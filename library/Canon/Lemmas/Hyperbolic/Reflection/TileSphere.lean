/-
The isometries of hyperbolic 3-space at the sphere at infinity, and shadows of sets there.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.SphereAction

/-!
# Isometries at infinity and shadows

Every isometry of the upper half-space extends to the sphere at infinity.  For a set `S` of points
of hyperbolic space, `innerShadow S` is the set of the points at infinity near which all points
belong to `S`, and `outerShadow S` the set of those near which points of `S` occur.  The first is
open, the second is closed, and both move with the isometries.

## Main results

* `Hyperbolic.tendsto_sphereMap`: the extension of an isometry.
* `Hyperbolic.sphereMap_moebius`: on Möbius transformations it is `moebiusAtInfinity`.
* `Hyperbolic.sphereAction`: the action of the isometry group on the sphere.
* `Hyperbolic.isOpen_innerShadow`, `Hyperbolic.isClosed_outerShadow`.
-/

open Filter Topology Set Matrix
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- Every point at infinity is approached by points of hyperbolic space. -/
instance idealNhds_neBot (w : OnePoint ℂ) : (idealNhds w).NeBot := by
  have key : ∃ f : ℕ → UpperHalfSpace, Tendsto f atTop (idealNhds w) := by
    induction w using OnePoint.rec with
    | infty =>
      exact ⟨fun n => mk 0 ((n : ℝ) + 1) n.cast_add_one_pos, tendsto_idealNhds_infty_of_t
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)⟩
    | coe b =>
      refine ⟨fun n => mk b (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat,
        tendsto_idealNhds_coe_iff.2 ?_⟩
      simpa using tendsto_const_nhds.prodMk_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨f, hf⟩ := key
  exact (map_neBot (f := atTop) (m := f)).mono hf

/-- The reflection `(z, t) ↦ (conj z, t)` is complex conjugation at infinity. -/
theorem tendsto_reflection_idealNhds (w : OnePoint ℂ) :
    Tendsto reflection (idealNhds w) (idealNhds (w.map (starRingEnd ℂ))) := by
  have hid : Tendsto (id : UpperHalfSpace → UpperHalfSpace) (idealNhds w) (idealNhds w) :=
    tendsto_id
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty]
    rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded] at hid ⊢
    simpa [Prod.norm_def, reflection_apply_z, reflection_apply_t] using hid
  | coe b =>
    rw [OnePoint.map_some]
    rw [tendsto_idealNhds_coe_iff] at hid ⊢
    have hc : Continuous fun q : ℂ × ℝ => (starRingEnd ℂ q.1, q.2) :=
      (Complex.continuous_conj.comp continuous_fst).prodMk continuous_snd
    simpa [Function.comp_def, reflection_apply_z, reflection_apply_t] using
      (hc.tendsto (b, 0)).comp hid

/-- An isometry has a limit at every point at infinity. -/
theorem exists_tendsto_idealNhds (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    ∃ w', Tendsto g (idealNhds w) (idealNhds w') := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact ⟨_, tendsto_smul_idealNhds A w⟩
  · exact ⟨_, (tendsto_smul_idealNhds A _).comp (tendsto_reflection_idealNhds w)⟩

/-- The extension of an isometry to the sphere at infinity. -/
def sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) : OnePoint ℂ :=
  (exists_tendsto_idealNhds g w).choose

/-- The defining property of the extension. -/
theorem tendsto_sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    Tendsto g (idealNhds w) (idealNhds (sphereMap g w)) :=
  (exists_tendsto_idealNhds g w).choose_spec

/-- The extension is the only limit. -/
theorem sphereMap_eq_of_tendsto {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w w' : OnePoint ℂ}
    (h : Tendsto g (idealNhds w) (idealNhds w')) : sphereMap g w = w' :=
  eq_of_tendsto_idealNhds (tendsto_sphereMap g w) h

/-- The identity extends by the identity. -/
theorem sphereMap_one (w : OnePoint ℂ) : sphereMap 1 w = w :=
  sphereMap_eq_of_tendsto tendsto_id

/-- The extension respects composition. -/
theorem sphereMap_mul (g h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    sphereMap (g * h) w = sphereMap g (sphereMap h w) :=
  sphereMap_eq_of_tendsto ((tendsto_sphereMap g _).comp (tendsto_sphereMap h w))

/-- The isometry group acts on the sphere at infinity. -/
@[reducible]
def sphereAction : MulAction (UpperHalfSpace ≃ᵢ UpperHalfSpace) (OnePoint ℂ) where
  smul := sphereMap
  one_smul := sphereMap_one
  mul_smul := sphereMap_mul

/-- An isometry and its inverse are inverse to each other at infinity. -/
theorem sphereMap_inv_apply (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    sphereMap g⁻¹ (sphereMap g w) = w := by
  rw [← sphereMap_mul, inv_mul_cancel, sphereMap_one]

/-- An isometry and its inverse are inverse to each other at infinity. -/
theorem sphereMap_apply_inv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    sphereMap g (sphereMap g⁻¹ w) = w := by
  rw [← sphereMap_mul, mul_inv_cancel, sphereMap_one]

/-- A Poincaré extension is the Möbius transformation at infinity. -/
theorem sphereMap_moebius (A : SL(2, ℂ)) (w : OnePoint ℂ) :
    sphereMap (moebius A) w = moebiusAtInfinity A w :=
  sphereMap_eq_of_tendsto (tendsto_smul_idealNhds A w)

/-- The extension of an isometry is continuous. -/
theorem continuous_sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Continuous (sphereMap g) := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · rw [show sphereMap (moebius A) = moebiusAtInfinity A from funext (sphereMap_moebius A)]
    exact OnePoint.continuous_gl_smul _
  · rw [show sphereMap (moebius A * reflection) =
        moebiusAtInfinity A ∘ Complex.conjLIE.toHomeomorph.onePointCongr from funext fun w => by
      rw [sphereMap_mul, sphereMap_moebius,
        sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds w)]
      rfl]
    exact (OnePoint.continuous_gl_smul _).comp
      Complex.conjLIE.toHomeomorph.onePointCongr.continuous

/-- The points at infinity near which all points of hyperbolic space lie in `S`. -/
def innerShadow (S : Set UpperHalfSpace) : Set (OnePoint ℂ) := {w | ∀ᶠ p in idealNhds w, p ∈ S}

/-- The points at infinity near which points of `S` occur. -/
def outerShadow (S : Set UpperHalfSpace) : Set (OnePoint ℂ) := {w | ∃ᶠ p in idealNhds w, p ∈ S}

/-- The two shadows are complementary. -/
theorem compl_innerShadow (S : Set UpperHalfSpace) : (innerShadow S)ᶜ = outerShadow Sᶜ :=
  Set.ext fun w => (not_eventually : (¬∀ᶠ p in idealNhds w, p ∈ S) ↔ _)

/-- The inner shadow lies in the outer one. -/
theorem innerShadow_subset (S : Set UpperHalfSpace) : innerShadow S ⊆ outerShadow S :=
  fun _ hw => Eventually.frequently hw

/-- An inner shadow is open. -/
theorem isOpen_innerShadow (S : Set UpperHalfSpace) : IsOpen (innerShadow S) := by
  refine isOpen_iff_forall_mem_open.2 fun w (hw : S ∈ idealNhds w) => ?_
  obtain ⟨V, hV, hVS⟩ := mem_comap.1 hw
  obtain ⟨U, hUV, hUo, hwU⟩ := mem_nhds_iff.1 hV
  refine ⟨(OnePoint.map fun b : ℂ => ((b, 0) : ℂ × ℝ)) ⁻¹' U, fun w' hw' => ?_,
    hUo.preimage (OnePoint.continuous_map (by fun_prop) ?_), hwU⟩
  · exact mem_comap.2 ⟨U, hUo.mem_nhds hw', (preimage_mono hUV).trans hVS⟩
  · rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop)
      (fun a b h => congrArg Prod.fst h) (isClosedMap_prodMk_right (0 : ℝ))).tendsto_cocompact

/-- An outer shadow is closed. -/
theorem isClosed_outerShadow (S : Set UpperHalfSpace) : IsClosed (outerShadow S) := by
  rw [← compl_compl S, ← compl_innerShadow]
  exact (isOpen_innerShadow _).isClosed_compl

/-- The image of an inner shadow. -/
theorem sphereMap_mem_innerShadow_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (S : Set UpperHalfSpace) (w : OnePoint ℂ) :
    sphereMap g w ∈ innerShadow S ↔ w ∈ innerShadow (g ⁻¹' S) := by
  refine ⟨fun h => (tendsto_sphereMap g w).eventually h, fun h => ?_⟩
  have := (tendsto_sphereMap g⁻¹ (sphereMap g w))
  rw [sphereMap_inv_apply] at this
  filter_upwards [this.eventually h] with p hp
  rwa [mem_preimage, IsometryEquiv.apply_inv_self] at hp

/-- The image of an outer shadow. -/
theorem sphereMap_mem_outerShadow_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (S : Set UpperHalfSpace) (w : OnePoint ℂ) :
    sphereMap g w ∈ outerShadow S ↔ w ∈ outerShadow (g ⁻¹' S) := by
  rw [← compl_compl S, preimage_compl, ← compl_innerShadow, ← compl_innerShadow, mem_compl_iff,
    mem_compl_iff, sphereMap_mem_innerShadow_iff]

/-- An isometry fixes a point at infinity near which it has fixed points. -/
theorem sphereMap_eq_self_of_mem_outerShadow {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {w : OnePoint ℂ} (h : w ∈ outerShadow {p | g p = p}) : sphereMap g w = w := by
  have hne : (idealNhds w ⊓ 𝓟 {p | g p = p}).NeBot := frequently_mem_iff_neBot.1 h
  refine eq_of_tendsto_idealNhds (l := idealNhds w ⊓ 𝓟 {p | g p = p})
    ((tendsto_sphereMap g w).mono_left inf_le_left)
    ((tendsto_id.mono_left inf_le_left).congr' ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp using hp.symm

end Hyperbolic
