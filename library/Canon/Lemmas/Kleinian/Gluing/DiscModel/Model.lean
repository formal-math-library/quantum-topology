/-
The quasiconformal model of a disc of finite area.
-/
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Kleinian.FiniteArea.Discrete
import Canon.Lemmas.Kleinian.Gluing.DiscModel.Correspondence

/-!
# The model of a disc of finite area

A Jordan disc of finite area modulo a discrete group is the image of the upper half-plane under a
quasiconformal homeomorphism of the sphere that carries the isometries preserving the disc,
reversing ones included, to isometries preserving the half-plane.

## Main results

* `Kleinian.Gluing.exists_discModel_of_infty`: the model of a disc through infinity.
* `Kleinian.Gluing.exists_discModel`: the model.
-/

open Set Filter Topology Hyperbolic Complex MeasureTheory BarycentricExtension
open Kleinian.Uniformisation MeasurableRiemann
open scoped MatrixGroups OnePoint UpperHalfPlane ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- A real matrix, after the symmetry of the parity of `g`, is the action of an isometry of that
parity. -/
theorem exists_isometry_realMoebius (x : SL(2, ℝ)) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (h ∈ orientationPreserving ↔ g ∈ orientationPreserving) ∧ ∀ z : ℂ, z.im ≠ 0 →
        sphereMap h (z : OnePoint ℂ) =
          (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) (symmetryOf g z) : OnePoint ℂ) := by
  set X := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) x
  have hX : ∀ w : ℂ, w.im ≠ 0 → moebiusAtInfinity X (w : OnePoint ℂ) =
      (realMoebius (x 0 0) (x 0 1) (x 1 0) (x 1 1) w : OnePoint ℂ) := fun w hw => by
    rw [moebiusAtInfinity_coe_div]
    · rfl
    · exact BarycentricExtension.denom_ne_zero (det_entries_pos x) hw
  by_cases hop : g ∈ orientationPreserving
  · refine ⟨moebius X, iff_of_true ⟨X, rfl⟩ hop, fun z hz => ?_⟩
    rw [sphereMap_moebius, symmetryOf, if_pos hop, hX z hz]
  let D : SL(2, ℂ) := ⟨!![I, 0; 0, -I], by simp [Matrix.det_fin_two]⟩
  refine ⟨moebius X * (moebius D * reflection), iff_of_false (fun h => ?_) hop, fun z hz => ?_⟩
  · exact reflection_notMem_orientationPreserving ((orientationPreserving.mul_mem_cancel_left
      ⟨D, rfl⟩).1 ((orientationPreserving.mul_mem_cancel_left ⟨X, rfl⟩).1 h))
  · rw [sphereMap_mul, sphereMap_mul, sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds _),
      OnePoint.map_some, sphereMap_moebius, sphereMap_moebius,
      moebiusAtInfinity_coe_div (by simp [D]),
      show (D 0 0 * conj z + D 0 1) / (D 1 0 * conj z + D 1 1) = -conj z by
        simp [D]
        field_simp,
      hX _ (by simpa using hz), symmetryOf, if_neg hop]

/-- **The model of a disc through infinity.** -/
theorem exists_discModel_of_infty {Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΔ : DiscreteTopology (Δ.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hinf : (∞ : OnePoint ℂ) ∈ frontier U) (hstab : ∀ g ∈ Δ, sphereMap g '' U = U)
    {A : SL(2, ℂ)} {h : ℂ → ℂ} {D : Set ℂ} (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hi : InjOn h {z | 0 < z.im}) (him : ((↑) ∘ h) '' {z : ℂ | 0 < z.im} = moebiusAtInfinity A '' U)
    (hDsub : D ⊆ {z | 0 < z.im}) (hDm : MeasurableSet D)
    (hDfin : ∫⁻ z in D, ENNReal.ofReal (1 / z.im ^ 2) < ⊤)
    (hcov : ∀ p ∈ U, ∃ g ∈ Δ, g ∈ orientationPreserving ∧
      moebiusAtInfinity A (sphereMap g p) ∈ ((↑) ∘ h) '' D) :
    ∃ (k : ℝ) (F : ℂ ≃ₜ ℂ) (B : SL(2, ℂ)), 0 ≤ k ∧ k < 1 ∧ IsNormalisedQC k F ∧
      F.onePointCongr.trans (moebiusHomeomorph B) '' ((↑) '' {z : ℂ | 0 < z.im}) = U ∧
      ∀ g ∈ Δ, ∃ e : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        (e ∈ orientationPreserving ↔ g ∈ orientationPreserving) ∧
        sphereMap e '' ((↑) '' {z : ℂ | 0 < z.im}) = (↑) '' {z : ℂ | 0 < z.im} ∧
        ∀ p, F.onePointCongr.trans (moebiusHomeomorph B) (sphereMap e p) =
          sphereMap g (F.onePointCongr.trans (moebiusHomeomorph B) p) := by
  obtain ⟨R₁, W₁, g₀, hW₁, h₁, hRh⟩ := exists_isHalfPlaneMap hU hinf hd hi him
  obtain ⟨hVJ, hVfr⟩ := hU.compl_closure
  set V := (closure U)ᶜ
  obtain ⟨A₂, f₂, hf₂, hf₂i, hf₂m⟩ := hVJ.exists_riemannMap
  obtain ⟨R₂, W₂, -, hW₂, h₂, -⟩ := exists_isHalfPlaneMap hVJ (hVfr.symm ▸ hinf) hf₂ hf₂i hf₂m
  have hpre : ∀ {W : Set ℂ} {S : Set (OnePoint ℂ)}, (↑) '' W = S → W = (↑) ⁻¹' S :=
    fun e => by rw [← e, OnePoint.coe_injective.preimage_image]
  have hop := OnePoint.isOpenEmbedding_coe.isOpenMap (X := ℂ)
  have hclW : closure W₁ = ((↑) : ℂ → OnePoint ℂ) ⁻¹' closure U := by
    rw [hop.preimage_closure_eq_closure_preimage OnePoint.continuous_coe, ← hpre hW₁]
  have hW₂c : W₂ = (closure W₁)ᶜ := by rw [hclW, hpre hW₂, preimage_compl]
  have hdisj : Disjoint W₁ W₂ := hW₂c ▸ disjoint_compl_right.mono_left subset_closure
  have hcover : closure W₁ ∪ W₂ = univ := hW₂c ▸ union_compl_self _
  have hfr : frontier W₂ = frontier W₁ := by
    rw [hpre hW₂, hpre hW₁, ← hop.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe,
      hVfr, hop.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe]
  obtain ⟨φ, heq⟩ := exists_boundaryMap h₁ h₂ hdisj hfr
  have hstabV : ∀ g ∈ Δ, sphereMap g '' V = V := fun g hg => by
    show sphereHomeomorph g '' V = V
    rw [(sphereHomeomorph g).image_compl, (sphereHomeomorph g).image_closure,
      show sphereHomeomorph g '' U = U from hstab g hg]
  -- the group in the first map
  let Γ : Subgroup SL(2, ℝ) :=
    { carrier := {x | ∃ M ∈ Δ.comap moebius, ∀ z : ℍ,
        (R₁ ↑(x • z) : OnePoint ℂ) = moebiusAtInfinity M (R₁ z : OnePoint ℂ)}
      one_mem' := ⟨1, one_mem _, fun z => by
        rw [one_smul, ← sphereMap_moebius, map_one, sphereMap_one]⟩
      mul_mem' := by
        rintro x y ⟨M, hM, hx⟩ ⟨N, hN, hy⟩
        exact ⟨M * N, mul_mem hM hN, fun z => by rw [mul_smul, hx, hy, moebiusAtInfinity_mul]⟩
      inv_mem' := by
        rintro x ⟨M, hM, hx⟩
        refine ⟨M⁻¹, inv_mem hM, fun z => ?_⟩
        have := hx (x⁻¹ • z)
        rw [smul_inv_smul] at this
        rw [this, moebiusAtInfinity_inv_apply] }
  have : DiscreteTopology Γ := FiniteArea.discreteTopology_of_smul
    (h₁.differentiableOn.continuousOn) (h₁.injOn.mono fun _ hz => mem_closedHalfPlane_of_pos hz)
    (Δ := Δ.comap moebius) (by
      show moebius (-1) ∈ Δ
      rw [moebius_neg, map_one]
      exact one_mem _) fun x hx => hx
  set D₁ : Set ℍ := UpperHalfPlane.coe ⁻¹' D
  have hD₁ : MeasurableSet ((g₀ • ·) ⁻¹' D₁) :=
    (continuous_const_smul g₀).measurable (UpperHalfPlane.measurable_coe hDm)
  have hfin : volume ((g₀ • ·) ⁻¹' D₁) ≠ ⊤ := by
    rw [show volume ((g₀ • ·) ⁻¹' D₁) = volume D₁ from
      SMulInvariantMeasure.measure_preimage_smul (g₀ : GL (Fin 2) ℝ)
        (UpperHalfPlane.measurable_coe hDm), UpperHalfPlane.volume_eq_lintegral,
      show UpperHalfPlane.coe '' D₁ = D from
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, hDsub hz⟩, rfl⟩]
    refine (lt_of_eq_of_lt (setLIntegral_congr_fun hDm fun z hz => ?_) hDfin).ne
    have hz0 : 0 < z.im := hDsub hz
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos hz0, div_pow, one_pow]
  have hmeet : ∀ z : ℍ, ∃ x ∈ Γ, x • z ∈ (g₀ • ·) ⁻¹' D₁ := fun z => by
    obtain ⟨g, hgΔ, hgop, d, hdD, hd'⟩ := hcov (R₁ z) (hW₁ ▸ mem_image_of_mem _
      (h₁.image_upper ▸ mem_image_of_mem R₁ z.im_pos))
    obtain ⟨M, rfl⟩ := hgop
    obtain ⟨x, hx⟩ := exists_smul_eq_sphereMap h₁ hW₁ (hstab _ hgΔ)
    have hop' : moebius M ∈ orientationPreserving := ⟨M, rfl⟩
    simp only [symmetryOf, if_pos hop'] at hx
    refine ⟨x, ⟨M, hgΔ, fun w => by rw [hx, sphereMap_moebius]⟩, ?_⟩
    show ((g₀ • x • z : ℍ) : ℂ) ∈ D
    rwa [show ((g₀ • x • z : ℍ) : ℂ) = d from
      hi (UpperHalfPlane.im_pos _) (hDsub hdD) (OnePoint.coe_injective (by
        rw [← hRh, hx]
        exact hd'.symm))]
  obtain ⟨k, hk0, hk1, hk⟩ := exists_norm_dilatationOf_le φ Γ hD₁ hfin hmeet fun x hx => by
    obtain ⟨M, hM, hxM⟩ := hx
    have hop' : moebius M ∈ orientationPreserving := ⟨M, rfl⟩
    obtain ⟨ψ, x', y, -, -, hint, hψ, -⟩ := exists_intertwines_of_smul h₁ h₂ hW₂
      (hstabV _ hM) heq (x := x) fun z => by
        simp only [symmetryOf, if_pos hop']
        rw [hxM, sphereMap_moebius]
    exact ⟨y, hψ hop' ▸ hint⟩
  obtain ⟨F, a, b, ha, hF, hfF⟩ :=
    exists_isNormalisedQC_gluedMap h₁ h₂ hdisj hcover heq hk0 hk1 hk
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self a
  have hs0 : s ≠ 0 := fun e => ha (by rw [hs, e, mul_zero])
  let B : SL(2, ℂ) := ⟨!![s, b / s; 0, s⁻¹], by simp [Matrix.det_fin_two, hs0]⟩
  set Ψ := F.onePointCongr.trans (moebiusHomeomorph B)
  have hΨ : ∀ z : ℂ, Ψ (z : OnePoint ℂ) = (gluedMap R₁ R₂ φ z : OnePoint ℂ) := fun z => by
    show moebiusAtInfinity B (F z : OnePoint ℂ) = _
    rw [moebiusAtInfinity_coe_div (by simp [B, hs0]), hfF, hs]
    congr 1
    simp [B]
    field_simp
  have hΨu : Ψ '' ((↑) '' {z : ℂ | 0 < z.im}) = U := by
    rw [← hW₁, ← h₁.image_upper, image_image, image_image]
    exact image_congr fun z (hz : 0 < z.im) => by rw [hΨ, gluedMap_of_nonneg hz.le]
  refine ⟨k, F, B, hk0, hk1, hF, hΨu, fun g hg => ?_⟩
  obtain ⟨x, hx⟩ := exists_realMoebius_gluedMap h₁ h₂ hW₁ hW₂ (hstab g hg) (hstabV g hg) heq
  obtain ⟨e, hop', he⟩ := exists_isometry_realMoebius x g
  have hall : ∀ p, Ψ (sphereMap e p) = sphereMap g (Ψ p) := by
    refine congrFun (Continuous.ext_on dense_upperSphere_union_lowerSphere
      (Ψ.continuous.comp (continuous_sphereMap e)) ((continuous_sphereMap g).comp Ψ.continuous)
      fun p hp => ?_)
    obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, z.im ≠ 0 ∧ (z : OnePoint ℂ) = p := by
      rcases hp with hp | hp
      · obtain ⟨z, hz, rfl⟩ := hp
        exact ⟨z, ne_of_gt hz, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hp
        exact ⟨z, ne_of_lt hz, rfl⟩
    show Ψ (sphereMap e (z : OnePoint ℂ)) = sphereMap g (Ψ (z : OnePoint ℂ))
    rw [he z hz, hΨ, hΨ, hx z hz]
  refine ⟨e, hop', Ψ.injective.image_injective ?_, hall⟩
  show Ψ '' (sphereMap e '' _) = _
  rw [image_image, image_congr fun p _ => hall p, ← image_image (sphereMap g), hΨu, hstab g hg]

/-- **The quasiconformal model of a disc of finite area.** -/
theorem exists_discModel {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) :
    ∃ (k : ℝ) (F : ℂ ≃ₜ ℂ) (B : SL(2, ℂ)), 0 ≤ k ∧ k < 1 ∧ IsNormalisedQC k F ∧
      F.onePointCongr.trans (moebiusHomeomorph B) '' ((↑) '' {z : ℂ | 0 < z.im}) = U ∧
      ∀ g ∈ G ⊓ setStabiliser U, ∃ e : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        (e ∈ orientationPreserving ↔ g ∈ orientationPreserving) ∧
        sphereMap e '' ((↑) '' {z : ℂ | 0 < z.im}) = (↑) '' {z : ℂ | 0 < z.im} ∧
        ∀ p, F.onePointCongr.trans (moebiusHomeomorph B) (sphereMap e p) =
          sphereMap g (F.onePointCongr.trans (moebiusHomeomorph B) p) := by
  obtain ⟨A, h, D, hd, hi, him, hDsub, hDm, hDfin, hcov⟩ := hfa
  obtain ⟨q, hq⟩ : (frontier U).Nonempty := by
    obtain ⟨ψ, rfl⟩ := hU
    rw [← ψ.image_frontier, frontier_coe_upper]
    exact ⟨_, mem_image_of_mem _ infty_mem_realCircle⟩
  -- a transformation taking a boundary point to infinity
  obtain ⟨T, hT⟩ : ∃ T : SL(2, ℂ), moebiusAtInfinity T q = ∞ := by
    induction q using OnePoint.rec with
    | infty => exact ⟨1, by rw [← sphereMap_moebius, map_one, sphereMap_one]⟩
    | coe z =>
      exact ⟨⟨!![0, 1; -1, z], by simp [Matrix.det_fin_two]⟩,
        moebiusAtInfinity_coe_pole (show (-1 : ℂ) * z + z = 0 by ring)⟩
  set t := moebius T
  set c : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    (MulAut.conj t).toMonoidHom
  have hc : ∀ g p, sphereMap (c g) (sphereMap t p) = sphereMap t (sphereMap g p) := fun g p => by
    show sphereMap (t * g * t⁻¹) _ = _
    rw [sphereMap_mul, sphereMap_mul, sphereMap_inv_apply]
  set U' := sphereMap t '' U
  set Δ := (G ⊓ setStabiliser U).map c
  have hΔ : DiscreteTopology (Δ.comap moebius) := by
    have : DiscreteTopology ((G ⊓ setStabiliser U).comap moebius) :=
      DiscreteTopology.of_subset hG (Subgroup.comap_mono inf_le_left)
    have hmem : ∀ M ∈ Δ.comap moebius,
        T⁻¹ * M * T ∈ (G ⊓ setStabiliser U).comap moebius := fun M hM => by
      obtain ⟨g, hg, hgM⟩ := hM
      show moebius (T⁻¹ * M * T) ∈ G ⊓ setStabiliser U
      rw [map_mul, map_mul, map_inv, ← hgM]
      show (moebius T)⁻¹ * (t * g * t⁻¹) * moebius T ∈ _
      simpa [t, mul_assoc] using hg
    refine DiscreteTopology.of_continuous_injective
      (f := fun M : Δ.comap moebius => (⟨T⁻¹ * M * T, hmem M M.2⟩ :
        (G ⊓ setStabiliser U).comap moebius)) ?_ ?_
    · exact Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul
        continuous_const) _
    · exact fun u v e => Subtype.ext (mul_left_cancel (mul_right_cancel (Subtype.ext_iff.1 e)))
  have hinf : (∞ : OnePoint ℂ) ∈ frontier U' := by
    rw [show U' = sphereHomeomorph t '' U from rfl, ← (sphereHomeomorph t).image_frontier]
    exact ⟨q, hq, (sphereMap_moebius T q).trans hT⟩
  have hstab : ∀ g ∈ Δ, sphereMap g '' U' = U' := by
    rintro _ ⟨g, hg, rfl⟩
    show sphereMap (c g) '' (sphereMap t '' U) = sphereMap t '' U
    rw [image_image, image_congr fun p _ => hc g p, ← image_image (sphereMap t),
      mem_setStabiliser.1 hg.2]
  have hA : ∀ p, moebiusAtInfinity (A * T⁻¹) (sphereMap t p) = moebiusAtInfinity A p := fun p => by
    rw [moebiusAtInfinity_mul, sphereMap_moebius, moebiusAtInfinity_inv_apply]
  obtain ⟨k, F, B, hk0, hk1, hF, hΨu, hequiv⟩ := exists_discModel_of_infty hΔ
    (hU.sphereMap_image t) hinf hstab (A := A * T⁻¹) hd hi
    (by rw [him, image_image, image_congr fun p _ => hA p]) hDsub hDm hDfin
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨g, hg, hgop, hgp⟩ := hcov p hp
      exact ⟨c g, ⟨g, hg, rfl⟩, mul_mem (mul_mem ⟨T, rfl⟩ hgop) (inv_mem ⟨T, rfl⟩),
        by rwa [hc, hA]⟩)
  have hB : ∀ p, F.onePointCongr.trans (moebiusHomeomorph (T⁻¹ * B)) p =
      moebiusAtInfinity T⁻¹ (F.onePointCongr.trans (moebiusHomeomorph B) p) := fun p => by
    show moebiusAtInfinity (T⁻¹ * B) _ = _
    rw [moebiusAtInfinity_mul]
    rfl
  refine ⟨k, F, T⁻¹ * B, hk0, hk1, hF, ?_, fun g hg => ?_⟩
  · rw [image_congr fun p _ => hB p, ← image_image (moebiusAtInfinity T⁻¹), hΨu, image_image,
      image_congr fun p _ => (by rw [sphereMap_moebius, moebiusAtInfinity_inv_apply] :
        moebiusAtInfinity T⁻¹ (sphereMap t p) = p), image_id']
  · obtain ⟨e, hop, he, hall⟩ := hequiv (c g) ⟨g, hg, rfl⟩
    refine ⟨e, hop.trans ?_, he, fun p => ?_⟩
    · have ht : t ∈ orientationPreserving := ⟨T, rfl⟩
      show t * g * t⁻¹ ∈ _ ↔ _
      rw [orientationPreserving.mul_mem_cancel_right (inv_mem ht),
        orientationPreserving.mul_mem_cancel_left ht]
    · rw [hB, hB, hall]
      generalize F.onePointCongr.trans (moebiusHomeomorph B) p = r
      have hr : sphereMap t (moebiusAtInfinity T⁻¹ r) = r := by
        rw [sphereMap_moebius, moebiusAtInfinity_apply_inv]
      conv_lhs => rw [← hr, hc, sphereMap_moebius, moebiusAtInfinity_inv_apply]

end Kleinian.Gluing
