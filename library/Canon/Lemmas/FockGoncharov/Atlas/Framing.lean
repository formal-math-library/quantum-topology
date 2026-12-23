/-
The framed local system of a gauge and of flags at the corners of the triangles.
-/
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag

/-!
# Framed local systems from triangles and edges

Let each triangle carry three flags at its centre, and each side an element of `PGL_m` that carries
the two flags at its ends to those of the glued side.  The local system of the crossings then has,
at the points near the corners, a flat field of flags, so it is framed and has the given flags as
flags at the corners.

## Main definitions and statements

* `FockGoncharov.IsGluedFlags T A G`: the crossings carry the flags at the ends of sides.
* `FockGoncharov.gluedSystem`, `FockGoncharov.isCornerFlag_gluedSystem`.
-/

open Surface Filter Topology CategoryTheory Set
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)

/-- The crossings `A` carry the flags `G` at the ends of each side to those of the glued side. -/
def IsGluedFlags (A : F × Fin 3 → PGL(m, K)) (G : F → Fin 3 → Flag K m) : Prop :=
  ∀ {f g : F} {k l : Fin 3}, T.IsMate (f, k) (g, l) →
    A (f, k) • G f k = G g (l + 1) ∧ A (f, k) • G f (k + 1) = G g l

/-- The points near the corners of the triangles. -/
def cornerRegion : Set ↥((P : Set M)ᶜ) :=
  {z | ∃ (f : F) (i : Fin 3) (x : idealTriangle),
    T.faceMap f x = z ∧ 1 / 2 < (x : Fin 3 → ℝ) i}

variable (η : F → idealTriangle → PGL(m, K)) (G : F → Fin 3 → Flag K m)

/-- The flag at a point near a corner, that of the corner seen from the point. -/
def vertexFlag (z : ↥((P : Set M)ᶜ)) : Flag K m :=
  open Classical in
  if h : ∃ (f : F) (i : Fin 3) (x : idealTriangle),
      T.faceMap f x = z ∧ 1 / 2 < (x : Fin 3 → ℝ) i then
    (η h.choose h.choose_spec.choose_spec.choose)⁻¹ • G h.choose h.choose_spec.choose
  else ((1 : GL (Fin m) K) : Flag K m)

variable {T η G} {A : F × Fin 3 → PGL(m, K)}

/-- The flag near a corner. -/
theorem vertexFlag_apply (hη : T.IsGauge A η) (hG : IsGluedFlags T A G) {f : F} {i : Fin 3}
    {x : idealTriangle} (hx : 1 / 2 < (x : Fin 3 → ℝ) i) :
    vertexFlag T η G (T.faceMap f x) = (η f x)⁻¹ • G f i := by
  have h : ∃ (g : F) (j : Fin 3) (y : idealTriangle),
      T.faceMap g y = T.faceMap f x ∧ 1 / 2 < (y : Fin 3 → ℝ) j := ⟨f, i, x, rfl, hx⟩
  rw [vertexFlag, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec.choose_spec
  generalize h.choose_spec.choose_spec.choose = y at h1 h2 ⊢
  generalize h.choose_spec.choose = j at h2 ⊢
  generalize h.choose = g at h1 ⊢
  rcases T.faceMap_eq_faceMap_iff.1 h1.symm with ⟨rfl, rfl⟩ | hgl
  · rw [eq_of_half_lt x.2 i hx h2]
  obtain ⟨k, l, hne, hs, hk, hl, e1, e2⟩ := hgl
  change (x : Fin 3 → ℝ) (k + 2) = 0 at hk
  change (y : Fin 3 → ℝ) (l + 2) = 0 at hl
  change (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) at e1
  change (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k at e2
  rw [hη ⟨hne, hs⟩ hk hl h1.symm, mul_inv_rev, mul_smul]
  congr 1
  rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
  · rw [← eq_of_half_lt y.2 (l + 1) (e2 ▸ hx) h2, ← (hG ⟨hne, hs⟩).1, inv_smul_smul]
  · rw [← eq_of_half_lt y.2 l (e1 ▸ hx) h2, ← (hG ⟨hne, hs⟩).2, inv_smul_smul]
  · rw [hk] at hx
    norm_num at hx

/-- Where a local primitive is defined near the corners, the flag it sees is locally constant. -/
theorem isOpen_vertexFlag_eq (hη : T.IsGauge A η) (hG : IsGluedFlags T A G) {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (a : F ⊕ E) (Ψ : Flag K m) :
    IsOpen {z | z ∈ (T.localPrimitives hη hσ).U a ∧ z ∈ cornerRegion T ∧
      (T.localPrimitives hη hσ).g a z • vertexFlag T η G z = Ψ} := by
  have hrep : ∀ {f : F} {x : idealTriangle}, T.faceMap f x ∈ cornerRegion T →
      ∃ i, 1 / 2 < (x : Fin 3 → ℝ) i := by
    rintro f x ⟨g, j, y, hy, hj⟩
    rcases T.faceMap_eq_faceMap_iff.1 hy with ⟨-, rfl⟩ | ⟨k, l, -, -, hk, -, e1, e2⟩
    · exact ⟨j, hj⟩
    change (y : Fin 3 → ℝ) (k + 2) = 0 at hk
    change (x : Fin 3 → ℝ) l = (y : Fin 3 → ℝ) (k + 1) at e1
    change (x : Fin 3 → ℝ) (l + 1) = (y : Fin 3 → ℝ) k at e2
    rcases eq_or_eq_add_one_or_eq_add_two k j with rfl | rfl | rfl
    · exact ⟨l + 1, e2 ▸ hj⟩
    · exact ⟨l, e1 ▸ hj⟩
    · rw [hk] at hj
      norm_num at hj
  rw [T.isOpen_iff_faceMap]
  intro f
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxU, hxV, hxΨ⟩
  obtain ⟨i, hi⟩ := hrep hxV
  have hi' : {w : idealTriangle | 1 / 2 < (w : Fin 3 → ℝ) i} ∈ 𝓝 x :=
    (isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)).mem_nhds hi
  rcases a with f₀ | e
  · obtain ⟨rfl, hpos⟩ := IdealTriangulation.faceMap_mem_inl.1 hxU
    have hpos' : {w : idealTriangle | ∀ j, 0 < (w : Fin 3 → ℝ) j} ∈ 𝓝 x :=
      eventually_all.2 fun j =>
        ((continuous_apply j).comp continuous_subtype_val).continuousAt.eventually
          (lt_mem_nhds (hpos j))
    filter_upwards [hi', hpos'] with w hw hwpos
    refine ⟨IdealTriangulation.faceMap_mem_inl.2 ⟨rfl, hwpos⟩, ⟨f, i, w, rfl, hw⟩,
      Eq.trans ?_ hxΨ⟩
    show T.facePrimitive η f (T.faceMap f w) • _ = T.facePrimitive η f (T.faceMap f x) • _
    rw [IdealTriangulation.facePrimitive_apply hwpos, IdealTriangulation.facePrimitive_apply hpos,
      vertexFlag_apply hη hG hw, vertexFlag_apply hη hG hi, smul_inv_smul, smul_inv_smul]
  · obtain ⟨j, hj, rfl⟩ := IdealTriangulation.faceMap_mem_inr.1 hxU
    have hj' : {w : idealTriangle | NearSide (w : Fin 3 → ℝ) j} ∈ 𝓝 x :=
      (IdealRealization.isOpen_nearSide j).mem_nhds hj
    filter_upwards [hi', hj'] with w hw hwj
    refine ⟨IdealTriangulation.faceMap_mem_inr.2 ⟨j, hwj, rfl⟩, ⟨f, i, w, rfl, hw⟩,
      Eq.trans ?_ hxΨ⟩
    show T.edgePrimitive A σ η _ (T.faceMap f w) • _ =
      T.edgePrimitive A σ η _ (T.faceMap f x) • _
    rw [IdealTriangulation.edgePrimitive_apply hη hσ hwj,
      IdealTriangulation.edgePrimitive_apply hη hσ hj, mul_smul, mul_smul,
      vertexFlag_apply hη hG hw, vertexFlag_apply hη hG hi, smul_inv_smul, smul_inv_smul]

/-- **The flags near the corners are flat.** -/
theorem vertexFlag_flat (hη : T.IsGauge A η) (hG : IsGluedFlags T A G) {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {x y : ↥((P : Set M)ᶜ)} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ cornerRegion T) :
    vertexFlag T η G y = transport (T.gaugeFunctor hη hσ) γ • vertexFlag T η G x := by
  set c := T.localPrimitives hη hσ
  let Φ : unitInterval → Flag K m := fun t =>
    (c.lift γ t).val • vertexFlag T η G (γ t)
  have hΦ : IsLocallyConstant Φ := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun Ψ => ?_
    have hW : IsOpen {p : c.Total | p.pt ∈ cornerRegion T ∧
        p.val • vertexFlag T η G p.pt = Ψ} := by
      refine c.isOpen_total_iff.2 fun a h => ?_
      convert isOpen_vertexFlag_eq hη hG hσ a (h⁻¹ • Ψ) using 1
      ext z
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
      · rw [eq_inv_smul_iff, smul_smul]
        exact h3
      · show (h * c.g a z) • vertexFlag T η G z = Ψ
        rw [mul_smul]
        exact (eq_inv_smul_iff).1 h3
    convert hW.preimage (c.lift γ).continuous using 1
    ext t
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, c.pt_lift, Φ]
    exact ⟨fun h => ⟨hγ t, h⟩, fun h => h.2⟩
  have h01 := hΦ.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (0 : unitInterval))
    (mem_univ 1)
  simp only [Φ, c.lift_zero, c.lift_one, one_smul, Path.source, Path.target] at h01
  show vertexFlag T η G y = (c.hol γ)⁻¹ • vertexFlag T η G x
  rw [h01, inv_smul_smul]

variable [CompactSpace M] [T2Space M]

/-- The points near a puncture are near the corners. -/
theorem exists_nhds_subset_cornerRegion (p : P) :
    ∃ U ∈ 𝓝 (p : M), ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ U → z ∈ cornerRegion T := by
  obtain ⟨U, hU, hUz⟩ := mem_comap.1 (eventually_exists_corner T p
    (s := fun _ i => {x | 1 / 2 < (x : Fin 3 → ℝ) i}) fun f i => preimage_mem_comap
      ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds (by norm_num)))
  refine ⟨U, hU, fun z hz => ?_⟩
  obtain ⟨f, i, x, hx, e, -⟩ := hUz hz
  exact ⟨f, i, x, e, hx⟩

/-- **The framed local system of glued flags.** -/
def gluedSystem (hη : T.IsGauge A η) (hG : IsGluedFlags T A G) {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) : FramedLocalSystem K m P where
  localSystem := T.gaugeFunctor hη hσ
  flag _ := vertexFlag T η G
  flag_flat p :=
    let ⟨U, hU, hUV⟩ := exists_nhds_subset_cornerRegion (T := T) p
    ⟨U, hU, fun _ _ γ hγ => vertexFlag_flat hη hG hσ γ fun t => hUV _ (hγ t)⟩

/-- The transport of the system of glued flags inside a face. -/
theorem classTransport_gluedSystem (hη : T.IsGauge A η) (hG : IsGluedFlags T A G)
    {σ : E → F × Fin 3} (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (f : F) (x y : idealTriangle) :
    classTransport (gluedSystem hη hG hσ).localSystem (T.faceClass f x y) =
      (η f y)⁻¹ * η f x :=
  IdealTriangulation.classTransport_gaugeFunctor hη hσ f x y

/-- **The flags at the corners of the system of glued flags.** -/
theorem isCornerFlag_gluedSystem (hη : T.IsGauge A η) (hG : IsGluedFlags T A G)
    {σ : E → F × Fin 3} (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (f : F) (i : Fin 3)
    (y : idealTriangle) :
    IsCornerFlag T (gluedSystem hη hG hσ) f i y ((η f y)⁻¹ • G f i) := by
  have hP : ((P : Set M)).Finite := P.finite_toSet
  have hj : IsOpenEmbedding (fun z => (T.toHomeomorph z : M)) :=
    (hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp T.toHomeomorph.isOpenEmbedding
  have hr : range (fun z => (T.toHomeomorph z : M)) = (P : Set M)ᶜ := by
    show range (Subtype.val ∘ T.toHomeomorph) = _
    rw [range_comp, T.toHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨p, hp, hpt⟩ := IdealRealization.exists_tendsto_mk_of_isOpenEmbedding hP hj hr f i
  have hlt : ∀ᶠ v in 𝓝 (Pi.single i 1 : Fin 3 → ℝ), 1 / 2 < v i :=
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (by norm_num))
  refine isCornerFlag_iff.2 ⟨⟨p, hp⟩, hpt.mono_left (Tendsto.le_comap ?_),
    (eventually_comap.2 (hlt.mono fun v hv z hz => hz ▸ hv)).mono fun z hz => ?_⟩
  · simpa [Function.comp_def] using
      ((continuous_apply i).tendsto (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).comp tendsto_comap
  · rw [classTransport_gluedSystem]
    show (η f y)⁻¹ • G f i = _ • vertexFlag T η G (T.faceMap f z)
    rw [vertexFlag_apply hη hG hz, smul_smul, mul_assoc, mul_inv_cancel, mul_one]

end FockGoncharov
