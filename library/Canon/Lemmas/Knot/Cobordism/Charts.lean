/-
Positive parametrizations of surfaces, and the pieces of link cobordisms: collars and rescaled
pieces.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.CylinderChart

section

/-
Positive parametrizations of surfaces: restriction, localization, transport, and cylinders.
-/

/-!
# Positive parametrizations

General facts on `Knot.IsPositiveChart`: restriction to a smaller open set, change of the surface
and of the pair of forms away from the image, transport by a smooth homeomorphism, and the
parametrizations of the cylinder over a link.
-/

open scoped Manifold ContDiff

namespace Knot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem wedge_apply (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) :
    wedge ab u w = ab.1 u * ab.2 w - ab.1 w * ab.2 u := rfl

/-- The exterior product of two forms changes its sign when its two arguments are exchanged. -/
theorem wedge_swap (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) :
    wedge ab w u = -wedge ab u w := by
  rw [wedge_apply, wedge_apply]
  ring

namespace IsPositiveChart

variable {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}

theorem isOpen (h : IsPositiveChart S c V φ) : IsOpen V := h.1

theorem contDiffOn (h : IsPositiveChart S c V φ) : ContDiffOn ℝ ∞ φ V := h.2.1

theorem injOn (h : IsPositiveChart S c V φ) : Set.InjOn φ V := h.2.2.1

theorem exists_isOpen_image (h : IsPositiveChart S c V φ) {V' : Set (ℝ × ℝ)} (hV' : V' ⊆ V)
    (ho : IsOpen V') : ∃ U : Set E, IsOpen U ∧ φ '' V' = S ∩ U := h.2.2.2.1 V' hV' ho

theorem wedge_pos (h : IsPositiveChart S c V φ) {q : ℝ × ℝ} (hq : q ∈ V) :
    0 < wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := h.2.2.2.2 q hq

theorem differentiableAt (h : IsPositiveChart S c V φ) {q : ℝ × ℝ} (hq : q ∈ V) :
    DifferentiableAt ℝ φ q :=
  (h.contDiffOn.differentiableOn (by simp) q hq).differentiableAt (h.isOpen.mem_nhds hq)

theorem mapsTo (h : IsPositiveChart S c V φ) : Set.MapsTo φ V S := by
  intro q hq
  obtain ⟨U, -, hU⟩ := h.exists_isOpen_image subset_rfl h.isOpen
  have : φ q ∈ φ '' V := ⟨q, hq, rfl⟩
  rw [hU] at this
  exact this.1

/-- A positive parametrization stays one on every smaller open set. -/
theorem mono (h : IsPositiveChart S c V φ) {V₁ : Set (ℝ × ℝ)} (hV₁ : V₁ ⊆ V) (ho : IsOpen V₁) :
    IsPositiveChart S c V₁ φ :=
  ⟨ho, h.contDiffOn.mono hV₁, h.injOn.mono hV₁,
    fun _ hV' hV'o => h.exists_isOpen_image (hV'.trans hV₁) hV'o,
    fun _ hq => h.wedge_pos (hV₁ hq)⟩

/-- A positive parametrization of `S` with image in an open set `U₀` is one of every set `S'`
that agrees with `S` inside `U₀`, for every pair of forms that agrees with the given one on the
image. -/
theorem of_inter_eq (h : IsPositiveChart S c V φ) {S' : Set E}
    {c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {U₀ : Set E} (hU₀ : IsOpen U₀)
    (hS : S ∩ U₀ = S' ∩ U₀) (hφ : ∀ q ∈ V, φ q ∈ U₀) (hc : ∀ q ∈ V, c' (φ q) = c (φ q)) :
    IsPositiveChart S' c' V φ := by
  refine ⟨h.isOpen, h.contDiffOn, h.injOn, fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_image hV' hV'o
    refine ⟨U ∩ U₀, hU.inter hU₀, ?_⟩
    have hsub : φ '' V' ⊆ U₀ := by
      rintro _ ⟨q, hq, rfl⟩
      exact hφ q (hV' hq)
    rw [← Set.inter_eq_left.2 hsub, hUeq, Set.inter_assoc, Set.inter_comm U U₀,
      ← Set.inter_assoc, hS, Set.inter_assoc]
  · rw [hc q hq]
    exact h.wedge_pos hq

/-- Transport of a positive parametrization by a smooth homeomorphism `Ψ`: if the pair of forms
`c'` is positive on the images under the derivative of `Ψ` of the partial derivatives of `φ`,
then `Ψ ∘ φ` is a positive parametrization of the image of the surface. -/
theorem comp_homeomorph (h : IsPositiveChart S c V φ) (Ψ : E ≃ₜ E') (hΨ : ContDiff ℝ ∞ Ψ)
    {c' : E' → (E' →L[ℝ] ℝ) × (E' →L[ℝ] ℝ)}
    (hpos : ∀ q ∈ V, 0 < wedge (c' (Ψ (φ q))) (fderiv ℝ Ψ (φ q) (fderiv ℝ φ q (1, 0)))
      (fderiv ℝ Ψ (φ q) (fderiv ℝ φ q (0, 1)))) :
    IsPositiveChart (Ψ '' S) c' V (Ψ ∘ φ) := by
  refine ⟨h.isOpen, hΨ.comp_contDiffOn h.contDiffOn, Ψ.injective.comp_injOn h.injOn,
    fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_image hV' hV'o
    refine ⟨Ψ '' U, Ψ.isOpenMap U hU, ?_⟩
    rw [Set.image_comp, hUeq, Set.image_inter Ψ.injective]
  · have hd : DifferentiableAt ℝ Ψ (φ q) := (hΨ.differentiable (by simp)).differentiableAt
    rw [fderiv_comp q hd (h.differentiableAt hq)]
    exact hpos q hq

end IsPositiveChart

/-- A parametrization on which the pair of forms is positive on the two partial derivatives taken
in the opposite order becomes a positive parametrization after the exchange of the two
parameters. -/
theorem isPositiveChart_comp_swap {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hinj : Set.InjOn φ V)
    (himg : ∀ V' ⊆ V, IsOpen V' → ∃ U : Set E, IsOpen U ∧ φ '' V' = S ∩ U)
    (hpos : ∀ q ∈ V, 0 < wedge (c (φ q)) (fderiv ℝ φ q (0, 1)) (fderiv ℝ φ q (1, 0))) :
    IsPositiveChart S c (Prod.swap ⁻¹' V) (φ ∘ Prod.swap) := by
  have hsw : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  refine ⟨hV.preimage continuous_swap, hφ.comp hsw.contDiffOn fun q hq => hq,
    hinj.comp Prod.swap_injective.injOn fun q hq => hq, fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hUeq⟩ := himg (Prod.swap '' V') (by
      rintro _ ⟨q, hq, rfl⟩
      exact hV' hq) ((Homeomorph.prodComm ℝ ℝ).isOpenMap V' hV'o)
    exact ⟨U, hU, by rw [Set.image_comp, hUeq]⟩
  · have hd : DifferentiableAt ℝ φ q.swap :=
      (hφ.differentiableOn (by simp) q.swap hq).differentiableAt (hV.mem_nhds hq)
    have hs : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    rw [(hd.hasFDerivAt.comp q hs).fderiv]
    exact hpos q.swap hq

/-- A positive parametrization with its two parameters exchanged is a positive parametrization
for every pair of forms of the opposite sign. -/
theorem IsPositiveChart.comp_swap {S : Set E} {c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} (h : IsPositiveChart S c V φ)
    (hneg : ∀ q ∈ V, wedge (c' (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) < 0) :
    IsPositiveChart S c' (Prod.swap ⁻¹' V) (φ ∘ Prod.swap) :=
  isPositiveChart_comp_swap h.isOpen h.contDiffOn h.injOn (fun _ hV' hV'o =>
    h.exists_isOpen_image hV' hV'o) fun q hq => by
      rw [wedge_swap]
      exact neg_pos.2 (hneg q hq)

end General

section Cylinder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The map `(s, τ) ↦ (L i s, τ)`, for parameters `s` in an open interval of length at most `2π`
and heights `τ` in an open set `J`, is a positive parametrization of the cylinder over the link
`L` for every pair of forms that is positive on the pair (velocity of `L`, upward vector) over
the heights of `J`. -/
theorem isPositiveChart_cylinderMap (L : Link 𝓘(ℝ, F) F n)
    (c : F × ℝ → ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ)) (i : Fin n) {J : Set ℝ} (hJ : IsOpen J)
    (s₀ : ℝ) {δ : ℝ} (hδ : δ ≤ Real.pi)
    (hpos : ∀ τ ∈ J, ∀ s, 0 < wedge (c (L i s, τ)) (deriv (L i) s, 0) (0, 1)) :
    IsPositiveChart {p : F × ℝ | p.1 ∈ L.carrier} c (Set.Ioo (s₀ - δ) (s₀ + δ) ×ˢ J)
      (fun q : ℝ × ℝ => (L i q.1, q.2)) := by
  refine ⟨isOpen_Ioo.prod hJ, (L.contDiff_cylinderMap i).contDiffOn,
    L.injOn_cylinderMap i J s₀ hδ, fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · exact L.exists_isOpen_image_cylinderMap i s₀ hδ hV'o
      (hV'.trans (Set.prod_mono subset_rfl (Set.subset_univ J)))
  · rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
    exact hpos q.2 hq.2 q.1

end Cylinder

section Collar

/-- The pair of forms of a collar: the inner product with `v` and the height form. -/
theorem collarCoframe_eq (v : EuclideanSpace ℝ (Fin 3)) :
    collarCoframe v =
      ((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) := by
  refine Prod.ext (ContinuousLinearMap.ext fun p => ?_) (ContinuousLinearMap.ext fun p => ?_) <;>
    simp [collarCoframe]

/-- The pair of forms of a collar over a curve with velocity `v` takes the value `‖v‖ ^ 2` on the
pair (`v`, upward vector). -/
theorem wedge_collarCoframe (v : EuclideanSpace ℝ (Fin 3)) :
    wedge (collarCoframe v) (v, 0) (0, 1) = ‖v‖ ^ 2 := by
  simp [wedge, collarCoframe]

/-- The pair of forms of a collar over a curve with nonzero velocity `v` is positive on the pair
(`v`, upward vector). -/
theorem wedge_collarCoframe_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < wedge (collarCoframe v) (v, 0) (0, 1) := by
  rw [wedge_collarCoframe]
  positivity

end Collar

end Knot


end

section

/-
Subsets of `ℝ³ × ℝ` that are, over an interval of heights, a collar over a link or a rescaled copy
of a link cobordism.
-/

/-!
# Pieces and collars

A subset `C` of `ℝ³ × ℝ` with a pair `c` of fields of linear forms is, over a set `I` of heights,

* a *collar* over a link `L` if its slices at the heights of `I` are `L` and `c` is the pair of
  forms of a collar over `L` there (`Knot.IsCollarOn`);
* a *piece* of a link cobordism `S` if the map `(x, t) ↦ (x, m * t + k)` carries it into `S` over
  `I` and `c` is the rescaled pair of forms of `S` (`Knot.IsPieceOn`).

Points of collars and of pieces over open sets of heights lie in positive parametrizations.  These
predicates are proof devices for the stacking of link cobordisms and for its laws.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The linear map `(x, t) ↦ (x, a * t)` of `F × ℝ`. -/
noncomputable def timeScale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) :
    (F × ℝ) →L[ℝ] (F × ℝ) :=
  (ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℝ)

section TimeScale

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp] theorem timeScale_apply (a : ℝ) (u : F × ℝ) : timeScale a u = (u.1, a * u.2) := rfl

theorem timeScale_timeScale (a b : ℝ) (u : F × ℝ) :
    timeScale a (timeScale b u) = timeScale (a * b) u := by
  simp [mul_assoc]

theorem timeScale_one (u : F × ℝ) : timeScale (1 : ℝ) u = u := by simp

theorem affine_cancel_left {m : ℝ} (hm : m ≠ 0) (k t : ℝ) : (m * t + k - k) / m = t := by
  field_simp
  exact add_sub_cancel_right _ _

theorem affine_cancel_right {m : ℝ} (hm : m ≠ 0) (k t : ℝ) : m * ((t - k) / m) + k = t := by
  field_simp
  exact sub_add_cancel _ _

/-- The homeomorphism `(x, t) ↦ (x, m * t + k)` of `F × ℝ`, for `m ≠ 0`. -/
noncomputable def timeAffine (m k : ℝ) (hm : m ≠ 0) : (F × ℝ) ≃ₜ (F × ℝ) where
  toFun p := (p.1, m * p.2 + k)
  invFun p := (p.1, (p.2 - k) / m)
  left_inv p := by
    exact Prod.ext rfl (affine_cancel_left hm k p.2)
  right_inv p := by
    exact Prod.ext rfl (affine_cancel_right hm k p.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [NormedSpace ℝ F] in
@[simp] theorem timeAffine_apply (m k : ℝ) (hm : m ≠ 0) (p : F × ℝ) :
    timeAffine m k hm p = (p.1, m * p.2 + k) := rfl

omit [NormedSpace ℝ F] in
@[simp] theorem timeAffine_symm_apply (m k : ℝ) (hm : m ≠ 0) (p : F × ℝ) :
    (timeAffine m k hm).symm p = (p.1, (p.2 - k) / m) := rfl

/-- The derivative of a map `(x, t) ↦ (x, θ t)`. -/
theorem hasFDerivAt_prodMk_fst_comp_snd {θ : ℝ → ℝ} {θ' : ℝ} {p : F × ℝ}
    (h : HasDerivAt θ θ' p.2) :
    HasFDerivAt (fun p : F × ℝ => (p.1, θ p.2)) (timeScale θ' : (F × ℝ) →L[ℝ] (F × ℝ)) p := by
  have h2 : HasFDerivAt (fun p : F × ℝ => θ p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ θ').comp (ContinuousLinearMap.snd ℝ F ℝ)) p :=
    h.hasFDerivAt.comp p hasFDerivAt_snd
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk h2
  have h4 : (timeScale θ' : (F × ℝ) →L[ℝ] (F × ℝ)) = (ContinuousLinearMap.fst ℝ F ℝ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ θ').comp (ContinuousLinearMap.snd ℝ F ℝ)) := by
    ext u <;> simp [mul_comm]
  rw [h4]
  exact h3

theorem contDiff_timeAffine (m k : ℝ) (hm : m ≠ 0) :
    ContDiff ℝ ∞ (timeAffine (F := F) m k hm) := by
  show ContDiff ℝ ∞ (fun p : F × ℝ => (p.1, m * p.2 + k))
  fun_prop

theorem contDiff_timeAffine_symm (m k : ℝ) (hm : m ≠ 0) :
    ContDiff ℝ ∞ (timeAffine (F := F) m k hm).symm := by
  show ContDiff ℝ ∞ (fun p : F × ℝ => (p.1, (p.2 - k) / m))
  fun_prop

theorem fderiv_timeAffine (m k : ℝ) (hm : m ≠ 0) (p : F × ℝ) :
    fderiv ℝ (timeAffine (F := F) m k hm) p = timeScale m := by
  have h : HasDerivAt (fun t : ℝ => m * t + k) m p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul m).add_const k
  exact (hasFDerivAt_prodMk_fst_comp_snd h).fderiv

theorem fderiv_timeAffine_symm (m k : ℝ) (hm : m ≠ 0) (p : F × ℝ) :
    fderiv ℝ (timeAffine (F := F) m k hm).symm p = timeScale m⁻¹ := by
  have h : HasDerivAt (fun t : ℝ => (t - k) / m) m⁻¹ p.2 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id p.2).sub_const k).mul_const m⁻¹
  exact (hasFDerivAt_prodMk_fst_comp_snd h).fderiv

end TimeScale

section Rescale

theorem rescaleCoframe_fst_apply (a : ℝ)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (rescaleCoframe a ab).1 u = ab.1 (timeScale a u) := by
  simp [rescaleCoframe, timeScale]

theorem rescaleCoframe_snd_apply (a : ℝ)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (rescaleCoframe a ab).2 u = a⁻¹ * ab.2 (timeScale a u) := by
  simp [rescaleCoframe, timeScale]

/-- The exterior product of a rescaled pair of forms. -/
theorem wedge_rescaleCoframe (a : ℝ)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (rescaleCoframe a ab) u w = a⁻¹ * wedge ab (timeScale a u) (timeScale a w) := by
  rw [wedge_apply, wedge_apply, rescaleCoframe_fst_apply, rescaleCoframe_fst_apply,
    rescaleCoframe_snd_apply, rescaleCoframe_snd_apply]
  ring

/-- Rescaling keeps the pair of forms of a collar. -/
theorem rescaleCoframe_collarCoframe {a : ℝ} (ha : a ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    rescaleCoframe a (collarCoframe v) = collarCoframe v := by
  refine Prod.ext ?_ ?_
  · ext u
    · simp [rescaleCoframe, collarCoframe]
    · simp [rescaleCoframe, collarCoframe]
  · ext u
    · simp [rescaleCoframe, collarCoframe]
    · simp [rescaleCoframe, collarCoframe, ha]

theorem rescaleCoframe_one
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)) :
    rescaleCoframe 1 ab = ab := by
  refine Prod.ext ?_ ?_ <;> ext u <;> simp [rescaleCoframe]

theorem rescaleCoframe_rescaleCoframe (a b : ℝ)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)) :
    rescaleCoframe a (rescaleCoframe b ab) = rescaleCoframe (b * a) ab := by
  refine Prod.ext ?_ ?_ <;> ext u <;> simp [rescaleCoframe, mul_comm, mul_assoc]

end Rescale

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Over the heights of `I`, the set `C` with the pair of forms `c` is a collar over the link `L`:
its slices are `L`, and `c` is the pair of forms of a collar over `L`. -/
def IsCollarOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (I : Set ℝ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ t ∈ I, (∀ x, (x, t) ∈ C ↔ x ∈ L.carrier) ∧
    ∀ i s, c (L i s, t) = collarCoframe (deriv (L i) s)

/-- Over the heights of `I`, the set `C` with the pair of forms `c` is the preimage of the link
cobordism `S` under `(x, t) ↦ (x, m * t + k)`, with the rescaled pair of forms of `S` on its
points. -/
def IsPieceOn (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (I : Set ℝ) (S : LinkCobordism L₀ L₁) (m k : ℝ) : Prop :=
  ∀ t ∈ I, ∀ x, ((x, t) ∈ C ↔ (x, m * t + k) ∈ S.carrier) ∧
    ((x, t) ∈ C → c (x, t) = rescaleCoframe m (S.coframe (x, m * t + k)))

section Charts

variable {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {I : Set ℝ}

theorem IsCollarOn.mono {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {I' : Set ℝ}
    (h : IsCollarOn C c I L) (hI : I' ⊆ I) : IsCollarOn C c I' L :=
  fun t ht => h t (hI ht)

theorem IsPieceOn.mono {S : LinkCobordism L₀ L₁} {m k : ℝ} {I' : Set ℝ}
    (h : IsPieceOn C c I S m k) (hI : I' ⊆ I) : IsPieceOn C c I' S m k :=
  fun t ht => h t (hI ht)

/-- Every point of a collar over an open set of heights lies in a positive parametrization. -/
theorem IsCollarOn.exists_chart {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsCollarOn C c I L) (hI : IsOpen I) {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ C)
    (hpI : p.2 ∈ I) : ∃ V φ, IsPositiveChart C c V φ ∧ p ∈ φ '' V := by
  have hp1 : p.1 ∈ L.carrier := ((h p.2 hpI).1 p.1).1 hp
  obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp1
  have hch : IsPositiveChart {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} c
      (Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I) (fun q : ℝ × ℝ => (L i q.1, q.2)) := by
    refine isPositiveChart_cylinderMap L c i hI s₀ le_rfl fun τ hτ s => ?_
    rw [(h τ hτ).2 i s]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  refine ⟨_, _, hch.of_inter_eq (U₀ := {p | p.2 ∈ I}) (hI.preimage continuous_snd) ?_
    (fun q hq => hq.2) (fun _ _ => rfl), (s₀, p.2), ⟨?_, hpI⟩, Prod.ext hs₀ rfl⟩
  · ext q
    constructor
    · rintro ⟨hq1, hq2⟩
      exact ⟨((h q.2 hq2).1 q.1).2 hq1, hq2⟩
    · rintro ⟨hq1, hq2⟩
      exact ⟨((h q.2 hq2).1 q.1).1 hq1, hq2⟩
  · constructor <;> linarith [Real.pi_pos]

/-- Every point of a piece of a link cobordism over an open set of heights lies in a positive
parametrization. -/
theorem IsPieceOn.exists_chart {S : LinkCobordism L₀ L₁} {m k : ℝ}
    (h : IsPieceOn C c I S m k) (hI : IsOpen I) (hm : 0 < m)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ C) (hpI : p.2 ∈ I) :
    ∃ V φ, IsPositiveChart C c V φ ∧ p ∈ φ '' V := by
  have hm0 : m ≠ 0 := hm.ne'
  have hp' : (p.1, m * p.2 + k) ∈ S.carrier := ((h p.2 hpI p.1).1).1 hp
  obtain ⟨V₀, φ₀, hch₀, q₀, hq₀, hφq₀⟩ := S.exists_chart' _ hp'
  set Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (timeAffine m k hm0).symm with hΨ
  have hU₀ : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 ∈ I} := hI.preimage continuous_snd
  set V : Set (ℝ × ℝ) := V₀ ∩ φ₀ ⁻¹' (Ψ ⁻¹' {p | p.2 ∈ I}) with hV
  have hVo : IsOpen V :=
    hch₀.contDiffOn.continuousOn.isOpen_inter_preimage hch₀.isOpen (hU₀.preimage Ψ.continuous)
  have hch₁ : IsPositiveChart S.carrier S.coframe V φ₀ := hch₀.mono Set.inter_subset_left hVo
  have hmem : ∀ q ∈ V, Ψ (φ₀ q) ∈ C ∧ (Ψ (φ₀ q)).2 ∈ I ∧
      c (Ψ (φ₀ q)) = rescaleCoframe m (S.coframe (φ₀ q)) := by
    intro q hq
    have hqI : (Ψ (φ₀ q)).2 ∈ I := hq.2
    have hS : φ₀ q ∈ S.carrier := hch₁.mapsTo hq
    have heq : (φ₀ q).1 = (Ψ (φ₀ q)).1 ∧ m * (Ψ (φ₀ q)).2 + k = (φ₀ q).2 := by
      exact ⟨rfl, affine_cancel_right hm0 k _⟩
    have hS' : ((Ψ (φ₀ q)).1, m * (Ψ (φ₀ q)).2 + k) ∈ S.carrier := by
      rw [heq.2, ← heq.1]
      exact hS
    have hC : Ψ (φ₀ q) ∈ C := ((h _ hqI (Ψ (φ₀ q)).1).1).2 hS'
    refine ⟨hC, hqI, ?_⟩
    have := (h _ hqI (Ψ (φ₀ q)).1).2 hC
    rw [heq.2, ← heq.1] at this
    exact this
  have hch₂ : IsPositiveChart (Ψ '' S.carrier) c V (Ψ ∘ φ₀) := by
    refine hch₁.comp_homeomorph Ψ (contDiff_timeAffine_symm m k hm0) fun q hq => ?_
    rw [(hmem q hq).2.2, hΨ, fderiv_timeAffine_symm, wedge_rescaleCoframe,
      timeScale_timeScale, timeScale_timeScale, mul_inv_cancel₀ hm0, timeScale_one, timeScale_one]
    exact mul_pos (inv_pos.2 hm) (hch₁.wedge_pos hq)
  refine ⟨V, Ψ ∘ φ₀, hch₂.of_inter_eq hU₀ ?_ (fun q hq => (hmem q hq).2.1) (fun _ _ => rfl),
    q₀, ⟨hq₀, ?_⟩, ?_⟩
  · ext q
    constructor
    · rintro ⟨⟨q', hq', rfl⟩, hq2⟩
      refine ⟨((h _ hq2 _).1).2 ?_, hq2⟩
      have : m * (Ψ q').2 + k = q'.2 := affine_cancel_right hm0 k _
      rw [this]
      exact hq'
    · rintro ⟨hq1, hq2⟩
      refine ⟨⟨(q.1, m * q.2 + k), ((h _ hq2 _).1).1 hq1, ?_⟩, hq2⟩
      exact Prod.ext rfl (affine_cancel_left hm0 k q.2)
  · show (Ψ (φ₀ q₀)).2 ∈ I
    rw [hφq₀]
    have : (Ψ (p.1, m * p.2 + k)).2 = p.2 := affine_cancel_left hm0 k p.2
    rw [this]
    exact hpI
  · show Ψ (φ₀ q₀) = p
    rw [hφq₀]
    exact Prod.ext rfl (affine_cancel_left hm0 k p.2)

end Charts

section Collars

variable {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}

/-- A link cobordism is a collar over its source below some positive height. -/
theorem LinkCobordism.exists_isCollarOn_bottom (S : LinkCobordism L₀ L₁) :
    ∃ ε > 0, IsCollarOn S.carrier S.coframe (Set.Iio ε) L₀ := S.bottom'

/-- A link cobordism is a collar over its target above some height less than `1`. -/
theorem LinkCobordism.exists_isCollarOn_top (S : LinkCobordism L₀ L₁) :
    ∃ ε > 0, IsCollarOn S.carrier S.coframe (Set.Ioi (1 - ε)) L₁ := S.top'

theorem IsCollarOn.union {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {I I' : Set ℝ}
    (h : IsCollarOn C c I L) (h' : IsCollarOn C c I' L) : IsCollarOn C c (I ∪ I') L := by
  rintro t (ht | ht)
  · exact h t ht
  · exact h' t ht

/-- A piece of a link cobordism is a collar over the heights that are mapped to a collar of the
cobordism. -/
theorem IsPieceOn.isCollarOn {S : LinkCobordism L₀ L₁} {m k : ℝ} {I : Set ℝ}
    (h : IsPieceOn C c I S m k) (hm : m ≠ 0) {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {J : Set ℝ}
    (hS : IsCollarOn S.carrier S.coframe J L) :
    IsCollarOn C c (I ∩ {t | m * t + k ∈ J}) L := by
  rintro t ⟨htI, htJ⟩
  have hcar : ∀ x, (x, t) ∈ C ↔ x ∈ L.carrier := fun x =>
    ((h t htI x).1).trans ((hS _ htJ).1 x)
  refine ⟨hcar, fun i s => ?_⟩
  have hC : (L i s, t) ∈ C := (hcar _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)
  rw [(h t htI _).2 hC, (hS _ htJ).2 i s, rescaleCoframe_collarCoframe hm]

end Collars

end Knot


end
