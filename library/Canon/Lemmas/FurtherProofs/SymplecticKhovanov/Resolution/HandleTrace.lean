/-
A handle over a resolution has the shape of a resolution.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandlePoints

/-!
# Handles over resolutions

A handle over a resolution is embedded in the product with one more plane.  It is a closed
submanifold with a stable frame, it is simply connected, and its tangent spaces split over the
planes.  So it has the shape of a resolution.

## Main definitions

* `SymplecticKhovanov.handleDrag P x`: the tangent vectors of the handle over those below.

## Main results

* `SymplecticKhovanov.IsHandleChart.isSubmanifold_handleSet`: the handle is a closed submanifold.
* `SymplecticKhovanov.IsHandle.isTrace_handleSet`: it has the shape of a resolution.
-/

open Set Metric EmbeddedKahler SeidelSmith Filter Topology Function Module
open FurtherProofs.SeidelSmith
open scoped ContDiff ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-! ### The submanifold -/

/-- The point of the sphere turns with the direction of the height. -/
def handleDrag {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] {N : ℕ}
    (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    PlaneSpace E₀ N →L[ℝ] PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ _).prod ((handleHeight P x • fderiv ℝ (handlePole P) x.1 -
    ((innerSL ℝ x.2.1).comp (fderiv ℝ (handlePole P) x.1)).smulRight (handlePole P x.1)).prod 0)

namespace IsHandleChart

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N m : ℕ} {ε : Bool} {η : ℝ}
  {H : Handle} {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ} {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E}
  {V : Set (PlaneSpace E₀ N)} (h : IsHandleChart ε η H P Ψ V)
include h

omit [FiniteDimensional ℂ E₀] in
/-- The handle is the image of the embedding. -/
theorem image_handleMap :
    handleMap ε η H P Ψ '' crossSpace H.cap H.rise (handlePole P) V = handleSet ε η H P Ψ V := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx.1, x.2.1, mem_sphere_zero_iff_norm.2 hx.2.1, x.2.2.1, x.2.2.2,
      h.splitEntry_eq hx ▸ h.mem_surface hx, rfl⟩
  · rintro ⟨p, hp, v, hv, s, t, hst, rfl⟩
    refine ⟨(p, v, s, t), ⟨hp, mem_sphere_zero_iff_norm.1 hv, ?_⟩, rfl⟩
    have h1 := hst.2
    rw [splitEntry_eq_inner (h.projection p hp).1 (h.projection p hp).2] at h1
    exact h1

/-- The first components are bounded. -/
theorem isBounded_handleSet (hb : Bornology.IsBounded (WithLp.fst '' V)) :
    Bornology.IsBounded (WithLp.fst '' handleSet ε η H P Ψ V) := by
  have := FiniteDimensional.proper ℂ E₀
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hP := h.contDiff_projection.continuous
  let F : E₀ × EuclideanSpace ℝ (Fin 3) × ℂ × ℂ × ℂ → E := fun z =>
    Ψ (z.1, crossMatrix (P z.1) (splitPauli (P z.1) z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  have hF : Continuous F := h.contDiff_chart.continuous.comp (continuous_fst.prodMk
    (contDiff_crossMatrix.continuous.comp ((hP.comp continuous_fst).prodMk continuous_snd)))
  have h1 : IsCompact (closedBall (0 : E₀) R ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
      closedBall (0 : ℂ) η ×ˢ closedBall (0 : ℂ) (η ^ 2 + η ^ 2) ×ˢ closedBall (0 : ℂ) η) :=
    (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  refine (h1.image hF).isBounded.subset ?_
  rw [← h.image_handleMap]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨h2, h3⟩ := h.isHandle.norm_le _ (h.mem_surface hx).1 _ (h.cap_le hx)
  rw [← h.splitEntry_eq hx] at h2 h3
  refine ⟨(x.1.fst, x.2.1, _, _, _), ⟨hR ⟨x.1, hx.1, rfl⟩, mem_sphere_zero_iff_norm.2 hx.2.1, ?_,
    ?_, ?_⟩, rfl⟩
  · rw [mem_closedBall_zero_iff, norm_mul]
    cases ε <;> simpa using h2
  · rw [mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    · simp
  · rw [mem_closedBall_zero_iff, norm_mul]
    cases ε <;> simpa using h3

variable [FiniteDimensional ℂ E] (hV : HigherBord.IsSubmanifold m V) (hc : IsClosed V)
  (hb : Bornology.IsBounded (WithLp.fst '' V))
include hV hc hb

/-- **The handle is a closed submanifold**, with these tangent vectors. -/
theorem isSubmanifold_handleSet : HigherBord.IsSubmanifold (m + 3) (handleSet ε η H P Ψ V) ∧
    IsClosed (handleSet ε η H P Ψ V) ∧
    (∀ x ∈ crossSpace H.cap H.rise (handlePole P) V,
      tangent (handleSet ε η H P Ψ V) (handleMap ε η H P Ψ x) =
        (Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x)).map
          (fderiv ℝ (handleMap ε η H P Ψ) x :
            PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ →ₗ[ℝ] PlaneSpace E (N + 1))) ∧
    ∃ g : PlaneSpace E (N + 1) → PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ,
      ContDiff ℝ ∞ g ∧ ∀ x ∈ crossSpace H.cap H.rise (handlePole P) V,
        g (handleMap ε η H P Ψ x) = x := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  rw [← h.image_handleMap]
  exact isSubmanifold_image_of_isCompact_preimage (isSubmanifold_crossSpace h.isHandle.toIsCross hV
    (contDiff_handlePole h.contDiff_projection) fun p => h.norm_handlePole).1
    (h.isHandle.contDiff_handleMap h.contDiff_projection h.contDiff_chart) h.injOn_handleMap
    (fun x hx v hv => h.eq_zero_of_fderiv_handleMap hV hx hv) (h.isCompact_inter_preimage hc hb)

/-- The handle is simply connected. -/
theorem simplyConnectedSpace_handleSet [SimplyConnectedSpace V] :
    SimplyConnectedSpace (handleSet ε η H P Ψ V) := by
  obtain ⟨-, -, -, g, hg, hg'⟩ := h.isSubmanifold_handleSet hV hc hb
  have := simplyConnectedSpace_crossSpace (V := V) h.isHandle.toIsCross (ν := handlePole P)
    (contDiff_handlePole h.contDiff_projection).continuous.continuousOn fun p => h.norm_handlePole
  rw [← h.image_handleMap]
  exact simplyConnectedSpace_image (h.isHandle.contDiff_handleMap h.contDiff_projection
    h.contDiff_chart).continuous hg.continuous hg'

/-- The handle has a stable frame. -/
theorem isStablyFramed_handleSet (hf : IsStablyFramed m V) :
    IsStablyFramed (m + 3) (handleSet ε η H P Ψ V) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨-, -, ht, g, hg, hg'⟩ := h.isSubmanifold_handleSet hV hc hb
  obtain ⟨f, hf, hfV⟩ := hf
  obtain ⟨f', hf', hfV'⟩ := exists_frame_crossSpace h.isHandle.toIsCross hV
    (contDiff_handlePole h.contDiff_projection) (fun p => h.norm_handlePole) hf hfV
  have hm := h.isHandle.contDiff_handleMap (ε := ε) (N := N) h.contDiff_projection h.contDiff_chart
  refine ⟨fun w => ((fderiv ℝ (handleMap ε η H P Ψ) (g w)).prodMap (.id ℝ _)).comp (f' (g w)), ?_,
    ?_⟩
  · refine contDiff_clm_apply_iff.2 fun z => ?_
    have h1 : ContDiff ℝ ∞ fun w => f' (g w) z := (hf'.comp hg).clm_apply contDiff_const
    exact (((hm.fderiv_right (m := ∞) (by simp)).comp hg).clm_apply h1.fst).prodMk h1.snd
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := h.image_handleMap.ge hw
    dsimp only
    rw [hg' x hx, ht x hx]
    refine BijOn.comp (g := (fderiv ℝ (handleMap ε η H P Ψ) x).prodMap (.id ℝ _)) ⟨fun w hw =>
      ⟨w.1, hw, rfl⟩, fun w hw w' hw' hww => ?_, ?_⟩ (hfV' x hx)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hww
      refine Prod.ext (sub_eq_zero.1 (h.eq_zero_of_fderiv_handleMap hV hx (sub_mem hw hw') ?_)) h2
      rw [map_sub]
      exact sub_eq_zero.2 h1
    · rintro ⟨_, z⟩ ⟨w, hw, rfl⟩
      exact ⟨(w, z), hw, rfl⟩

omit [FiniteDimensional ℂ E] hc hb in
/-- The tangent vectors of the handle over those below. -/
theorem handleDrag_mem {x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ}
    (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) {w : PlaneSpace E₀ N}
    (hw : w ∈ tangent V x.1) : handleDrag P x w ∈
      Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  have hν := contDiff_handlePole (N := N) h.contDiff_projection
  have h1 := h.norm_handlePole hx.1
  have h2 : ⟪handlePole P x.1, fderiv ℝ (handlePole P) x.1 w⟫_ℝ = 0 := by
    have h2 := (hν.differentiable (by simp) x.1).hasFDerivAt
    have h3 := fderiv_eq_of_eqOn_of_mem_span (h2.inner ℝ h2).differentiableAt
      (differentiableAt_const (1 : ℝ)) (fun p hp => by
        rw [real_inner_self_eq_norm_sq, h.norm_handlePole hp, one_pow]) hx.1 hw
    rw [(h2.inner ℝ h2).fderiv, fderiv_const_apply, zero_apply] at h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at h3
    linarith [real_inner_comm (handlePole P x.1) (fderiv ℝ (handlePole P) x.1 w)]
  refine ((isSubmanifold_crossSpace h.isHandle.toIsCross hV hν fun p => h.norm_handlePole).2 x hx
    _).2 ⟨hw, ?_, ?_⟩
  · change ⟪x.2.1, handleHeight P x • fderiv ℝ (handlePole P) x.1 w -
      ⟪x.2.1, fderiv ℝ (handlePole P) x.1 w⟫_ℝ • handlePole P x.1⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, inner_smul_right, handleHeight, real_inner_comm x.2.1,
      mul_comm, sub_self]
  · change 2 * x.2.2.2 * 0 = deriv H.cap _ * (⟪fderiv ℝ (handlePole P) x.1 w, x.2.1⟫_ℝ +
      ⟪handlePole P x.1, handleHeight P x • fderiv ℝ (handlePole P) x.1 w -
        ⟪x.2.1, fderiv ℝ (handlePole P) x.1 w⟫_ℝ • handlePole P x.1⟫_ℝ) + deriv H.rise _ * 0
    rw [inner_sub_right, inner_smul_right, inner_smul_right, h2, real_inner_self_eq_norm_sq, h1,
      real_inner_comm x.2.1 (fderiv ℝ (handlePole P) x.1 w)]
    ring

/-- The tangent spaces of the handle split over the planes. -/
theorem exists_splitting_handleSet {p : PlaneSpace E (N + 1)} (hp : p ∈ handleSet ε η H P Ψ V)
    (hs : ∀ p ∈ V, ∀ k, ∃ U ∈ 𝓝 p, ∃ A : PlaneSpace E₀ N → PlaneSpace E₀ N →L[ℝ] PlaneSpace E₀ N,
      ContDiffOn ℝ ∞ A U ∧ ∀ q ∈ V ∩ U, ∀ v ∈ tangent V q,
        A q v ∈ tangent V q ∧ (A q v).snd = EuclideanSpace.single k (v.snd k))
    (k : Fin (N + 1)) : ∃ U ∈ 𝓝 p, ∃ A : PlaneSpace E (N + 1) → PlaneSpace E (N + 1) →L[ℝ]
      PlaneSpace E (N + 1), ContDiffOn ℝ ∞ A U ∧ ∀ q ∈ handleSet ε η H P Ψ V ∩ U,
        ∀ v ∈ tangent (handleSet ε η H P Ψ V) q, A q v ∈ tangent (handleSet ε η H P Ψ V) q ∧
          (A q v).snd = EuclideanSpace.single k (v.snd k) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  have : FiniteDimensional ℝ (PlaneSpace E (N + 1)) := FiniteDimensional.complexToReal _
  obtain ⟨-, -, ht, g, hg, hg'⟩ := h.isSubmanifold_handleSet hV hc hb
  have hm := h.isHandle.contDiff_handleMap (ε := ε) (N := N) h.contDiff_projection h.contDiff_chart
  obtain ⟨x₀, hx₀, rfl⟩ := h.image_handleMap.ge hp
  -- it suffices to split the tangent spaces of the shape
  suffices hA : ∃ U ∈ 𝓝 x₀, ∃ A : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ →
      PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ →L[ℝ]
        PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ, ContDiffOn ℝ ∞ A U ∧
      ∀ x ∈ crossSpace H.cap H.rise (handlePole P) V ∩ U, ∀ w ∈
        Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x),
        A x w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x) ∧
          (fderiv ℝ (handleMap ε η H P Ψ) x (A x w)).snd =
            EuclideanSpace.single k ((fderiv ℝ (handleMap ε η H P Ψ) x w).snd k) by
    obtain ⟨U, hU, A, hA, hAU⟩ := hA
    refine ⟨g ⁻¹' U, hg.continuous.continuousAt (by rwa [hg' x₀ hx₀]), fun q =>
      (fderiv ℝ (handleMap ε η H P Ψ) (g q)).comp ((A (g q)).comp (fderiv ℝ g q)), ?_, ?_⟩
    · exact ((hm.fderiv_right (m := ∞) (by simp)).comp hg).contDiffOn.clm_comp
        ((hA.comp hg.contDiffOn fun q hq => hq).clm_comp (hg.fderiv_right (by simp)).contDiffOn)
    · rintro q ⟨hq, hqU⟩ v hv
      obtain ⟨x, hx, rfl⟩ := h.image_handleMap.ge hq
      rw [ht x hx] at hv ⊢
      obtain ⟨w, hw, rfl⟩ := hv
      rw [mem_preimage, hg' x hx] at hqU
      have h1 : fderiv ℝ g (handleMap ε η H P Ψ x) (fderiv ℝ (handleMap ε η H P Ψ) x w) = w := by
        have h1 := (hg.differentiable (by simp) (handleMap ε η H P Ψ x)).hasFDerivAt.comp x
          (hm.differentiable (by simp) x).hasFDerivAt
        have h2 := fderiv_eq_of_eqOn_of_mem_span h1.differentiableAt differentiableAt_id
          (fun y hy => hg' y hy) hx hw
        rwa [h1.fderiv, fderiv_id] at h2
      obtain ⟨h2, h3⟩ := hAU x ⟨hx, hqU⟩ w hw
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, hg' x hx, h1]
      exact ⟨⟨_, h2, rfl⟩, h3⟩
  have hd := h.isHandle.fderiv_handleMap (ε := ε) (N := N) h.contDiff_projection h.contDiff_chart
  have hdrag : ContDiff ℝ ∞ fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
      handleDrag P x := by
    have hν := contDiff_handlePole (N := N) h.contDiff_projection
    have h1 := hν.comp (contDiff_fst (F := EuclideanSpace ℝ (Fin 3) × ℝ × ℝ))
    refine contDiff_clm_apply_iff.2 fun w => ?_
    have h2 := ((hν.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst (F := EuclideanSpace ℝ (Fin 3) × ℝ × ℝ))).clm_apply (contDiff_const (c := w))
    exact contDiff_const.prodMk ((((h1.inner ℝ contDiff_snd.fst).smul h2).sub
      ((contDiff_snd.fst.inner ℝ h2).smul h1)).prodMk contDiff_const)
  have hX {x} (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) {w} (hw : w ∈
      Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x)) :
      w.1 ∈ tangent V x.1 :=
    (((isSubmanifold_crossSpace h.isHandle.toIsCross hV (contDiff_handlePole h.contDiff_projection)
      fun p => h.norm_handlePole).2 x hx w).1 hw).1
  refine Fin.lastCases ?_ (fun l => ?_) k
  · refine ⟨univ, univ_mem, fun x => .id ℝ _ - (handleDrag P x).comp (.fst ℝ _ _), ?_, ?_⟩
    · exact (contDiff_const.sub (hdrag.clm_comp contDiff_const)).contDiffOn
    · rintro x ⟨hx, -⟩ w hw
      refine ⟨sub_mem hw (h.handleDrag_mem hV hx (hX hx hw)), WithLp.ofLp_injective 2 (funext ?_)⟩
      rw [hd, hd]
      refine Fin.lastCases ?_ fun l => ?_
      · simp [snocPoint_snd_last, handleDrag]
      · simp [snocPoint_snd_castSucc, handleDrag]
  · obtain ⟨U, hU, A, hA, hAU⟩ := hs x₀.1 hx₀.1 l
    refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt hU, fun x => (handleDrag P x).comp
      ((A x.1).comp (.fst ℝ _ _)), ?_, ?_⟩
    · exact hdrag.contDiffOn.clm_comp ((hA.comp contDiff_fst.contDiffOn fun x hx => hx).clm_comp
        contDiffOn_const)
    · rintro x ⟨hx, hxU⟩ w hw
      obtain ⟨h1, h2⟩ := hAU x.1 ⟨hx.1, hxU⟩ w.1 (hX hx hw)
      refine ⟨h.handleDrag_mem hV hx h1, WithLp.ofLp_injective 2 (funext ?_)⟩
      rw [hd, hd]
      refine Fin.lastCases ?_ fun j => ?_
      · simp [snocPoint_snd_last, handleDrag]
      · simp [snocPoint_snd_castSucc, handleDrag, h2]

end IsHandleChart

section Handle

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N d : ℕ} {K : Set E₀} {L : (Fin N → Bool) → Set E₀}
  {V : Set (PlaneSpace E₀ N)} {r η : ℝ} {H : Handle} {ε : Bool} {F₀ : Set E₀}
  {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ} {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E}
  {T : Set (E₀ × Matrix (Fin 2) (Fin 2) ℂ)}

/-- Coordinates that are embedded on a set with the matrices of the handle. -/
theorem IsHandle.isHandleChart (h : IsHandle η H) (hVF : V ⊆ overPlanes F₀ N) (hP : ContDiff ℝ ∞ P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (hΨ : ContDiff ℝ ∞ Ψ) (hi : InjOn Ψ T)
    (hd : ∀ z ∈ T, Injective (fderiv ℝ Ψ z))
    (hT : ∀ p ∈ V, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t,
      H.cap (splitEntry (P p.fst) v) ≤ t ^ 2 + 1 → (p.fst, handleMatrix ε η H (P p.fst) v t) ∈ T) :
    IsHandleChart ε η H P Ψ V := by
  have h1 (x) (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) : handlePoint ε η H P x ∈ T := by
    refine hT x.1 hx.1 x.2.1 (mem_sphere_zero_iff_norm.2 hx.2.1) x.2.2.2 ?_
    rw [splitEntry_eq_inner (hF _ (hVF hx.1)).1 (hF _ (hVF hx.1)).2, hx.2.2]
    exact le_add_of_nonneg_right (h.toIsCross.rise_nonneg _)
  exact ⟨h, hP, fun p hp => hF _ (hVF hp), hΨ, hi.mono (image_subset_iff.2 h1),
    fun x hx => hd _ (h1 x hx)⟩

/-- **The handle over a resolution has the shape of a resolution.** -/
theorem IsHandle.isTrace_handleSet [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E]
    (h : IsHandle η H) (hη : 0 < η) (hV : IsTrace d K L V r)
    (hVF : V ⊆ overPlanes F₀ N) (hP : ContDiff ℝ ∞ P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (hΨ : ContDiff ℝ ∞ Ψ) (hi : InjOn Ψ T)
    (hd : ∀ z ∈ T, Injective (fderiv ℝ Ψ z))
    (hT : ∀ p ∈ V, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t,
      H.cap (splitEntry (P p.fst) v) ≤ t ^ 2 + 1 → (p.fst, handleMatrix ε η H (P p.fst) v t) ∈ T) :
    ∃ r', IsTrace (d + 2) (arcSet P Ψ (-η ^ 2) 0 (turnedArc ε H.arc) K)
      (fun S => arcSet P Ψ (-η ^ 2) 0 (sideArc (S (Fin.last N) == ε) η)
        (L fun l => S l.castSucc))
      (handleSet ε η H P Ψ V) r' := by
  have hc := h.isHandleChart hVF hP hF hΨ hi hd hT
  have hdim : d + 2 + (N + 1) = d + N + 3 := by omega
  have := hV.simplyConnected
  obtain ⟨h1, h2, -⟩ := hc.isSubmanifold_handleSet hV.isSubmanifold hV.isClosed hV.isBounded
  obtain ⟨r', hr', h3, h4⟩ := h.exists_axes_handleSet (ε := ε) (Ψ := Ψ) hV hc.projection hη
  exact ⟨r', {
    isSubmanifold := hdim ▸ h1
    isClosed := h2
    isBounded := hc.isBounded_handleSet hV.isBounded
    simplyConnected := hc.simplyConnectedSpace_handleSet hV.isSubmanifold hV.isClosed hV.isBounded
    isStablyFramed := hdim ▸ hc.isStablyFramed_handleSet hV.isSubmanifold hV.isClosed hV.isBounded
      hV.isStablyFramed
    mem_quadrants := fun p => h.mul_nonneg_of_mem_handleSet hV hc.projection
    pos := hr'
    mem_axes := fun p hp k hk => (h3 p hp k hk).1
    update_mem := fun p hp k hk => (h3 p hp k hk).2
    exists_diagonal := h.exists_diagonal_handleSet hV hc.projection
    exists_splitting := fun p hp => hc.exists_splitting_handleSet hV.isSubmanifold hV.isClosed
      hV.isBounded hp hV.exists_splitting
    mem_zero_iff := fun y => h.planePoint_zero_mem_handleSet_iff hV hc.projection
    mem_corner_iff := h4 }⟩

end Handle

end SymplecticKhovanov
