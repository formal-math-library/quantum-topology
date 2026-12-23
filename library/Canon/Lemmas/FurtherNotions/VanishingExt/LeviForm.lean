/-
Classes supported near a totally real diagonal.
-/
import Canon.Lemmas.FurtherNotions.VanishingExt.BoundedDeformation
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Classes supported near a totally real diagonal

The second derivative of a strictly plurisubharmonic function is positive on a real subspace of at
least half the dimension.  The square of the distance of two points is strictly plurisubharmonic if
the complex structure is conjugated in the second factor.  So classes of low degree supported near
the diagonal vanish.

## Main definitions

* `FurtherNotions.VanishingExt.HasConvexVanishing F`: the cohomology of `F` with supports in the set
  where a function is at most zero vanishes below the dimension of a subspace on which the second
  derivative is positive.

## Main results

* `FurtherNotions.VanishingExt.exists_submodule_pos`: positive subspaces from a positive Levi form.
* `FurtherNotions.VanishingExt.exists_submodule_pos_comp`: positive subspaces from holomorphic
  immersions.
* `FurtherNotions.VanishingExt.isRelCoboundary_res_of_norm_sub`: classes supported near the diagonal.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Set Filter Topology Module TopCat
open TopCat.SheafComplex

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Positive subspaces from a positive Levi form

Let `B` be a symmetric bilinear form on a real vector space with a complex structure `J`.  If
`B v v + B (J v) (J v)` is positive for all nonzero `v`, then `B` is positive definite on a subspace
of at least half the dimension. -/

section PositiveSubspace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric bilinear form with positive Levi form is positive definite on a subspace of half the
dimension. -/
theorem exists_submodule_pos {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {J : V →ₗ[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) (h : ∀ v ≠ 0, 0 < B v v + B (J v) (J v)) :
    ∃ P : Submodule ℝ V, finrank ℝ V ≤ 2 * finrank ℝ P ∧ ∀ v ∈ P, v ≠ 0 → 0 < B v v := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hsum : ∀ v, B v v = ∑ i, b.repr v i ^ 2 * B (b i) (b i) := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hj
      have : B (b j) (b i) = 0 := hb hj
      rw [this]; ring
    · simp
  let s : Set (Fin (finrank ℝ V)) := {i | 0 < B (b i) (b i)}
  have hc : IsCompl (Submodule.span ℝ (b '' s)) (Submodule.span ℝ (b '' sᶜ)) :=
    b.linearIndependent.isCompl_span_image b.span_eq isCompl_compl
  have hN : ∀ v ∈ Submodule.span ℝ (b '' sᶜ), B v v ≤ 0 := by
    intro v hv
    rw [hsum]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : b.repr v i = 0
    · rw [hi]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (not_lt.1 (b.mem_span_image.1 hv (Finsupp.mem_support_iff.2 hi)))
  refine ⟨Submodule.span ℝ (b '' s), ?_, fun v hv hv0 => ?_⟩
  · by_contra hlt
    have hdim := Submodule.finrank_add_eq_of_isCompl hc
    have hJinj : Function.Injective J := fun v w hvw => by
      rw [← neg_inj, ← hJ, ← hJ, hvw]
    have hJN := LinearMap.finrank_range_of_inj
      (f := J.comp (Submodule.span ℝ (b '' sᶜ)).subtype) (hJinj.comp Subtype.val_injective)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (fun hbot => by
      have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (b '' sᶜ))
        (LinearMap.range (J.comp (Submodule.span ℝ (b '' sᶜ)).subtype))
      rw [hbot, finrank_bot, hJN] at this
      have := Submodule.finrank_le (Submodule.span ℝ (b '' sᶜ) ⊔
        LinearMap.range (J.comp (Submodule.span ℝ (b '' sᶜ)).subtype))
      omega : Submodule.span ℝ (b '' sᶜ) ⊓
        LinearMap.range (J.comp (Submodule.span ℝ (b '' sᶜ)).subtype) ≠ ⊥)
    obtain ⟨hvN, w, rfl⟩ := hv
    have h₁ := h _ hv0
    have h₂ := hN _ hvN
    have h₃ := hN _ w.2
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, hJ, map_neg, LinearMap.neg_apply,
      neg_neg] at h₁ h₂ h₃
    linarith
  · rw [hsum]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ b.repr.injective).2 hv0)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : b.repr v j = 0
      · rw [hj]; simp
      · exact mul_nonneg (sq_nonneg _)
          (show 0 < B (b j) (b j) from
            b.mem_span_image.1 hv (Finsupp.mem_support_iff.2 hj)).le
    · exact mul_pos (sq_pos_of_ne_zero hi) (b.mem_span_image.1 hv (Finsupp.mem_support_iff.2 hi))

end PositiveSubspace

/-! ### Strictly plurisubharmonic functions near the diagonal

Let `G` be a function of class `C²` on `E × E` whose second derivative is positive on the complex
lines of `E × conj E`.  Then the second derivative of `G (g y, g' z)`, for holomorphic immersions
`g` and `g'`, is positive definite on a real subspace of half the dimension. -/

section Comp

variable {Y F K : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The second derivative of a composite. -/
theorem fderiv_fderiv_comp {Γ : Y → F} {G : F → K} {p : Y} (hΓ : ContDiffAt ℝ 2 Γ p)
    (hG : ContDiffAt ℝ 2 G (Γ p)) (v w : Y) :
    fderiv ℝ (fderiv ℝ (G ∘ Γ)) p v w =
      fderiv ℝ (fderiv ℝ G) (Γ p) (fderiv ℝ Γ p v) (fderiv ℝ Γ p w) +
        fderiv ℝ G (Γ p) (fderiv ℝ (fderiv ℝ Γ) p v w) := by
  have h₁ : fderiv ℝ (G ∘ Γ) =ᶠ[𝓝 p] fun q => (fderiv ℝ G (Γ q)).comp (fderiv ℝ Γ q) := by
    filter_upwards [hΓ.eventually (by simp), hΓ.continuousAt.eventually (hG.eventually (by simp))]
      with q hq hq'
    exact fderiv_comp q (hq'.differentiableAt two_ne_zero) (hq.differentiableAt two_ne_zero)
  have h₂ : HasFDerivAt (fderiv ℝ Γ) (fderiv ℝ (fderiv ℝ Γ) p) p :=
    ((hΓ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h₃ : HasFDerivAt (fun q => fderiv ℝ G (Γ q))
      ((fderiv ℝ (fderiv ℝ G) (Γ p)).comp (fderiv ℝ Γ p)) p :=
    ((hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp p
      (hΓ.differentiableAt two_ne_zero).hasFDerivAt
  rw [h₁.fderiv_eq, (h₃.clm_comp h₂).fderiv]
  simp [add_comm]

/-- The second derivative of a composite with a continuous linear map on the left. -/
theorem fderiv_fderiv_clm_comp {Γ : Y → F} (L : F →L[ℝ] K) {p : Y} (hΓ : ContDiffAt ℝ 2 Γ p)
    (v w : Y) :
    fderiv ℝ (fderiv ℝ (L ∘ Γ)) p v w = L (fderiv ℝ (fderiv ℝ Γ) p v w) := by
  have h := fderiv_fderiv_comp hΓ (L.contDiff.contDiffAt (n := 2)) v w
  have h₁ : fderiv ℝ L = fun _ => L := funext fun q => L.fderiv
  rw [h₁] at h
  simpa using h

/-- The second derivative of a composite with a continuous linear map on the right. -/
theorem fderiv_fderiv_comp_clm {G : F → K} (L : Y →L[ℝ] F) {p : Y} (hG : ContDiffAt ℝ 2 G (L p))
    (v w : Y) :
    fderiv ℝ (fderiv ℝ (G ∘ L)) p v w = fderiv ℝ (fderiv ℝ G) (L p) (L v) (L w) := by
  have h := fderiv_fderiv_comp (L.contDiff.contDiffAt (n := 2)) hG v w
  have h₁ : fderiv ℝ L = fun _ => L := funext fun q => L.fderiv
  rw [h₁] at h
  simpa using h

end Comp

section Holomorphic

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- The second derivative of a holomorphic map changes its sign on multiplication by `i`. -/
theorem fderiv_fderiv_I_smul {g : Y → E} {y : Y} (hg : ContDiffAt ℂ 2 g y) (v : Y) :
    fderiv ℝ (fderiv ℝ g) y (Complex.I • v) (Complex.I • v) = -fderiv ℝ (fderiv ℝ g) y v v := by
  have h₁ : fderiv ℝ g =ᶠ[𝓝 y] fun q => (fderiv ℂ g q).restrictScalars ℝ := by
    filter_upwards [hg.eventually (by simp)] with q hq
    exact (hq.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ |>.fderiv
  have h₂ : HasFDerivAt (fderiv ℂ g) (fderiv ℂ (fderiv ℂ g) y) y :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h₃ : ∀ v w, fderiv ℝ (fderiv ℝ g) y v w = fderiv ℂ (fderiv ℂ g) y v w := by
    intro v w
    have h := (ContinuousLinearMap.restrictScalarsL ℂ Y E ℝ ℝ).hasFDerivAt.comp y
      (h₂.restrictScalars ℝ)
    rw [h₁.fderiv_eq, show (fun q => (fderiv ℂ g q).restrictScalars ℝ) =
      ContinuousLinearMap.restrictScalarsL ℂ Y E ℝ ℝ ∘ fderiv ℂ g from rfl, h.fderiv]
    rfl
  rw [h₃, h₃, map_smul, map_smul, smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

variable {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℂ Y'] [FiniteDimensional ℂ Y]
  [FiniteDimensional ℂ Y']

/-- A function on `E × E` that is strictly plurisubharmonic for the complex structure of
`E × conj E` restricts, along holomorphic immersions, to a function whose second derivative is
positive definite on a real subspace of half the dimension. -/
theorem exists_submodule_pos_comp {g : Y → E} {g' : Y' → E} {p : Y × Y'}
    (hg : ContDiffAt ℂ 2 g p.1) (hg' : ContDiffAt ℂ 2 g' p.2)
    (hi : Function.Injective (fderiv ℂ g p.1)) (hi' : Function.Injective (fderiv ℂ g' p.2))
    {G : E × E → ℝ} (hG : ContDiffAt ℝ 2 G (g p.1, g' p.2))
    (hpos : ∀ w : E × E, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) (g p.1, g' p.2) w w +
      fderiv ℝ (fderiv ℝ G) (g p.1, g' p.2) (Complex.I • w.1, -(Complex.I • w.2))
        (Complex.I • w.1, -(Complex.I • w.2))) :
    ∃ P : Submodule ℝ (Y × Y'), finrank ℝ (Y × Y') ≤ 2 * finrank ℝ P ∧ ∀ v ∈ P, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ fun q : Y × Y' => G (g q.1, g' q.2)) p v v := by
  let Γ : Y × Y' → E × E := fun q => (g q.1, g' q.2)
  have hgR : ContDiffAt ℝ 2 g p.1 := hg.restrict_scalars ℝ
  have hgR' : ContDiffAt ℝ 2 g' p.2 := hg'.restrict_scalars ℝ
  have hΓ : ContDiffAt ℝ 2 Γ p :=
    (hgR.comp p contDiffAt_fst).prodMk (hgR'.comp p contDiffAt_snd)
  have hh : ContDiffAt ℝ 2 (G ∘ Γ) p := ContDiffAt.comp p hG hΓ
  have : FiniteDimensional ℝ Y := FiniteDimensional.trans ℝ ℂ Y
  have : FiniteDimensional ℝ Y' := FiniteDimensional.trans ℝ ℂ Y'
  let J : (Y × Y') →ₗ[ℝ] Y × Y' :=
    ((Complex.I • LinearMap.id : Y →ₗ[ℂ] Y).restrictScalars ℝ).prodMap
      ((-(Complex.I • LinearMap.id) : Y' →ₗ[ℂ] Y').restrictScalars ℝ)
  have hJ : ∀ v, J v = (Complex.I • v.1, -(Complex.I • v.2)) := fun v => rfl
  have h₁ : fderiv ℝ g p.1 = (fderiv ℂ g p.1).restrictScalars ℝ :=
    ((hg.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv
  have h₂ : fderiv ℝ g' p.2 = (fderiv ℂ g' p.2).restrictScalars ℝ :=
    ((hg'.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv
  have hD : ∀ v, fderiv ℝ Γ p v = (fderiv ℂ g p.1 v.1, fderiv ℂ g' p.2 v.2) := by
    intro v
    have := ((hgR.differentiableAt two_ne_zero).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hgR'.differentiableAt two_ne_zero).hasFDerivAt.comp p hasFDerivAt_snd)
    rw [show fderiv ℝ Γ p = _ from this.fderiv, h₁, h₂]
    rfl
  have hDD : ∀ v, fderiv ℝ (fderiv ℝ Γ) p v v =
      (fderiv ℝ (fderiv ℝ g) p.1 v.1 v.1, fderiv ℝ (fderiv ℝ g') p.2 v.2 v.2) := fun v =>
    Prod.ext ((fderiv_fderiv_clm_comp (ContinuousLinearMap.fst ℝ E E) hΓ v v).symm.trans
      (fderiv_fderiv_comp_clm (ContinuousLinearMap.fst ℝ Y Y') hgR v v))
      ((fderiv_fderiv_clm_comp (ContinuousLinearMap.snd ℝ E E) hΓ v v).symm.trans
      (fderiv_fderiv_comp_clm (ContinuousLinearMap.snd ℝ Y Y') hgR' v v))
  refine exists_submodule_pos (B := (fderiv ℝ (fderiv ℝ (G ∘ Γ)) p).toLinearMap₁₂) ?_ (J := J)
    (fun v => ?_) fun v hv => ?_
  · exact ⟨fun v w => (hh.isSymmSndFDerivAt (by simp)) v w⟩
  · rw [hJ, hJ]
    exact Prod.ext (by simp [smul_smul]) (by simp [smul_smul])
  · have hw := hpos (fderiv ℝ Γ p v) fun h => hv ?_
    · rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, fderiv_fderiv_comp hΓ hG,
        fderiv_fderiv_comp hΓ hG]
      have e : fderiv ℝ (fderiv ℝ Γ) p (J v) (J v) = -fderiv ℝ (fderiv ℝ Γ) p v v := by
        rw [hDD, hDD, hJ]
        simp [fderiv_fderiv_I_smul hg, fderiv_fderiv_I_smul hg']
      have e' : fderiv ℝ Γ p (J v) =
          (Complex.I • (fderiv ℝ Γ p v).1, -(Complex.I • (fderiv ℝ Γ p v).2)) := by
        rw [hD, hD, hJ]
        simp
      rw [e, e', map_neg]
      linarith
    · rw [hD] at h
      exact Prod.ext (hi (by simpa using congrArg Prod.fst h))
        (hi' (by simpa using congrArg Prod.snd h))

end Holomorphic

section Distance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The second derivative of the square of the distance. -/
theorem fderiv_fderiv_normSq_sub (p w : H × H) :
    fderiv ℝ (fderiv ℝ fun q : H × H => ‖q.1 - q.2‖ ^ 2) p w w = 2 * ‖w.1 - w.2‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have h₁ : fderiv ℝ (fun x : H => ‖x‖ ^ 2) = fun x => (2 : ℝ) • innerSL ℝ x := by
    funext x
    ext v
    rw [fderiv_norm_sq]
    simp [two_smul]
  have h₂ : fderiv ℝ (fderiv ℝ fun x : H => ‖x‖ ^ 2) = fun _ => (2 : ℝ) • innerSL ℝ := by
    rw [h₁]
    funext x
    exact ((2 : ℝ) • innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).fderiv
  have h := fderiv_fderiv_comp_clm (G := fun x : H => ‖x‖ ^ 2)
    (ContinuousLinearMap.fst ℝ H H - ContinuousLinearMap.snd ℝ H H) (p := p)
    (contDiff_norm_sq ℝ).contDiffAt w w
  rw [h₂] at h
  refine h.trans ?_
  show (2 : ℝ) * inner ℝ (w.1 - w.2) (w.1 - w.2) = _
  rw [real_inner_self_eq_norm_sq]

/-- The second derivative of a sum with a multiple. -/
theorem fderiv_fderiv_sub_const_add_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A χ : V → ℝ} {p : V} (hA : ContDiffAt ℝ 2 A p) (hχ : ContDiffAt ℝ 2 χ p) (c ε : ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ fun q => A q - c + ε * χ q) p v w =
      fderiv ℝ (fderiv ℝ A) p v w + ε * fderiv ℝ (fderiv ℝ χ) p v w := by
  have h₁ : fderiv ℝ (fun q => A q - c + ε * χ q) =ᶠ[𝓝 p]
      fderiv ℝ A + ε • fderiv ℝ χ := by
    filter_upwards [hA.eventually (by simp), hχ.eventually (by simp)] with q hq hq'
    exact (((hq.differentiableAt two_ne_zero).hasFDerivAt.sub_const c).add
      ((hq'.differentiableAt two_ne_zero).hasFDerivAt.const_mul ε)).fderiv
  have h₂ := ((hA.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h₃ := ((hχ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  rw [h₁.fderiv_eq, (h₂.add (h₃.const_smul ε)).fderiv]
  rfl

/-- The square of the distance of two points of a complex inner product space is strictly
plurisubharmonic if the complex structure is conjugated in the second variable, and it stays so
after adding a function with small second derivative. -/
theorem levi_normSq_sub_add_pos {χ : H × H → ℝ} {p : H × H} (hχ : ContDiffAt ℝ 2 χ p) {c C ε : ℝ}
    (hε : 0 ≤ ε) (hC : ∀ w : H × H, |fderiv ℝ (fderiv ℝ χ) p w w| ≤ C * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2))
    (hεC : ε * C < 2) {w : H × H} (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ fun q : H × H => ‖q.1 - q.2‖ ^ 2 - c + ε * χ q) p w w +
      fderiv ℝ (fderiv ℝ fun q : H × H => ‖q.1 - q.2‖ ^ 2 - c + ε * χ q) p
        (Complex.I • w.1, -(Complex.I • w.2)) (Complex.I • w.1, -(Complex.I • w.2)) := by
  have hA : ContDiffAt ℝ 2 (fun q : H × H => ‖q.1 - q.2‖ ^ 2) p := by
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    exact ((contDiff_fst.sub contDiff_snd).norm_sq ℝ).contDiffAt
  rw [fderiv_fderiv_sub_const_add_mul hA hχ, fderiv_fderiv_sub_const_add_mul hA hχ,
    fderiv_fderiv_normSq_sub, fderiv_fderiv_normSq_sub]
  have h₁ := abs_le.1 (hC w)
  have h₂ := abs_le.1 (hC (Complex.I • w.1, -(Complex.I • w.2)))
  simp only [norm_neg, norm_smul, Complex.norm_I, one_mul] at h₂
  have h₃ : ‖Complex.I • w.1 - -(Complex.I • w.2)‖ = ‖w.1 + w.2‖ := by
    rw [sub_neg_eq_add, ← smul_add, norm_smul, Complex.norm_I, one_mul]
  have h₄ : ‖w.1 + w.2‖ ^ 2 + ‖w.1 - w.2‖ ^ 2 = 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    have := parallelogram_law_with_norm ℂ w.1 w.2
    simpa [sq] using this
  have h₅ : 0 < ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
    by_contra! h
    have h₁ : ‖w.1‖ = 0 := by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
    have h₂ : ‖w.2‖ = 0 := by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
    exact hw (Prod.ext (norm_eq_zero.1 h₁) (norm_eq_zero.1 h₂))
  rw [h₃]
  nlinarith [mul_le_mul_of_nonneg_left h₁.1 hε, mul_le_mul_of_nonneg_left h₂.1 hε,
    mul_lt_mul_of_pos_right hεC h₅]

end Distance

/-! ### Classes supported near the diagonal

Let `β` and `α` be maps from a space `X` to a complex inner product space `H`, such that `(β, α)` is
in local charts a product of holomorphic immersions of `Y` and `Y'`, where `Y` and `Y'` have
complex dimension `m`.  The square of the distance of `β` and `α` is strictly plurisubharmonic if
the complex structure is conjugated in the second factor.  Hence a class of degree less than `2 m`
with support in the set where `β` and `α` are close to each other vanishes on a smaller open set. -/

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- In every chart the sets `{h ≤ 0}`, where the second derivative of `h` is positive definite on a
subspace, support no cohomology of `F` below the dimension of the subspace at the zeros of `h`. -/
def HasConvexVanishing (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) : Prop :=
  ∀ ⦃V : Type⦄ [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : OpenPartialHomeomorph X V) ⦃x : X⦄ (_ : x ∈ e.source) ⦃h : X → ℝ⦄ (hh : Continuous h)
    (_ : h x = 0) (_ : ContDiffAt ℝ 2 (h ∘ e.symm) (e x)) (P : Submodule ℝ V)
    (_ : ∀ v ∈ P, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (h ∘ e.symm)) (e x) v v),
    RelAcyclicBelow F (finrank ℝ P) (positiveSet hh) ⊤ x

variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} {n₀ k : ℤ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]

/-- **Classes near the diagonal die on a smaller set.** -/
theorem isRelCoboundary_res_of_norm_sub [T2Space X] (hF : HasConvexVanishing F)
    (hfl : ∀ i, (F.X i).IsFlasque) (hb : ∀ i < n₀, IsZero (F.X i)) {β α : X → H}
    (hβ : Continuous β) (hα : Continuous α) {χ : H × H → ℝ} (hχ : ContDiff ℝ 2 χ)
    (h0 : ∀ q, 0 ≤ χ q) {C : ℝ}
    (hC : ∀ q w, |fderiv ℝ (fderiv ℝ χ) q w w| ≤ C * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) {W O : Opens X}
    (hχc : HasCompactSupport fun x => χ (β x, α x)) (hχW : tsupport (fun x => χ (β x, α x)) ⊆ W)
    (hchart : ∀ x ∈ tsupport fun x => χ (β x, α x), ∃ (e : OpenPartialHomeomorph X (Y × Y))
      (g g' : Y → H), x ∈ e.source ∧ ContDiffAt ℂ 2 g (e x).1 ∧ ContDiffAt ℂ 2 g' (e x).2 ∧
        Function.Injective (fderiv ℂ g (e x).1) ∧ Function.Injective (fderiv ℂ g' (e x).2) ∧
        ∀ q ∈ e.target, β (e.symm q) = g q.1 ∧ α (e.symm q) = g' q.2)
    {d : ℝ} (hd : 0 < d) (hdC : d ^ 2 * C < 1) (hk : k < 2 * finrank ℂ Y) (hOW : O ≤ W)
    (hO : ∀ x ∈ O, 1 ≤ χ (β x, α x)) {Ω : Opens X} (hΩ : ∀ x, x ∈ Ω ↔ d < ‖β x - α x‖)
    {c : sec F k W} (hc : IsRelCocycle Ω c) :
    IsRelCoboundary Ω (SheafComplex.res F hOW c) := by
  have hχβ : Continuous fun x => χ (β x, α x) := hχ.continuous.comp (hβ.prodMk hα)
  have hτ : Continuous fun x => ‖β x - α x‖ ^ 2 - d ^ 2 := by fun_prop
  have hχ' : Continuous fun x => 2 * d ^ 2 * χ (β x, α x) := hχβ.const_mul _
  have hsub : tsupport (fun x => 2 * d ^ 2 * χ (β x, α x)) ⊆ tsupport fun x => χ (β x, α x) :=
    closure_mono fun x hx => right_ne_zero_of_mul hx
  obtain rfl : Ω = positiveSet hτ := Opens.ext (Set.ext fun x => by
    rw [SetLike.mem_coe, hΩ]
    show d < _ ↔ 0 < ‖β x - α x‖ ^ 2 - d ^ 2
    rw [sub_pos, sq_lt_sq₀ hd.le (norm_nonneg _)])
  refine isRelCoboundary_res_of_cutoff (N := 2 * finrank ℂ Y) hfl hb hτ hχ'
    (fun x => mul_nonneg (by positivity) (h0 _))
    (hχc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hχW)
    (fun s hs hs1 x hx hx0 => ?_) hk hOW (fun x hx => ?_) hc
  · obtain ⟨e, g, g', hxe, hg, hg', hi, hi', he⟩ := hchart x (hsub hx)
    have : FiniteDimensional ℝ Y := FiniteDimensional.trans ℝ ℂ Y
    have hs2 : s * (2 * d ^ 2) * C < 2 := by
      rcases le_total (d ^ 2 * C) 0 with h | h
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h]
      · nlinarith [mul_le_mul_of_nonneg_right hs1 h]
    let G : H × H → ℝ := fun q => ‖q.1 - q.2‖ ^ 2 - d ^ 2 + s * (2 * d ^ 2) * χ q
    have hG : ContDiff ℝ 2 G := by
      let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
      exact (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).sub contDiff_const).add
        (contDiff_const.mul hχ)
    obtain ⟨P, hP, hpos⟩ := exists_submodule_pos_comp hg hg' hi hi' (G := G) hG.contDiffAt
      fun w hw => levi_normSq_sub_add_pos hχ.contDiffAt (by positivity) (hC _) hs2 hw
    have heq : ((fun x => ‖β x - α x‖ ^ 2 - d ^ 2 + s * (2 * d ^ 2 * χ (β x, α x))) ∘ e.symm)
        =ᶠ[nhds (e x)] fun q => G (g q.1, g' q.2) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with q hq
      simp only [Function.comp_apply, (he q hq).1, (he q hq).2, G]
      ring
    have hGc : ContDiffAt ℝ 2 (fun q : Y × Y => G (g q.1, g' q.2)) (e x) :=
      hG.contDiffAt.comp (e x) (((hg.restrict_scalars ℝ).comp (e x) contDiffAt_fst).prodMk
        ((hg'.restrict_scalars ℝ).comp (e x) contDiffAt_snd))
    refine (hF e hxe (hτ.add (hχ'.const_mul s)) hx0 (hGc.congr_of_eventuallyEq heq) P
      fun v hv hv0 => ?_).mono ?_
    · exact (hpos v hv hv0).trans_eq
        (congrArg (fun L : (Y × Y) →L[ℝ] (Y × Y) →L[ℝ] ℝ => L v v) heq.fderiv.fderiv_eq).symm
    · rw [finrank_prod, _root_.finrank_real_of_complex] at hP
      omega
  · have := hO x hx
    have := sq_nonneg ‖β x - α x‖
    nlinarith [sq_pos_of_pos hd]

end FurtherNotions.VanishingExt

end
