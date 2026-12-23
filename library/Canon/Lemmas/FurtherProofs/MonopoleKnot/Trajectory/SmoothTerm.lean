/-
Symmetric terms of order zero which depend smoothly on a vector.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm

/-!
# Terms which depend smoothly on a vector

Let `K w` be symmetric operators on the smooth vectors of a solvable operator, for each vector `w`,
with lifts to every high order which depend smoothly on the lift of `w`.  A symmetric operator is
bounded in order zero by its norm in a higher order, so `K w` is bounded there too and depends
continuously on `w`.  Along a path of vectors which is bounded with all derivatives and stays in
compact sets the operators are a term of order zero of the equation on paths.

## Main definition

* `FurtherProofs.MonopoleKnot.IsSmoothTerm hT K`: the operators `K w` depend smoothly on `w`.

## Main results

* `FurtherProofs.MonopoleKnot.norm_apply_le_of_isSymmetric`: the bound in order zero.
* `FurtherProofs.MonopoleKnot.IsSmoothTerm.exists_isOrderZero`: the term along a path.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

/-- **A symmetric operator which is bounded for a stronger norm** is bounded with the same
constant. -/
theorem norm_apply_le_of_isSymmetric {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : End ℝ S} (hs : K.IsSymmetric) {ι : S →ₗ[ℝ] W}
    {A C : ℝ} (hA : 0 ≤ A) (hK : ∀ u, ‖ι (K u)‖ ≤ A * ‖ι u‖) (hC : ∀ u, ‖u‖ ≤ C * ‖ι u‖) (u : S) :
    ‖K u‖ ≤ A * ‖u‖ := by
  by_contra! h
  have hu : 0 < ‖u‖ := norm_pos_iff.2 fun h0 => by simp [h0] at h
  set r := ‖K u‖ / ‖u‖ with hr
  have hr' : r * ‖u‖ = ‖K u‖ := div_mul_cancel₀ _ hu.ne'
  have hAr : A < r := (lt_div_iff₀ hu).2 h
  have hr0 : 0 < r := hA.trans_lt hAr
  -- the norms of the iterates grow like powers of `r`
  have h1 : ∀ m : ℕ, 0 < ‖(K ^ m) u‖ ∧ r * ‖(K ^ m) u‖ ≤ ‖(K ^ (m + 1)) u‖ := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simpa using hr'.le⟩
    | succ m ih =>
      have h2 : 0 < ‖(K ^ (m + 1)) u‖ := (mul_pos hr0 ih.1).trans_le ih.2
      refine ⟨h2, le_of_mul_le_mul_left ?_ ih.1⟩
      have h3 : ‖(K ^ (m + 1)) u‖ ^ 2 ≤ ‖(K ^ m) u‖ * ‖(K ^ (m + 1 + 1)) u‖ := by
        rw [← real_inner_self_eq_norm_sq]
        refine (le_of_eq ?_).trans (real_inner_le_norm _ _)
        rw [pow_succ' K (m + 1), Module.End.mul_apply, ← hs, ← Module.End.mul_apply, ← pow_succ']
      nlinarith [ih.2]
  have h2 : ∀ m : ℕ, r ^ m * ‖u‖ ≤ ‖(K ^ m) u‖ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_trans ?_ (h1 m).2
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hr0.le
  have h3 : ∀ m : ℕ, ‖ι ((K ^ m) u)‖ ≤ A ^ m * ‖ι u‖ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
      exact (hK _).trans (mul_le_mul_of_nonneg_left ih hA)
  have h4 : ∀ m : ℕ, ‖u‖ ≤ |C| * ‖ι u‖ * (A / r) ^ m := fun m => by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr0 m), mul_comm ‖u‖]
    refine (h2 m).trans (((hC _).trans (mul_le_mul (le_abs_self C) (h3 m) (norm_nonneg _)
      (abs_nonneg C))).trans_eq (by ring))
  have h5 : Tendsto (fun m : ℕ => |C| * ‖ι u‖ * (A / r) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hA hr0.le)
      ((div_lt_one hr0).2 hAr)).const_mul (|C| * ‖ι u‖)
  exact hu.not_ge (ge_of_tendsto' h5 h4)

/-- **Composition**: a smooth map whose derivatives are bounded along a bounded smooth path takes it
to a bounded smooth path. -/
theorem isBddSmooth_comp {X Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : ℝ → X} {Φ : X → Z} {j : ℕ}
    (hp : IsBddSmooth j p) (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ k : ℕ, ∃ C, ∀ t, ‖iteratedFDeriv ℝ k Φ (p t)‖ ≤ C) :
    IsBddSmooth j fun t => Φ (p t) := by
  have hbd : ∃ C, ∀ t, ‖Φ (p t)‖ ≤ C := by simpa using hb 0
  induction j generalizing Z with
  | zero => exact ⟨hΦ.continuous.comp hp.continuous, hbd⟩
  | succ j ih =>
    obtain ⟨-, p', hd, hp'⟩ := id hp
    have hb' : ∀ k : ℕ, ∃ C, ∀ t, ‖iteratedFDeriv ℝ k (fderiv ℝ Φ) (p t)‖ ≤ C := fun k => by
      simpa only [norm_iteratedFDeriv_fderiv] using hb (k + 1)
    exact ⟨hbd, _, fun t =>
      ((hΦ.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t),
      (ih hp.of_succ (hΦ.fderiv_right (by simp)) hb' (by simpa using hb' 0)).clmApply hp'⟩

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The operators `K w`, for vectors `w`, are symmetric and have to every order from the second
lifts which depend smoothly on the lift of `w`. -/
structure IsSmoothTerm (hT : SolvableOperator T) (K : S → End ℝ S) : Prop where
  isSymmetric (w : S) : (K w).IsSymmetric
  exists_lift (n : ℕ) : 2 ≤ n → ∃ Λ : Completion S → Completion S →L[ℝ] Completion S,
    ContDiff ℝ ∞ Λ ∧ ∀ w u, Λ (hT.embed n w) (hT.embed n u) = hT.embed n (K w u)

namespace IsSmoothTerm

variable {hT : SolvableOperator T} {K : S → End ℝ S} (hK : IsSmoothTerm hT K)

include hK

/-- The operators have order zero. -/
theorem isBoundedTerm (w : S) : InstantonKnot.IsBoundedTerm hT (K w) := by
  have h1 : ∀ n, 2 ≤ n → hT.IsScaleBounded n n (K w) := fun n hn => by
    obtain ⟨Λ, -, hΛ⟩ := hK.exists_lift n hn
    refine ⟨‖Λ (hT.embed n w)‖, fun u => ?_⟩
    rw [← hT.norm_embed, ← hT.norm_embed, ← hΛ]
    exact (Λ _).le_opNorm _
  obtain ⟨A, hA⟩ := h1 2 le_rfl
  obtain ⟨C, -, hC⟩ := hT.exists_norm_pow_le (Nat.zero_le 2)
  refine ⟨⟨|A|, fun u => ?_⟩, 2, h1⟩
  simp only [pow_zero, LinearEquiv.coe_one, id_eq] at hC ⊢
  refine norm_apply_le_of_isSymmetric (hK.isSymmetric w) (ι := hT.embed 2) (C := C)
    (abs_nonneg A) (fun u => ?_) (fun u => ?_) u
  · rw [hT.norm_embed, hT.norm_embed]
    exact (hA u).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _))
  · rw [hT.norm_embed]
    exact hC u

/-- The extensions to the completion are as near as the lifts. -/
theorem norm_extension_sub_le {n : ℕ} {Λ : Completion S → Completion S →L[ℝ] Completion S}
    (hΛ : ∀ w u, Λ (hT.embed n w) (hT.embed n u) = hT.embed n (K w u)) (w w' : S) :
    ‖(hK.isBoundedTerm w).extension - (hK.isBoundedTerm w').extension‖ ≤
      ‖Λ (hT.embed n w) - Λ (hT.embed n w')‖ := by
  obtain ⟨C, -, hC⟩ := hT.exists_norm_pow_le (Nat.zero_le n)
  simp only [pow_zero, LinearEquiv.coe_one, id_eq] at hC
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [sub_apply, InstantonKnot.IsBoundedTerm.extension_coe,
      InstantonKnot.IsBoundedTerm.extension_coe, ← Completion.coe_sub, Completion.norm_coe,
      Completion.norm_coe, ← LinearMap.sub_apply]
    refine norm_apply_le_of_isSymmetric ((hK.isSymmetric w).sub (hK.isSymmetric w'))
      (ι := hT.embed n) (C := C) (norm_nonneg _) (fun u => ?_) (fun u => ?_) u
    · rw [LinearMap.sub_apply, map_sub, ← hΛ, ← hΛ, ← sub_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    · rw [hT.norm_embed]
      exact hC u

/-- The extensions depend continuously on the vector. -/
theorem tendsto_extension {α : Type*} {l : Filter α} {p : α → S} {x : S}
    (h : Tendsto (fun a => hT.embed 2 (p a)) l (𝓝 (hT.embed 2 x))) :
    Tendsto (fun a => (hK.isBoundedTerm (p a)).extension) l
      (𝓝 (hK.isBoundedTerm x).extension) := by
  obtain ⟨Λ, hc, hΛ⟩ := hK.exists_lift 2 le_rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => hK.norm_extension_sub_le hΛ _ _) ?_
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((hc.continuous.tendsto _).comp h)

/-- **The term along a path** which is bounded with all derivatives and stays in compact sets. -/
theorem exists_isOrderZero {p : ℝ → S} (hp : IsBddFieldPath hT p)
    (hc : ∀ n, ∃ L, IsCompact L ∧ ∀ t, hT.embed n (p t) ∈ L) :
    ∃ B : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
      InstantonKnot.IsOrderZero hT (fun t => K (p t)) B ∧
        ∀ t, B t = (hK.isBoundedTerm (p t)).extension := by
  choose! Λ hΛc hΛ using hK.exists_lift
  have hb : ∀ n, 2 ≤ n → ∀ j, IsBddSmooth j fun t => Λ n (hT.embed n (p t)) := fun n hn j => by
    obtain ⟨L, hL, hLp⟩ := hc n
    refine isBddSmooth_comp (hp n j) (hΛc n hn) fun k => ?_
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
      ((hΛc n hn).continuous_iteratedFDeriv (m := k) (mod_cast le_top)).continuousOn
    exact ⟨C, fun t => hC _ (hLp t)⟩
  have hcont : Continuous fun t => (hK.isBoundedTerm (p t)).extension :=
    continuous_iff_continuousAt.2 fun t => hK.tendsto_extension ((hp 2 0).continuous.tendsto t)
  obtain ⟨C, hC⟩ := (hb 2 le_rfl 0).exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont
    (‖(hK.isBoundedTerm (p 0)).extension‖ + (C + C)) fun t => ?_,
    InstantonKnot.isOrderZero_of_isBddSmooth (fun t u => (hK.isBoundedTerm (p t)).extension_coe u) hb
      fun n hn t x => ?_, fun t => rfl⟩
  · refine (norm_le_insert' _ (hK.isBoundedTerm (p 0)).extension).trans (add_le_add le_rfl ?_)
    exact (hK.norm_extension_sub_le (hΛ 2 le_rfl) _ _).trans
      ((norm_sub_le _ _).trans (add_le_add (hC t) (hC 0)))
  · refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
      (f := (hT.inclusion ^ n).comp (Λ n (hT.embed n (p t))))
      (f' := (hK.isBoundedTerm (p t)).extension.comp (hT.inclusion ^ n)) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, hΛ n hn, inclusion_pow_embed_self,
      InstantonKnot.IsBoundedTerm.extension_coe]

end IsSmoothTerm

end FurtherProofs.MonopoleKnot
