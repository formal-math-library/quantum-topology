/-
Bounded solutions in the coefficients of an eigenbasis are smooth in a scale.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Solutions in the coefficients of an eigenbasis

Let `T` be a solvable operator whose scale has its vectors as smooth core, and let `D(t)` be a path
of bounded operators which acts smoothly in all high orders.  A bounded solution of
`v' + T v = D(t) v` in the coefficients of an eigenbasis is a path of vectors which is bounded with
all derivatives in every order.

## Main results

* `FurtherProofs.InstantonKnot.exists_isBddFieldPath_of_isSolution`: the regularity.
-/

open Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- **Smoothness in a scale.**  Bounded solutions of `v' + T v = D(t) v` in the coefficients of an
eigenbasis are bounded with all derivatives in every order. -/
theorem exists_isBddFieldPath_of_isSolution (hc : HasSmoothCore hT)
    {b : HilbertBasis ι ℝ (Completion S)} {lam ρ : ι → ℝ}
    (hb : ∀ k, ∃ v : S, b k = v ∧ T v = lam k • v)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hρ : ∀ k x, ⟪b k, hT.inclusion x⟫ = ρ k * ⟪b k, x⟫)
    {D : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {m : ℕ}
    (hD : ∀ n, m ≤ n → ∃ A : ℝ → Completion S →L[ℝ] Completion S, (∀ j, IsBddSmooth j A) ∧
      ∀ t x, (hT.inclusion ^ n) (A t x) = D t ((hT.inclusion ^ n) x))
    {g : ℝ →ᵇ Completion S} (hg : IsSolution b lam (fun t => D t (g t)) g) :
    ∃ p : ℝ → S, IsBddFieldPath hT p ∧ ∀ t, (p t : Completion S) = g t := by
  choose ev hev hTev using hb
  choose! A hA hAD using hD
  set R := hT.inclusion
  have hie (k : ι) : toCompletion (ev k) = b k := (hev k).symm
  have hAe (k : ι) : (toCompletion ∘ₗ T) (ev k) = lam k • b k := by
    rw [LinearMap.comp_apply, hTev, map_smul, hie]
  have h1 : IsWeak toCompletion (toCompletion ∘ₗ T) (fun _ => 0) (mulOp D g) g :=
    IsSolution.isWeak hie hAe (fun φ ψ => by
      simpa only [LinearMap.comp_apply, toCompletion_apply, Completion.inner_coe] using
        hT.isSymmetric φ ψ) hg
  have h2 : IsWeak toCompletion (toCompletion ∘ₗ T) (-D : ℝ →ᵇ _) (0 : ℝ →ᵇ Completion S) g := by
    convert h1.change (-D : ℝ →ᵇ _) using 2 with t
    simp
  have h3 (y : Completion S) (φ : S) : ⟪y + hT.shiftConst • R y, toCompletion φ⟫ =
      ⟪R y, (toCompletion ∘ₗ T) φ⟫ := by
    have h : T φ = hT.shiftEquiv φ + hT.shiftConst • φ := by
      rw [SolvableOperator.shiftEquiv_apply, sub_add_cancel]
    rw [LinearMap.comp_apply, h, map_add, map_smul, inner_add_right, inner_smul_right,
      inner_inclusion hT, toCompletion_apply, toCompletion_apply, SolvableOperator.inclusion_coe,
      LinearEquiv.symm_apply_apply, inner_add_left, real_inner_smul_left]
  have hR : Function.Injective R := by simpa using hT.injective_inclusion_pow 1
  set M : Completion S →L[ℝ] Completion S := .id ℝ _ + hT.shiftConst • R
  have h4 (x : Completion S) : R (M x) = M (R x) := by
    simp [M]
  have h5 (n : ℕ) (hn : m ≤ n) (j : ℕ) : IsBddSmooth j fun t => -A n t :=
    (hA n hn j).map (-.id ℝ _)
  have h6 (n : ℕ) (hn : m ≤ n) (t : ℝ) (x : Completion S) :
      (R ^ n) ((-A n t) x) = (-D : ℝ →ᵇ (Completion S →L[ℝ] Completion S)) t ((R ^ n) x) := by
    rw [neg_apply, map_neg, hAD n hn]
    rfl
  choose U hU hUs using exists_smooth_lift hie hAe hfin Completion.denseRange_coe hR hρ h4 h3 h5 h6
    (fs := fun _ _ => 0) (fun n j => isBddSmooth_zero j) (fun n t => map_zero _) h2
  choose p hp using fun t => hc (g t) fun n => ⟨U n t, hU n t⟩
  refine ⟨p, fun n j => ?_, hp⟩
  have h7 : (fun t => hT.embed n (p t)) = U n := funext fun t => hT.injective_inclusion_pow n
    ((inclusion_pow_embed_self hT n (p t)).trans ((hp t).trans (hU n t).symm))
  exact h7 ▸ hUs n j

end FurtherProofs.InstantonKnot
