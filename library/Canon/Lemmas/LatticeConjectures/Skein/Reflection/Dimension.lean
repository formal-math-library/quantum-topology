import Canon.Lemmas.LatticeConjectures.Skein.Reflection.PartSum
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopAdmissible
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection

/-!
# The ground space of reflected curves has the same dimension

The dimension is a sum over labels of products of two part sums, each of which depends on the
labels of its part alone. Reflection conjugates one of them, so it keeps the absolute value, and
both dimensions are natural numbers.

## Main results

* `LatticeConjectures.Reflection.norm_sum_star_mul`: conjugating one of two independent factors
  keeps the absolute value of a sum.
* `LatticeConjectures.Reflection.norm_sum_trace_netOperator_curves`: the sums have one absolute
  value.
* `LatticeConjectures.Reflection.finrank_groundSpace_curves_of_sums`,
  `LatticeConjectures.Reflection.finrank_groundSpace_curves_of_nets`: the dimensions agree.
-/

open FusionTheory CombinatorialMapB LatticeConjectures.Modular

namespace LatticeConjectures.Reflection

universe u

/-- A sum of products of two functions of disjoint sets of coordinates is a product of sums. -/
theorem card_mul_sum_mul {P M : Type*} [Fintype (P → M)] (A : P → Bool) (f g : (P → M) → ℂ)
    (hf : ∀ x y, (∀ p, A p = true → x p = y p) → f x = f y)
    (hg : ∀ x y, (∀ p, A p = false → x p = y p) → g x = g y) :
    (Fintype.card (P → M) : ℂ) * ∑ x, f x * g x = (∑ x, f x) * ∑ x, g x := by
  let mix : (P → M) × (P → M) → (P → M) × (P → M) := fun z =>
    (fun p => bif A p then z.1 p else z.2 p, fun p => bif A p then z.2 p else z.1 p)
  have hmix : Function.Involutive mix := fun z => by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;> simp only [mix] <;>
      cases A p <;> rfl
  calc (Fintype.card (P → M) : ℂ) * ∑ x, f x * g x
      = ∑ z : (P → M) × (P → M), f z.1 * g z.1 := by
        simp [Fintype.sum_prod_type, Finset.mul_sum]
    _ = ∑ z : (P → M) × (P → M), f z.1 * g z.2 :=
        Fintype.sum_equiv hmix.toPerm _ _ fun z => congrArg₂ (· * ·)
          (hf _ _ fun p hp => by simp [mix, hp]) (hg _ _ fun p hp => by simp [mix, hp])
    _ = (∑ x, f x) * ∑ x, g x := by rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- Conjugating one of two independent factors keeps the absolute value of a sum. -/
theorem norm_sum_star_mul {P M : Type*} [Fintype (P → M)] [Nonempty M] (A : P → Bool)
    (f g : (P → M) → ℂ) (hf : ∀ x y, (∀ p, A p = true → x p = y p) → f x = f y)
    (hg : ∀ x y, (∀ p, A p = false → x p = y p) → g x = g y) :
    ‖∑ x, star (f x) * g x‖ = ‖∑ x, f x * g x‖ := by
  have hn : (Fintype.card (P → M) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mul_left_cancel₀ (norm_ne_zero_iff.2 hn) ?_
  rw [← norm_mul, ← norm_mul, card_mul_sum_mul A f g hf hg,
    card_mul_sum_mul A (fun x => star (f x)) g (fun x y h => by rw [hf x y h]) hg, norm_mul,
    norm_mul, ← star_sum, norm_star]

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {σ : V → Bool} {P : Type*} [Fintype P] [DecidableEq P]
  {L : PlaquetteCurves Γ P} (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}}
include hσ

/-- **The weighted sums of traces of reflected curves have the same absolute value.** -/
theorem norm_sum_trace_netOperator_curves :
    ‖∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) * LinearMap.trace ℂ _
        (netOperator (curves σ L hσ) (fun _ => true) lab B
          ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩).toLinearMap‖ =
      ‖∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
        LinearMap.trace ℂ _ (netOperator L (fun _ => true) lab B b).toLinearMap‖ := by
  have : Nonempty M := ⟨T.one⟩
  let A := curveSide σ L
  let w : Bool → (P → M) → ℂ := fun i lab =>
    ∏ p ∈ Finset.univ.filter (fun p => A p = i), (T.qdim (lab p) : ℂ)
  let f : (P → M) → ℂ := fun lab =>
    w true lab * partSum L hσ (fun _ => true) lab B b (· = true)
  let g : (P → M) → ℂ := fun lab =>
    w false lab * partSum L hσ (fun _ => true) lab B b (¬· = true)
  have hw : ∀ lab, ∏ p, (T.qdim (lab p) : ℂ) = w true lab * w false lab := fun lab => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun p => A p = true]
    simp only [w, Bool.not_eq_true]
  have hwc : ∀ i x y, (∀ p, A p = i → x p = y p) → w i x = w i y := fun i x y h =>
    Finset.prod_congr rfl fun p hp => by rw [h p (Finset.mem_filter.1 hp).2]
  have hreal : ∀ lab, star (w true lab) = w true lab := fun lab => by
    simp [w, Complex.conj_ofReal]
  refine Eq.trans (congrArg norm (Finset.sum_congr rfl fun lab _ => ?_))
    ((norm_sum_star_mul A f g (fun x y h => ?_) fun x y h => ?_).trans
      (congrArg norm (Finset.sum_congr rfl fun lab _ => ?_)))
  · rw [trace_netOperator_curves, hw, star_mul', hreal]
    simp only [g]
    ring
  · simp only [f]
    rw [hwc true x y h, partSum_congr L hσ _ _ B b _ h]
  · simp only [g]
    rw [hwc false x y h, partSum_congr L hσ _ _ B b _ fun p hp => h p (Bool.eq_false_iff.2 hp)]
  · rw [trace_netOperator_eq_partSum L hσ, hw]
    simp only [f, g]
    ring

/-- **The ground spaces of curves and reflected curves have one dimension**, once both are the
weighted sums of the traces of their nets. -/
theorem finrank_groundSpace_curves_of_sums
    (hL : (Module.finrank ℂ (L.groundSpace T B b) : ℂ) =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ Fintype.card P *
        ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
          LinearMap.trace ℂ _ (netOperator L (fun _ => true) lab B b).toLinearMap)
    (hL' : (Module.finrank ℂ ((curves σ L hσ).groundSpace T B
        ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩) : ℂ) =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ Fintype.card P *
        ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) * LinearMap.trace ℂ _
          (netOperator (curves σ L hσ) (fun _ => true) lab B
            ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩).toLinearMap) :
    Module.finrank ℂ ((curves σ L hσ).groundSpace T B
        ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩) =
      Module.finrank ℂ (L.groundSpace T B b) := by
  have h := congrArg norm hL
  have h' := congrArg norm hL'
  rw [norm_mul, norm_sum_trace_netOperator_curves hσ, ← norm_mul, ← h, Complex.norm_natCast,
    Complex.norm_natCast] at h'
  exact_mod_cast h'

/-- **The ground spaces of curves and reflected curves have one dimension**, once for both the
loops are the rescaled nets of their curves and two nets of one curve fuse by the fusion rules. -/
theorem finrank_groundSpace_curves_of_nets
    (hbridge : ∀ p s, (L.loopOp T B b p s).toLinearMap * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ
        (netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    (hfusion : ∀ p s t, netOperator L (fun q => decide (q = p)) (fun _ => s) B b *
        netOperator L (fun q => decide (q = p)) (fun _ => t) B b =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) •
        netOperator L (fun q => decide (q = p)) (fun _ => u) B b)
    (hbridge' : ∀ p s, ((curves σ L hσ).loopOp T B
        ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩ p s).toLinearMap *
          admissibleProjection T (Γ := map Γ σ) ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩ =
      (fusionScale T (Γ := map Γ σ) ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩).conjAlgEquiv ℂ
        (netOperator (curves σ L hσ) (fun q => decide (q = p)) (fun _ => s) B
          ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩).toLinearMap)
    (hfusion' : ∀ p s t, netOperator (curves σ L hσ) (fun q => decide (q = p)) (fun _ => s) B
          ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩ *
        netOperator (curves σ L hσ) (fun q => decide (q = p)) (fun _ => t) B
          ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩ =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) •
        netOperator (curves σ L hσ) (fun q => decide (q = p)) (fun _ => u) B
          ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩) :
    Module.finrank ℂ ((curves σ L hσ).groundSpace T B
        ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩) =
      Module.finrank ℂ (L.groundSpace T B b) :=
  finrank_groundSpace_curves_of_sums hσ
    (finrank_groundSpace_eq_sum_netOperator L.trivalent hbridge
      (fun lab _ _ hd => netOperator_mul_netOperator L lab B L.trivalent b hd)
      (fun lab => netOperator_none L lab B L.trivalent b) hfusion)
    (finrank_groundSpace_eq_sum_netOperator (curves σ L hσ).trivalent hbridge'
      (fun lab _ _ hd => netOperator_mul_netOperator _ lab B (curves σ L hσ).trivalent _ hd)
      (fun lab => netOperator_none _ lab B (curves σ L hσ).trivalent _) hfusion')

end LatticeConjectures.Reflection
