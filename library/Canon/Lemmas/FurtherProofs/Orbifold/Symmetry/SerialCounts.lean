/-
The numbers of solutions on composites in series, modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SerialDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CompositeCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitDegrees

/-!
# Composites in series

A bordism is cut into two halves such that all its incoming ends belong to the first one and all its
outgoing ends to the second one.  Then the matrix of the numbers of solutions modulo automorphisms
is the product of those of the halves.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsComposite.isOrbitCount_serial`
-/

open scoped Quaternion
open Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open Join (noSymmetry)

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq η] {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {X : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N')}
  {L : Bordism (Sum.elim N noSlice) (Sum.elim noSlice K)}
  {R : Bordism (Sum.elim noSlice K) (Sum.elim N' noSlice)} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {SK : ∀ k, (K k).Symmetry} {left right c c'} [Nonempty L.Space]
  [Nonempty R.Space]

/-- **Composites in series**: the numbers of solutions modulo automorphisms are multiplied as
matrices. -/
theorem IsComposite.isOrbitCount_serial (h : X.IsComposite L R left right c c')
    {a : X.OrientingForm (Sum.rec S noSymmetry) (Sum.rec noSymmetry S')}
    {a₁ : L.OrientingForm (Sum.rec S noSymmetry) (Sum.rec noSymmetry SK)}
    {a₂ : R.OrientingForm (Sum.rec noSymmetry SK) (Sum.rec S' noSymmetry)}
    (ha₁ : a₁.IsPullback a left) (ha₂ : a₂.IsPullback a right)
    (hX : ∀ U ∈ X.symmetries (Sum.rec S noSymmetry) (Sum.rec noSymmetry S'), ∀ k, ∃ ε > 0, ∀ t,
      |t| < ε → (fun y => U (c k (t, y))) ∈ (SK k).group)
    (hL : ∀ u : ∀ k, (K k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, u k ∈ (SK k).group) →
      ∃ U ∈ L.symmetries (Sum.rec S noSymmetry) (Sum.rec noSymmetry SK), ∀ k, ∃ q, ∀ t > q,
        (fun y : (K k).Space => U (L.outgoing (.inr k) (t, y))) * (u k)⁻¹ ∈
          (K k).bundle.innerAutomorphisms)
    {r : ι → ℕ} {r' : κ → ℕ} {q : η → ℕ} {n : OrbitEntries S SK} {n' : OrbitEntries SK S'}
    (hn : L.IsOrbitCount (Sum.elim r isEmptyElim) (Sum.elim isEmptyElim q) a₁
      fun s t => n (fun i => s (.inl i)) fun k => t (.inr k))
    (hn' : R.IsOrbitCount (Sum.elim isEmptyElim q) (Sum.elim r' isEmptyElim) a₂
      fun s t => n' (fun k => s (.inr k)) fun k => t (.inl k)) :
    X.IsOrbitCount (Sum.elim r isEmptyElim) (Sum.elim isEmptyElim r') a
      fun s t => ∑ x, n (fun i => s (.inl i)) x * n' x fun k => t (.inr k) := by
  refine (congrArg (X.IsOrbitCount _ _ a) (funext₂ fun s t => Finset.sum_congr rfl
    fun x _ => ?_)).mp (h.isOrbitCount ha₁ ha₂ hX hL hn.1
      ((injective_of_subsingleton _).sumElim (fun i j hij => Sum.inl_injective (hn'.2.1 hij))
        fun k => k.elim) (q := fun a b D => (D + ∑ k, a k) * (D + ∑ k, b k)) (by
      rw [show endSign ι Empty = fun _ => -1 from funext (Sum.rec (fun _ => rfl) fun k => k.elim),
        show endSign Empty κ = fun _ => 1 from funext (Sum.rec (fun k => k.elim) fun _ => rfl)]
      exact LongNeck.isFormDegree_serial (fun _ _ => .rfl) (fun _ _ => .rfl) fun _ _ => .rfl)
    hn hn')
  by_cases h1 : n (fun j => s (.inl j)) x = 0
  · have h2 : n (fun j => s (.inl j)) x * n' x (fun j => t (.inr j)) = 0 := by rw [h1, zero_mul]
    exact (mul_eq_zero_of_right _ h2).trans h2.symm
  · -- the solutions keep the degrees
    have h2 := hn.sum_degree_eq (s := Sum.rec (fun j => s (.inl j)) isEmptyElim)
      (t := Sum.rec isEmptyElim x) (by exact h1)
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add,
      Sum.elim_inl, Sum.elim_inr] at h2 ⊢
    rw [h2, CharTwo.add_self_eq_zero, zero_mul, ZMod.val_zero, pow_zero]
    exact one_mul _

end FurtherProofs.Orbifold.Bordism
