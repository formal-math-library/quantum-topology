/-
The differential of the complex of two collections of decorated curves squares to zero.
-/
import Canon.Lemmas.FurtherTheory.BorderedFloer.BrokenBigons

/-!
# The differential of intersection Floer homology squares to zero

The bigon matrix of two decorated curves is a finite sum over shifts by whole periods of matrices
of bigons tensor the transports of the local systems.  In its square the coefficient of a transport
counts pairs of consecutive bigons between two crossings, which are even in number when the curves
are pulled tight and cross transversely.

## Main results

* `FurtherTheory.CurveFloer.bigonMatrix_mul_self`: the bigon matrix squares to zero.
* `FurtherTheory.CurveFloer.floerDifferential_comp_self`: so does the differential.
-/

open Set Matrix
open BorderedFloer BorderedFloer.CurveFloer
open scoped Kronecker

noncomputable section

namespace FurtherTheory.CurveFloer

section Pair

variable {c c' : DecoratedCurve}

/-- There is a bigon from the crossing `x` to the crossing `y` moved by `n` periods. -/
def HasBigon (c c' : DecoratedCurve) (x y : ℝ × ℝ) (n : ℤ × ℤ) : Prop :=
  IsBigon c.curve c'.curve x.1 (y.1 + n.1) x.2 (y.2 + n.2)

/-- The shifts by whole periods along which some bigon starts in the first period are finite in
number. -/
theorem finite_hasBigon (hc : c.IsPulledTight) (hc' : c'.IsPulledTight)
    (htr : IsTransverse c.curve c'.curve) :
    {n : ℤ × ℤ | ∃ x y : intersectionParameters c.curve c'.curve, HasBigon c c' x y n}.Finite := by
  have := (finite_intersectionParameters c.isImmersed c'.isImmersed htr).to_subtype
  simp only [Set.ofPred_exists]
  refine Set.finite_iUnion fun x => Set.finite_iUnion fun y => ?_
  refine Set.Finite.preimage (f := fun n : ℤ × ℤ => (y : ℝ × ℝ) + latticePoint n)
    (fun n _ m _ h => ?_) (finite_isBigon hc hc' htr (x : ℝ × ℝ))
  simpa [latticePoint, Prod.ext_iff] using h

/-- Pairs of consecutive bigons from one crossing to a shift of another one, sorted by the crossing
of the first period under the middle corner, are even in number. -/
theorem even_ncard_hasBigon (hc : c.IsPulledTight) (hc' : c'.IsPulledTight)
    (htr : IsTransverse c.curve c'.curve) (x z : ℝ × ℝ) (k : ℤ × ℤ) :
    Even {q : (ℤ × ℤ) × (ℤ × ℤ) × intersectionParameters c.curve c'.curve |
      HasBigon c c' x q.2.2 q.1 ∧ HasBigon c c' q.2.2 z q.2.1 ∧ q.1 + q.2.1 = k}.ncard := by
  have hcl := c.isImmersed.1
  have hcl' := c'.isImmersed.1
  have h := even_ncard_isBigon_isBigon hc hc' htr x (z + latticePoint k)
  have hshift : ∀ (y : ℝ × ℝ) (n m : ℤ × ℤ),
      IsBigon c.curve c'.curve (y + latticePoint n).1 (z + latticePoint (n + m)).1
        (y + latticePoint n).2 (z + latticePoint (n + m)).2 ↔ HasBigon c c' y z m := fun y n m => by
    rw [HasBigon, ← isBigon_add_int_iff hcl hcl' n.1 n.2 (s := y.1)]
    simp only [latticePoint, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [add_comm (n.1 : ℝ), add_comm (n.2 : ℝ), ← add_assoc, ← add_assoc]
  refine (congrArg Even ?_).mpr h
  refine Set.ncard_congr (fun q _ => (q.2.2 : ℝ × ℝ) + latticePoint q.1) ?_ ?_ ?_
  · rintro ⟨n, m, y⟩ ⟨h₁, h₂, rfl⟩
    exact ⟨h₁, (hshift y n m).2 h₂⟩
  · rintro ⟨n, m, y⟩ ⟨n', m', y'⟩ ⟨h₁, -, hk⟩ ⟨h₁', -, hk'⟩ e
    have hY := (mem_crossings_of_isBigon h₁).2
    have hu := (existsUnique_reduce hcl hcl' hY).unique (y₁ := n) (y₂ := n')
    have e₁ : (((y : ℝ × ℝ).1 + n.1, (y : ℝ × ℝ).2 + n.2) : ℝ × ℝ) - latticePoint n = y := by
      simp [latticePoint]
    have e₂ : (((y : ℝ × ℝ).1 + n.1, (y : ℝ × ℝ).2 + n.2) : ℝ × ℝ) - latticePoint n' = y' := by
      rw [sub_eq_iff_eq_add]
      exact e
    obtain rfl : n = n' := hu (by rw [e₁]; exact y.2) (by rw [e₂]; exact y'.2)
    obtain rfl : y = y' := Subtype.ext (e₁.symm.trans e₂)
    obtain rfl : m = m' := add_left_cancel (hk.trans hk'.symm)
    rfl
  · rintro Y ⟨h₁, h₂⟩
    obtain ⟨n, hn, -⟩ := existsUnique_reduce hcl hcl' (mem_crossings_of_isBigon h₁).2
    have hY : Y - latticePoint n + latticePoint n = Y := sub_add_cancel _ _
    refine ⟨(n, k - n, ⟨_, hn⟩), ⟨?_, ?_, add_sub_cancel _ _⟩, hY⟩
    · rw [← hY] at h₁
      exact h₁
    · refine (hshift _ n _).1 ?_
      rw [add_sub_cancel]
      exact hY.symm ▸ h₂

open Classical in
/-- **The bigon matrix of two pulled tight curves squares to zero.** -/
theorem bigonMatrix_mul_self [Fintype (intersectionParameters c.curve c'.curve)]
    (hc : c.IsPulledTight) (hc' : c'.IsPulledTight) (htr : IsTransverse c.curve c'.curve) :
    bigonMatrix c c' * bigonMatrix c c' = 0 := by
  set F := (finite_hasBigon hc hc' htr).toFinset with hF
  have hmem : ∀ {x y : intersectionParameters c.curve c'.curve} {n : ℤ × ℤ},
      HasBigon c c' x y n → n ∈ F := fun {x y n} h => (Set.Finite.mem_toFinset _).2 ⟨x, y, h⟩
  have hB : ∀ x y i j, bigonMatrix c c' (x, i) (y, j) =
      ∑ n ∈ F, if HasBigon c c' x y n then transport c c' n i j else 0 := fun x y i j => by
    rw [bigonMatrix_apply]
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    exact hmem hn.1
  ext ⟨x, i⟩ ⟨z, l⟩
  have key : ∀ y, ∑ j, bigonMatrix c c' (x, i) (y, j) * bigonMatrix c c' (y, j) (z, l) =
      ∑ n ∈ F, ∑ m ∈ F, if HasBigon c c' x y n ∧ HasBigon c c' y z m then
        transport c c' (n + m) i l else 0 := fun y => by
    simp only [hB, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h₁ : HasBigon c c' x y n <;> by_cases h₂ : HasBigon c c' y z m <;>
      simp [h₁, h₂, transport_add, Matrix.mul_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.zero_apply]
  simp only [key]
  set Q := (F ×ˢ F ×ˢ (Finset.univ : Finset (intersectionParameters c.curve c'.curve))).filter
    fun q => HasBigon c c' x q.2.2 q.1 ∧ HasBigon c c' q.2.2 z q.2.1 with hQ
  have hsum : (∑ y : intersectionParameters c.curve c'.curve, ∑ n ∈ F, ∑ m ∈ F,
      if HasBigon c c' x y n ∧ HasBigon c c' y z m then transport c c' (n + m) i l else 0) =
        ∑ q ∈ Q, transport c c' (q.1 + q.2.1) i l := by
    rw [hQ, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_product, Finset.sum_comm]
  refine hsum.trans ((Finset.sum_comp (s := Q) (fun k => transport c c' k i l)
    fun q => q.1 + q.2.1).trans (Finset.sum_eq_zero fun k _ => ?_))
  have heven := even_ncard_hasBigon hc hc' htr (x : ℝ × ℝ) z k
  have hcard : (Q.filter fun q => q.1 + q.2.1 = k).card = {q : (ℤ × ℤ) × (ℤ × ℤ) ×
      intersectionParameters c.curve c'.curve | HasBigon c c' x q.2.2 q.1 ∧
        HasBigon c c' q.2.2 z q.2.1 ∧ q.1 + q.2.1 = k}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext ⟨n, m, y⟩
    simp only [hQ, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨⟨hmem h.1, hmem h.2.1⟩, h.1, h.2.1⟩, h.2.2⟩⟩
  rw [hcard, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 heven, zero_mul]

end Pair

/-- **The differential squares to zero** for pulled tight collections in admissible position. -/
theorem floerDifferential_comp_self {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (hC : ∀ c, (C c).IsPulledTight)
    (hC' : ∀ d, (C' d).IsPulledTight) (h : IsAdmissiblePair C C') :
    floerDifferential C C' h ∘ₗ floerDifferential C C' h = 0 := by
  classical
  let _ : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    fun i => (finite_intersectionParameters (C i.1).isImmersed (C' i.2).isImmersed
      (h i.1 i.2).1).fintype
  have hd : floerDifferential C C' h =
      (Matrix.blockDiagonal' fun i : Fin r × Fin r' =>
        bigonMatrix (C i.1) (C' i.2)).vecMulLinear := by
    unfold floerDifferential
    congr! 1
  rw [hd]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
    Matrix.vecMul_vecMul, ← Matrix.blockDiagonal'_mul]
  simp only [bigonMatrix_mul_self (hC _) (hC' _) (h _ _).1]
  rw [show (fun i : Fin r × Fin r' => (0 : Matrix (intersectionParameters (C i.1).curve
      (C' i.2).curve × (Fin (C' i.2).rank × Fin (C i.1).rank)) _ (ZMod 2))) = 0 from rfl,
    Matrix.blockDiagonal'_zero, Matrix.vecMul_zero]
  rfl

end FurtherTheory.CurveFloer
