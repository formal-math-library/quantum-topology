/-
Positive maps on tuples of at most two points.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Limit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Irreducible
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry

/-!
# Short positive tuples

A map from an infinite set of points of the circle to flags that takes triples in positive order to
positive triples does the same for pairs and single points, as these extend to triples.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_injective_extension`
* `GarsideBaxter.HigherTeichmuller.isPositiveTuple_of_three_le`
-/

open FockGoncharov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

/-- A tuple of distinct elements of an infinite set extends to every larger length. -/
theorem exists_injective_extension {α : Type*} {E : Set α} (hE : E.Infinite) {n k : ℕ} (h : n ≤ k)
    {x : Fin n → α} (hx : Function.Injective x) (hxE : ∀ i, x i ∈ E) :
    ∃ y : Fin k → α, Function.Injective y ∧ (∀ i, y i ∈ E) ∧ y ∘ Fin.castLE h = x := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨x, hx, hxE, rfl⟩
  | succ k h ih =>
    obtain ⟨y, hy, hyE, rfl⟩ := ih
    obtain ⟨z, hz, hzy⟩ := hE.exists_notMem_finite (Set.finite_range y)
    refine ⟨Fin.snoc y z, Fin.snoc_injective_iff.2 ⟨hy, hzy⟩, fun i => ?_, funext fun i =>
      Fin.snoc_castSucc (α := fun _ => α) z y (Fin.castLE h i)⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hz
    · simpa using hyE i

/-- A map that is positive on all longer tuples in positive order is positive on the short ones. -/
theorem isPositiveTuple_of_three_le {m : ℕ} {E : Set (ℙ ℝ (Fin 2 → ℝ))} (hE : E.Infinite)
    {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n → (∀ i, x i ∈ E) →
      IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x)) {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hxE : ∀ i, x i ∈ E) (hx : IsInPositiveOrder x) : IsPositiveTuple (Ψ ∘ x) := by
  rcases le_total 3 n with h | h
  · exact hpos n x h hxE hx
  have hinj : Function.Injective x := fun i j hij =>
    by_contra fun hne => ne_of_isInPositiveOrder hx hne hij
  obtain ⟨y, hy, hyE, rfl⟩ := exists_injective_extension hE h hinj hxE
  refine IsPositiveTuple.comp_strictMono (F := Ψ ∘ y) ?_ (Fin.strictMono_castLE h)
  have e : y = ![y 0, y 1, y 2] := funext fun i => by fin_cases i <;> rfl
  rcases isInPositiveOrder_three (hy.ne (by decide : (0 : Fin 3) ≠ 1))
    (hy.ne (by decide : (0 : Fin 3) ≠ 2)) (hy.ne (by decide : (1 : Fin 3) ≠ 2)) with h | h
  · exact hpos 3 y le_rfl hyE (by rw [e]; exact h)
  · have hyE' : ∀ i, ![y 1, y 0, y 2] i ∈ E := fun i => by fin_cases i <;> exact hyE _
    convert IsPositiveTuple.rotate (IsPositiveTuple.reverse (hpos 3 _ le_rfl hyE' h)) using 1
    funext i
    fin_cases i <;> rfl

/-- The endpoints of a cocompact group are infinite in number. -/
theorem infinite_geodesicEndpoints {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}
    (h₀ : IsCocompactRep ρ₀) : (geodesicEndpoints ρ₀).Infinite := by
  obtain ⟨C, hC, hcov⟩ := h₀
  choose v hv hmem hv1 hlo using fun n : ℕ => Anosov.exists_endpoint_slope hC hcov 1
    (lo := 2 * (n : ℝ)) (hi := 2 * n + 1) (lt_add_one _)
  refine Set.infinite_of_injective_forall_mem (f := fun n => Projectivization.mk ℝ (v n) (hv n))
    (fun i j hij => ?_) hmem
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hij
  have hslope : v i 0 / v i 1 = v j 0 / v j 1 := by
    have hc0 : c ≠ 0 := fun h => hv i (by rw [← hc, h, zero_smul])
    rw [← congrFun hc 0, ← congrFun hc 1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_div_mul_left _ _ hc0]
  have hi := hlo i
  have hj := hlo j
  simp only [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, hslope,
    Set.mem_Ioo] at hi hj
  have h1 : (i : ℝ) < j + 1 := by linarith
  have h2 : (j : ℝ) < i + 1 := by linarith
  norm_cast at h1 h2
  omega

end GarsideBaxter.HigherTeichmuller
