import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Torus
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary

/-!
# Cocharacters of `GL₂` at small levels

A cocharacter of the diagonal torus is dominant when its first value is at least the second, and
the standard lattices of its point have level `N` when both values have absolute value at most
`N`. The minuscule `(1, 0)` has no smaller dominant cocharacter, and the points of `(1, 0)` and
`(0, 1)` differ, as all points of different cocharacters do.

## Main results

* `LanglandsSatake.glTwo_isDominant_iff`, `LanglandsSatake.isBounded_glTwo_loopPoint`.
* `LanglandsSatake.eq_fst_of_dominanceLE`, `LanglandsSatake.glTwo_grassmannianPoint_injective`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfPoint WithConv LanglandsStatement
open scoped TensorProduct
open HopfAlgebra.GLTwoBorelTorus

namespace LanglandsSatake

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `t^0` is the unit. -/
theorem glTwo_loopPoint_zero : (glTwo k).loopPoint 0 = 1 :=
  mul_left_cancel (a := (glTwo k).loopPoint 0)
    (by rw [← HopfAlgebra.BorelTorus.loopPoint_add, zero_add, mul_one])

/-- The inverse of `t^l` is `t^(-l)`. -/
theorem glTwo_loopPoint_neg (l : ℤ × ℤ →+ ℤ) :
    ((glTwo k).loopPoint l)⁻¹ = (glTwo k).loopPoint (-l) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← HopfAlgebra.BorelTorus.loopPoint_add, add_neg_cancel, glTwo_loopPoint_zero]

omit [IsAlgClosed k] in
/-- The inverse of a point evaluates the antipodes. -/
theorem point_inv_apply {R : Type} [CommRing R] [Algebra k R] {A : Type} [CommRing A]
    [HopfAlgebra k A] (u : (WithConv (A →ₐ[k] R))ˣ) (a : A) :
    (u⁻¹).val.ofConv a = u.val.ofConv (HopfAlgebra.antipode k a) := by
  conv_lhs => rw [← HopfPoint.ofAlgHom_ofConv u]
  rfl

/-- `t^l` has level `N` on the standard lattices when the values of `l` are at most `N` in
absolute value. -/
theorem isBounded_glTwo_loopPoint (N : ℕ) {l : ℤ × ℤ →+ ℤ}
    (h : ∀ i, |l (e i)| ≤ (N : ℤ)) :
    (GLTwoSchubert.standard k).IsBounded N ((glTwo k).loopPoint l) := by
  have key : ∀ m : ℤ × ℤ →+ ℤ, (∀ i, |m (e i)| ≤ (N : ℤ)) → ∀ (a b : Fin 2) (n : ℤ), n < -N →
      (((glTwo k).loopPoint m).val.ofConv (1 ⊗ₜ GLTwo.x a b)).coeff n = 0 := by
    intro m hm a b n hn
    rw [GLTwoSchubert.loopPoint_matrix]
    have := abs_le.1 (hm a)
    split_ifs
    · exact HahnSeries.coeff_single_of_ne (by omega)
    · rfl
  intro _ a b n hn
  refine ⟨key l h a b n hn, ?_⟩
  rw [← point_inv_apply, glTwo_loopPoint_neg]
  exact key (-l) (fun i => by simpa using h i) a b n hn

variable [CharZero k]

/-- A cocharacter of `GL₂` is dominant when its first value is at least the second. -/
theorem glTwo_isDominant_iff (l : ℤ × ℤ →+ ℤ) :
    (glTwo k).IsDominant l ↔ l (0, 1) ≤ l (1, 0) := by
  have h : l (1, -1) = l (1, 0) - l (0, 1) := by
    rw [← map_sub]; simp
  simp only [HopfAlgebra.BorelTorus.IsDominant, positiveRoots_eq, Set.mem_singleton_iff, forall_eq,
    h, sub_nonneg]

/-- The values of a positive coroot of `GL₂` sum to zero and differ by two. -/
theorem glTwo_positiveCoroot_values {l : ℤ × ℤ →+ ℤ}
    (hl : l ∈ (glTwo k).positiveCoroots) : l (1, 0) = 1 ∧ l (0, 1) = -1 := by
  obtain ⟨α, hα, hαl⟩ := hl
  rw [positiveRoots_eq, Set.mem_singleton_iff] at hα
  subst hα
  have h2 : l (1, 0) - l (0, 1) = 2 := by rw [← map_sub]; simpa using hαl.2.1
  suffices l (1, 0) + l (0, 1) = 0 by omega
  have key : ∀ ξ ∈ Submodule.span k (Set.image2 (fun x y : HopfAlgebra.PointDerivation k (G k) => ⁅x, y⁆)
      ((glTwo k).weightSpace (1, -1)) ((glTwo k).weightSpace (-(1, -1)))),
      entry 0 0 ξ + entry 1 1 ξ = 0 := by
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, -, b, -, rfl⟩ := hx
      simp only [entry_lie, Fin.sum_univ_two]
      ring
    | zero => simp [entry]
    | add x y _ _ hx hy => simp only [entry, map_add, LinearMap.add_apply] at hx hy ⊢; linear_combination hx + hy
    | smul c x _ hx => simp only [entry, map_smul, LinearMap.smul_apply, smul_eq_mul] at hx ⊢; linear_combination c * hx
  have := key _ hαl.2.2
  simp only [entry_cocharacterDerivation, e, reduceIte, one_ne_zero] at this
  exact_mod_cast this

/-- A sum of positive coroots of `GL₂` has values of sum zero, the first of them non-negative. -/
theorem glTwo_sum_positiveCoroots {d : ℤ × ℤ →+ ℤ}
    (hd : d ∈ AddSubmonoid.closure (glTwo k).positiveCoroots) :
    d (1, 0) + d (0, 1) = 0 ∧ 0 ≤ d (1, 0) := by
  induction hd using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨a, b⟩ := glTwo_positiveCoroot_values k hx; omega
  | zero => simp
  | add x y _ _ hx hy => simp only [AddMonoidHom.add_apply]; omega

/-- A cocharacter whose first value exceeds the second by at most one has no smaller dominant
cocharacter. -/
theorem eq_of_dominanceLE_of_le_add_one {l ν : ℤ × ℤ →+ ℤ} (hl : l (1, 0) ≤ l (0, 1) + 1)
    (hν : (glTwo k).IsDominant ν) (hle : (glTwo k).DominanceLE ν l) : ν = l := by
  have h1 := glTwo_sum_positiveCoroots k hle
  have h2 := (glTwo_isDominant_iff k ν).1 hν
  simp only [AddMonoidHom.sub_apply] at h1
  refine AddMonoidHom.ext fun p => ?_
  have hp : p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • (0, 1) := by ext <;> simp
  rw [hp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    show ν (1, 0) = l (1, 0) by omega, show ν (0, 1) = l (0, 1) by omega]

/-- The minuscule `(1, 0)` has no smaller dominant cocharacter. -/
theorem eq_fst_of_dominanceLE {ν : ℤ × ℤ →+ ℤ} (hν : (glTwo k).IsDominant ν)
    (hle : (glTwo k).DominanceLE ν (AddMonoidHom.fst ℤ ℤ)) : ν = AddMonoidHom.fst ℤ ℤ :=
  eq_of_dominanceLE_of_le_add_one k (by simp) hν hle

omit [CharZero k] in
/-- Equal points `t^l` and `t^m` come from equal cocharacters. -/
theorem glTwo_grassmannianPoint_injective {l m : ℤ × ℤ →+ ℤ}
    (h : (glTwo k).grassmannianPoint l = (glTwo k).grassmannianPoint m) : l = m := by
  have key : ∀ {l m : ℤ × ℤ →+ ℤ}, (glTwo k).grassmannianPoint l =
      (glTwo k).grassmannianPoint m → ∀ i, l (e i) ≤ m (e i) := by
    intro l m h i
    by_contra hlt
    obtain ⟨a, ha⟩ := AlgebraicGeometry.loopQuotientPoint_ground_eq_iff.1 h
    have h1 := congrArg (fun g : AlgebraicGeometry.LoopGroup k (G k) k =>
      ((GLTwoSchubert.loopMatrix k k g).val i i).coeff (m (e i) - l (e i))) ha
    rw [glTwo_loopPoint_neg, ← HopfAlgebra.BorelTorus.loopPoint_add] at h1
    simp only [GLTwo.matrixEquiv_apply, GLTwoSchubert.loopPoint_matrix, if_pos] at h1
    rw [show (ArcGroup.toLoopGroup k (G k) k a).val.ofConv (1 ⊗ₜ GLTwo.x i i) =
      HahnSeries.ofPowerSeries ℤ k (a.val.ofConv (1 ⊗ₜ GLTwo.x i i)) from rfl,
      PowerSeries.coeff_coe, if_pos (by omega), AddMonoidHom.add_apply, AddMonoidHom.neg_apply,
      show -l (e i) + m (e i) = m (e i) - l (e i) by ring, HahnSeries.coeff_single_same] at h1
    exact zero_ne_one h1
  have h' := fun i => le_antisymm (key h i) (key h.symm i)
  refine AddMonoidHom.ext fun p => ?_
  have hp : p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • (0, 1) := by ext <;> simp
  rw [hp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    show l (1, 0) = m (1, 0) from h' 0, show l (0, 1) = m (0, 1) from h' 1]

end LanglandsSatake

end
