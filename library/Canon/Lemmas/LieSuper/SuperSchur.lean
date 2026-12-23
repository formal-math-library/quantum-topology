import Canon.Lemmas.LieSuper.StateSum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant tensors with three factors of a simple metrized Lie superalgebra

For a simple Lie superalgebra of finite dimension over an algebraically closed field, metrized by
a form `B`, the tensors with three indices in a homogeneous basis that are even, antisymmetric in
the graded sense and can be moved across the bracket are the multiples of one tensor: such a
tensor is `B(φ [x, y], z)` for an even linear map `φ` that commutes with the brackets, and such a
map is a scalar by Schur's lemma.

## Main definitions

* `LieSuperalgebraB.dualVec`: the vectors dual to a basis on the right with respect to the form.

## Main results

* `LieSuperalgebraB.exists_forall_eq_smul_of_isSimple`: the tensors are the multiples of one
  tensor.
-/

namespace LieSuperalgebraB

open Jacobi.Diagram

section DualVec

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}

/-- The vectors dual to the vectors of a basis `w` on the right with respect to a form `B` whose
matrix in `w` is invertible: `B (w j) (dualVec B w a)` is `1` for `j = a` and `0` otherwise. -/
noncomputable def dualVec (B : LinearMap.BilinForm R L) (w : Module.Basis ι R L) (a : ι) : L :=
  ∑ s, casimirMatrix B w s a • w s

variable {w : Module.Basis ι R L} (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det)

include hG in
/-- The vectors of the basis pair to `1` or `0` with the dual vectors. -/
theorem form_basis_dualVec (j a : ι) : B (w j) (dualVec B w a) = if j = a then 1 else 0 := by
  have h1 := Matrix.mul_nonsing_inv (LinearMap.BilinForm.toMatrix w B) hG
  have h2 := congrFun (congrFun h1 j) a
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  rw [← h2]
  simp only [dualVec, map_sum, map_smul, smul_eq_mul, casimirMatrix,
    LinearMap.BilinForm.toMatrix_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

include hG in
/-- A vector in the coordinates of the basis: the coefficients are its pairings with the dual
vectors. -/
theorem sum_form_dualVec_smul (X : L) : ∑ s, B X (dualVec B w s) • w s = X := by
  have h1 : ∀ s, B X (dualVec B w s) = w.repr X s := by
    intro s
    conv_lhs => rw [← w.sum_repr X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      form_basis_dualVec hG, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  simp only [h1]
  exact w.sum_repr X

include hG in
/-- A vector as a combination of the dual vectors: the coefficients are the pairings of the
vectors of the basis with it. -/
theorem sum_form_smul_dualVec (X : L) : ∑ a, B (w a) X • dualVec B w a = X := by
  simp only [dualVec, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [← w.sum_repr X]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [← sum_casimirMatrix_mul_form hG X s]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The dual vectors of a homogeneous basis are homogeneous, of the same degrees. -/
theorem dualVec_mem_part (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) (a : ι) :
    dualVec B b.basis a ∈ g.part (b.degree a) := by
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : b.degree s = b.degree a
  · exact Submodule.smul_mem _ _ (hs ▸ b.mem_part s)
  · rw [casimirMatrix_eq_zero h b.mem_part hG hs, zero_smul]
    exact Submodule.zero_mem _

/-- The pairing of a bracket with two dual vectors in its last two places, in the Casimir
coefficients. -/
theorem form_bracket_dualVec_right (x : L) (a a' : ι) :
    B (g.bracket x (dualVec B w a)) (dualVec B w a') =
      ∑ j, ∑ k, casimirMatrix B w j a * casimirMatrix B w k a' * B (g.bracket x (w j)) (w k) := by
  simp only [dualVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The pairing of a bracket with two dual vectors in its first two places, in the Casimir
coefficients. -/
theorem form_bracket_dualVec_left (a a' : ι) (y : L) :
    B (g.bracket (dualVec B w a) (dualVec B w a')) y =
      ∑ i, ∑ j, casimirMatrix B w i a * casimirMatrix B w j a' * B (g.bracket (w i) (w j)) y := by
  simp only [dualVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq ι] in
/-- A bilinear map on two combinations of vectors. -/
theorem bilin_sum_smul {M : Type*} [AddCommGroup M] [Module R M] (f : L →ₗ[R] L →ₗ[R] M)
    (c c' : ι → R) (v v' : ι → L) :
    f (∑ a, c a • v a) (∑ a, c' a • v' a) = ∑ a, ∑ a', (c a * c' a') • f (v a) (v' a') := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [mul_comm]

end DualVec

section Schur

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- A sign identity for the cyclic permutation of three indices whose degrees add up to zero. -/
theorem ksgn_cyclic (x y : ZMod 2) :
    ksgn K x (x + y) * ksgn K y (x + y) = -ksgn K (x + 1) (y + 1) * ksgn K x y := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [ksgn, h11]

/-- A sign identity for an index whose degree is the sum of two degrees. -/
theorem ksgn_succ_add (x y : ZMod 2) : ksgn K (x + 1) (x + y + 1) = ksgn K (x + 1) (y + 1) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [ksgn, h11]

omit [DecidableEq ι] in
/-- A simple Lie superalgebra is spanned by the brackets of the vectors of a family of
homogeneous vectors that spans it. -/
theorem span_bracket_eq_top_of_isSimple (hs : g.IsSimple) (v : ι → L) (q : ι → ZMod 2)
    (hv : ∀ a, v a ∈ g.part (q a)) (c : L → ι → K) (hc : ∀ X, ∑ a, c X a • v a = X) :
    Submodule.span K (Set.range fun z : ι × ι => g.bracket (v z.1) (v z.2)) = ⊤ := by
  set I := Submodule.span K (Set.range fun z : ι × ι => g.bracket (v z.1) (v z.2)) with hI
  have hmem : ∀ x y : L, g.bracket x y ∈ I := by
    intro x y
    rw [← hc x, ← hc y, bilin_sum_smul]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun a' _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, a'), rfl⟩)
  have hideal : g.IsIdeal I := by
    refine ⟨Submodule.span_le.mpr ?_, fun x y _ => hmem x y⟩
    rintro _ ⟨z, rfl⟩
    have h1 : g.bracket (v z.1) (v z.2) ∈ I := Submodule.subset_span ⟨z, rfl⟩
    have h2 := g.bracket_mem _ _ _ _ (hv z.1) (hv z.2)
    have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases h01 (q z.1 + q z.2) with h3 | h3
    · rw [h3] at h2
      exact Submodule.mem_sup_left ⟨h1, h2⟩
    · rw [h3] at h2
      exact Submodule.mem_sup_right ⟨h1, h2⟩
  rcases hs.2 I hideal with h | h
  · obtain ⟨x, y, hxy⟩ := hs.1
    have := hmem x y
    rw [h, Submodule.mem_bot] at this
    exact absurd this hxy
  · exact h

/-- **Schur's lemma for tensors with three factors of a simple metrized Lie superalgebra.** Let
`g` be a simple Lie superalgebra of finite dimension over an algebraically closed field, metrized
by `B`, with a homogeneous basis. The tensors with three indices that are even, change sign in
the graded sense when two neighbouring indices are exchanged, and can be moved across the
bracket, form a space of dimension at most one: they are the multiples of one tensor. Such a
tensor is `B(φ [x, y], z)` for an even linear map `φ` that commutes with the brackets, and such a
map is a scalar. -/
theorem exists_forall_eq_smul_of_isSimple [IsAlgClosed K] (h : g.IsMetrized B) (hs : g.IsSimple)
    (b : g.HomogeneousBasis ι) :
    ∃ S₀ : (Fin 3 → ι) → K, ∀ U : (Fin 3 → ι) → K,
      (∀ a, ∑ l, b.degree (a l) ≠ 0 → U a = 0) →
      (∀ a, U (a ∘ Equiv.swap 0 1) = -(ksgn K (b.degree (a 0)) (b.degree (a 1)) * U a)) →
      (∀ a, U (a ∘ Equiv.swap 1 2) = -(ksgn K (b.degree (a 1)) (b.degree (a 2)) * U a)) →
      (∀ a : Fin 4 → ι,
        ksgn K (b.degree (a 2)) (b.degree (a 3)) * ∑ e, U ![a 0, a 1, e] *
            -B (g.bracket (b.basis e) (dualVec B b.basis (a 2))) (dualVec B b.basis (a 3)) =
          -ksgn K (b.degree (a 0) + 1) (b.degree (a 1) + 1) * ∑ e, U ![e, a 2, a 3] *
            -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1))) (b.basis e)) →
      ∃ c : K, U = c • S₀ := by
  classical
  have hG := h.isUnit_det_toMatrix b.basis
  have hfin : FiniteDimensional K L := Module.Finite.of_basis b.basis
  set w := b.basis with hw
  set p := b.degree with hp
  set β : ι → L := dualVec B w with hβ
  have hβ1 : ∀ j a, B (w j) (β a) = if j = a then 1 else 0 := form_basis_dualVec hG
  have hβ2 : ∀ X : L, ∑ s, B X (β s) • w s = X := sum_form_dualVec_smul hG
  have hβ3 : ∀ X : L, ∑ a, B (w a) X • β a = X := sum_form_smul_dualVec hG
  have hβ4 : ∀ a, β a ∈ g.part (p a) := dualVec_mem_part h b hG
  set ν : ι → ι → K := fun i j => -ksgn K (p i + 1) (p j + 1) with hν
  have hνν : ∀ i j, ν i j * ν i j = 1 := by
    intro i j
    simp only [hν]
    have := ksgn_mul_self (R := K) (p i + 1) (p j + 1)
    linear_combination this
  refine ⟨fun a => ν (a 0) (a 1) * B (g.bracket (β (a 0)) (β (a 1))) (β (a 2)),
    fun U hev h01 h12 htree => ?_⟩
  have h5 : ∀ x y z : ZMod 2, x + y + z = 0 → z = x + y := by decide
  have hev3 : ∀ i j k, p i + p j + p k ≠ 0 → U ![i, j, k] = 0 := by
    intro i j k hijk
    refine hev _ ?_
    rw [Fin.sum_univ_three]
    exact hijk
  have h12' : ∀ i j k, U ![i, k, j] = -(ksgn K (p j) (p k) * U ![i, j, k]) := by
    intro i j k
    have e : ![i, j, k] ∘ Equiv.swap (1 : Fin 3) 2 = ![i, k, j] := by
      funext t
      fin_cases t <;> rfl
    have h1 := h12 ![i, j, k]
    rw [e] at h1
    exact h1
  have h01' : ∀ i j k, U ![j, i, k] = -(ksgn K (p i) (p j) * U ![i, j, k]) := by
    intro i j k
    have e : ![i, j, k] ∘ Equiv.swap (0 : Fin 3) 1 = ![j, i, k] := by
      funext t
      fin_cases t <;> rfl
    have h1 := h01 ![i, j, k]
    rw [e] at h1
    exact h1
  have hcyc : ∀ e c d, U ![e, c, d] = ν c d * ksgn K (p c) (p d) * U ![c, d, e] := by
    intro e c d
    rw [h01' c e d, h12' c d e]
    by_cases hp0 : p c + p d + p e = 0
    · have h6 := ksgn_cyclic (K := K) (p c) (p d)
      rw [← h5 _ _ _ hp0] at h6
      simp only [hν]
      linear_combination (U ![c, d, e]) * h6
    · rw [hev3 c d e hp0]
      ring
  set brv : ι × ι → L := fun z => g.bracket (β z.1) (β z.2) with hbrv
  set psv : ι × ι → L := fun z => ν z.1 z.2 • ∑ k, U ![z.1, z.2, k] • w k with hpsv
  set br : (ι × ι → K) →ₗ[K] L := Fintype.linearCombination K brv with hbr
  set ps : (ι × ι → K) →ₗ[K] L := Fintype.linearCombination K psv with hps
  have hcore : ∀ z z', B (psv z) (brv z') = B (brv z) (psv z') := by
    rintro ⟨a, a'⟩ ⟨c, d⟩
    simp only [hbrv, hpsv, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    have e1 : ∀ k, B (w k) (g.bracket (β c) (β d)) = B (g.bracket (w k) (β c)) (β d) :=
      fun k => (h.invariant _ _ _).symm
    simp only [e1]
    have ht := htree ![a, a', c, d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at ht
    have e2 : ∀ e, U ![e, c, d] * -B (g.bracket (β a) (β a')) (w e) =
        -(ν c d * ksgn K (p c) (p d)) * (U ![c, d, e] * B (g.bracket (β a) (β a')) (w e)) := by
      intro e
      rw [hcyc]
      ring
    have e3 : ∀ e, U ![a, a', e] * -B (g.bracket (w e) (β c)) (β d) =
        -1 * (U ![a, a', e] * B (g.bracket (w e) (β c)) (β d)) := by
      intro e
      ring
    simp only [e2, e3, ← Finset.mul_sum] at ht
    have hk := ksgn_mul_self (R := K) (p c) (p d)
    have hn := hνν a a'
    simp only [hν] at ht hn ⊢
    linear_combination (ksgn K (p a + 1) (p a' + 1) * ksgn K (p c) (p d)) * ht +
      (ksgn K (p a + 1) (p a' + 1) *
          (∑ e, U ![a, a', e] * B (g.bracket (w e) (β c)) (β d)) -
        ksgn K (p c + 1) (p d + 1) *
          (∑ e, U ![c, d, e] * B (g.bracket (β a) (β a')) (w e)) *
          (ksgn K (p a + 1) (p a' + 1) * ksgn K (p a + 1) (p a' + 1))) * hk -
      ksgn K (p c + 1) (p d + 1) *
        (∑ e, U ![c, d, e] * B (g.bracket (β a) (β a')) (w e)) * hn
  have h1 : ∀ t s, B (ps t) (br s) = B (br t) (ps s) := by
    intro t s
    simp only [hbr, hps, Fintype.linearCombination_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hcore]
  have hsurj : LinearMap.range br = ⊤ := by
    rw [hbr, Fintype.range_linearCombination]
    exact span_bracket_eq_top_of_isSimple hs β p hβ4 (fun X a => B (w a) X) hβ3
  have hker : ∀ t, br t = 0 → ps t = 0 := by
    intro t ht
    refine h.nondegenerate.1 _ fun y => ?_
    obtain ⟨s, rfl⟩ := LinearMap.range_eq_top.mp hsurj y
    rw [h1, ht, map_zero, LinearMap.zero_apply]
  obtain ⟨sec, hsec⟩ := br.exists_rightInverse_of_surjective hsurj
  set φ : L →ₗ[K] L := ps ∘ₗ sec with hφdef
  have hφ : ∀ t, φ (br t) = ps t := by
    intro t
    have e1 : br (sec (br t) - t) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hsec, LinearMap.id_apply, sub_self]
    have e2 := hker _ e1
    rw [map_sub, sub_eq_zero] at e2
    exact e2
  have hself : ∀ x y, B (φ x) y = B x (φ y) := by
    intro x y
    obtain ⟨t, rfl⟩ := LinearMap.range_eq_top.mp hsurj x
    obtain ⟨s, rfl⟩ := LinearMap.range_eq_top.mp hsurj y
    rw [hφ, hφ, h1]
  have hφβ : ∀ a a', φ (g.bracket (β a) (β a')) = ν a a' • ∑ k, U ![a, a', k] • w k := by
    intro a a'
    have e1 : br (Pi.single (a, a') 1) = g.bracket (β a) (β a') := by
      rw [hbr, Fintype.linearCombination_apply_single, one_smul]
    have e2 : ps (Pi.single (a, a') 1) = ν a a' • ∑ k, U ![a, a', k] • w k := by
      rw [hps, Fintype.linearCombination_apply_single, one_smul]
    rw [← e1, hφ, e2]
  have hBφ : ∀ a a' k, B (φ (g.bracket (β a) (β a'))) (β k) = ν a a' * U ![a, a', k] := by
    intro a a' k
    rw [hφβ]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, hβ1,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hpsv_mem : ∀ z : ι × ι, psv z ∈ g.part (p z.1 + p z.2) := by
    intro z
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
    by_cases hk : p z.1 + p z.2 + p k = 0
    · rw [← h5 _ _ _ hk]
      exact Submodule.smul_mem _ _ (b.mem_part k)
    · rw [hev3 _ _ _ hk, zero_smul]
      exact Submodule.zero_mem _
  have hbrv_mem : ∀ z : ι × ι, brv z ∈ g.part (p z.1 + p z.2) :=
    fun z => g.bracket_mem _ _ _ _ (hβ4 z.1) (hβ4 z.2)
  have h01c : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hdisj : ∀ i j : ZMod 2, i ≠ j → ∀ x, x ∈ g.part i → x ∈ g.part j → x = 0 := by
    intro i j hij x hxi hxj
    rcases h01c i with rfl | rfl <;> rcases h01c j with rfl | rfl
    · exact absurd rfl hij
    · exact Submodule.disjoint_def.mp g.isCompl.disjoint x hxi hxj
    · exact Submodule.disjoint_def.mp g.isCompl.disjoint x hxj hxi
    · exact absurd rfl hij
  have heven : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g.part i := by
    intro i x hx
    obtain ⟨t, rfl⟩ := LinearMap.range_eq_top.mp hsurj x
    set t₁ : ι × ι → K := fun z => if p z.1 + p z.2 = i then t z else 0 with ht₁
    set t₂ : ι × ι → K := fun z => if p z.1 + p z.2 = i then 0 else t z with ht₂
    have hsum : t = t₁ + t₂ := by
      funext z
      simp only [ht₁, ht₂, Pi.add_apply]
      split_ifs <;> simp
    have hbr1 : br t₁ ∈ g.part i := by
      rw [hbr, Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun z _ => ?_
      by_cases hz : p z.1 + p z.2 = i
      · exact Submodule.smul_mem _ _ (hz ▸ hbrv_mem z)
      · simp only [ht₁, if_neg hz, zero_smul]
        exact Submodule.zero_mem _
    have hps1 : ps t₁ ∈ g.part i := by
      rw [hps, Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun z _ => ?_
      by_cases hz : p z.1 + p z.2 = i
      · exact Submodule.smul_mem _ _ (hz ▸ hpsv_mem z)
      · simp only [ht₁, if_neg hz, zero_smul]
        exact Submodule.zero_mem _
    have hbr2 : br t₂ ∈ g.part (i + 1) := by
      rw [hbr, Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun z _ => ?_
      by_cases hz : p z.1 + p z.2 = i
      · simp only [ht₂, if_pos hz, zero_smul]
        exact Submodule.zero_mem _
      · have h6 : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
        have h7 := hbrv_mem z
        rw [h6 _ _ hz] at h7
        exact Submodule.smul_mem _ _ h7
    have hbr2' : br t₂ ∈ g.part i := by
      have e : br t₂ = br t - br t₁ := by
        rw [hsum, map_add]
        abel
      rw [e]
      exact Submodule.sub_mem _ hx hbr1
    have hne : ∀ i : ZMod 2, i ≠ i + 1 := by decide
    have h0 : br t₂ = 0 := hdisj i (i + 1) (hne i) _ hbr2' hbr2
    have e : φ (br t) = ps t₁ := by
      rw [hφ, hsum, map_add, hker t₂ h0, add_zero]
    rw [e]
    exact hps1
  have hext : ∀ X Y : L, (∀ k, B X (β k) = B Y (β k)) → X = Y := by
    intro X Y hXY
    rw [← hβ2 X, ← hβ2 Y]
    simp only [hXY]
  have hR : ∀ a a' k, B (φ (g.bracket (β a) (β k))) (β a') =
      -(ksgn K (p a') (p k) * B (φ (g.bracket (β a) (β a'))) (β k)) := by
    intro a a' k
    rw [hBφ, hBφ, h12' a a' k]
    by_cases hp0 : p a + p a' + p k = 0
    · have h6 := ksgn_succ_add (K := K) (p a) (p a')
      rw [← h5 _ _ _ hp0] at h6
      simp only [hν]
      rw [h6]
      ring
    · rw [hev3 _ _ _ hp0]
      ring
  have hcomm_basis : ∀ a a', φ (g.bracket (β a) (β a')) = g.bracket (β a) (φ (β a')) := by
    intro a a'
    refine hext _ _ fun k => ?_
    have hs1 := g.bracket_skew _ _ _ _ (heven _ _ (hβ4 a')) (hβ4 k)
    rw [h.invariant (β a) (φ (β a')) (β k), hs1, neg_one_pow_val_mul, map_neg, map_smul,
      smul_eq_mul, ← h.invariant, ← hself, hR a a' k]
    have hk := ksgn_mul_self (R := K) (p a') (p k)
    linear_combination (-B (φ (g.bracket (β a) (β a'))) (β k)) * hk
  have hcomm : ∀ x y, φ (g.bracket x y) = g.bracket x (φ y) := by
    intro x y
    have e := bilin_sum_smul (g.bracket.compr₂ φ) (fun a => B (w a) x) (fun a => B (w a) y) β β
    have e' := bilin_sum_smul (g.bracket.compl₂ φ) (fun a => B (w a) x) (fun a => B (w a) y) β β
    rw [hβ3 x, hβ3 y] at e e'
    rw [LinearMap.compr₂_apply] at e
    rw [LinearMap.compl₂_apply] at e'
    rw [e, e']
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply, hcomm_basis]
  have hnt : Nontrivial L := by
    obtain ⟨x, y, hxy⟩ := hs.1
    exact ⟨⟨g.bracket x y, 0, hxy⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue φ
  have hE : g.IsIdeal (Module.End.eigenspace φ c) := by
    refine ⟨fun x hx => ?_, fun x y hy => ?_⟩
    · have hxtop : x ∈ g.part 0 ⊔ g.part 1 := by
        rw [g.isCompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨x0, hx0, x1, hx1, rfl⟩ := Submodule.mem_sup.mp hxtop
      rw [Module.End.mem_eigenspace_iff, map_add, smul_add] at hx
      have h2 : φ x0 - c • x0 = -(φ x1 - c • x1) := by
        have h3 := sub_eq_zero.mpr hx
        rw [eq_neg_iff_add_eq_zero, ← h3]
        abel
      have h3 : φ x0 - c • x0 ∈ g.part 0 :=
        Submodule.sub_mem _ (heven 0 _ hx0) (Submodule.smul_mem _ _ hx0)
      have h4 : φ x0 - c • x0 ∈ g.part 1 := by
        rw [h2]
        exact Submodule.neg_mem _
          (Submodule.sub_mem _ (heven 1 _ hx1) (Submodule.smul_mem _ _ hx1))
      have h6 := hdisj 0 1 (by decide) _ h3 h4
      have h7 : φ x1 - c • x1 = 0 := by
        rw [h6] at h2
        exact neg_eq_zero.mp h2.symm
      exact Submodule.add_mem_sup ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h6), hx0⟩
        ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h7), hx1⟩
    · rw [Module.End.mem_eigenspace_iff] at hy ⊢
      rw [hcomm, hy, map_smul]
  have hEtop : Module.End.eigenspace φ c = ⊤ := (hs.2 _ hE).resolve_left hc
  have hφc : ∀ x, φ x = c • x := fun x =>
    Module.End.mem_eigenspace_iff.mp (hEtop ▸ Submodule.mem_top)
  refine ⟨c, funext fun a => ?_⟩
  have ha : U a = U ![a 0, a 1, a 2] := by
    congr 1
    funext t
    fin_cases t <;> rfl
  have h7 := hBφ (a 0) (a 1) (a 2)
  rw [hφc, map_smul, LinearMap.smul_apply, smul_eq_mul] at h7
  have hn := hνν (a 0) (a 1)
  show U a = c * (ν (a 0) (a 1) * B (g.bracket (β (a 0)) (β (a 1))) (β (a 2)))
  rw [ha]
  linear_combination (-ν (a 0) (a 1)) * h7 - U ![a 0, a 1, a 2] * hn

end Schur

end LieSuperalgebraB
