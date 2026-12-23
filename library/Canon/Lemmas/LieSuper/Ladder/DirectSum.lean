import Canon.LieSuper.DirectSum
import Canon.LieSuper.DiagramTensor
import Canon.LieSuper.ClosedWeightSystem
import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.LieSuper.Ladder.Equiv
import Canon.Lemmas.LieSuper.Ladder.DirectSumStateSum
import Canon.Lemmas.LieSuper.Ladder.MercedesCasimir

/-!
# The weight systems of a direct sum of simple Lie superalgebras on the Mercedes-Benz diagram

Let `g` be a Lie superalgebra isomorphic to the direct sum of simple Lie superalgebras `s k`,
metrized by a form `B`. A simple Lie superalgebra is spanned by its brackets and the summands
bracket to zero with each other, so the summands are orthogonal for the invariant form `B`, and
`B` restricts to a form that metrizes each summand. In a basis made of homogeneous bases of the
summands the matrix of `B`, the Casimir coefficients and the structure constants are made of
blocks, so the tensor of a connected diagram has no coefficient at basis vectors of two summands,
and at basis vectors of one summand it is the tensor of the diagram for that summand. Hence on a
connected graph put on the Wilson loop the weight system of a representation of `g` is the sum
of the weight systems of the restrictions to the summands, and on `u · t₁`, the vertex action of
an element `u` of `Λ` on the Mercedes-Benz diagram, each summand contributes the value of its
character at `u` times its weight system on `t₁`.

## Main definitions

* `LieSuperalgebraB.HomogeneousBasis.pi`: the homogeneous basis of a direct sum made of
  homogeneous bases of the summands.

## Main results

* `LieSuperalgebraB.IsSimple.span_range_bracket_eq_top`: a simple Lie superalgebra is spanned by
  its brackets.
* `LieSuperalgebraB.form_single_single_of_ne`: the summands of a direct sum of simple Lie
  superalgebras are orthogonal for every invariant form.
* `LieSuperalgebraB.IsMetrized.comp_symm_single`: the restrictions of a metrizing form to the
  summands metrize them.
* `LieSuperalgebraB.tensorCoeff_pi_comp`, `LieSuperalgebraB.tensorCoeff_pi_eq_zero`: the tensor
  of a connected diagram for a direct sum.
* `LieSuperalgebraB.weightSystem_attachLoop_eq_sum`: the weight system of a direct sum on a
  connected graph put on the Wilson loop.
* `LieSuperalgebraB.weightSystem_mercedesAct_eq_sum`: the weight system of a direct sum on
  `u · t₁`.
* `LieSuperalgebraB.weightSystem_mercedesAct_eq_zero_of_forall`: it vanishes if, for every
  summand, the character vanishes at `u` or the Killing form is zero.
* `LieSuperalgebraB.weightSystem_mercedesAct_of_subsingleton`: the weight systems of the zero
  Lie superalgebra vanish on `u · t₁`.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section Perfect

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- A simple Lie superalgebra is spanned by its brackets. -/
theorem IsSimple.span_range_bracket_eq_top (hs : g.IsSimple) :
    Submodule.span R (Set.range fun z : L × L => g.bracket z.1 z.2) = ⊤ := by
  set I := Submodule.span R (Set.range fun z : L × L => g.bracket z.1 z.2) with hI
  have hmem : ∀ x y : L, g.bracket x y ∈ I := fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  have hsplit : ∀ x : L, ∃ a ∈ g.part 0, ∃ c ∈ g.part 1, a + c = x := fun x =>
    Submodule.mem_sup.mp (by rw [g.isCompl.sup_eq_top]; exact Submodule.mem_top)
  have hideal : g.IsIdeal I := by
    refine ⟨Submodule.span_le.mpr ?_, fun x y _ => hmem x y⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hsplit x
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hsplit y
    have e : g.bracket (x₀ + x₁) (y₀ + y₁) =
        (g.bracket x₀ y₀ + g.bracket x₁ y₁) + (g.bracket x₀ y₁ + g.bracket x₁ y₀) := by
      simp only [map_add, LinearMap.add_apply]
      abel
    show g.bracket (x₀ + x₁) (y₀ + y₁) ∈ _
    rw [e]
    refine Submodule.add_mem_sup (Submodule.add_mem _ ⟨hmem _ _, ?_⟩ ⟨hmem _ _, ?_⟩)
      (Submodule.add_mem _ ⟨hmem _ _, ?_⟩ ⟨hmem _ _, ?_⟩)
    · exact g.bracket_mem 0 0 _ _ hx₀ hy₀
    · exact g.bracket_mem 1 1 _ _ hx₁ hy₁
    · exact g.bracket_mem 0 1 _ _ hx₀ hy₁
    · exact g.bracket_mem 1 0 _ _ hx₁ hy₀
  rcases hs.2 I hideal with h | h
  · obtain ⟨x, y, hxy⟩ := hs.1
    have := hmem x y
    rw [h, Submodule.mem_bot] at this
    exact absurd this hxy
  · exact h

end Perfect

section Pi

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] {V : σ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)] (s : ∀ k, LieSuperalgebraB R (V k))

/-- A homogeneous element of a summand is homogeneous, of the same degree, in the direct
sum. -/
theorem single_mem_part_pi (k : σ) {i : ZMod 2} {x : V k} (hx : x ∈ (s k).part i) :
    Pi.single k x ∈ (pi s).part i := by
  intro l _
  by_cases hl : l = k
  · subst hl
    rw [Pi.single_eq_same]
    exact hx
  · rw [Pi.single_eq_of_ne hl]
    exact Submodule.zero_mem _

/-- The bracket of two elements of one summand of a direct sum is their bracket in the
summand. -/
theorem pi_bracket_single_single (k : σ) (x y : V k) :
    (pi s).bracket (Pi.single k x) (Pi.single k y) = Pi.single k ((s k).bracket x y) := by
  funext l
  show (s l).bracket (Pi.single k x l) (Pi.single k y l) = _
  by_cases hl : l = k
  · subst hl
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hl x, Pi.single_eq_of_ne hl y, Pi.single_eq_of_ne hl, map_zero]

/-- The bracket of elements of two different summands of a direct sum is zero. -/
theorem pi_bracket_single_single_of_ne {k l : σ} (hkl : k ≠ l) (x : V k) (y : V l) :
    (pi s).bracket (Pi.single k x) (Pi.single l y) = 0 := by
  funext r
  show (s r).bracket (Pi.single k x r) (Pi.single l y r) = 0
  by_cases hr : r = k
  · subst hr
    rw [Pi.single_eq_of_ne hkl, map_zero]
  · rw [Pi.single_eq_of_ne hr, map_zero, LinearMap.zero_apply]

/-- The summands of a direct sum of simple Lie superalgebras are orthogonal to each other for
every invariant form: a simple Lie superalgebra is spanned by its brackets, and the bracket of
elements of two different summands is zero. -/
theorem form_single_single_of_ne (hs : ∀ k, (s k).IsSimple)
    {B : LinearMap.BilinForm R (∀ k, V k)} (hinv : (pi s).IsInvariantForm B) {k l : σ}
    (hkl : k ≠ l) (x : V k) (y : V l) : B (Pi.single k x) (Pi.single l y) = 0 := by
  have hle : Submodule.span R (Set.range fun z : V k × V k => (s k).bracket z.1 z.2) ≤
      LinearMap.ker ((B.flip (Pi.single l y)).comp (LinearMap.single R V k)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x', x''⟩, rfl⟩
    show B (Pi.single k ((s k).bracket x' x'')) (Pi.single l y) = 0
    rw [← pi_bracket_single_single, hinv, pi_bracket_single_single_of_ne s hkl, map_zero]
  have hx : x ∈ Submodule.span R (Set.range fun z : V k × V k => (s k).bracket z.1 z.2) := by
    rw [(hs k).span_range_bracket_eq_top]
    exact Submodule.mem_top
  exact hle hx

variable {s}

/-- A form that metrizes a direct sum of Lie superalgebras and for which the summands are
orthogonal to each other restricts to a form that metrizes each summand. -/
theorem IsMetrized.comp_single [Fintype σ] {B : LinearMap.BilinForm R (∀ k, V k)}
    (h : (pi s).IsMetrized B)
    (horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l), B (Pi.single k x) (Pi.single l y) = 0)
    (k : σ) : (s k).IsMetrized (B.comp (LinearMap.single R V k) (LinearMap.single R V k)) := by
  have hsum : ∀ z : ∀ l, V l, ∑ l, Pi.single l (z l) = z := fun z => Finset.univ_sum_single z
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun x hx y hy => ?_, fun i j x y hx hy => ?_,
    fun x y z => ?_⟩
  · have h0 : Pi.single k x = 0 := by
      refine h.nondegenerate.1 _ fun z => ?_
      rw [← hsum z, map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : k = l
      · subst hl
        exact hx (z k)
      · exact horth k l hl x (z l)
    have h1 := congrFun h0 k
    rwa [Pi.single_eq_same] at h1
  · have h0 : Pi.single k y = 0 := by
      refine h.nondegenerate.2 _ fun z => ?_
      rw [← hsum z, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = k
      · subst hl
        exact hy (z l)
      · exact horth l k hl (z l) y
    have h1 := congrFun h0 k
    rwa [Pi.single_eq_same] at h1
  · exact h.even _ (single_mem_part_pi s k hx) _ (single_mem_part_pi s k hy)
  · exact h.supersymmetric i j _ _ (single_mem_part_pi s k hx) (single_mem_part_pi s k hy)
  · show B (Pi.single k ((s k).bracket x y)) (Pi.single k z) =
      B (Pi.single k x) (Pi.single k ((s k).bracket y z))
    rw [← pi_bracket_single_single, ← pi_bracket_single_single, h.invariant]

/-- A representation of a direct sum of Lie superalgebras restricts to a representation of each
summand. -/
theorem IsRepresentation.comp_single {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ZMod 2}
    {ρ : (∀ k, V k) →ₗ[R] Matrix κ κ R} (hρ : (pi s).IsRepresentation ε ρ) (k : σ) :
    (s k).IsRepresentation ε (ρ ∘ₗ LinearMap.single R V k) := by
  refine ⟨fun i x hx => hρ.1 i _ (single_mem_part_pi s k hx), fun i j x y hx hy => ?_⟩
  show ρ (Pi.single k ((s k).bracket x y)) = _
  rw [← pi_bracket_single_single,
    hρ.2 i j _ _ (single_mem_part_pi s k hx) (single_mem_part_pi s k hy)]
  rfl

/-- The homogeneous basis of a direct sum of Lie superalgebras made of homogeneous bases of the
summands. -/
noncomputable def HomogeneousBasis.pi [Fintype σ] {J : σ → Type*}
    (b : ∀ k, (s k).HomogeneousBasis (J k)) : (pi s).HomogeneousBasis (Σ k, J k) where
  basis := Pi.basis fun k => (b k).basis
  degree ki := (b ki.1).degree ki.2
  mem_part ki := by
    rw [Pi.basis_apply]
    exact single_mem_part_pi s ki.1 ((b ki.1).mem_part ki.2)

end Pi

section Tensor

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ] {V : σ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] {s : ∀ k, LieSuperalgebraB K (V k)}
  {J : σ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {B : LinearMap.BilinForm K (∀ k, V k)}

/-- The matrix of a form on a direct sum for which the summands are orthogonal to each other, in
a basis made of bases of the summands, is made of the blocks of the restrictions. -/
theorem toMatrix_pi_basis (b : ∀ k, Module.Basis (J k) K (V k))
    (horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l), B (Pi.single k x) (Pi.single l y) = 0) :
    LinearMap.BilinForm.toMatrix (Pi.basis b) B = Matrix.blockDiagonal' fun k =>
      LinearMap.BilinForm.toMatrix (b k)
        (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [LinearMap.BilinForm.toMatrix_apply, Pi.basis_apply, Pi.basis_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [Matrix.blockDiagonal'_apply_eq, LinearMap.BilinForm.toMatrix_apply]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkl]
    exact horth k l hkl _ _

/-- The Casimir coefficients of a form on a direct sum for which the summands are orthogonal to
each other, in a basis made of bases of the summands, are made of the blocks of the Casimir
coefficients of the restrictions, when the matrices of the restrictions are invertible. -/
theorem casimirMatrix_pi_basis (b : ∀ k, Module.Basis (J k) K (V k))
    (horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l), B (Pi.single k x) (Pi.single l y) = 0)
    (hG : ∀ k, IsUnit (LinearMap.BilinForm.toMatrix (b k)
      (B.comp (LinearMap.single K V k) (LinearMap.single K V k))).det) :
    casimirMatrix B (Pi.basis b) = Matrix.blockDiagonal' fun k =>
      casimirMatrix (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) (b k) := by
  unfold casimirMatrix
  rw [toMatrix_pi_basis b horth]
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun k => (LinearMap.BilinForm.toMatrix (b k)
      (B.comp (LinearMap.single K V k) (LinearMap.single K V k)))⁻¹ *
      LinearMap.BilinForm.toMatrix (b k)
        (B.comp (LinearMap.single K V k) (LinearMap.single K V k))) = fun _ => 1 :=
    funext fun k => Matrix.nonsing_inv_mul _ (hG k)
  rw [h1]
  exact Matrix.blockDiagonal'_one

variable (h : (pi s).IsMetrized B)
  (horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l), B (Pi.single k x) (Pi.single l y) = 0)
  (b : ∀ k, (s k).HomogeneousBasis (J k))

include h horth

/-- The Casimir coefficients of a metrized direct sum with orthogonal summands, in the basis made
of homogeneous bases of the summands, vanish at basis vectors of two summands. -/
theorem casimirMatrix_pi_of_ne {i j : Σ k, J k} (hij : i.1 ≠ j.1) :
    casimirMatrix B (HomogeneousBasis.pi b).basis i j = 0 := by
  obtain ⟨k, i⟩ := i
  obtain ⟨l, j⟩ := j
  show casimirMatrix B (Pi.basis fun k => (b k).basis) ⟨k, i⟩ ⟨l, j⟩ = 0
  rw [casimirMatrix_pi_basis _ horth fun k =>
    (h.comp_single horth k).isUnit_det_toMatrix (b k).basis]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ hij

/-- The Casimir coefficients of a metrized direct sum with orthogonal summands, in the basis made
of homogeneous bases of the summands, at basis vectors of one summand: those of the summand. -/
theorem casimirMatrix_pi_mk (k : σ) (i j : J k) :
    casimirMatrix B (HomogeneousBasis.pi b).basis ⟨k, i⟩ ⟨k, j⟩ =
      casimirMatrix (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) (b k).basis
        i j := by
  show casimirMatrix B (Pi.basis fun k => (b k).basis) ⟨k, i⟩ ⟨k, j⟩ = _
  rw [casimirMatrix_pi_basis _ horth fun k =>
    (h.comp_single horth k).isUnit_det_toMatrix (b k).basis]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

omit h [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] in
/-- The structure constants of a direct sum with orthogonal summands, in the basis made of
homogeneous bases of the summands, vanish at basis vectors of two summands. -/
theorem structure_pi_of_ne {i j l : Σ k, J k} (hne : i.1 ≠ j.1 ∨ j.1 ≠ l.1) :
    -B ((pi s).bracket ((HomogeneousBasis.pi b).basis i) ((HomogeneousBasis.pi b).basis j))
      ((HomogeneousBasis.pi b).basis l) = 0 := by
  show -B ((pi s).bracket (Pi.basis (fun k => (b k).basis) i)
    (Pi.basis (fun k => (b k).basis) j)) (Pi.basis (fun k => (b k).basis) l) = 0
  rw [Pi.basis_apply, Pi.basis_apply, Pi.basis_apply, neg_eq_zero]
  by_cases hij : i.1 = j.1
  · obtain ⟨k, i⟩ := i
    obtain ⟨k', j⟩ := j
    obtain rfl : k = k' := hij
    rw [pi_bracket_single_single]
    exact horth _ _ (hne.resolve_left (fun h => h rfl)) _ _
  · rw [pi_bracket_single_single_of_ne s hij, map_zero, LinearMap.zero_apply]

omit horth h [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] in
/-- The structure constants of a direct sum, in the basis made of homogeneous bases of the
summands, at basis vectors of one summand: those of the summand for the restricted form. -/
theorem structure_pi_mk (k : σ) (i j l : J k) :
    -B ((pi s).bracket ((HomogeneousBasis.pi b).basis ⟨k, i⟩)
      ((HomogeneousBasis.pi b).basis ⟨k, j⟩)) ((HomogeneousBasis.pi b).basis ⟨k, l⟩) =
      -(B.comp (LinearMap.single K V k) (LinearMap.single K V k))
        ((s k).bracket ((b k).basis i) ((b k).basis j)) ((b k).basis l) := by
  show -B ((pi s).bracket (Pi.basis (fun k => (b k).basis) ⟨k, i⟩)
    (Pi.basis (fun k => (b k).basis) ⟨k, j⟩)) (Pi.basis (fun k => (b k).basis) ⟨k, l⟩) = _
  rw [Pi.basis_apply, Pi.basis_apply, Pi.basis_apply, pi_bracket_single_single]
  rfl

/-- **The tensor of a connected diagram for a direct sum**, at basis vectors of one summand. For
a metrized direct sum of Lie superalgebras whose summands are orthogonal to each other, in the
basis made of homogeneous bases of the summands, the coefficient of the tensor of a connected
diagram with a leg at basis vectors of the summand `k` is the coefficient of the tensor of the
diagram for the summand `k` with the restricted form. -/
theorem tensorCoeff_pi_comp {n m : ℕ} {D : Diagram (Fin n) (Fin m)} (hD : D.Connected)
    (hm : 0 < m) (k : σ) (a : Fin m → J k) :
    (pi s).tensorCoeff B (HomogeneousBasis.pi b) D (Sigma.mk k ∘ a) =
      (s k).tensorCoeff (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) (b k) D
        a := by
  unfold tensorCoeff
  rw [superStateSum_comp_of_connected (Sigma.fst : (Σ k, J k) → σ)
    (fun i j hij => casimirMatrix_pi_of_ne h horth b hij)
    (fun i j l hne => structure_pi_of_ne horth b hne) sigma_mk_injective
    (k := k) (fun i hi => ⟨hi ▸ i.2, by subst hi; rfl⟩) hD a (l₀ := ⟨0, hm⟩) rfl]
  have e1 : (fun i j : J k => casimirMatrix B (HomogeneousBasis.pi b).basis ⟨k, i⟩ ⟨k, j⟩) =
      casimirMatrix (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) (b k).basis :=
    funext fun i => funext fun j => casimirMatrix_pi_mk h horth b k i j
  have e2 : (fun i j l : J k => -B ((pi s).bracket ((HomogeneousBasis.pi b).basis ⟨k, i⟩)
      ((HomogeneousBasis.pi b).basis ⟨k, j⟩)) ((HomogeneousBasis.pi b).basis ⟨k, l⟩)) =
      fun i j l => -(B.comp (LinearMap.single K V k) (LinearMap.single K V k))
        ((s k).bracket ((b k).basis i) ((b k).basis j)) ((b k).basis l) :=
    funext fun i => funext fun j => funext fun l => structure_pi_mk b k i j l
  rw [e1, e2]
  rfl

/-- **The tensor of a connected diagram for a direct sum**, at basis vectors of two summands. For
a metrized direct sum of Lie superalgebras whose summands are orthogonal to each other, in the
basis made of homogeneous bases of the summands, the coefficients of the tensor of a connected
diagram at basis vectors that do not all lie in one summand are zero. -/
theorem tensorCoeff_pi_eq_zero {n m : ℕ} {D : Diagram (Fin n) (Fin m)} (hD : D.Connected)
    (a : Fin m → Σ k, J k) {l l' : Fin m} (hll : (a l).1 ≠ (a l').1) :
    (pi s).tensorCoeff B (HomogeneousBasis.pi b) D a = 0 :=
  superStateSum_eq_zero_of_colour_ne (Sigma.fst : (Σ k, J k) → σ)
    (fun _ _ hij => casimirMatrix_pi_of_ne h horth b hij)
    (fun _ _ _ hne => structure_pi_of_ne horth b hne) hD a hll

end Tensor

section DiagramTensor

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ] {V : σ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] {s : ∀ k, LieSuperalgebraB K (V k)}
  {J : σ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {B : LinearMap.BilinForm K (∀ k, V k)} (A : Type*) [CommRing A] [Algebra A K]
  (h : (pi s).IsMetrized B)
  (horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l), B (Pi.single k x) (Pi.single l y) = 0)
  (b : ∀ k, (s k).HomogeneousBasis (J k))

include h horth

/-- The tensor of a combination of connected diagrams with a leg for a metrized direct sum with
orthogonal summands, at basis vectors of one summand: the tensor for the summand with the
restricted form. -/
theorem diagramTensor_pi_comp {m : ℕ} (hm : 0 < m) {x : Space A (Fin m)}
    (hx : x ∈ connSubmodule A (Fin m)) (k : σ) (a : Fin m → J k) :
    (pi s).diagramTensor A B (HomogeneousBasis.pi b) m x (Sigma.mk k ∘ a) =
      (s k).diagramTensor A (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) (b k) m
        x a := by
  have key : Set.EqOn
      ((LinearMap.proj (R := A) (φ := fun _ : Fin m → Σ k, J k => K) (Sigma.mk k ∘ a)) ∘ₗ
        (pi s).diagramTensor A B (HomogeneousBasis.pi b) m)
      ((LinearMap.proj (R := A) (φ := fun _ : Fin m → J k => K) a) ∘ₗ
        (s k).diagramTensor A (B.comp (LinearMap.single K V k) (LinearMap.single K V k))
          (b k) m)
      (connSubmodule A (Fin m)) := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨n, D, hD, rfl⟩
    show (pi s).diagramTensor A B (HomogeneousBasis.pi b) m (Space.of A n D) (Sigma.mk k ∘ a) =
      (s k).diagramTensor A (B.comp (LinearMap.single K V k) (LinearMap.single K V k)) (b k) m
        (Space.of A n D) a
    rw [diagramTensor_of_isMetrized A h, diagramTensor_of_isMetrized A (h.comp_single horth k)]
    exact tensorCoeff_pi_comp h horth b hD hm k a
  exact key hx

/-- The tensor of a combination of connected diagrams for a metrized direct sum with orthogonal
summands has no coefficient at basis vectors that do not all lie in one summand. -/
theorem diagramTensor_pi_eq_zero {m : ℕ} {x : Space A (Fin m)}
    (hx : x ∈ connSubmodule A (Fin m)) (a : Fin m → Σ k, J k) {l l' : Fin m}
    (hll : (a l).1 ≠ (a l').1) :
    (pi s).diagramTensor A B (HomogeneousBasis.pi b) m x a = 0 := by
  have key : Set.EqOn
      ((LinearMap.proj (R := A) (φ := fun _ : Fin m → Σ k, J k => K) a) ∘ₗ
        (pi s).diagramTensor A B (HomogeneousBasis.pi b) m)
      (0 : Space A (Fin m) →ₗ[A] K) (connSubmodule A (Fin m)) := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨n, D, hD, rfl⟩
    show (pi s).diagramTensor A B (HomogeneousBasis.pi b) m (Space.of A n D) a = 0
    rw [diagramTensor_of_isMetrized A h]
    exact tensorCoeff_pi_eq_zero h horth b hD a hll
  exact key hx

end DiagramTensor

section CloseThree

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ] {V : σ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
  {J : σ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype σ] [DecidableEq σ] [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] in
/-- A family of indices of a basis made of bases of the summands of a direct sum that all lie in
one summand is a family of indices of the basis of that summand. -/
theorem exists_eq_sigma_mk_comp {m : ℕ} (a : Fin m → Σ k, J k) (k : σ)
    (hk : ∀ l, (a l).1 = k) : ∃ a' : Fin m → J k, a = Sigma.mk k ∘ a' := by
  have h1 : ∀ l, ∃ j : J k, a l = ⟨k, j⟩ := by
    intro l
    rcases hal : a l with ⟨k', j⟩
    have := hk l
    rw [hal] at this
    obtain rfl : k' = k := this
    exact ⟨j, rfl⟩
  choose a' ha' using h1
  exact ⟨a', funext ha'⟩

omit [∀ k, DecidableEq (J k)] in
/-- The linear form that applies the matrices of a representation of a direct sum to the three
factors of a tensor and takes the supertrace of the product, on the coordinates in a basis made
of bases of the summands of a tensor that has no coefficient at basis vectors of two summands:
the sum over the summands of the forms of the restricted representations. -/
theorem closeThree_pi_basis (b : ∀ k, Module.Basis (J k) K (V k)) (ε : κ → ZMod 2)
    (ρ : (∀ k, V k) →ₗ[K] Matrix κ κ K) (T : (Fin 3 → Σ k, J k) → K)
    (hT : ∀ a : Fin 3 → Σ k, J k, (∃ l l', (a l).1 ≠ (a l').1) → T a = 0) :
    closeThree (Pi.basis b) ε ρ T =
      ∑ k, closeThree (b k) ε (ρ ∘ₗ LinearMap.single K V k) fun a => T (Sigma.mk k ∘ a) := by
  rw [closeThree_apply]
  simp only [closeThree_apply]
  rw [← Fintype.sum_sigma' (f := fun (k : σ) (a : Fin 3 → J k) => T (Sigma.mk k ∘ a) *
      Matrix.supertrace ε (List.ofFn fun i =>
        (ρ ∘ₗ LinearMap.single K V k) (b k (a i))).prod)]
  symm
  refine Fintype.sum_of_injective (fun ka : Σ k, (Fin 3 → J k) => Sigma.mk ka.1 ∘ ka.2)
    ?_ _ _ (fun a ha => ?_) (fun ka => ?_)
  · rintro ⟨k, a⟩ ⟨k', a'⟩ hka
    have h0 := congrFun hka 0
    obtain rfl : k = k' := congrArg Sigma.fst h0
    have : a = a' := funext fun l => sigma_mk_injective (congrFun hka l)
    rw [this]
  · by_cases hc : ∃ l l', (a l).1 ≠ (a l').1
    · rw [hT a hc, zero_mul]
    · exfalso
      have hk : ∀ l, (a l).1 = (a 0).1 := fun l => by
        by_contra hne
        exact hc ⟨l, 0, hne⟩
      obtain ⟨a', ha'⟩ := exists_eq_sigma_mk_comp a _ hk
      exact ha ⟨⟨_, a'⟩, ha'.symm⟩
  · obtain ⟨k, a⟩ := ka
    simp only [Function.comp_apply, Pi.basis_apply, LinearMap.comp_apply,
      LinearMap.single_apply]

end CloseThree

section Main

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {V : σ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module K (V k)] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K}
  (s : ∀ k, LieSuperalgebraB K (V k))

omit [Algebra ℚ K] [Fintype σ] [DecidableEq σ] [DecidableEq κ] in
/-- A representation of a Lie superalgebra gives a representation of an isomorphic one. -/
theorem IsRepresentation.comp_symm {L' : Type*} [AddCommGroup L'] [Module K L']
    {g' : LieSuperalgebraB K L'} (hρ : g.IsRepresentation ε ρ) (e : L ≃ₗ[K] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) :
    g'.IsRepresentation ε (ρ ∘ₗ (e.symm : L' →ₗ[K] L)) := by
  have hs := symm_mem_part_of_linearEquiv e hp
  refine ⟨fun i x hx => hρ.1 i _ (hs i x hx), fun i j x y hx hy => ?_⟩
  show ρ (e.symm (g'.bracket x y)) = _
  rw [symm_bracket_of_linearEquiv e hb, hρ.2 i j _ _ (hs i x hx) (hs j y hy)]
  rfl

omit [Algebra ℚ K] in
/-- A form that metrizes a Lie superalgebra isomorphic to a direct sum of simple Lie
superalgebras restricts to a form that metrizes each summand: the summands are orthogonal to
each other. -/
theorem IsMetrized.comp_symm_single (hs : ∀ k, (s k).IsSimple) (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y)) (h : g.IsMetrized B)
    (k : σ) :
    (s k).IsMetrized (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
      ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) :=
  (h.of_linearEquiv e hp hb).comp_single
    (fun _ _ hkl => form_single_single_of_ne s hs (h.of_linearEquiv e hp hb).invariant hkl) k

/-- **The weight system of a direct sum on a connected graph put on the Wilson loop.** Let `g`
be a Lie superalgebra of finite dimension, isomorphic to the direct sum of simple Lie
superalgebras `s k`, metrized by a form `B`, with a representation `ρ`. On a combination of
connected graphs with three legs put on the Wilson loop, the weight system of `g` is the sum over
`k` of the weight systems of the summands `s k`, with the restrictions of `B` and of `ρ`. -/
theorem weightSystem_attachLoop_eq_sum [FiniteDimensional K L] (hs : ∀ k, (s k).IsSimple)
    (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y))
    (h : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ) {x : Space ℚ (Fin 3)}
    (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    g.weightSystem ℚ B ε ρ (attachLoop ℚ x) =
      ∑ k, (s k).weightSystem ℚ
        (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) ε
        (ρ ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k) (attachLoop ℚ x) := by
  have hfin : ∀ k, FiniteDimensional K (V k) := fun k =>
    Module.Finite.of_surjective ((LinearMap.proj k : (∀ k, V k) →ₗ[K] V k) ∘ₗ
      (e : L →ₗ[K] ∀ k, V k)) fun v => ⟨e.symm (Pi.single k v), by simp⟩
  choose d hd using fun k => nonempty_homogeneousBasis (s k)
  set b : ∀ k, (s k).HomogeneousBasis (Fin (d k)) := fun k => (hd k).some with hbdef
  have h' := h.of_linearEquiv e hp hb
  have horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l),
      (B.comp (e.symm : (∀ k, V k) →ₗ[K] L) (e.symm : (∀ k, V k) →ₗ[K] L))
        (Pi.single k x) (Pi.single l y) = 0 :=
    fun _ _ hkl => form_single_single_of_ne s hs h'.invariant hkl
  have hρ' := hρ.comp_symm e hp hb
  rw [weightSystem_attachLoop h
    ((HomogeneousBasis.pi b).mapEquiv e.symm (symm_mem_part_of_linearEquiv e hp)) hρ hx,
    diagramTensor_mapEquiv_symm ℚ B e hp hb (HomogeneousBasis.pi b) 3]
  have e1 : closeThree ((HomogeneousBasis.pi b).mapEquiv e.symm
      (symm_mem_part_of_linearEquiv e hp)).basis ε ρ =
      closeThree (Pi.basis fun k => (b k).basis) ε (ρ ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L)) := by
    refine LinearMap.ext fun T => ?_
    rw [closeThree_apply, closeThree_apply]
    rfl
  rw [e1, closeThree_pi_basis _ _ _ _ fun a ⟨l, l', hll⟩ =>
    diagramTensor_pi_eq_zero ℚ h' horth b hx a hll]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : (fun a : Fin 3 → Fin (d k) =>
      (pi s).diagramTensor ℚ
        (B.comp (e.symm : (∀ k, V k) →ₗ[K] L) (e.symm : (∀ k, V k) →ₗ[K] L))
        (HomogeneousBasis.pi b) 3 x (Sigma.mk k ∘ a)) =
      (s k).diagramTensor ℚ
        (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) (b k) 3 x :=
    funext fun a => diagramTensor_pi_comp ℚ h' horth b (by norm_num) hx k a
  rw [e2]
  exact (weightSystem_attachLoop (h'.comp_single horth k) (b k) (hρ'.comp_single k) hx).symm

/-- **The weight systems of a direct sum of simple Lie superalgebras on the vertex action of
`Λ` on the Mercedes-Benz diagram.** Let `g` be a Lie superalgebra of finite dimension over an
algebraically closed field, isomorphic to the direct sum of simple Lie superalgebras `s k`,
metrized by a form `B`, with a representation `ρ`. The weight system of `g` takes on `u · t₁`
the sum over `k` of the value of the character of `s k` at `u` times the value on `t₁` of the
weight system of `s k`, with the restrictions of `B` and of `ρ`. -/
theorem weightSystem_mercedesAct_eq_sum [IsAlgClosed K] [FiniteDimensional K L]
    (hs : ∀ k, (s k).IsSimple) (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y))
    (h : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ) (u : Lambda) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) =
      ∑ k, (s k).vogelCharacter
          (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
            ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) u *
        (s k).weightSystem ℚ
          (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
            ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) ε
          (ρ ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k) (mercedesAct 1) := by
  rw [mercedesAct_eq_attachLoop,
    weightSystem_attachLoop_eq_sum s hs e hp hb h hρ (Lambda.val_mem_conn u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfin : FiniteDimensional K (V k) :=
    Module.Finite.of_surjective ((LinearMap.proj k : (∀ k, V k) →ₗ[K] V k) ∘ₗ
      (e : L →ₗ[K] ∀ k, V k)) fun v => ⟨e.symm (Pi.single k v), by simp⟩
  rw [← mercedesAct_eq_attachLoop]
  exact weightSystem_mercedesAct_of_isSimple (IsMetrized.comp_symm_single s hs e hp hb h k)
    (hs k) ((hρ.comp_symm e hp hb).comp_single k) u

/-- The weight systems of a direct sum of simple Lie superalgebras vanish on `u · t₁` if, for
every summand, the character vanishes at `u` or the Killing form is zero: in the second case the
weight systems of the summand vanish on the Mercedes-Benz diagram `t₁`. -/
theorem weightSystem_mercedesAct_eq_zero_of_forall [IsAlgClosed K] [FiniteDimensional K L]
    (hs : ∀ k, (s k).IsSimple) (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y))
    (h : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ) (u : Lambda)
    (hu : ∀ k, (s k).vogelCharacter
        (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) u = 0 ∨
      ∀ x y : V k, (s k).supertrace ((s k).bracket x ∘ₗ (s k).bracket y) = 0) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) = 0 := by
  rw [weightSystem_mercedesAct_eq_sum s hs e hp hb h hρ u]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases hu k with h0 | h0
  · rw [h0, zero_mul]
  · have hW : (s k).weightSystem ℚ
        (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) ε
        (ρ ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k) (mercedesAct 1) = 0 :=
      weightSystem_mercedesAct_one_eq_zero (IsMetrized.comp_symm_single s hs e hp hb h k)
        ((hρ.comp_symm e hp hb).comp_single k) h0
    rw [hW, mul_zero]

omit [Fintype σ] [DecidableEq σ] in
/-- The weight systems of the zero Lie superalgebra vanish on `u · t₁`: a graph with a leg on
the Wilson loop gets a matrix of the representation, and these are zero. -/
theorem weightSystem_mercedesAct_of_subsingleton [Subsingleton L] (u : Lambda) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) = 0 := by
  by_cases hρ : g.IsRepresentation ε ρ
  · have hB : ∀ x y : L, B x y = 0 := fun x y => by
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    have h : g.IsMetrized B :=
      ⟨⟨fun x _ => Subsingleton.elim x 0, fun y _ => Subsingleton.elim y 0⟩,
        fun x _ y _ => ⟨hB x y, hB y x⟩, fun i j x y _ _ => by rw [hB, hB, mul_zero],
        fun x y z => by rw [hB, hB]⟩
    obtain ⟨n, ⟨b⟩⟩ := nonempty_homogeneousBasis g
    rw [mercedesAct_eq_attachLoop, weightSystem_attachLoop h b hρ (Lambda.val_mem_conn u),
      closeThree_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : (fun i : Fin 3 => ρ (b.basis (a i))) = fun _ => 0 :=
      funext fun i => by rw [Subsingleton.elim (b.basis (a i)) 0, map_zero]
    rw [h0]
    simp [List.ofFn_succ]
  · unfold weightSystem
    rw [dif_neg fun hc => hρ hc.1, LinearMap.zero_apply]

end Main

end LieSuperalgebraB
