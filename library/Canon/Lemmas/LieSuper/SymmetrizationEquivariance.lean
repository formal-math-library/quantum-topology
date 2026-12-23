/-
The symmetrization map of a Lie superalgebra is a map of modules over the Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Duflo.AdjointCoproduct
import Canon.Lemmas.LieSuper.Duflo.OddTrace

/-!
# The symmetrization map intertwines the adjoint actions

For a Lie superalgebra `g` over a field of characteristic zero and a homogeneous `x ∈ g` of
degree `p`, the symmetrization map `χ : S(g) → U(g)` intertwines the adjoint action of `x` on
`S(g)` with the supercommutator with `x` in `U(g)`:
`χ (x · u) = x χ(u) - χ(Π^p u) x`, where `Π` is the parity automorphism of `S(g)`; for a
homogeneous `u` of degree `i` this reads `χ (x · u) = x χ(u) - (-1)^(p i) χ(u) x`.

* `LieSuper.symmetrization_adjointAction`: the statement with the parity automorphism.
* `LieSuper.symmetrization_adjointAction_of_mem_part`: the statement for homogeneous elements.
* `LieSuper.ι_mul_symmetrization_of_mem_symmetricInvariants`: the symmetrization of a homogeneous
  invariant supercommutes with the elements of `g`.
* `LieSuper.symmetrization_mem_center_of_mem_part_zero`: the symmetrization of an even invariant
  is central in `U(g)`.
-/

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra

open scoped TensorProduct

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

omit [CharZero k] in
/-- The counit is invariant under the powers of the parity automorphism. -/
theorem UniversalEnveloping.counit_parityHom_pow (s : LieSuperalgebraB k L) (m : ℕ)
    (c : UniversalEnveloping s) :
    counit s (((parityHom s).toLinearMap ^ m) c) = counit s c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, AlgHom.toLinearMap_apply, counit_parityHom, ih]

omit [CharZero k] in
/-- When the bracket is zero, the projection of `U(s)` onto `s` intertwines the powers of the
parity automorphism with the powers of the parity operator. -/
theorem UniversalEnveloping.linearPart_parityHom_pow {s : LieSuperalgebraB k L}
    (hs : s.bracket = 0) (m : ℕ) (c : UniversalEnveloping s) :
    linearPart s hs (((parityHom s).toLinearMap ^ m) c) =
      (s.parityOperator ^ m) (linearPart s hs c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, AlgHom.toLinearMap_apply, linearPart_parityHom, ih,
      pow_succ', Module.End.mul_apply]

omit [CharZero k] in
/-- In `U(g)` the image of the bracket of a homogeneous `x` of degree `p` with any `y` is the
supercommutator of the images: `[x, y] = x y - (P^p y) x` with the parity operator `P`. -/
theorem UniversalEnveloping.ι_bracket_eq_sub {p : ZMod 2} {x : L} (hx : x ∈ g.part p) (y : L) :
    UniversalEnveloping.ι g (g.bracket x y) =
      UniversalEnveloping.ι g x * UniversalEnveloping.ι g y -
        UniversalEnveloping.ι g ((g.parityOperator ^ p.val) y) * UniversalEnveloping.ι g x := by
  have hpow : ∀ {j : ZMod 2} {z : L}, z ∈ g.part j →
      (g.parityOperator ^ p.val) z = (-1 : k) ^ (p.val * j.val) • z := by
    intro j z hz
    generalize p.val = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      change _ • parityOperator g.part g.isCompl z = _
      rw [parityOperator_apply_of_mem g.part g.isCompl hz, smul_smul, ← pow_add]
      congr 2
      ring
  have hy : y ∈ g.part 0 ⊔ g.part 1 := g.isCompl.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨y0, hy0, y1, hy1, rfl⟩ := Submodule.mem_sup.1 hy
  have h0 := UniversalEnveloping.ι_mul_ι hx hy0
  have h1 := UniversalEnveloping.ι_mul_ι hx hy1
  rw [map_add, map_add, map_add, map_add, hpow hy0, hpow hy1, map_add, map_smul, map_smul,
    mul_add, add_mul, smul_mul_assoc, smul_mul_assoc, h0, h1]
  abel

/-- The counit of `S(g)` vanishes on the image of the adjoint action. -/
theorem counit_adjointAction' (x : L) (u : SuperSymmetricAlgebra g) :
    counit (LieSuperalgebraB.abelian g.part g.isCompl) (adjointAction g x u) = 0 := by
  rw [adjointAction, convolve_apply]
  generalize comul (LieSuperalgebraB.abelian g.part g.isCompl) u = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul, LinearMap.comp_apply, counit_ι,
      zero_mul]
  | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht', add_zero]

/-- The map `S(g) → g → U(g)` intertwines the adjoint action of a homogeneous `x` of degree `p`
on `S(g)` with the supercommutator with `x` in `U(g)`. -/
theorem ι_linearPart_adjointAction_of_mem {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    (u : SuperSymmetricAlgebra g) :
    (UniversalEnveloping.ι g ∘ₗ linearPart g) (adjointAction g x u) =
      UniversalEnveloping.ι g x * (UniversalEnveloping.ι g ∘ₗ linearPart g) u -
        (UniversalEnveloping.ι g ∘ₗ linearPart g)
            (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) *
          UniversalEnveloping.ι g x := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    linearPart_adjointAction', linearPart_parityHom_pow]
  exact ι_bracket_eq_sub hx _

/-- If two linear maps `S(g) → U(g)` intertwine the adjoint action of a homogeneous `x` of
degree `p` with the supercommutator with `x`, then so does their convolution. -/
theorem convolve_adjointAction_of_intertwine {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {F G : SuperSymmetricAlgebra g →ₗ[k] UniversalEnveloping g}
    (hF : ∀ u, F (adjointAction g x u) = UniversalEnveloping.ι g x * F u -
      F (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) *
        UniversalEnveloping.ι g x)
    (hG : ∀ u, G (adjointAction g x u) = UniversalEnveloping.ι g x * G u -
      G (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) *
        UniversalEnveloping.ι g x)
    (u : SuperSymmetricAlgebra g) :
    convolve (LieSuperalgebraB.abelian g.part g.isCompl) F G (adjointAction g x u) =
      UniversalEnveloping.ι g x * convolve (LieSuperalgebraB.abelian g.part g.isCompl) F G u -
        convolve (LieSuperalgebraB.abelian g.part g.isCompl) F G
            (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) *
          UniversalEnveloping.ι g x := by
  rw [convolve_apply, convolve_apply, convolve_apply, comul_adjointAction g hx,
    parityHom_pow_toLinearMap, ← map_parityHom_pow_comul]
  generalize comul (LieSuperalgebraB.abelian g.part g.isCompl) u = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, hF, hG]
    noncomm_ring
  | add t t' ht ht' =>
    simp only [map_add] at ht ht' ⊢
    rw [add_add_add_comm, ht, ht', mul_add, add_mul]
    abel

/-- The convolution powers of `S(g) → g → U(g)` intertwine the adjoint action of a homogeneous
`x` of degree `p` on `S(g)` with the supercommutator with `x` in `U(g)`. -/
theorem convPow_ι_linearPart_adjointAction_of_mem {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    (n : ℕ) (u : SuperSymmetricAlgebra g) :
    convPow (LieSuperalgebraB.abelian g.part g.isCompl)
        (UniversalEnveloping.ι g ∘ₗ linearPart g) n (adjointAction g x u) =
      UniversalEnveloping.ι g x * convPow (LieSuperalgebraB.abelian g.part g.isCompl)
          (UniversalEnveloping.ι g ∘ₗ linearPart g) n u -
        convPow (LieSuperalgebraB.abelian g.part g.isCompl)
            (UniversalEnveloping.ι g ∘ₗ linearPart g) n
            (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) *
          UniversalEnveloping.ι g x := by
  induction n generalizing u with
  | zero =>
    rw [convPow_zero_apply, convPow_zero_apply, convPow_zero_apply, counit_adjointAction',
      counit_parityHom_pow, map_zero, Algebra.commutes, sub_self]
  | succ n ih =>
    rw [convPow_succ]
    exact convolve_adjointAction_of_intertwine hx (ι_linearPart_adjointAction_of_mem hx) ih u

/-- The symmetrization map is a map of modules over the Lie superalgebra: for a homogeneous
`x ∈ g` of degree `p` it intertwines the adjoint action of `x` on `S(g)` with the supercommutator
with `x` in `U(g)`, `χ (x · u) = x χ(u) - χ(Π^p u) x`, where `Π` is the parity automorphism. -/
theorem symmetrization_adjointAction {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    (u : SuperSymmetricAlgebra g) :
    symmetrization g (adjointAction g x u) =
      UniversalEnveloping.ι g x * symmetrization g u -
        symmetrization g
            (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) *
          UniversalEnveloping.ι g x := by
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (LieSuperalgebraB.abelian g.part g.isCompl)
    (bracket_eq_zero g) u
  have hN1 : ∀ n, N < n → degreeComp (LieSuperalgebraB.abelian g.part g.isCompl)
      (bracket_eq_zero g) n (adjointAction g x u) = 0 := fun n hn => by
    rw [degreeComp_adjointAction, hN n hn, map_zero]
  have hN2 : ∀ n, N < n → degreeComp (LieSuperalgebraB.abelian g.part g.isCompl)
      (bracket_eq_zero g) n
      (((parityHom (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ^ p.val) u) = 0 :=
    fun n hn => by rw [degreeComp_parityHom_pow, hN n hn, map_zero]
  rw [symmetrization, byDegree_eq_sum _ _ _ _ hN1, byDegree_eq_sum _ _ _ _ hN,
    byDegree_eq_sum _ _ _ _ hN2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [degreeComp_adjointAction, degreeComp_parityHom_pow, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, convPow_ι_linearPart_adjointAction_of_mem hx,
    smul_sub, mul_smul_comm, smul_mul_assoc]

/-- The symmetrization map on homogeneous elements: for `x ∈ g` of degree `p` and `u ∈ S(g)` of
degree `i`, `χ (x · u) = x χ(u) - (-1)^(p i) χ(u) x`. -/
theorem symmetrization_adjointAction_of_mem_part {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {u : SuperSymmetricAlgebra g}
    (hu : u ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i) :
    symmetrization g (adjointAction g x u) =
      UniversalEnveloping.ι g x * symmetrization g u -
        (-1 : k) ^ (p.val * i.val) • (symmetrization g u * UniversalEnveloping.ι g x) := by
  rw [symmetrization_adjointAction hx, parityHom_pow_of_mem hu, map_smul, smul_mul_assoc]

/-- The symmetrization of a homogeneous invariant of `S(g)` supercommutes with the elements of
`g`: `x χ(u) = (-1)^(p i) χ(u) x` for `x` of degree `p` and an invariant `u` of degree `i`. -/
theorem ι_mul_symmetrization_of_mem_symmetricInvariants {p i : ZMod 2} {x : L}
    (hx : x ∈ g.part p) {u : SuperSymmetricAlgebra g} (hu : u ∈ symmetricInvariants g)
    (hui : u ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i) :
    UniversalEnveloping.ι g x * symmetrization g u =
      (-1 : k) ^ (p.val * i.val) • (symmetrization g u * UniversalEnveloping.ι g x) := by
  have h := symmetrization_adjointAction_of_mem_part hx hui
  rw [(mem_symmetricInvariants_iff u).1 hu x, map_zero] at h
  exact sub_eq_zero.1 h.symm

/-- The symmetrization of an even invariant of `S(g)` commutes with every element of `U(g)`. -/
theorem commute_symmetrization_of_mem_part_zero {u : SuperSymmetricAlgebra g}
    (hu : u ∈ symmetricInvariants g)
    (hu0 : u ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) 0)
    (a : UniversalEnveloping g) : Commute a (symmetrization g u) := by
  have hι : ∀ {p : ZMod 2} {x : L}, x ∈ g.part p →
      Commute (UniversalEnveloping.ι g x) (symmetrization g u) := by
    intro p x hx
    have h := ι_mul_symmetrization_of_mem_symmetricInvariants hx hu hu0
    rw [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
    exact h
  induction a using UniversalEnveloping.induction_left with
  | one => exact Commute.one_left _
  | add v w hv hw => exact hv.add_left hw
  | smul r v hv => exact hv.smul_left r
  | ι_mul x v hv =>
    have hx : x ∈ g.part 0 ⊔ g.part 1 := g.isCompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨x0, hx0, x1, hx1, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact ((hι hx0).add_left (hι hx1)).mul_left hv

/-- The symmetrization map sends the even invariants of `S(g)` into the centre of `U(g)`. -/
theorem symmetrization_mem_center_of_mem_part_zero {u : SuperSymmetricAlgebra g}
    (hu : u ∈ symmetricInvariants g)
    (hu0 : u ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) 0) :
    symmetrization g u ∈ Subalgebra.center k (UniversalEnveloping g) :=
  Subalgebra.mem_center_iff.2 fun a => (commute_symmetrization_of_mem_part_zero hu hu0 a).eq

end LieSuper
