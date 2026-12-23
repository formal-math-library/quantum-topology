/-
A criterion for a basis of the eigenforms of a lattice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Weights

/-!
# Bases of the eigenforms of a lattice

The eigenforms of the lattice of a representation `V` for the character of a weight are known at the
regular vectors of the torus: there they are the linear forms on `V` of this weight, up to
conjugation.  So eigenforms with dual vectors, polynomial in the vector of the torus, are a basis if
their number is the dimension of the space of linear forms of this weight.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.weightFunctionals φ V m`: the linear forms on `V` of weight `m`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_forall_eq_sum`: the criterion.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Linear forms with dual vectors span a space whose dimension is their number. -/
theorem apply_eq_sum_of_finrank_eq {W : Submodule k (Dual k V)} {r : ℕ} (hr : finrank k W = r)
    {b : Fin r → Dual k V} (hb : ∀ j, b j ∈ W) {w : Fin r → V}
    (hw : ∀ j l, b j (w l) = if j = l then 1 else 0) {a : Dual k V} (ha : a ∈ W) (v : V) :
    a v = ∑ j, a (w j) * b j v := by
  have h (c : Fin r → k) (l) : (∑ j, c j • b j) (w l) = c l := by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hw, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hlin : LinearIndependent k b := Fintype.linearIndependent_iff.2 fun c hc l ↦ by
    rw [← h c l, hc, LinearMap.zero_apply]
  have hspan : Submodule.span k (Set.range b) = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 hb)) (by
      rw [finrank_span_eq_card hlin, Fintype.card_fin, hr])
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspan.ge ha)
  simp only [h]
  rw [LinearMap.sum_apply]
  rfl

end

/-- The linear forms on a representation on which the Lie algebra of a torus acts with a weight. -/
def weightFunctionals {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) (V : FDComod k H) (m : X) : Submodule k (Dual k V) where
  carrier := {a | ∀ z u, a (V.lieAction (PointDerivation.map φ z) u) =
    characterDifferential m z * a u}
  add_mem' {a b} ha hb z u := by
    rw [LinearMap.add_apply, LinearMap.add_apply, ha z u, hb z u, mul_add]
  zero_mem' z u := by simp
  smul_mem' c a ha z u := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ha z u, smul_eq_mul, smul_eq_mul, mul_left_comm]

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X]
  {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {V : FDComod ℂ G.functions}

/-- A polynomial map to a representation gives an element of its lattice with coefficients in the
functions on the torus. -/
theorem exists_finsupp_eq {e h f : G.LieAlg} {hehf : IsPrincipalSl2Triple e h f}
    {hS : HasAbelianCentralisers (kostantSlice hehf)}
    {t : PointDerivation ℂ (AddMonoidAlgebra ℂ X) → V} (ht : IsPolynomialMap ℂ t) :
    ∃ T : Lattice hS V →₀ CartanRing hehf φ,
      ∀ (α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) x,
        CartanRing.eval x (T.sum fun c a ↦ a * α c) =
          CartanRing.eval x (α (Lattice.const hS V (t x))) := by
  let b := finBasis ℂ V
  let a (i) : CartanRing hehf φ := ⟨_, ht (b.coord i)⟩
  refine ⟨∑ i, Finsupp.single (Lattice.const hS V (b i)) (a i), fun α x ↦ ?_⟩
  have h (T : Lattice hS V →₀ CartanRing hehf φ) : (T.sum fun c a ↦ a * α c) =
    Finsupp.linearCombination (CartanRing hehf φ) α T := rfl
  conv_rhs => rw [← b.sum_repr (t x)]
  rw [h, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.linearCombination_single, smul_eq_mul, map_mul, (Lattice.const hS V).map_smul,
    ← algebraMap_smul (SliceRing (kostantSlice hehf)), α.map_smul, CartanRing.eval_smul_slice,
    AlgHom.commutes]
  rfl

variable [Module.Free ℤ X] [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
  (hS : HasAbelianCentralisers (kostantSlice hehf)) {m : X} {r : ℕ}
  (hr : finrank ℂ (weightFunctionals φ V m) = r)
  {β : Fin r → Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ}
  (hβ : ∀ j, β j ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)))

include hF hr hβ

/-- At a regular vector of the torus, eigenforms with dual vectors span the eigenforms if their
number is the dimension of the space of linear forms of this weight. -/
theorem eval_eq_sum_of_forall_root_ne_zero {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}
    (hx : ∀ i, characterDifferential (R.root i) x ≠ 0) {t : Fin r → V}
    (ht : ∀ j l, CartanRing.eval x (β j (Lattice.const hS V (t l))) = if j = l then 1 else 0)
    {α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ}
    (hα : α ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m))) (c : Lattice hS V) :
    CartanRing.eval x (α c) =
      ∑ j, CartanRing.eval x (α (Lattice.const hS V (t j))) * CartanRing.eval x (β j c) := by
  obtain ⟨g, hg⟩ := exists_adjoint_slicePoint_eq hF hehf hx
  let E (α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) : Dual ℂ V :=
    (CartanRing.eval x).toLinearMap ∘ₗ α.restrictScalars ℂ ∘ₗ Lattice.const hS V ∘ₗ pointAct V g⁻¹
  have hE (α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) (u : V) :
      E α (pointAct V g u) = CartanRing.eval x (α (Lattice.const hS V u)) := by
    have h : pointAct V g⁻¹ (pointAct V g u) = u := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact congrArg (fun u ↦ CartanRing.eval x (α (Lattice.const hS V u))) h
  have h := apply_eq_sum_of_finrank_eq hr (b := fun j ↦ E (β j)) (w := fun l ↦ pointAct V g (t l))
    (fun j z u ↦ eval_apply_const_pointAct_inv hehf F hS hg (hβ j) z u)
    (fun j l ↦ (hE _ _).trans (ht j l))
    (a := E α) (fun z u ↦ eval_apply_const_pointAct_inv hehf F hS hg hα z u)
    (pointAct V g (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x)) c))
  simpa only [hE, eval_apply_const_value] using h

/-- **Eigenforms with dual vectors.**  Eigenforms with dual vectors that are polynomial in the
vector of the torus are a basis of the eigenforms if their number is the dimension of the space of
linear forms of this weight. -/
theorem exists_forall_eq_sum {t : Fin r → PointDerivation ℂ (AddMonoidAlgebra ℂ X) → V}
    (ht : ∀ l, IsPolynomialMap ℂ (t l))
    (hβt : ∀ x j l, CartanRing.eval x (β j (Lattice.const hS V (t l x))) =
      if j = l then 1 else 0) :
    ∃ T : Fin r → Lattice hS V →₀ CartanRing hehf φ,
      (∀ j l, ((T j).sum fun c a ↦ a * β l c) = if j = l then 1 else 0) ∧
      ∀ α ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)), ∀ c,
        α c = ∑ j, ((T j).sum fun c a ↦ a * α c) * β j c := by
  choose T hT using fun l ↦ exists_finsupp_eq (hS := hS) (hehf := hehf) (φ := φ) (ht l)
  refine ⟨T, fun j l ↦ CartanRing.ext_eval fun x ↦ ?_, fun α hα c ↦ sub_eq_zero.1
    (CartanRing.eq_zero_of_forall_regular R fun x hx ↦ ?_)⟩
  · refine (hT j (β l) x).trans ((hβt x l j).trans ?_)
    simp only [eq_comm (a := l)]
    split_ifs
    exacts [(map_one _).symm, (map_zero _).symm]
  · rw [map_sub, sub_eq_zero, eval_eq_sum_of_forall_root_ne_zero hF hehf hS hr hβ hx (hβt x) hα c,
      map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hT]

end FurtherTheory.GinzburgKazhdan
