/-
Words in the Johnson homomorphism of a homology cylinder and Massey products of its closure.
-/
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.Proofs.Tensor

/-!
# Words in the Johnson homomorphism

For a homology cylinder acting trivially on `H` the coefficient of a word in the Lie element of
`τ_k(a)` is the value of the cup product of the Massey product of the word with the class dual to
`a` on the fundamental class of the closure.

## Main results

* `FurtherTheorems.TreeLevel.repr_johnson_eq_neg_sum`: the coefficients for dual classes of a basis.
* `FurtherTheorems.TreeLevel.repr_johnson_eq_neg_kronecker`: the coefficients for the class dual to
  `a`.
-/

open AlgebraicTopology TopManifold Surface.OneBoundary
open FurtherTheorems.JohnsonMassey

namespace FurtherTheorems.TreeLevel

variable {g : ℕ} {S : Surface.OneBoundary g} {N : HomologyCylinder S} {k : ℕ}

/-- The coefficients of the Johnson homomorphism are sums of values of Massey products. -/
theorem repr_johnson_eq_neg_sum {X : Type} [Fintype X] [DecidableEq X]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (h1 : N.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) (hk : 1 ≤ k)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonPair N.piMinus N.piPlus k τ)
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)} (hΦ : b.IsLieClassEquiv k Φ)
    {U : X → singularCohomologyB ℤ N.Closure ℤ 1}
    (hU : ∀ x y, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (U x)
      (N.closurePlus (S.homologyClass (b y))) = if y = x then 1 else 0)
    {I : Fin (k + 1) → X} {m : singularCohomologyB ℤ N.Closure ℤ 2}
    (hm : IsMasseyProduct (fun j => U (I j)) m)
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of N.Closure)} (hw : N.IsClosureClass w)
    (a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    (FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ a)))
        (FreeMonoid.ofList (List.ofFn I)) =
      -∑ x, ω (S.homologyClass (b x)) a * singularCohomologyB.kronecker ℤ N.Closure ℤ (1 + 2)
        (cupProductB (LinearMap.mul ℤ ℤ) (U x) m) w := by
  have hflip := bijective_flip_of_isIntersectionForm hω
  choose d hd using exists_dual b hflip.2
  let C : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+ ℤ := AddMonoidHom.mk'
    (fun a => (FreeAlgebra.basisFreeMonoid ℤ X).repr
      (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ a))) (FreeMonoid.ofList (List.ofFn I)))
    fun a a' => by rw [map_add, map_add, Submodule.coe_add, map_add, map_add, Finsupp.add_apply]
  have ha : a = ∑ x, ω (S.homologyClass (b x)) a • d x := hflip.1 <| LinearMap.ext fun c => by
    obtain ⟨v, rfl⟩ := (basisClass_bijective b).2 c
    refine LinearMap.congr_fun (f := (ω.flip a).comp (S.basisClass b))
      (g := (ω.flip (∑ x, ω (S.homologyClass (b x)) a • d x)).comp (S.basisClass b)) ?_ v
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    have h2 : ∀ x, ω (S.basisClass b (Finsupp.single y 1)) (d x) = if y = x then 1 else 0 :=
      fun x => (LinearMap.congr_fun (hd x) _).trans (by simp [Finsupp.single_apply])
    change ω (S.basisClass b (Finsupp.single y 1)) a =
      ω (S.basisClass b (Finsupp.single y 1)) (∑ x, ω (S.homologyClass (b x)) a • d x)
    rw [map_sum, congrArg (fun c => ω c a) (basisClass_single b y)]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => (map_zsmul _ _ _).symm)
    simp [h2]
  have h4 : C a = ∑ x, ω (S.homologyClass (b x)) a * C (d x) := by
    conv_lhs => rw [ha, map_sum]
    exact Finset.sum_congr rfl fun x _ => (map_zsmul C _ _).trans (smul_eq_mul _ _)
  refine h4.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kronecker_cupProduct_eq_neg_repr b h1 hω hk hτ hΦ hU hm hw (hd x), mul_neg, neg_neg]
  rfl

/-- **The coefficients for the class dual to `a`.**  The coefficient of a word in `τ_k(a)` is minus
the value on the fundamental class of the cup product of the class dual to `ω(·, a)` with the Massey
product of the dual classes of the letters. -/
theorem repr_johnson_eq_neg_kronecker {X : Type} [Fintype X] [DecidableEq X]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (h1 : N.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) (hk : 1 ≤ k)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonPair N.piMinus N.piPlus k τ)
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)} (hΦ : b.IsLieClassEquiv k Φ)
    {U : X → singularCohomologyB ℤ N.Closure ℤ 1}
    (hU : ∀ x y, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (U x)
      (N.closurePlus (S.homologyClass (b y))) = if y = x then 1 else 0)
    {I : Fin (k + 1) → X} {m : singularCohomologyB ℤ N.Closure ℤ 2}
    (hm : IsMasseyProduct (fun j => U (I j)) m)
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of N.Closure)} (hw : N.IsClosureClass w)
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    {u : singularCohomologyB ℤ N.Closure ℤ 1}
    (hu : ∀ h, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 u (N.closurePlus h) = ω h a) :
    (FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ a)))
        (FreeMonoid.ofList (List.ofFn I)) =
      -singularCohomologyB.kronecker ℤ N.Closure ℤ (1 + 2)
        (cupProductB (LinearMap.mul ℤ ℤ) u m) w := by
  let L : singularCohomologyB ℤ N.Closure ℤ 1 →+ ℤ := AddMonoidHom.mk'
    (fun V => singularCohomologyB.kronecker ℤ N.Closure ℤ (1 + 2)
      (cupProductB (LinearMap.mul ℤ ℤ) V m) w)
    fun V V' => by
      rw [map_add, LinearMap.add_apply, map_add]
      rfl
  have hsum : u = ∑ x, ω (S.homologyClass (b x)) a • U x := by
    refine singularCohomologyB.kronecker_one_injective ℤ N.Closure ℤ (LinearMap.ext fun z => ?_)
    obtain ⟨h, rfl⟩ := N.closurePlus_surjective z
    obtain ⟨v, rfl⟩ := (basisClass_bijective b).2 h
    refine LinearMap.congr_fun (f := ((singularCohomologyB.kronecker ℤ N.Closure ℤ 1 u).comp
      N.closurePlus).comp (S.basisClass b)) (g := ((singularCohomologyB.kronecker ℤ N.Closure ℤ 1
        (∑ x, ω (S.homologyClass (b x)) a • U x)).comp N.closurePlus).comp (S.basisClass b)) ?_ v
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    have h2 := fun (V : singularCohomologyB ℤ N.Closure ℤ 1) => congrArg (fun c =>
      singularCohomologyB.kronecker ℤ N.Closure ℤ 1 V (N.closurePlus c)) (basisClass_single b y)
    refine (h2 u).trans (Eq.trans ?_ (h2 _).symm)
    rw [hu, map_sum, LinearMap.sum_apply]
    simp [hU]
  refine (repr_johnson_eq_neg_sum b h1 hω hk hτ hΦ hU hm hw a).trans (congrArg Neg.neg ?_)
  change ∑ x, ω (S.homologyClass (b x)) a * L (U x) = L u
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_zsmul L _ _).symm

end FurtherTheorems.TreeLevel
