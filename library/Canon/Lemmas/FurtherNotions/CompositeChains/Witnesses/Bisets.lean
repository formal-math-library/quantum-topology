import Canon.Lemmas.FurtherNotions.CompositeChains.Witnesses.CompositeCriterion
import Canon.Models.FoundationalLemmas.RelativeTensor.GroupSets

/-!
# Composite algebras of bisets

In the types with the cartesian product algebras are monoids and bimodules are types with two
commuting actions.  For monoids `A`, `B`, `C`, an `A`-`B`-biset `M`, a `B`-`C`-biset `N` and an
`A`-`C`-biset `Q`, a balanced pairing of `M` and `N` with values in `Q` is an algebra over the
objects over `[2]`.  It is composite exactly when the pairing makes `Q` the balanced product
`M ×_B N`, the relative tensor product.

## Main definitions and results

* `FurtherNotions.CompositeChains.BisetPairing`: balanced pairings of bisets.
* `FurtherNotions.CompositeChains.BisetPairing.alg`: the algebra over the objects over `[2]`.
* `FurtherNotions.CompositeChains.BisetPairing.isComposite_alg_iff`: it is composite exactly when `Q` is
  the balanced product.
* `FurtherNotions.CompositeChains.isComposite_alg_balancedPairing`: the balanced product gives a
  composite algebra.
-/

open CategoryTheory SSet Limits InfinityCat FoundationalLemmas MulOpposite

noncomputable section

namespace FurtherNotions.CompositeChains

variable (A B C M N Q : Type) [Monoid A] [Monoid B] [Monoid C]
  [MulAction A M] [MulAction Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [MulAction B N] [MulAction Cᵐᵒᵖ N] [SMulCommClass B Cᵐᵒᵖ N]
  [MulAction A Q] [MulAction Cᵐᵒᵖ Q] [SMulCommClass A Cᵐᵒᵖ Q]

/-- A balanced pairing of an `A`-`B`-biset `M` and a `B`-`C`-biset `N` with values in an
`A`-`C`-biset `Q`. -/
structure BisetPairing where
  /-- The pairing. -/
  pair : M → N → Q
  /-- It is compatible with the action of `A`. -/
  pair_smul_left : ∀ (a : A) m n, pair (a • m) n = a • pair m n
  /-- It is balanced over `B`. -/
  pair_smul_mid : ∀ (b : B) m n, pair (op b • m) n = pair m (b • n)
  /-- It is compatible with the action of `C`. -/
  pair_smul_right : ∀ (c : C) m n, pair m (op c • n) = op c • pair m n

namespace BisetPairing

variable {A B C M N Q} (μ : BisetPairing A B C M N Q)

/-- The map from the balanced product that a balanced pairing induces. -/
def lift : Balanced B M N → Q :=
  Quot.lift (fun s => μ.pair s.1 s.2) fun s s' ⟨b, h₁, h₂⟩ => by
    rw [← h₂, ← μ.pair_smul_mid, h₁]

variable (A B C M N Q) in
/-- The hom-types of the category of a pairing. -/
abbrev Hom : Collage → Collage → Type
  | .left, .left => A
  | .left, .middle => M
  | .left, .right => Q
  | .middle, .middle => B
  | .middle, .right => N
  | .right, .right => C
  | _, _ => PEmpty

/-- The composition of the category of a pairing: the products, the actions and the pairing. -/
def comp : {a b c : Collage} → Hom A B C M N Q a b → Hom A B C M N Q b c → Hom A B C M N Q a c
  | .left, .left, .left, a, a' => (a * a' : A)
  | .left, .left, .middle, a, m => (a • m : M)
  | .left, .left, .right, a, q => (a • q : Q)
  | .left, .middle, .left, _, f => f.elim
  | .left, .middle, .middle, m, b => (op (show B from b) • m : M)
  | .left, .middle, .right, m, n => μ.pair m n
  | .left, .right, .left, _, f => f.elim
  | .left, .right, .middle, _, f => f.elim
  | .left, .right, .right, q, c => (op (show C from c) • q : Q)
  | .middle, .left, _, f, _ => f.elim
  | .middle, .middle, .left, _, f => f.elim
  | .middle, .middle, .middle, b, b' => (b * b' : B)
  | .middle, .middle, .right, b, n => (b • n : N)
  | .middle, .right, .left, _, f => f.elim
  | .middle, .right, .middle, _, f => f.elim
  | .middle, .right, .right, n, c => (op (show C from c) • n : N)
  | .right, .left, _, f, _ => f.elim
  | .right, .middle, _, f, _ => f.elim
  | .right, .right, .left, _, f => f.elim
  | .right, .right, .middle, _, f => f.elim
  | .right, .right, .right, c, c' => (c * c' : C)

variable (A B C) in
/-- The identities of the category of a pairing. -/
def id : (a : Collage) → Hom A B C M N Q a a
  | .left => (1 : A)
  | .middle => (1 : B)
  | .right => (1 : C)

/-- The category with three objects and the hom-types `A`, `M`, `Q`, `B`, `N`, `C`. -/
@[reducible] def category : Category.{0} Collage where
  Hom := Hom A B C M N Q
  id := id A B C
  comp f g := μ.comp f g
  id_comp {a b} f := by
    cases a <;> cases b <;> first
      | exact f.elim
      | exact one_mul _
      | exact one_smul A (show M from f)
      | exact one_smul A (show Q from f)
      | exact one_smul B (show N from f)
  comp_id {a b} f := by
    cases a <;> cases b <;> first
      | exact f.elim
      | exact mul_one _
      | exact one_smul Bᵐᵒᵖ (show M from f)
      | exact one_smul Cᵐᵒᵖ (show Q from f)
      | exact one_smul Cᵐᵒᵖ (show N from f)
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;> first
      | exact f.elim
      | exact g.elim
      | exact h.elim
      | exact mul_assoc _ _ _
      | exact mul_smul (show A from f) (show A from g) (show M from h)
      | exact mul_smul (show A from f) (show A from g) (show Q from h)
      | exact mul_smul (show B from f) (show B from g) (show N from h)
      | exact (smul_comm (show A from f) (op (show B from h)) (show M from g)).symm
      | exact (smul_comm (show A from f) (op (show C from h)) (show Q from g)).symm
      | exact (smul_comm (show B from f) (op (show C from h)) (show N from g)).symm
      | exact μ.pair_smul_left _ _ _
      | exact μ.pair_smul_mid _ _ _
      | exact (μ.pair_smul_right _ _ _).symm
      | exact (mul_smul (op (show B from h)) (op (show B from g)) (show M from f)).symm
      | exact (mul_smul (op (show C from h)) (op (show C from g)) (show N from f)).symm
      | exact (mul_smul (op (show C from h)) (op (show C from g)) (show Q from f)).symm

/-- The algebra over the objects over `[2]` of a balanced pairing: it has the values `A`, `B`, `C`
at `(0, 0)`, `(1, 1)`, `(2, 2)`, and `M`, `N`, `Q` at `(0, 1)`, `(1, 2)`, `(0, 2)`. -/
def alg : NDelta.over.{1} DeltaN.two ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  @overAlg Collage μ.category DeltaN.two ![.left, .middle, .right]

/-- The algebra of a balanced pairing is an algebra. -/
theorem isDeltaAlg_alg :
    IsDeltaAlg (NDelta.overProj DeltaN.two) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) μ.alg :=
  @isDeltaAlg_overAlg Collage μ.category DeltaN.two ![.left, .middle, .right]

/-- **The algebra of a balanced pairing is composite** exactly when the pairing makes its target
the balanced product. -/
theorem isComposite_alg_iff :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two μ.alg ↔
      Function.Bijective μ.lift := by
  let _ := μ.category
  refine (isComposite_overAlg_iff (K := Collage) ![.left, .middle, .right]).trans ?_
  refine ⟨fun ⟨hs, hi⟩ => ⟨?_, fun q => ?_⟩, fun ⟨hi, hs⟩ => ⟨fun q => ?_, fun m m' n n' h => ?_⟩⟩
  · rintro ⟨m, n⟩ ⟨m', n'⟩ h
    exact Quot.eq.2 (hi m m' n n' h)
  · obtain ⟨m, n, h⟩ := hs q
    exact ⟨Quot.mk _ (m, n), h⟩
  · obtain ⟨⟨m, n⟩, h⟩ := hs q
    exact ⟨m, n, h⟩
  · exact Quot.eq.1 (hi (a₁ := Quot.mk _ (m, n)) (a₂ := Quot.mk _ (m', n')) h)

open Simplicial in
/-- The values of the algebra of a balanced pairing at the six intervals of `[2]`. -/
theorem alg_value (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) :
    nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (Opposite.op ⦋0⦌)
      (μ.alg.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (Opposite.op (Over.mk ξ))))) =
      TypeProd.single.obj (Hom A B C M N Q
        (![.left, .middle, .right] ((ξ 0).toOrderHom (0 : Fin 2)))
        (![.left, .middle, .right] ((ξ 0).toOrderHom (1 : Fin 2)))) :=
  let _ := μ.category
  overAlg_value (K := Collage) (I := DeltaN.two) ![.left, .middle, .right] ξ

open Simplicial in
/-- If the algebra of a balanced pairing is composite, the target `Q` of the pairing is a relative
tensor product of the bimodules `M` and `N`. -/
theorem exists_isRelativeTensorProduct_of_isComposite
    (h : DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two μ.alg) :
    ∃ x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌,
      IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
        (nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫ μ.alg) x ∧
      nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (Opposite.op ⦋0⦌) x.1) =
        TypeProd.single.obj Q :=
  let _ := μ.category
  CompositeChains.exists_isRelativeTensorProduct_of_isComposite (K := Collage)
    ![.left, .middle, .right] h

end BisetPairing

section Balanced

/-- The balanced product of two bisets has the action of `A` on the first factor. -/
instance balancedLeftAction : MulAction A (Balanced B M N) where
  smul a := Quot.map (fun s => (a • s.1, s.2)) fun s s' ⟨b, h₁, h₂⟩ =>
    ⟨b, (smul_comm a (op b) s.1).symm.trans (congrArg (a • ·) h₁), h₂⟩
  one_smul := by
    rintro ⟨m, n⟩
    exact congrArg (Balanced.mk B M N · n) (one_smul A m)
  mul_smul := by
    rintro a a' ⟨m, n⟩
    exact congrArg (Balanced.mk B M N · n) (mul_smul a a' m)

/-- The balanced product of two bisets has the action of `C` on the second factor. -/
instance balancedRightAction : MulAction Cᵐᵒᵖ (Balanced B M N) where
  smul c := Quot.map (fun s => (s.1, c • s.2)) fun s s' ⟨b, h₁, h₂⟩ =>
    ⟨b, h₁, (smul_comm b c s'.2).trans (congrArg (c • ·) h₂)⟩
  one_smul := by
    rintro ⟨m, n⟩
    exact congrArg (Balanced.mk B M N m) (one_smul Cᵐᵒᵖ n)
  mul_smul := by
    rintro c c' ⟨m, n⟩
    exact congrArg (Balanced.mk B M N m) (mul_smul c c' n)

/-- The two actions on the balanced product commute. -/
instance balancedSMulCommClass : SMulCommClass A Cᵐᵒᵖ (Balanced B M N) where
  smul_comm := by
    rintro a c ⟨m, n⟩
    rfl

/-- The balanced pairing of two bisets with values in their balanced product. -/
def balancedPairing : BisetPairing A B C M N (Balanced B M N) where
  pair := Balanced.mk B M N
  pair_smul_left _ _ _ := rfl
  pair_smul_mid b m n := balanced_mk_smul B M N b m n
  pair_smul_right _ _ _ := rfl

/-- **The balanced product gives a composite algebra.**  In the types with the cartesian product
let `A`, `B`, `C` be monoids, `M` an `A`-`B`-biset and `N` a `B`-`C`-biset.  The algebra over the
objects over `[2]` with the values `M` at `(0, 1)`, `N` at `(1, 2)` and the balanced product
`M ×_B N` at `(0, 2)` is composite. -/
theorem isComposite_alg_balancedPairing :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
      (balancedPairing A B C M N).alg := by
  refine (balancedPairing A B C M N).isComposite_alg_iff.2 ?_
  have h : (balancedPairing A B C M N).lift = _root_.id := funext fun z => by
    obtain ⟨m, n⟩ := z
    rfl
  rw [h]
  exact Function.bijective_id

end Balanced

end FurtherNotions.CompositeChains
