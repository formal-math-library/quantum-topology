import Canon.Lemmas.FurtherProofs.MultifusionClassification.EquivariantFunctor

/-!
# Positive slices of an equivariant functor

A free involution of the identity functor of a category `Q` pairs the morphisms of `Q`, and a sign
chooses one in each pair. The chosen morphisms from an object of `Q` to the values of a functor are
the objects of a slice, which is the slice of the quotients by the involutions.

## Main definitions

* `FurtherProofs.MultifusionClassification.Sign τ`: a choice in each pair of morphisms.
* `FurtherProofs.MultifusionClassification.PositiveSlice s p a`: the chosen morphisms from `a` to
  the values of `p`.
* `FurtherProofs.MultifusionClassification.EquivariantFunctor.restrict`: restriction along an
  equivariant functor.
-/

universe v v' v'' w w' w''

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- A sign of the morphisms, which an involution changes and which is positive on identities. -/
structure Sign {Q : Type w} [Category.{v} Q] (τ : IdInvolution Q) where
  /-- The sign of a morphism. -/
  sign {x y : Q} (f : x ⟶ y) : Parity.{max w v}
  sign_pow {x y : Q} (f : x ⟶ y) (z : Parity.{max w v}) : sign (f ≫ τ.pow z y) = sign f * z
  sign_id (x : Q) : sign (𝟙 x) = 1

open Classical in
/-- A free involution has a sign. -/
theorem nonempty_sign {Q : Type w} [Category.{v} Q] {τ : IdInvolution Q}
    (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) : Nonempty (Sign τ) := by
  obtain ⟨ε, hε, hε', h2⟩ : ∃ ε : Parity.{max w v}, ε ≠ 1 ∧ (∀ z, z = 1 ∨ z = ε) ∧ ε * ε = 1 := by
    refine ⟨ULift.up (Multiplicative.ofAdd 1), fun h => absurd (congrArg ULift.down h) (by decide),
      fun ⟨z⟩ => ?_, ULift.ext _ _ (by decide)⟩
    have h : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
      unfold Multiplicative; decide
    exact (h z).imp (congrArg ULift.up) (congrArg ULift.up)
  have hτε (y : Q) : τ.pow ε y = τ.app y := if_neg hε
  let r {x y : Q} (f g : x ⟶ y) : Prop := g = f ∨ g = f ≫ τ.app y
  have hr {x y : Q} (f : x ⟶ y) : (f ≫ τ.app y) ≫ τ.app y = f := by
    rw [Category.assoc, τ.square, Category.comp_id]
  have he {x y : Q} : Equivalence (r (x := x) (y := y)) :=
    ⟨fun f => .inl rfl, fun {f g} h => by
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr (hr f).symm, fun {f g k} h h' => by
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl (hr f)⟩
  let c {x y : Q} (f : x ⟶ y) : x ⟶ y := Quotient.out (s := ⟨r, he⟩) (Quotient.mk _ f)
  have hc {x y : Q} (f : x ⟶ y) : f = c f ∨ f = c f ≫ τ.app y :=
    Quotient.exact (s := ⟨r, he⟩) (Quotient.out_eq _)
  have hc' {x y : Q} (f : x ⟶ y) : c (f ≫ τ.app y) = c f :=
    congrArg Quotient.out (Quotient.sound (s := ⟨r, he⟩) (.inr (hr f).symm))
  let t {x y : Q} (f : x ⟶ y) : Parity.{max w v} := if f = c f then 1 else ε
  have ht {x y : Q} (f : x ⟶ y) : t (f ≫ τ.app y) = t f * ε := by
    rcases hc f with h | h
    · have h3 : f ≫ τ.app y ≠ c (f ≫ τ.app y) := fun h' => hτ f (h'.trans ((hc' f).trans h.symm))
      exact (if_neg h3).trans ((one_mul ε).symm.trans (congrArg (· * ε) (if_pos h).symm))
    · have h3 : f ≠ c f := fun h' => hτ (c f) (h.symm.trans h')
      have h4 : f ≫ τ.app y = c (f ≫ τ.app y) :=
        (congrArg (· ≫ τ.app y) h).trans ((hr _).trans (hc' f).symm)
      exact (if_pos h4).trans (h2.symm.trans (congrArg (· * ε) (if_neg h3).symm))
  refine ⟨{ sign := fun {x y} f => t f * t (𝟙 x), sign_pow := fun {x y} f z => ?_,
            sign_id := fun x => ?_ }⟩
  · rcases hε' z with rfl | rfl
    · rw [τ.pow_one, Category.comp_id, mul_one]
    · rw [hτε, ht, mul_right_comm]
  · rcases hε' (t (𝟙 x)) with h | h <;> rw [h]
    · exact one_mul 1
    · exact h2

variable {Q : Type w} [Category.{v} Q] {τ : IdInvolution Q} (s : Sign τ) {P : Type w'}
  [Category.{v'} P] (p : P ⥤ Q)

/-- The positive morphisms from an object to the values of a functor. -/
structure PositiveSlice (a : Q) where
  /-- The object of the source. -/
  right : P
  /-- The morphism to its value. -/
  hom : a ⟶ p.obj right
  sign_hom : s.sign hom = 1

instance (a : Q) : Category.{v'} (PositiveSlice s p a) where
  Hom x y := {f : x.right ⟶ y.right // x.hom ≫ p.map f = y.hom}
  id x := ⟨𝟙 x.right, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [p.map_comp, ← Category.assoc, f.2, g.2]⟩

/-- Equivariant functors are restricted along equivariant functors. -/
def EquivariantFunctor.restrict {σ : IdInvolution P} {V : Type w''} [Category.{v''} V]
    (θ : IdInvolution V) (hp : ∀ x, p.map (σ.app x) = τ.app (p.obj x)) :
    EquivariantFunctor τ θ ⥤ EquivariantFunctor σ θ :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft P Q V).obj p) fun F x =>
    (congrArg F.obj.map (hp x)).trans (F.property (p.obj x))

end FurtherProofs.MultifusionClassification
