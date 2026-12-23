/-
Existence of lifts between charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart

/-!
# Lifts between charts

A 1-morphism between the objects of two charts and a functor between their shapes form a lift as
soon as they act in the same way on the legs up to isomorphism, and every 1-morphism has a lift.

## Main definitions and results

* `HigherFusion.Chart.liftOfLegs`: a lift from isomorphisms on the legs.
* `HigherFusion.Chart.exists_lift`: every 1-morphism has a lift.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]

namespace Chart

variable {X : G → D} {A B : Chart k X}

instance (g : G) : (A.eval g).Linear k := inferInstanceAs ((realisation _).Linear k)

variable [LocallyLinear k D] {f : A.obj ⟶ B.obj} {φ : A.shape ⟶ B.shape}

/-- Isomorphisms on the legs extend to a natural agreement of the two actions. -/
theorem exists_natIso
    (t : ∀ x, Nonempty (A.legs.leg x ≫ f ≅ (B.eval _).obj (single (pointPlace x rfl) ≫ φ)))
    (g : G) : Nonempty (A.eval g ⋙ postcomp (X g) f ≅ postcomp (point g) φ ⋙ B.eval g) := by
  have := postcomp_additive k (X g) f
  have := postcomp_additive k (point g) φ
  have t' : ∀ P : Place (point g) A.shape,
      Nonempty ((A.eval g).obj (single P) ≫ f ≅ (B.eval g).obj (single P ≫ φ)) := by
    intro P
    obtain ⟨⟨⟨⟩, x⟩, h⟩ := P
    change A.shape.deg x = g at h
    subst h
    exact (t x).map fun e => whiskerRightIso (A.evalLeg x) f ≪≫ e
  obtain ⟨τ, -⟩ := exists_natIso_of_additive
    (fun Z => GradedTwoVect.nonempty_decomposition Z)
    (A.eval g ⋙ postcomp (X g) f) (postcomp (point g) φ ⋙ B.eval g) (fun P => (t' P).some)
    fun {P P'} u => by
      change (A.eval g).map u ▷ f ≫ (t' P').some.hom =
        (t' P).some.hom ≫ (B.eval g).map (u ▷ φ)
      by_cases hP : P = P'
      · subst hP
        obtain ⟨c, rfl⟩ := single_scalar P u
        simp [Functor.map_smul, LocallyLinear.smul_whiskerRight]
      · rw [homOrthogonal_single.eq_zero hP u]
        have h0 : (0 : single P ⟶ single P') ▷ φ = 0 := (postcomp _ φ).map_zero _ _
        have h1 : (0 : (A.eval g).obj (single P) ⟶ (A.eval g).obj (single P')) ▷ f = 0 :=
          (postcomp _ f).map_zero _ _
        simp [h0, h1]
  exact ⟨τ⟩

variable (f φ) in
/-- The lift with a given 1-morphism and a given functor of shapes that act alike on the legs. -/
def liftOfLegs
    (t : ∀ x, Nonempty (A.legs.leg x ≫ f ≅ (B.eval _).obj (single (pointPlace x rfl) ≫ φ))) :
    A ⟶ B where
  hom := f
  shape := φ
  sq {g} u := (exists_natIso t g).some.app u
  sq_natural {g _ _} ζ := (exists_natIso t g).some.hom.naturality ζ

@[simp]
theorem liftOfLegs_hom
    (t : ∀ x, Nonempty (A.legs.leg x ≫ f ≅ (B.eval _).obj (single (pointPlace x rfl) ≫ φ))) :
    (liftOfLegs f φ t).hom = f :=
  rfl

@[simp]
theorem liftOfLegs_shape
    (t : ∀ x, Nonempty (A.legs.leg x ≫ f ≅ (B.eval _).obj (single (pointPlace x rfl) ≫ φ))) :
    (liftOfLegs f φ t).shape = φ :=
  rfl

variable (hX : IsSimpleFamily k X)
include hX

variable (f) in
/-- Every 1-morphism between the objects of two charts has a lift. -/
theorem exists_lift : ∃ p : A ⟶ B, p.hom = f := by
  choose w hw using fun x =>
    (B.isEquivalence_eval hX (A.shape.deg x)).essSurj.mem_essImage (A.legs.leg x ≫ f)
  let φ : A.shape ⟶ B.shape :=
    ⟨Σ x, (w x).basis, fun p => p.1, fun p => (w p.1).tgt p.2, fun p => (w p.1).deg_tgt p.2⟩
  have hφ : ∀ x, Nonempty (w x ≅ single (pointPlace x rfl) ≫ φ) := fun x => by
    refine ⟨relabel
      { toFun := fun b => Meet.mk () ⟨x, b⟩ rfl
        invFun := fun p =>
          cast (congrArg (fun y => (w y).basis) (show p.snd.1 = x from p.meet.symm)) p.snd.2
        left_inv := fun b => rfl
        right_inv := fun p => ?_ } (fun b => rfl) fun b => rfl⟩
    obtain ⟨⟨⟨⟩, ⟨y, b⟩⟩, h⟩ := p
    change x = y at h
    subst h
    rfl
  exact ⟨liftOfLegs f φ fun x => ⟨(hw x).some.symm ≪≫ (B.eval _).mapIso (hφ x).some⟩, rfl⟩

end Chart

end HigherFusion

end
