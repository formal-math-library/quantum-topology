/-
Actions of the algebras of walls and of their opposites.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleMap

/-!
# Signed actions

A wall at a line acts on the object of the line by its algebra or, if its sign is negative, by the
opposite algebra.

## Main results

* `FurtherNotions.RTDefect.isSignedAction_act`, `FurtherNotions.RTDefect.braidCommute_act`: the walls at a
  line act on its object, and the actions of different walls commute.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

section Actions

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type w} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- `a` is an action of the algebra `A` or, if the sign `s` is negative, of its opposite. -/
def IsSignedAction (A : Mon B) (s : ℤˣ) {M : B} (a : A.X ⊗ M ⟶ M) : Prop :=
  (s = 1 → IsAction A a) ∧ (s = -1 → IsAction (Mon.braidedOpposite A) a)

variable {A : Mon B} {s : ℤˣ} {M : B} {a : A.X ⊗ M ⟶ M}

/-- The image of a signed action, restricted along a homomorphism of algebras. -/
theorem IsSignedAction.image (h : IsSignedAction A s a) (F : B ⥤ D) [F.Braided] {A' : Mon D}
    (f : A' ⟶ F.mapMon.obj A) : IsSignedAction A' s (f.hom ▷ F.obj M ≫ imageAct F a) :=
  ⟨fun hs => (IsAction.image F (h.1 hs)).restrict f,
    fun hs => (IsAction.image F (h.2 hs)).restrict (oppositeMap F f)⟩

end Actions

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (x : LineLabel P E)

attribute [local instance] regionPivotal

/-- The walls of a line act on its object. -/
theorem isSignedAction_act (i : Fin x.size) :
    IsSignedAction ((wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2).mapMon.obj
      ⟨(x.wall i).1.surface.obj⟩) (x.sign i) (x.act i) := by
  let B := regionRibbon E _ x.isRibbon
  let alg : WallAmong P _ → Mon B.Obj := fun w => ⟨(w.algebra E x.isRibbon).obj⟩
  let A : Mon B.Obj := alg (x.wall i)
  have key : ∀ (s : ℤˣ) (m : ModObj (signedAlgebra B alg (x.wall i, s)).X x.obj)
      (h : A.X ⊗ x.obj = (signedAlgebra B alg (x.wall i, s)).X ⊗ x.obj),
      IsSignedAction A s (eqToHom h ≫ m.smul) := by
    refine fun s m h => ⟨?_, ?_⟩
    · rintro rfl
      exact (congrArg (IsAction A) (Category.id_comp m.smul)).mpr ⟨m.one_smul, m.mul_smul⟩
    · rintro rfl
      exact (congrArg (IsAction (Mon.braidedOpposite A)) (Category.id_comp m.smul)).mpr
        ⟨m.one_smul, m.mul_smul⟩
  exact key _ (x.multimodule.act i rfl) _

/-- The actions of different walls of a line commute. -/
theorem braidCommute_act {i j : Fin x.size} (h : i < j) : BraidCommute (x.act i) (x.act j) := by
  let B := regionRibbon E _ x.isRibbon
  let alg : WallAmong P _ → Mon B.Obj := fun w => ⟨(w.algebra E x.isRibbon).obj⟩
  have key : ∀ (a b : WallAmong P _) (s t : ℤˣ) (m : ModObj (signedAlgebra B alg (a, s)).X x.obj)
      (n : ModObj (signedAlgebra B alg (b, t)).X x.obj)
      (h : (alg a).X ⊗ x.obj = (signedAlgebra B alg (a, s)).X ⊗ x.obj)
      (h' : (alg b).X ⊗ x.obj = (signedAlgebra B alg (b, t)).X ⊗ x.obj),
      BraidCommute m.smul n.smul → BraidCommute (eqToHom h ≫ m.smul) (eqToHom h' ≫ n.smul) := by
    intro a b s t
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      exact fun m n h h' hc => (congrArg₂ BraidCommute (Category.id_comp m.smul)
        (Category.id_comp n.smul)).mpr hc
  exact key _ _ _ _ _ _ _ _ (x.multimodule.act_comm i j h)

variable {D : Type w} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  (F : (regionProduct E (loopRegions x.region)).carrier ⥤ D) [F.Braided]

/-- A braided functor carries the action of a wall to one of its image. -/
theorem isSignedAction_image (i : Fin x.size) {G : (P _ _).carrier ⥤ D} [G.Monoidal]
    (ω : wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2 ⋙ F ≅ G) [NatTrans.IsMonoidal ω.hom] :
    IsSignedAction (G.mapMon.obj ⟨(x.wall i).1.surface.obj⟩) (x.sign i)
      (ω.inv.app _ ▷ _ ≫ Functor.LaxMonoidal.μ F _ x.obj ≫ F.map (x.act i)) := by
  let A : Mon (P _ _).carrier := ⟨(x.wall i).1.surface.obj⟩
  have h := (isSignedAction_act x i).image F
    ((Functor.mapMonNatIso ω).inv.app A ≫ Functor.mapMonCompIso.hom.app A)
  exact (congrArg (fun f => IsSignedAction _ _ (f ▷ _ ≫ _)) (Category.comp_id _)).mp h

/-- The images of the actions of different walls commute. -/
theorem braidCommute_image {i j : Fin x.size} (h : i < j) {X Y : D} (f : X ⟶ F.obj _)
    (g : Y ⟶ F.obj _) :
    BraidCommute (f ▷ _ ≫ Functor.LaxMonoidal.μ F _ x.obj ≫ F.map (x.act i))
      (g ▷ _ ≫ Functor.LaxMonoidal.μ F _ x.obj ≫ F.map (x.act j)) :=
  ((BraidCommute.image F (braidCommute_act x h)).restrict_left f).restrict g

end FurtherNotions.RTDefect

end
