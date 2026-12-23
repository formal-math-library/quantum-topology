import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Diagrams with an initial value at a new least element

Let `P` be a preorder.  A diagram on the nerve of `P` extends to the nerve of `P` with a new least
element, with any given initial object as its value there.

## Main results

* `InfinityCat.exists_extension_withBot`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P : Type u} [Preorder P]

/-- The inclusion of a preorder into the preorder with a new least element, on nerves. -/
def toWithBot (P : Type u) [Preorder P] : nerve P ⟶ nerve (WithBot P) :=
  nerveMap (Monotone.functor (f := WithBot.some) WithBot.coe_mono)

/-- The simplices of the nerve that have no vertex or all vertices at the new least element. -/
def bottomPart (P : Type u) [Preorder P] : (nerve (WithBot P)).Subcomplex where
  obj _ := {σ | (∀ i, σ.obj i ≠ ⊥) ∨ ∀ i, σ.obj i = ⊥}
  map φ _ hσ := hσ.imp (fun h i ↦ h (φ.unop.toOrderHom i)) fun h i ↦ h (φ.unop.toOrderHom i)

/-- The part of a simplex without the new least element. -/
noncomputable def unbotSimplex {m : SimplexCategoryᵒᵖ} (σ : (nerve (WithBot P)).obj m)
    (h : ∀ i, σ.obj i ≠ ⊥) : (nerve P).obj m :=
  Monotone.functor (f := fun i ↦ (σ.obj i).unbot (h i)) fun _ _ hij ↦
    (WithBot.unbot_le_unbot_iff _ _).2 (leOfHom (σ.map (homOfLE hij)))

open scoped Classical in
/-- A diagram on `P` together with a value at the new least element. -/
noncomputable def bottomDiagram (G : nerve P ⟶ C) (z : C _⦋0⦌) :
    (bottomPart P : SSet.{u}) ⟶ C where
  app m := ↾fun σ ↦ if h : ∀ i, σ.1.obj i ≠ ⊥ then G.app m (unbotSimplex σ.1 h)
    else (const z : (bottomPart P : SSet.{u}) ⟶ C).app m σ
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    by_cases h : ∀ i, σ.1.obj i ≠ ⊥
    · have h' : ∀ i, ((bottomPart P : SSet.{u}).map φ σ).1.obj i ≠ ⊥ := fun i ↦
        h (φ.unop.toOrderHom i)
      refine (dif_pos h').trans (Eq.trans ?_ (congrArg (C.map φ) (dif_pos h)).symm)
      exact NatTrans.naturality_apply G φ (unbotSimplex σ.1 h)
    · have h' : ¬ ∀ i, ((bottomPart P : SSet.{u}).map φ σ).1.obj i ≠ ⊥ := fun h' ↦
        h' 0 (σ.2.resolve_left h _)
      refine (dif_neg h').trans (Eq.trans ?_ (congrArg (C.map φ) (dif_neg h)).symm)
      exact NatTrans.naturality_apply (const z : (bottomPart P : SSet.{u}) ⟶ C) φ σ

/-- **A diagram on a preorder extends to the preorder with a new least element**, with any given
initial object as its value there. -/
theorem exists_extension_withBot (G : nerve P ⟶ C) {z : C _⦋0⦌} (hz : IsStronglyInitial z) :
    ∃ Z : nerve (WithBot P) ⟶ C, toWithBot P ≫ Z = G ∧
      Z.app (op ⦋0⦌) (nerveEquiv.symm ⊥) = z := by
  have hA : ∀ b : (nerve (WithBot P)) _⦋0⦌, b ∈ (bottomPart P).obj (op ⦋0⦌) := fun b ↦ by
    by_cases h : b.obj 0 = ⊥
    · exact Or.inr fun i ↦ by rwa [Subsingleton.elim (α := Fin 1) i 0]
    · exact Or.inl fun i ↦ by rwa [Subsingleton.elim (α := Fin 1) i 0]
  have hbot : ∀ b : (nerve (WithBot P)) _⦋0⦌, b.obj 0 = ⊥ →
      (bottomDiagram G z).app _ ⟨b, hA b⟩ = z := fun b hb ↦
    (dif_neg fun h ↦ h 0 hb).trans (const_app_vertex z _)
  obtain ⟨Z, hZ⟩ := hz.exists_extension (bottomPart P) hA (bottomDiagram G z) fun n b _ hb ↦ by
    refine hbot _ ?_
    by_contra h0
    refine hb (Or.inl fun i hi ↦ ?_)
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h0
    exact WithBot.not_coe_le_bot a (ha.le.trans ((leOfHom (b.map (homOfLE (Fin.zero_le i)))).trans
      hi.le))
  refine ⟨Z, ?_, ?_⟩
  · let j : nerve P ⟶ (bottomPart P : SSet.{u}) :=
      Subcomplex.lift (toWithBot P) (by
        rintro m _ ⟨σ, rfl⟩
        exact Or.inl fun i ↦ WithBot.coe_ne_bot)
    have hj : toWithBot P = j ≫ (bottomPart P).ι := (Subcomplex.lift_ι _ _).symm
    rw [hj, Category.assoc, hZ]
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    exact dif_pos fun i ↦ WithBot.coe_ne_bot
  · exact (congrArg (fun f : (bottomPart P : SSet.{u}) ⟶ C ↦ f.app _ ⟨_, hA _⟩) hZ).trans
      (hbot _ rfl)

end InfinityCat
