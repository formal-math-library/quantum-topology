import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# The two steps of the construction of free algebras

Let `B` be a category with a class `W` of morphisms, for pointed finite sets the semi-inert
ones.  Free algebras are made in two steps: from the sections over an object `o` to those over
the subcategory `Sub W`, along the stage `Pointed W o`, and from these to all sections, along
`Stage (fun _ ↦ True) W`.  The conditions on sections say that arrows in a class `I`, for pointed
finite sets the inert ones, go to coCartesian edges (Lurie, *Higher algebra*, Section 3.1.3).

## Main definitions

* `InfinityCat.SectionKan.Sub`: the wide subcategory, as the bottom of its stage.
* `InfinityCat.SectionKan.Pointed`: the stage of one object in the subcategory.
* `InfinityCat.SectionKan.isLow`: the part of the stage over `o` and a zero object.
* `InfinityCat.SectionKan.cartesianCondition`: the condition on sections.
* `InfinityCat.SectionKan.restrictSub`: restriction of such sections to the subcategory.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B]

/-- The class of the identities. -/
def identities (A : Type u) [Category.{0} A] : MorphismProperty A := fun a b f ↦
  ∃ h : a = b, f = eqToHom h

instance (A : Type u) [Category.{0} A] : (identities A).IsMultiplicative where
  id_mem _ := ⟨rfl, rfl⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, Category.comp_id _⟩

variable (W : MorphismProperty B) [W.IsMultiplicative]

/-- The wide subcategory of the morphisms in `W`, as the part at time `0` of its stage. -/
abbrev Sub : Type u := Stage.Bottom (fun _ : B ↦ True) W

/-- The inclusion of the subcategory. -/
abbrev subIncl : Sub W ⥤ B := Stage.bottom (fun _ : B ↦ True) W ⋙ Stage.proj _ W

/-- The stage of one object in the subcategory: its object at time `0`, with the identity, and
the subcategory at time `1`. -/
abbrev Pointed (o : B) : Type u :=
  Stage (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))

/-- The objects of the pointed stage over the object `o` and over a zero object `z`. -/
abbrev isLow (o z : B) : ObjectProperty (Pointed W o) := fun a ↦
  (subIncl W).obj a.obj = o ∨ (subIncl W).obj a.obj = z

variable {W} {D : Type u} [Category.{0} D] {X K : SSet.{u}}

/-- The sections that send the edges over `I` to coCartesian edges. -/
def cartesianCondition (p : X ⟶ nerve D) (u : K ⟶ nerve D) (I : MorphismProperty D) :
    Set (((ihom K).obj X) _⦋0⦌) :=
  {s | ∀ e : K _⦋1⦌, I (ComposableArrows.hom (u.app _ e)) →
    IsCoCartesianEdge p (((homVertexEquiv K X).symm s).app _ e)}

/-- Restricted sections satisfy the condition. -/
theorem pre_mem_cartesianCondition {K' : SSet.{u}} (a : K' ⟶ K) {p : X ⟶ nerve D}
    {u : K ⟶ nerve D} {u' : K' ⟶ nerve D} {I : MorphismProperty D} (h : a ≫ u = u')
    {s : ((ihom K).obj X) _⦋0⦌} (hs : s ∈ cartesianCondition p u I) :
    ((MonoidalClosed.pre a).app X).app _ s ∈ cartesianCondition p u' I := by
  subst h
  intro e he
  rw [homVertexEquiv_symm_pre_app]
  exact hs (a.app _ e) he

variable (W) in
/-- Restriction of the sections with coCartesian images of the arrows in `I` to the
subcategory. -/
noncomputable abbrev restrictSub (p : X ⟶ nerve B) (I : MorphismProperty B) :
    (fullSections p (𝟙 (nerve B)) (cartesianCondition p (𝟙 (nerve B)) I) : SSet.{u}) ⟶
      (fullSections p (nerveMap (subIncl W))
        (cartesianCondition p (nerveMap (subIncl W)) I) : SSet.{u}) :=
  restrict (nerveMap (subIncl W)) (Category.comp_id _)
    fun _ hs _ ↦ pre_mem_cartesianCondition _ (Category.comp_id _) hs

end InfinityCat.SectionKan
