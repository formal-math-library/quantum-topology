import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Characters

/-!
# The forgetful functor of the representations of the grading group

A group element acts on the representations of the grading group of graded 2-vector spaces, which
is a monoidal automorphism of their forgetful functor.  On a character it is the value.

## Main definitions

* `HigherFusion.GradedString.forget L G`: the forgetful functor.
* `HigherFusion.GradedString.graded L G`: 2-vector spaces graded by `G`, with the central functor
  from its representations.
* `HigherFusion.GradedString.actIso L h`: the action of `h`.
-/

open CategoryTheory ShortProofs ShortProofs.GradedPaths

noncomputable section

namespace HigherFusion.GradedString

/-- The forgetful functor from the representations of `G`. -/
abbrev forget (L G : Type) [Field L] [Group G] : Action (UnitEnd L G) G ⥤ UnitEnd L G :=
  Action.forget (UnitEnd L G) G

/-- 2-vector spaces graded by `G`, with the central functor from its representations. -/
abbrev graded (L G : Type) [Field L] [Group G] :
    CentralCat.{0, 0} L (Fin 1) (Action (UnitEnd L G) G) :=
  ⟨gray L G, repCentral L G⟩

variable (L : Type) {G : Type} [Field L] [Group G]

/-- The action of `h`, as an automorphism of the forgetful functor. -/
def actIso (h : G) : forget L G ≅ forget L G :=
  NatIso.ofComponents (fun e => e.ρAut h) fun f => (f.comm h).symm

instance isMonoidal_actIso (h : G) : NatTrans.IsMonoidal (actIso L h).hom where
  unit := (Category.id_comp _).trans rfl
  tensor _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- A group element acts on a character by its value. -/
theorem mat_characterAction (χ : G →* Lˣ) (a : G) :
    mat (X := unitSpace L G) (Y := unitSpace L G) ((characterAction (k := L) χ).ρ a)
      ([], []) ([], []) = (χ a : L) := by
  change (χ a : L) * mat (𝟙 (𝟙 (unitSpace L G))) ([], []) ([], []) = _
  rw [mat_id_nil, mul_one]

end HigherFusion.GradedString
