import Canon.Lemmas.SatakeTheory.Tori.Localisation.Reading

/-!
# Sections given by points, along a constant functor

Along a constant functor to a category of operators whose value has one position, the points over
the images of operations are those over the identity of the value.  A section read at them is the
same everywhere.

## Main definitions and results

* `FurtherNotions.constantPoints`: the points over the identity.
* `FurtherNotions.reading_constant`: the section read at them.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat SatakeTheory

noncomputable section

namespace FurtherNotions

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O} {x : O}
  (e : g = (Functor.const D).obj x) {r : Fin (π.obj x).card} (hr : ∀ s, s = r)
  {B E W K : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)

include hr in
/-- The images of operations under a constant functor are identities. -/
theorem along_const : Operation.along ((Functor.const D).obj x) π =
    (Functor.const _).obj (Operation.identity x r) := by
  refine CategoryTheory.Functor.hext (fun ρ => congrArg (Operation.mk x x (𝟙 x)) (hr ρ.root)) ?_
  rintro ⟨_, _, _, s⟩ ⟨_, _, _, s'⟩ f
  obtain rfl : s = r := hr s
  obtain rfl : s' = s := hr s'
  exact heq_of_eq (Operation.Hom.ext rfl rfl)

/-- **The points over the images of operations** under a constant functor lie over the identity. -/
def constantPoints : imagePoints g ω ⟶ pullback (SSet.const (nerveEquiv.symm
    (Operation.identity x r)) : Δ[0] ⟶ nerve (Operation π)) ω :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _) (by
    subst e
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ pullback.condition)
    exact (congrArg (pullback.fst (nerveMap (Operation.along ((Functor.const D).obj x) π)) ω ≫ ·)
      (congrArg nerveMap (along_const hr))).trans rfl |>.symm)

variable (h : HasOnePosition (g ⋙ π)) {j : pullback (SSet.const (nerveEquiv.symm
    (Operation.identity x r)) : Δ[0] ⟶ nerve (Operation π)) ω ⟶ K}
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

include hj in
/-- They lie over the base. -/
theorem constantPoints_base : (constantPoints e hr ω ≫ j) ≫ a = pullback.snd _ _ ≫ β := by
  rw [Category.assoc, hj, constantPoints, pullback.lift_snd_assoc]

/-- **The sections given by points along a constant functor** are constant. -/
theorem reading_constant :
    reading ω β p a h (constantPoints e hr ω ≫ j) (constantPoints_base e hr ω β a hj) =
      fst _ _ ≫ correspondenceFamily.ofSections hr ω β p a j hj := by
  subst e
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
  refine congrArg (Sigma.mk (constChain x d.unop.len)) (Subtype.ext ?_)
  refine congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm y.1 ≫ sectionsEvaluation p a) ?_
  refine congrArg₂ lift ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) ?_)) rfl
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))

end FurtherNotions

end
