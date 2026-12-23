import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent

/-!
# The parameters in the functions on a disc

The algebra of parameters maps to the functions on a disc as algebras over the ground field, and
without punctures these functions are complete for the ideal of the graphs.

## Main results

* `LanglandsTheory.baseHom_algebraMap`
* `LanglandsTheory.isAdicComplete_graphsFunctionsIdeal`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
  LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The functions on the base go through those on the test scheme. -/
theorem appTop_discTestMap {ι : Type u} [Fintype ι] {S : Over (Spec (CommRingCat.of k))}
    (x : ι → (S ⟶ X)) : S.hom.appTop ≫ PuncturedDiscData.discTestMap x = discBaseMap x := by
  refine limit.hom_ext fun n => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (PuncturedDiscData.discTestMap_π x n)).trans
    (Eq.trans ?_ (discBaseMap_π x n).symm))
  refine (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop ?_)
  exact Category.assoc _ _ _

omit [IsAlgClosed k] in
/-- The parameters act through the ground field. -/
theorem baseHom_algebraMap (c : k) :
    D.baseHom (algebraMap k D.algebra c) =
      algebraMap k (PuncturedDiscData.functionsFunctor.obj D : Type u) c := by
  have h₁ := congrArg (fun φ => φ.hom c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k D.algebra)))
  have h₂ := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
    (appTop_discTestMap D.tuple)
  refine congrArg (toPuncturedAt D.tuple D.puncturedLabels).hom ?_
  exact (congrArg (PuncturedDiscData.discTestMap D.tuple).hom h₁).trans h₂

omit [IsAlgClosed k] in
/-- The functions on the disc are complete for the ideal of the graphs. -/
theorem isAdicComplete_graphsFunctionsIdeal (hD : D.punctured = ∅) :
    IsAdicComplete (graphsFunctionsIdeal D) (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
  (IsAdicComplete.congr_ringEquiv (discKer D.tuple 0)
    (RingEquiv.ofBijective (toPuncturedAt D.tuple D.puncturedLabels).hom
      (bijective_toPuncturedAt hD))).2 (isAdicComplete_discKer D.tuple)

end LanglandsTheory
