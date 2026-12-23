import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# CoCartesian edges under natural equivalences and equivalences over the base

Maps that are naturally equivalent over the base carry the same edges to coCartesian edges.  Over
the nerve of a category an equivalence over the base reflects coCartesian edges.

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.isCoCartesianEdge_app_iff`;
* `InfinityCat.IsEquivalenceOver.isCoCartesianEdge_of_app`.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Maps that are naturally equivalent over the base carry the same edges to coCartesian edges. -/
theorem AreNaturallyEquivalentOver.isCoCartesianEdge_app_iff {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {F G : K ⟶ X} (h : AreNaturallyEquivalentOver p F G)
    (e : K _⦋1⦌) : IsCoCartesianEdge p (F.app _ e) ↔ IsCoCartesianEdge p (G.app _ e) := by
  obtain ⟨H, hH, h₀, h₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  have := Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hp H _ hH.comp_eq hH.component e
  rwa [h₀, h₁] at this

/-- An equivalence over the nerve of a category reflects coCartesian edges. -/
theorem IsEquivalenceOver.isCoCartesianEdge_of_app {D : Type (max v w)} [Category.{v} D]
    {X Y : SSet.{max v w}} [Quasicategory X] [Quasicategory Y] {p : X ⟶ nerve D}
    {q : Y ⟶ nerve D} {f : X ⟶ Y} (hf : IsEquivalenceOver p q f) (hp : IsCoCartesianFibration p)
    {e : X _⦋1⦌} (he : IsCoCartesianEdge q (f.app _ e)) : IsCoCartesianEdge p e := by
  obtain ⟨hfp, g, hg, hfg, hgf⟩ := hf
  have hg' : IsEquivalence g :=
    ⟨inferInstance, inferInstance, f, hgf.areNaturallyEquivalent.symm,
      hfg.areNaturallyEquivalent.symm⟩
  have h := hg'.isCoCartesianEdge_app (p := p) (p' := q)
    (fun x => eqToIso (congrArg nerveEquiv (ConcreteCategory.congr_hom
      (NatTrans.congr_app hg.symm _) x)))
    (fun {x y} d => by subst hg; exact (Category.comp_id _).trans (Category.id_comp _).symm) he
  exact (hfg.isCoCartesianEdge_app_iff hp e).2 h

end InfinityCat
