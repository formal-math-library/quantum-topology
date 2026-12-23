import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver
import Canon.Lemmas.LanglandsStatement.RightAdjointOn

/-!
# Right adjoints on parts of families, relative to a base

A map of coCartesian fibrations with right adjoints on the fibres has a right adjoint relative to
the base and to a further map out of the target, such as the one that keeps scalars.  It is a
right adjoint on the values of every functor, in the sense used for global sections, and it keeps
a coCartesian edge where base change holds.

## Main results

* `LanglandsSpectral.exists_rightAdjointOn_of_fibres`: the relative right adjoint.
* `LanglandsSpectral.isCoCartesianEdge_map_rightAdjoint`: base change gives coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **A right adjoint relative to a base on the values of every functor.**  A map `F` over `B` of
coCartesian fibrations over `S` that preserves coCartesian edges and has right adjoints on the
fibres, with counits invertible in `B`, has a right adjoint `G` over `B`, and for every `T` the
functor `T ≫ G` gives values of a right adjoint of `F` on those of `T`. -/
theorem exists_rightAdjointOn_of_fibres {M N : SSet.QCat.{u}} {B S : SSet.{u}}
    [Quasicategory B] [Quasicategory S] {r : N.obj ⟶ B} {ρ : B ⟶ S} [InnerFibration r]
    {p : M.obj ⟶ S} {q : N.obj ⟶ S} (F : M ⟶ N) (hr : r ≫ ρ = q) (hFq : F.hom ≫ q = p)
    (hm : InfinityCat.IsIsofibration (F.hom ≫ r))
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩)
      (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G),
      ∀ y, IsInvertibleEdge
        (((MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map r)) :
    ∃ (G : N ⟶ M) (_ : InfinityCat.Adjunction F G), G.hom ≫ F.hom ≫ r = r ∧ G.hom ≫ p = q ∧
      ∀ {K : SSet.{u}} (T : K ⟶ N.obj),
        LanglandsStatement.IsRightAdjointOn F.hom T (T ≫ G.hom) := by
  obtain ⟨G, adj, hadj⟩ := exists_adjunction_isOver_of_fibres F hr hFq hm hp hq hF hfib
  refine ⟨G, adj, hadj.2.1, ?_, fun T =>
    (LanglandsStatement.isRightAdjointOn_iff adj T _).2 (areNaturallyEquivalent_refl _)⟩
  rw [← hFq, ← hr, ← Category.assoc F.hom, ← Category.assoc G.hom, hadj.2.1]

/-- **Base change gives coCartesian edges.**  Let `G` be right adjoint to `F`, `e : x ⟶ y` an
edge and `e' : G x ⟶ z` a coCartesian one.  If an arrow `c : F z ⟶ y` through which the counit
followed by `e` factors after `F e'` is final among arrows from values of `F` to `y`, then `G e`
is coCartesian. -/
theorem isCoCartesianEdge_map_rightAdjoint {D : Type u} [Category.{0} D] {M N : SSet.QCat.{u}}
    {F : M ⟶ N} {G : N ⟶ M} (adj : InfinityCat.Adjunction F G) {p : M.obj ⟶ nerve D}
    (hp : InnerFibration p) {x y : N.obj _⦋0⦌} (e : Edge x y) {z : M.obj _⦋0⦌}
    (e' : Edge (G.hom.app _ x) z) (he' : IsCoCartesianEdge p e'.edge)
    (c : Edge (F.hom.app _ z) y)
    (hc : HomotopyCategory.homMk (e'.map F.hom).toTruncated ≫
        HomotopyCategory.homMk c.toTruncated =
      HomotopyCategory.homMk (adj.counitArrow x).toTruncated ≫
        HomotopyCategory.homMk e.toTruncated)
    (hfin : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge c))) :
    IsCoCartesianEdge p (G.hom.app _ e.edge) := by
  let A := adj.homotopyCategoryAdjunction
  have hiso := (adj.isStronglyFinal_pointOfEdge_iff c).1 hfin
  obtain ⟨m₀, hm₀⟩ := TwoCells.exists_homMk_eq (A.homEquiv (HomotopyCategory.mk z)
    (HomotopyCategory.mk y) (HomotopyCategory.homMk c.toTruncated))
  let m : Edge z (G.hom.app _ y) := m₀
  have hm : HomotopyCategory.homMk m.toTruncated = _ := hm₀
  rw [← hm₀] at hiso
  have hmi : M.obj.IsInvertibleEdge m.edge := (isInvertibleEdge_iff_isIso_homMk m).2 hiso
  have hx : A.homEquiv (HomotopyCategory.mk (G.hom.app _ x)) (HomotopyCategory.mk x)
      (HomotopyCategory.homMk (adj.counitArrow x).toTruncated) = 𝟙 _ := by
    refine (adj.homEquiv_eq_homMk (Edge.id (G.hom.app _ x)) ?_).trans (HomotopyCategory.homMk_id _)
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _)
    exact (congrArg (fun d => HomotopyCategory.homMk d)
      (Truncated.Edge.ext (Edge.map_id (G.hom.app _ x) F.hom ▸ rfl))).trans
        (HomotopyCategory.homMk_id _)
  have key : HomotopyCategory.homMk e'.toTruncated ≫ HomotopyCategory.homMk m.toTruncated =
      HomotopyCategory.homMk (e.map G.hom).toTruncated := by
    refine (congrArg (_ ≫ ·) hm).trans ((A.homEquiv_naturality_left _ _).symm.trans ?_)
    refine (congrArg (A.homEquiv _ _) hc).trans ?_
    refine (A.homEquiv_naturality_right _ _).trans ?_
    exact (congrArg (· ≫ _) hx).trans (Category.id_comp _)
  exact IsCoCartesianEdge.comp_of_homMk_eq hp key he'
    (isCoCartesianEdge_of_isInvertibleEdge hp m hmi)

end LanglandsSpectral

end
