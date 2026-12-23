import Canon.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# CoCartesian edges of the symmetric monoidal ∞-category of manifolds

A morphism of finite families of manifolds gives a coCartesian edge of `MfldOp n` if composition
with it is a homeomorphism from the morphisms over `β` out of its target to the morphisms over the
composite out of its source.

## Main statement

* `Published2.ManifoldCoCartesian.isCoCartesianEdge`.
-/

universe u

open CategoryTheory Opposite Simplicial FactorizationHomology FactorizationHomology.MfldOp
open MonoidalCategory SimplicialCategory

namespace Published2.ManifoldCoCartesian

variable {n : ℕ} {X Y Z : Fam.{u} n}

/-- The morphisms of a simplex of the simplicial set of morphisms, as a continuous map on the
topological simplex. -/
noncomputable abbrev points {d : SimplexCategoryᵒᵖ} :
    (sHom X Y).obj d ≃ C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d

/-- The product of two singular simplices is the singular simplex of pairs. -/
theorem toSSetObjEquiv_μ {A B : TopCat.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (TopCat.toSSet.obj A).obj d) (y : (TopCat.toSSet.obj B).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    (TopCat.toSSetObjEquiv _ d ((Functor.LaxMonoidal.μ TopCat.toSSet A B).app d (x, y)) t :
      (A ⊗ B : TopCat)) = (TopCat.toSSetObjEquiv A d x t, TopCat.toSSetObjEquiv B d y t) := by
  refine Prod.ext ?_ ?_
  · exact congrArg (fun φ => TopCat.toSSetObjEquiv A d (φ.app d (x, y)) t)
      (Functor.Monoidal.μ_fst TopCat.toSSet A B)
  · exact congrArg (fun φ => TopCat.toSSetObjEquiv B d (φ.app d (x, y)) t)
      (Functor.Monoidal.μ_snd TopCat.toSSet A B)

theorem points_sComp {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    points (CoherentNerve.sComp x y) t = points x t ≫ points y t :=
  congrArg (eComp TopCat X Y Z)
    (toSSetObjEquiv_μ (A := TopCat.of (X ⟶ Y)) (B := TopCat.of (Y ⟶ Z)) x y t)

theorem points_constSimplex (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : points (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [Fam.homEquiv'_eq]
  rfl

/-- A simplex of morphisms lies over `β` if all its morphisms have the index map `β`. -/
theorem over_iff {β : (Fam.indexFunctor n).obj X ⟶ (Fam.indexFunctor n).obj Y}
    {d : SimplexCategoryᵒᵖ} {x : (sHom X Y).obj d} :
    CoherentNerve.Over (Fam.indexFunctor n) β x ↔ ∀ t, Fam.Hom.index (points x t) = β := by
  have h (i : Fin (d.unop.len + 1)) : (Fam.indexFunctor n).map ((homEquiv' X Y).symm
      ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) = Fam.Hom.index (points x
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)) := by
    rw [Fam.homEquiv'_symm_eq]
    rfl
  refine ⟨fun hx t => ?_, fun hx i => (h i).trans (hx _)⟩
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  exact (((Fam.isLocallyConstant_hom_index X Y).comp_continuous
    (points x).continuous).apply_eq_of_preconnectedSpace t _).trans ((h 0).symm.trans (hx 0))

/-- A morphism `e : X ⟶ Y` of finite families of manifolds is a coCartesian edge of `MfldOp n` over
the nerve of pointed finite sets if composition with `e` is, for all `Z` and `β`, a homeomorphism
from the morphisms `Y ⟶ Z` over `β` to the morphisms `X ⟶ Z` over the composite of the index map of
`e` and `β`. -/
theorem isCoCartesianEdge (e : X ⟶ Y)
    (h : ∀ (Z : Fam.{u} n) (β : Fin Y.1 → Option (Fin Z.1)),
      ∃ Φ : {g : Y ⟶ Z // Fam.Hom.index g = β} ≃ₜ
        {f : X ⟶ Z // Fam.Hom.index f = fun i => (Fam.Hom.index e i).bind β},
        ∀ g, (Φ g).1 = e ≫ g.1) :
    InfinityCat.IsCoCartesianEdge (proj.{u} n) ((CoherentNerve.ofNerve (Fam.{u} n)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ e)) := by
  have hk (Z : Fam.{u} n) : SSet.KanComplex (sHom X Z) :=
    TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Z))
  refine CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor n)
    (Fam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) e fun Z β d x hx => ?_
  obtain ⟨Φ, hΦ⟩ := h Z β
  have hx' := over_iff.1 hx
  let F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), Y ⟶ Z) :=
    ⟨fun t => (Φ.symm ⟨points x t, hx' t⟩).1, by fun_prop⟩
  have hF (t) : e ≫ F t = points x t :=
    (hΦ _).symm.trans (congrArg Subtype.val (Φ.apply_symm_apply ⟨points x t, hx' t⟩))
  refine ⟨points.symm F, ⟨over_iff.2 fun t => ?_, points.injective ?_⟩, fun y ⟨hy, hyx⟩ => ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact (Φ.symm _).2
  · ext1 t
    rw [points_sComp, points_constSimplex, Equiv.apply_symm_apply, hF]
  · refine points.injective ?_
    ext1 t
    have ht : e ≫ points y t = points x t := by
      rw [← hyx, points_sComp, points_constSimplex]
    have hy' : Φ ⟨points y t, over_iff.1 hy t⟩ = ⟨points x t, hx' t⟩ :=
      Subtype.ext ((hΦ _).trans ht)
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (Φ.eq_symm_apply.2 hy')

end Published2.ManifoldCoCartesian
