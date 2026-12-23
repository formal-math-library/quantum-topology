/-
Right fibrations of coherent nerves.
-/
import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesDeduction
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoherentCartesian
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# Right fibrations of coherent nerves

An inner fibration is a right fibration as soon as edges lift with a given end and all edges are
Cartesian.

## Main results

* `InfinityCat.isRightFibration_of_forall_isCartesianEdge`: the criterion.
* `CoherentNerve.IsStrictlyCoCartesianRel.isLiftingCoCartesianRel`: unique lifts of simplices along
  a morphism of a simplicial category are lifts of maps relative to simplicial subsets.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

variable {K X : SSet.{u}}

/-- An inner fibration all of whose edges are Cartesian, and in which edges lift with a given end,
is a right fibration. -/
theorem isRightFibration_of_forall_isCartesianEdge {q : X ⟶ K} [hq : InnerFibration q]
    (hlift : ∀ (x : X _⦋0⦌) (f : K _⦋1⦌), K.δ 0 f = q.app _ x →
      ∃ e : X _⦋1⦌, X.δ 0 e = x ∧ q.app _ e = f) (h : ∀ e, SSet.IsCartesianEdge q e) :
    IsRightFibration q := by
  intro n i hi σ₀ τ w
  by_cases h0 : i = Fin.last (n + 1)
  · subst h0
    obtain _ | n := n
    · obtain ⟨e, he, hf⟩ := hlift (σ₀.app _ (horn.face 1 0 (by decide)))
        (SSet.yonedaEquiv τ) (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 2) 0 (by decide),
            Category.assoc]
          refine (congrArg (fun φ => SSet.yonedaEquiv (horn.ι (1 : Fin 2) 0 (by decide) ≫ φ))
            w.symm).trans ?_
          rw [SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]
          rfl)
      refine ⟨SSet.yonedaEquiv.symm e, horn.hom_ext _ _ fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by fin_cases j <;> simp_all
        rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he, horn.yonedaEquiv_ι]
        rfl
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]
    · have sq : CommSq σ₀ Λ[n + 2, Fin.last (n + 2)].ι q τ := ⟨w⟩
      have := h _ n σ₀ τ rfl sq
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · obtain _ | n := n
    · exact absurd (show i = Fin.last 1 by fin_cases i <;> simp_all) h0
    · have := mem_innerFibrations q _
        (innerHornInclusions.intro i hi (Fin.lt_last_iff_ne_last.2 h0))
      have sq : CommSq σ₀ Λ[n + 2, i].ι q τ := ⟨w⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end InfinityCat

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {G : EnrichedFunctor SSet.{v} C D}

/-- A morphism along which simplices of mapping objects lift uniquely has the relative lifting
property. -/
theorem IsStrictlyCoCartesianRel.isLiftingCoCartesianRel {X Y : C} {e : X ⟶ Y}
    (he : IsStrictlyCoCartesianRel G e) : IsLiftingCoCartesianRel G e := by
  intro Z K S y₀ x g h₁ h₂ h₃
  choose y hy hu using fun (d : SimplexCategoryᵒᵖ) (k : K.obj d) => he Z d (x.app d k) (g.app d k)
    (h₃ d k)
  refine ⟨{ app := fun d => ↾fun k => y d k, naturality := fun d d' θ => ?_ }, ?_, ?_, ?_⟩
  · ext k
    refine (hu d' (K.map θ k) ((sHom Y Z).map θ (y d k)) ⟨?_, ?_⟩).symm
    · exact (NatTrans.naturality_apply (G.map Y Z) θ _).trans ((congrArg _ (hy d k).1).trans
        (NatTrans.naturality_apply g θ k).symm)
    · refine Eq.trans ?_ ((congrArg ((sHom X Z).map θ) (hy d k).2).trans
        (NatTrans.naturality_apply x θ k).symm)
      rw [sComp_map, map_constSimplex]
  · ext d s
    refine (hu d s.1 (y₀.app d s) ⟨?_, h₂ d s⟩).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) s
  · ext d k
    exact (hy d k).1
  · exact fun d k => (hy d k).2

section Nerve

variable [∀ X Y : D, KanComplex (sHom X Y)] (hG : ∀ X Y : C, Fibration (G.map X Y))
include hG

/-- The edge of a composite of morphisms with Cartesian edges is Cartesian. -/
theorem isCartesianEdge_nerveEdge_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : SSet.IsCartesianEdge (mapOfEnriched G) (nerveEdge f).edge)
    (hg : SSet.IsCartesianEdge (mapOfEnriched G) (nerveEdge g).edge) :
    SSet.IsCartesianEdge (mapOfEnriched G) (nerveEdge (f ≫ g)).edge := by
  let t := (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
  have h₀ : (SimplicialNerve C).δ 0 t = (nerveEdge g).edge :=
    (SSet.δ_naturality_apply (ofNerve C) (0 : Fin 3) _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq f g))
  have h₁ : (SimplicialNerve C).δ 1 t = (nerveEdge (f ≫ g)).edge :=
    (SSet.δ_naturality_apply (ofNerve C) (1 : Fin 3) _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq f g))
  have h₂ : (SimplicialNerve C).δ 2 t = (nerveEdge f).edge :=
    (SSet.δ_naturality_apply (ofNerve C) (2 : Fin 3) _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq f g))
  rw [← h₁]
  exact InfinityCat.IsCartesianEdge.long_of_triangle (innerFibration_mapOfEnriched G hG) t
    (h₀ ▸ hg) (h₂ ▸ hf)

omit [∀ X Y : D, KanComplex (sHom X Y)] in
/-- A simplicial functor with Kan fibrations on mapping objects gives a right fibration of coherent
nerves when morphisms lift with a given end and all edges are Cartesian. -/
theorem isRightFibration_mapOfEnriched
    (hlift : ∀ (Y : C) (Z : D) (φ : Z ⟶ G.obj Y), ∃ (X : C) (e : X ⟶ Y) (h : G.obj X = Z),
      (underlying G).map e = eqToHom h ≫ φ)
    (hcart : ∀ (X Y : C) (e : X ⟶ Y),
      SSet.IsCartesianEdge (mapOfEnriched G) (nerveEdge e).edge) :
    InfinityCat.IsRightFibration (mapOfEnriched G) := by
  have := innerFibration_mapOfEnriched G hG
  refine InfinityCat.isRightFibration_of_forall_isCartesianEdge (fun x f hf => ?_) fun e => ?_
  · obtain ⟨Y, rfl⟩ := exists_eq_vertexOf x
    obtain ⟨Z, hZ⟩ := exists_eq_vertexOf ((SimplicialNerve D).δ 1 f)
    obtain ⟨φ, hφ⟩ := exists_nerveEdge_eq (SSet.Edge.mk f hZ (hf.trans (map_app_objVertex G Y)))
    obtain ⟨X, e, rfl, he⟩ := hlift Y Z φ
    refine ⟨(nerveEdge e).edge, (nerveEdge e).tgt_eq, ?_⟩
    rw [nerveEdge_map, he, eqToHom_refl, Category.id_comp]
    exact hφ
  · obtain ⟨X, hX⟩ := exists_eq_vertexOf ((SimplicialNerve C).δ 1 e)
    obtain ⟨Y, hY⟩ := exists_eq_vertexOf ((SimplicialNerve C).δ 0 e)
    obtain ⟨f, hf⟩ := exists_nerveEdge_eq (SSet.Edge.mk e hX hY)
    exact (congrArg (SSet.IsCartesianEdge _) hf).mp (hcart X Y f)

end Nerve

end CoherentNerve
