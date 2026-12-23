import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeNerveVertices
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Relative nerves over contractible groupoids

Let `F` be a diagram of infinity-categories on a category `I` that is equivalent to the category
with one morphism.  The relative nerve of `F` is the infinity-category of pairs `(i, x)` of an
object `i` of `I` and an object `x` of `F i`; the maps from `(i, x)` to `(j, y)` are the maps from
the image of `x` in `F j` to `y`.  It is equivalent to every value of `F`.

## Main results

* `Export.relativeNerve.isEquivalence_value`: the relative nerve is equivalent to every value.
* `Export.relativeNerve.bijective_edgeOfMap`: the maps in the relative nerve.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat
open Published2 (relativeNerveOfValue relativeNerveFibreIso)
open Published3 (RelativeNerveEdge.mk)

namespace Export.relativeNerve

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- Over a contractible groupoid the relative nerve of a diagram of infinity-categories is
equivalent to each value of the diagram. -/
theorem isEquivalence_value (hF : ∀ i, Quasicategory (F.obj i)) {i : I}
    (e : (Functor.const I).obj i ≅ 𝟭 I) :
    InfinityCat.IsEquivalence (relativeNerveOfValue F i) := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  let φ : (Δ[0] : SSet.{u}) ⟶ nerve I := SSet.yonedaEquiv.symm (nerveEquiv.symm i)
  have hφ : InfinityCat.IsEquivalence φ := by
    refine ⟨inferInstance, inferInstance, stdSimplex.isTerminalObj₀.from _, ?_, ?_⟩
    · rw [stdSimplex.isTerminalObj₀.hom_ext (φ ≫ _) (𝟙 _)]
      exact areNaturallyEquivalent_refl _
    · exact CoherentNerve.areNaturallyEquivalent_nerveMap e
  have hr := isIsofibration_of_isCoCartesianFibration
    (Monadicity.isCoCartesianFibration_proj_comp hF (𝟙 (nerve I)))
  rw [Category.comp_id] at hr
  have h : InfinityCat.IsEquivalence (pullback.fst (relativeNerve.proj F) φ) :=
    LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp hr hφ (𝟙 _)) (IsPullback.of_hasPullback _ _)
      (IsPullback.id_horiz _) (Category.comp_id _).symm _ (Category.comp_id _) pullback.condition
  have := hF i
  have e : (relativeNerveFibreIso F i).inv ≫ pullback.fst _ _ = relativeNerveOfValue F i :=
    IsPullback.isoPullback_hom_fst _
  exact e ▸ (isEquivalence_of_isIso (relativeNerveFibreIso F i).inv).comp h

variable {i j : I} (g : i ⟶ j) {x : (F.obj i) _⦋0⦌} {y : (F.obj j) _⦋0⦌}

/-- The map in the relative nerve from `x` to `y` over `g : i ⟶ j` that is given by a map from the
image of `x` to `y`. -/
noncomputable def edgeOfMap (e : Edge ((F.map g).app _ x) y) :
    Edge ((relativeNerveOfValue F i).app _ x) ((relativeNerveOfValue F j).app _ y) where
  edge := RelativeNerveEdge.mk g x e.edge e.src_eq
  src_eq := vertex_ext rfl (heq_of_eq
    ((Published3.RelativeNerveEdge.family_δ_one_mk g x _ e.src_eq).trans
      ((F.obj i).map_id_apply _ x).symm))
  tgt_eq := vertex_ext rfl (heq_of_eq (by
    change (F.obj j).map (𝟙 _ ≫ SimplexCategory.δ 0).op e.edge = (F.obj j).map (𝟙 _) y
    rw [Category.id_comp, Functor.map_id_apply]
    exact e.tgt_eq))

/-- If `g` is the only map from `i` to `j`, the maps in the relative nerve from `x` to `y` are the
maps from the image of `x` to `y`. -/
theorem bijective_edgeOfMap (hg : ∀ g', g' = g) :
    Function.Bijective (edgeOfMap g (x := x) (y := y)) := by
  refine ⟨fun e e' h => Edge.ext ?_, fun E => ?_⟩
  · have h₁ := congrArg (fun E => (show RelativeNerveSimplex F ⦋1⦌ from E.edge)) h
    have h₂ : (RelativeNerveEdge.mk g x e.edge e.src_eq).family ⦋1⦌ (𝟙 _) =
        (RelativeNerveEdge.mk g x e'.edge e'.src_eq).family ⦋1⦌ (𝟙 _) := by
      injection h₁ with h₁ h₂
      exact congrFun (congrFun h₂ ⦋1⦌) (𝟙 _)
    exact (Published3.RelativeNerveEdge.family_id_mk g x _ e.src_eq).symm.trans
      (h₂.trans (Published3.RelativeNerveEdge.family_id_mk g x _ e'.src_eq))
  · obtain ⟨s, h₁, h₀⟩ := E
    obtain ⟨c, f, hf⟩ := s
    obtain ⟨a, b, g', rfl⟩ := ComposableArrows.mk₁_surjective c
    obtain rfl : a = i := congrArg (fun s : RelativeNerveSimplex F ⦋0⦌ => s.chain.obj 0) h₁
    obtain rfl : b = j := congrArg (fun s : RelativeNerveSimplex F ⦋0⦌ => s.chain.obj 0) h₀
    obtain rfl := hg g'
    have key {s t : RelativeNerveSimplex F ⦋0⦌} (h : s = t) :
        s.family ⦋0⦌ (𝟙 _) ≍ t.family ⦋0⦌ (𝟙 _) := h ▸ HEq.rfl
    have hx : f ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 1) = x := by
      refine Eq.trans ?_ ((F.obj a).map_id_apply _ x)
      exact eq_of_heq (key h₁)
    have hy : f ⦋0⦌ (𝟙 _ ≫ SimplexCategory.δ 0) = y := by
      refine Eq.trans ?_ ((F.obj b).map_id_apply _ y)
      exact eq_of_heq (key h₀)
    let e : Edge ((F.map g').app _ x) y := Edge.mk (f ⦋1⦌ (𝟙 _))
      ((hf ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) (𝟙 _)).symm.trans
        (congrArg ((F.map g').app (op ⦋0⦌)) hx)) (by
          refine (hf ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) (𝟙 _)).symm.trans (Eq.trans ?_ hy)
          refine (congrArg (fun g => (F.map g).app (op ⦋0⦌) _)
            ((ComposableArrows.mk₁ g').map_id 1)).trans ?_
          rw [F.map_id]
          rfl)
    exact ⟨e, Edge.ext (Published3.RelativeNerveEdge.eq_mk (s := ⟨ComposableArrows.mk₁ g', f, hf⟩)
      e.src_eq rfl (heq_of_eq hx) HEq.rfl).symm⟩

end Export.relativeNerve
