import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# The top element, as a map from a point

The map from the point to the nerve of two elements in order with value the larger one carries
locally coCartesian edges to such edges over the point and does not preserve the initial object.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.TopPointMap

/-- One element. -/
abbrev One : Type u := ULift.{u} (Fin 1)

/-- Two elements in order. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

/-- The larger element, as a functor. -/
def topFunctor : One.{u} ⥤ Two.{u} :=
  (Monotone.functor (f := fun _ : One.{u} => (ULift.up 1 : Two.{u})) fun _ _ _ => le_rfl)

/-- The projection to the one element. -/
def projFunctor : Two.{u} ⥤ One.{u} :=
  (Monotone.functor (f := fun _ : Two.{u} => (ULift.up 0 : One.{u})) fun _ _ _ => le_rfl)

/-- The map with value the larger element. -/
def topMap : (nerve One.{u} : SSet.{u}) ⟶ nerve Two.{u} :=
  nerveMap topFunctor

/-- The projection to the point. -/
def toOne : (nerve Two.{u} : SSet.{u}) ⟶ nerve One.{u} :=
  nerveMap projFunctor

/-- Simplices of the point are unique. -/
theorem subsingleton_nerve_one (d : SimplexCategoryᵒᵖ) : Subsingleton ((nerve One.{u}).obj d) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- It lies over the point. -/
theorem topMap_toOne : topMap.{u} ≫ toOne = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact (subsingleton_nerve_one d).elim _ _

/-- An edge out of the point goes to a locally coCartesian edge. -/
theorem isLocallyCoCartesianEdge_topMap (e : (nerve One.{u} : SSet.{u}) _⦋1⦌) :
    IsLocallyCoCartesianEdge toOne.{u} (topMap.app _ e) := by
  let a : ComposableArrows Two.{u} 0 := ComposableArrows.mk₀ (ULift.up 1)
  have he : topMap.app _ e = (Edge.id (X := nerve Two.{u}) a).edge := by
    rw [(subsingleton_nerve_one _).elim e ((nerve One.{u}).σ 0 (ComposableArrows.mk₀ (ULift.up 0)))]
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  have h : IsCoCartesianEdge toOne.{u} (topMap.app _ e) := by
    rw [he]
    exact isCoCartesianEdge_nerveMap_id _ a
  intro n σ₀ τ hw h0
  obtain ⟨σ, h1, h2⟩ := h n (σ₀ ≫ pullback.fst _ _)
    (τ ≫ SSet.yonedaEquiv.symm (toOne.app _ (topMap.app _ e)))
    (by rw [Category.assoc, pullback.condition, reassoc_of% hw]) (by
      rw [NatTrans.comp_app_apply, h0, edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
        Equiv.apply_symm_apply])
  refine ⟨pullback.lift σ τ h2, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, h1]
  · rw [Category.assoc, pullback.lift_snd, hw]

/-- The larger element is not initial. -/
theorem not_preservesSmallColimits_topMap :
    ¬ SSet.PreservesSmallColimits.{w} topMap.{u} := by
  intro h
  let p : DiscreteDiagram.sset PEmpty.{u + 1} ⟶ nerve One.{u} :=
    DiscreteDiagram.hom PEmpty.elim
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (ULift.up 0) fun k => PEmpty.elim k
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hc]
    exact ⟨fun _ ⟨k, _⟩ => PEmpty.elim k, fun _ _ => (Subsingleton.elim _ _).le⟩
  have hl := (mapsToColimit_nerve_iff_isLUB _ p c).1
    (h _ (fun _ => inferInstanceAs (Small.{w} PEmpty.{u + 1})) p c hcol)
  have := hl.2 (show (ULift.up 0 : Two.{u}) ∈ upperBounds _ from fun _ ⟨k, _⟩ => PEmpty.elim k)
  exact absurd (show (1 : Fin 2) ≤ 0 from this) (by decide)

/-- So the maps between the fibres over the point do not all preserve colimits. -/
theorem not_forall_preserves_fibreMap_topMap (h : topMap.{u} ≫ toOne = 𝟙 _) :
    ¬ ∀ s, SSet.PreservesSmallColimits.{w} (fibreMap topMap.{u} h s) := by
  intro hs
  let s : (nerve One.{u} : SSet.{u}) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up 0)
  have htop : ∀ {A : SSet.{u}} (f : A ⟶ nerve One.{u}), fibre f s = ⊤ := fun f => by
    refine top_le_iff.1 ?_
    have hf : f = SSet.const s := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
      fun x => (subsingleton_nerve_one d).elim _ _)
    have := range_le_fibre f s (𝟙 _) ((Category.id_comp _).trans hf)
    rwa [Subcomplex.range_eq_top] at this
  have : IsIso (fibre (𝟙 (nerve One.{u} : SSet.{u})) s).ι := by rw [htop]; infer_instance
  have : IsIso (fibre toOne.{u} s).ι := by rw [htop]; infer_instance
  have e : topMap.{u} = inv (fibre (𝟙 (nerve One.{u} : SSet.{u})) s).ι ≫
      fibreMap topMap.{u} h s ≫ (fibre toOne.{u} s).ι := by
    rw [IsIso.eq_inv_comp, fibreMap, Subcomplex.lift_ι]
  refine not_preservesSmallColimits_topMap.{w, u} ?_
  rw [e]
  intro K hK p c hc
  exact MapsToColimit.comp (mapsToColimit_of_isIso _ hc) fun c₁ hc₁ =>
    MapsToColimit.comp (hs s K hK _ c₁ hc₁) fun c₂ hc₂ => mapsToColimit_of_isIso _ hc₂

end InfinityCat.TopPointMap

end
