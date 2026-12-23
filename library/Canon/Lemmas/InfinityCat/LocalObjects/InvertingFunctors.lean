import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.LocalObjects.ReflectionEdges
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Functors that invert a set of edges

A functor that preserves small colimits and inverts `S` pulls the fat slices back to maps that are
local for `S`, so it inverts all local equivalences.  A left adjoint of the inclusion of the local
objects inverts `S` (compare Lurie, *Higher topos theory*, Proposition 5.5.4.20).

## Main results

* `InfinityCat.isLocalFor_pullback`: pullbacks of fat slices.
* `InfinityCat.IsLocalEquiv.isInvertibleEdge_map`: local equivalences are inverted.
* `InfinityCat.IsLeftAdjoint.isInvertibleEdge_app_of_mem`: left adjoints invert `S`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- Orthogonality to a base change gives orthogonality to the map over the image. -/
theorem IsOrth.map_of_isPullback {R C R' C' A W : SSet.{u}} {π : R ⟶ C} {π' : R' ⟶ C'}
    {G : C' ⟶ C} {G' : R' ⟶ R} (sq : IsPullback G' π' π G) {p : W ⟶ C'} {i : A ⟶ W}
    (h : IsOrth π' p i) : IsOrth π (p ≫ G) i := by
  intro N M g₁ g₂ h₁ h₂ hc
  obtain ⟨g, hg₁, hg₂, hg⟩ := h M
    (sq.lift g₁ (snd _ _ ≫ i ≫ p) (by rw [h₁]; simp only [Category.assoc]))
    (sq.lift g₂ (snd _ _ ≫ p) (by rw [h₂]; simp only [Category.assoc]))
    (sq.lift_snd _ _ _) (sq.lift_snd _ _ _)
    (sq.hom_ext (by simp only [Category.assoc, IsPullback.lift_fst, hc])
      (by simp only [Category.assoc, IsPullback.lift_snd, whiskerRight_snd_assoc,
        whiskerLeft_snd_assoc]))
  refine ⟨g ≫ G', ?_, ?_, ?_⟩
  · rw [← Category.assoc, hg₁, sq.lift_fst]
  · rw [← Category.assoc, hg₂, sq.lift_fst]
  · rw [Category.assoc, sq.w, reassoc_of% hg]

variable {C E : SSet.{u}} {S : Set (C _⦋1⦌)} [Quasicategory C] [Quasicategory E]

/-- The pullback of a fat slice along a functor that preserves small colimits and inverts `S` is
local for `S`. -/
theorem isLocalFor_pullback {F : C ⟶ E} (hF : PreservesSmallColimits.{w} F)
    (hS : ∀ s ∈ S, E.IsInvertibleEdge (F.app _ s)) (z : E _⦋0⦌) :
    IsLocalFor.{w} S (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm z)) F) := by
  have sq := IsPullback.of_hasPullback (altSliceOver.forget (SSet.yonedaEquiv.symm z)) F
  refine ⟨(LiftsHomotopiesFromOne.altSliceOver_forget z).of_isPullback sq,
    fun U hU h x hh => ?_, fun s hs => ?_⟩
  · have e : coneDesc h x hh.1 ≫ F = coneDesc (h ≫ F) (F.app _ x)
        (by rw [← Category.assoc, hh.1, const_comp]) := by
      refine pushout.hom_ext ?_ ?_
      · exact (pushout.inl_desc_assoc _ _ _ F).trans (pushout.inl_desc _ _ _).symm
      · exact ((pushout.inr_desc_assoc _ _ _ F).trans (const_comp x F)).trans
          (pushout.inr_desc _ _ _).symm
    refine IsOrth.of_isPullback sq ?_
    rw [e]
    exact isOrth_coneBase _ _ ((preservesSmallColimits_iff F).1 hF U hU h x hh) _ z
  · refine IsOrth.of_isPullback sq ?_
    rw [show SSet.yonedaEquiv.symm s ≫ F = SSet.yonedaEquiv.symm (F.app _ s) from
      SSet.yonedaEquiv.injective (by simp)]
    exact isOrth_of_isInvertibleEdge (hS s hs) z

/-- A functor that preserves small colimits and inverts `S` inverts every local equivalence. -/
theorem IsLocalEquiv.isInvertibleEdge_map {F : C ⟶ E} (hF : PreservesSmallColimits.{w} F)
    (hS : ∀ s ∈ S, E.IsInvertibleEdge (F.app _ s)) {x y : C _⦋0⦌} (e : Edge x y)
    (he : IsLocalEquiv.{w} S (SSet.yonedaEquiv.symm e.edge)) :
    E.IsInvertibleEdge (F.app _ e.edge) := by
  refine isInvertibleEdge_of_isOrth (e.map F) fun z => ?_
  change IsOrth _ (SSet.yonedaEquiv.symm (F.app _ e.edge)) _
  rw [show SSet.yonedaEquiv.symm (F.app _ e.edge) = SSet.yonedaEquiv.symm e.edge ≫ F from
    SSet.yonedaEquiv.injective (by simp)]
  exact IsOrth.map_of_isPullback (IsPullback.of_hasPullback _ F)
    (he _ (isLocalFor_pullback hF hS z))

omit [Quasicategory E] in
/-- **A left adjoint of the inclusion of the local objects inverts `S`.** -/
theorem IsLeftAdjoint.isInvertibleEdge_app_of_mem {L : C ⟶ (localSubcategory S : SSet.{u})}
    (hL : IsLeftAdjoint L (localSubcategory S).ι) {s : C _⦋1⦌} (hs : s ∈ S) :
    (localSubcategory S : SSet.{u}).IsInvertibleEdge (L.app _ s) := by
  obtain ⟨u, hu₀, hu₁, hu⟩ := hL
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let f : C' ⟶ C' := ObjectProperty.homMk (𝟙 C)
  let g : C' ⟶ C' := ObjectProperty.homMk (L ≫ (localSubcategory S).ι)
  let e := Edge.mk' s
  obtain ⟨ea, hea, ha⟩ := hu (C.δ 1 s)
  obtain ⟨eb, heb, hb⟩ := hu (C.δ 0 s)
  have sq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk eb.toTruncated =
      HomotopyCategory.homMk ea.toTruncated ≫
        HomotopyCategory.homMk (e.map (L ≫ (localSubcategory S).ι)).toTruncated :=
    HoCat.square_congr (X := C)
      (HoCat.component_natural (C := C') (D := C') (f := f) (g := g) u hu₀ hu₁ e)
      rfl heb.symm hea.symm rfl
  have hloc : ∀ v : (localSubcategory S : SSet.{u}) _⦋0⦌,
      IsLocalObject S ((localSubcategory S).ι.app _ v) := fun v =>
    (vertex_mem_fullSubcomplex_iff (P := {Z | IsLocalObject S Z}) _).1 v.2
  have hP : IsReflectionEdge {Z | IsLocalObject S Z} (e.map (L ≫ (localSubcategory S).ι)) := by
    intro z hz
    have hsz := isReflectionEdge_of_isOrth (P := {Z | IsLocalObject S Z}) e
      (fun z hz => (isLocalObject_iff_isOrth S z).1 hz s hs) z hz
    have haz := (IsUniversalArrow.isReflectionEdge (P := {Z | IsLocalObject S Z}) ha) z hz
    have hbz := (IsUniversalArrow.isReflectionEdge (P := {Z | IsLocalObject S Z}) hb) z hz
    refine (Function.Bijective.of_comp_iff' haz _).1 ?_
    exact Eq.subst (motive := fun ψ => Function.Bijective ψ)
      (funext fun k => ((Category.assoc _ _ k).symm.trans (congrArg (· ≫ k) sq)).trans
        (Category.assoc _ _ k)) (hsz.comp hbz)
  obtain ⟨I⟩ := hP.isInvertibleEdge (hloc _) (hloc _)
  exact (isInvertibleEdge_fullSubcomplex (P := {Z | IsLocalObject S Z}) (L.app _ s)
    ⟨_, _, ⟨(I.ofEq rfl).homInvId⟩, ⟨(I.ofEq rfl).invHomId⟩⟩).nonempty_invStruct

end InfinityCat
