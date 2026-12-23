import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# Universal values of coCartesian arrows

The value of a section on a composite of maps of parts is universal when its value on the second
map is, the arrow of sections of a transport of the first is coCartesian at every point and
pullback along that transport is bijective on the arrows out of the value at the middle part into
the pullbacks from the last part.

## Main results

* `LanglandsTheory.isUniversalValue_comp_of_isCoCartesian`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

include hs in
/-- **A coCartesian value followed by a universal one is universal** where pullback is bijective
on the arrows out of the value at the middle part into the pullbacks from the last. -/
theorem isUniversalValue_comp_of_isCoCartesian [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) {x y z : SubOperation π σ}
    {f : x ⟶ y} {g : y ⟶ z} (h : PartTransport ω β f) {c : FinPtd.{w}}
    (χ : (SubOperation.toFinPtd σ).obj z ⟶ c)
    (hco : ∀ t : (partSpace ω x) _⦋0⦌, IsCoCartesianEdge p
      ((partsPoints (partEdge f) h.path h.path_toOperation ≫ s).app _
        ((partSpace ω x).σ 0 t, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w})))))
    (hg : IsUniversalValue hs g χ)
    (hsupp : ∀ (h' : PartTransport ω β g) ⦃v : PartSections ω β p z⦄
      (k : (h.pullFunctor p).obj (valueObj hs y) ⟶
        (h.pullFunctor p).obj ((h'.pullFunctor p).obj v)),
      (PartSections.index ω β p x).IsHomLift ((SubOperation.toFinPtd σ).map g ≫ χ) k →
      ∃! r : valueObj hs y ⟶ (h'.pullFunctor p).obj v,
        (PartSections.index ω β p y).IsHomLift ((SubOperation.toFinPtd σ).map g ≫ χ) r ∧
          (h.pullFunctor p).map r = k) :
    IsUniversalValue hs (f ≫ g) χ := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have := hp.isCoCartesianFibration_familiesProj (g := partSpace.base ω β x ▷ NFin.{w}) |>.1
  have : Quasicategory (sectionsOn p (partSpace.base ω β x)) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj p (partSpace.base ω β x ▷ NFin.{w}))
  have hc : IsCoCartesianEdge (coCartesianSectionsProj p (partSpace.base ω β x ▷ NFin.{w}))
      (h.valueEdge hs).edge := by
    refine (hp.isCoCartesianEdge_familiesProj_iff _).2 fun t => ?_
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hco t)
    rw [← edgeFamily_valueEdge hs h, edgeFamily]
    refine congrArg (fun e => (familiesMap p _).app _ ((partSpace ω x).σ 0 t, e)) ?_
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  have : (PartSections.index ω β p x).IsStronglyCocartesian ((SubOperation.toFinPtd σ).map f)
      (h.valueHom hs) := hc.isStronglyCocartesian_homMk ((SubOperation.toFinPtd σ).map f)
    ((proj_valueEdge hs h).trans (yonedaEquiv_partsPositions f))
  obtain ⟨h', hh'⟩ := hg
  obtain ⟨h'', hcomp⟩ := PartTransport.exists_isComposite hW h h'
  obtain ⟨t, t₂, t₀, t₁⟩ := hcomp.exists_triangle hs
  refine ⟨h'', ?_⟩
  rw [Functor.map_comp]
  have hu : IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p z)
      (h'.pullFunctor p ⋙ h.pullFunctor p)
      ((SubOperation.toFinPtd σ).map f ≫ (SubOperation.toFinPtd σ).map g) χ
      (h.valueHom hs ≫ (h.pullFunctor p).map (h'.valueHom hs)) := by
    intro v k hk
    rw [Category.assoc] at hk
    obtain ⟨k', ⟨hk', hfac⟩, huniq⟩ := Functor.IsStronglyCocartesian.universal_property
      (PartSections.index ω β p x) ((SubOperation.toFinPtd σ).map f) (h.valueHom hs)
      ((SubOperation.toFinPtd σ).map g ≫ χ)
      ((SubOperation.toFinPtd σ).map f ≫ (SubOperation.toFinPtd σ).map g ≫ χ) rfl k
    obtain ⟨r, ⟨hr, hrk⟩, hr'⟩ := hsupp h' k' hk'
    obtain ⟨l, ⟨hl, hlr⟩, hl'⟩ := hh' r hr
    refine ⟨l, ⟨hl, ?_⟩, fun l' ⟨hl₁, hl₂⟩ => ?_⟩
    · rw [Category.assoc, Functor.comp_map, ← (h.pullFunctor p).map_comp, hlr, hrk, hfac]
    have hT : (h'.pullFunctor p ⋙ PartSections.index ω β p y).IsHomLift χ l' :=
      (congrArg (fun G => Functor.IsHomLift G χ l')
        (sectionsFunctor_index p h'.target h'.target_base)).mpr hl₁
    have := isHomLift_map_of_comp (h'.pullFunctor p) (PartSections.index ω β p y) χ l'
    have := h'.isHomLift_valueHom hs
    have hr₁ : (PartSections.index ω β p y).IsHomLift ((SubOperation.toFinPtd σ).map g ≫ χ)
        (h'.valueHom hs ≫ (h'.pullFunctor p).map l') := inferInstance
    refine hl' l' ⟨hl₁, hr' _ ⟨hr₁, huniq _ ⟨?_, ?_⟩⟩⟩
    · have : (h.pullFunctor p ⋙ PartSections.index ω β p x).IsHomLift
          ((SubOperation.toFinPtd σ).map g ≫ χ) (h'.valueHom hs ≫ (h'.pullFunctor p).map l') :=
        (congrArg (fun G => Functor.IsHomLift G ((SubOperation.toFinPtd σ).map g ≫ χ)
          (h'.valueHom hs ≫ (h'.pullFunctor p).map l'))
            (sectionsFunctor_index p h.target h.target_base)).mpr hr₁
      exact isHomLift_map_of_comp (h.pullFunctor p) (PartSections.index ω β p x) _ _
    · rw [(h.pullFunctor p).map_comp, ← Category.assoc]
      exact hl₂
  have hfun : h'.pullFunctor p ⋙ h.pullFunctor p = h''.pullFunctor p := by
    rw [PartTransport.pullFunctor, PartTransport.pullFunctor, sectionsFunctor_comp]
    congr 1
    exact hcomp.1.symm
  have ez : (h.restrict p).app _ ((h'.restrict p).app _ (SSet.yonedaEquiv (partValue z hs))) =
      (h''.restrict p).app _ (SSet.yonedaEquiv (partValue z hs)) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (PartTransport.restrict_comp p h h' h'' hcomp.1) _) _
  have key : ∀ {R : PartSections ω β p z ⥤ PartSections ω β p x}
      (θ : valueObj hs x ⟶ R.obj (valueObj hs z))
      (_ : h'.pullFunctor p ⋙ h.pullFunctor p = R)
      (_ : θ ≍ h.valueHom hs ≫ (h.pullFunctor p).map (h'.valueHom hs)),
      IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p z) R
        ((SubOperation.toFinPtd σ).map f ≫ (SubOperation.toFinPtd σ).map g) χ θ := by
    rintro _ θ rfl hθ
    rw [eq_of_heq hθ]
    exact hu
  refine key (h''.valueHom hs) hfun (homMk_heq_comp_map (h.restrict p) (h.valueEdge hs)
    (h'.valueEdge hs) (h''.valueEdge hs) ez.symm (SSet.yonedaEquiv t) ?_ ?_ ?_)
  · exact (stdSimplex.yonedaEquiv_δ_comp t 2).symm.trans (congrArg SSet.yonedaEquiv t₂)
  · refine (stdSimplex.yonedaEquiv_δ_comp t 0).symm.trans
      ((congrArg SSet.yonedaEquiv (t₀.trans (congrArg (h'.edgeValue hs ≫ ·)
        (coCartesianSectionsRestrict_eqToHom p _ h.target_base)))).trans ?_)
    exact SSet.yonedaEquiv_comp _ _
  · exact (stdSimplex.yonedaEquiv_δ_comp t 1).symm.trans (congrArg SSet.yonedaEquiv t₁)

end LanglandsTheory

end
