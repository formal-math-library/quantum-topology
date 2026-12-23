import Canon.Lemmas.FoundationalLemmas.GoodTypes.FreeInvolutions
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Filtered colimits in the nerve of a category

In the nerve of a category with small filtered colimits every small filtered diagram has a colimit:
that of the functor that it induces on the homotopy category of its shape.  When a terminal object
is added to the category, it is not a colimit of such a diagram.  An example is the category of the
types with an involution without fixed point.

* `InfinityCat.exists_isColimitCocone_nerve_of_isCardinalFiltered`
* `InfinityCat.coconeApex_ne_star`
* `InfinityCat.exists_isColimitCocone_nerve_freeInvol`
-/

universe w v u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}

/-- A category with small filtered colimits has those of the functors on the homotopy category of a
small filtered simplicial set. -/
theorem hasColimitsOfShape_homotopyCategory [HasFilteredColimitsOfSize.{w, w} D]
    (hK : ∀ n, Small.{w} (K.obj n)) (hfil : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) :
    Limits.HasColimitsOfShape ((truncation 2).obj K).HomotopyCategory D := by
  have := hfil.1
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    SatakeTheory.IndCompletion.essentiallySmall_homotopyCategory
  have := isFilteredOrEmpty_homotopyCategory hfil
  obtain ⟨k₀⟩ := SSet.nonempty_vertex_of_isCardinalFiltered Cardinal.aleph0_ne_zero hfil
  have : IsFiltered ((truncation 2).obj K).HomotopyCategory :=
    { nonempty := ⟨Truncated.HomotopyCategory.mk k₀⟩ }
  have : IsFiltered (SmallModel.{w} ((truncation 2).obj K).HomotopyCategory) :=
    IsFiltered.of_equivalence (equivSmallModel _)
  have := HasFilteredColimitsOfSize.HasColimitsOfShape (C := D)
    (SmallModel.{w} ((truncation 2).obj K).HomotopyCategory)
  exact hasColimitsOfShape_of_equivalence (equivSmallModel _).symm

/-- In the nerve of a category with small filtered colimits every small filtered diagram has a
colimit. -/
theorem exists_isColimitCocone_nerve_of_isCardinalFiltered
    [HasFilteredColimitsOfSize.{w, w} D] (hK : ∀ n, Small.{w} (K.obj n))
    (hfil : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) (p : K ⟶ nerve D) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  have := hfil.1
  have := hasColimitsOfShape_homotopyCategory (D := D) hK hfil
  refine (exists_isColimitCocone_nerve_iff_exists_infinityCat p).2
    (hasColimitsOfShape_nerve_of_exists_legs (fun q => ?_) p)
  let F := SatakeTheory.IndCompletion.homotopyFunctor q
  let α (k : K _⦋0⦌) : nerveEquiv (q.app _ k) ⟶ colimit F :=
    colimit.ι F (Truncated.HomotopyCategory.mk k)
  have hα {k k' : K _⦋0⦌} (e : Edge k k') : nerve.homEquiv (e.map q) ≫ α k' = α k := by
    rw [← SatakeTheory.IndCompletion.homotopyFunctor_map]
    exact colimit.w F _
  refine ⟨colimit F, α, hα, (SatakeTheory.IndCompletion.nonempty_isColimit_familyCocone_iff q α
    hα).1 ⟨(colimit.isColimit F).ofIsoColimit (Cocone.ext (Iso.refl _) fun X => ?_)⟩⟩
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact Category.comp_id _

/-- A terminal object added to a category with small filtered colimits is not the colimit of a small
filtered diagram of the other objects. -/
theorem coconeApex_ne_star [HasFilteredColimitsOfSize.{w, w} D]
    (hK : ∀ n, Small.{w} (K.obj n)) (hfil : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K)
    {p : K ⟶ nerve (WithTerminal D)}
    (hp : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≠ WithTerminal.star)
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    nerveEquiv (coconeApex c) ≠ WithTerminal.star := by
  have := hfil.1
  have := hasColimitsOfShape_homotopyCategory (D := D) hK hfil
  obtain ⟨P, α, hP, hl, hα⟩ := exists_legs_of_cocone (coconeCylinder c) (ι₀_coconeCylinder c)
    (coconeApex c) (ι₁_coconeCylinder c)
  have hu := (isColimitCocone_nerve_iff_of_legs (coconeCylinder c) (ι₀_coconeCylinder c)
    ((ι₁_coconeCylinder c).trans (congrArg _ hP)) hl).1
    (by rw [← hP]; exact (isColimitCocone_nerve_iff_infinityCat c).1 hc)
  rw [hP, Equiv.apply_symm_apply]
  rintro rfl
  let F := SatakeTheory.IndCompletion.homotopyFunctor p
  have hF (X) : (WithTerminal.incl : D ⥤ _).essImage (F.obj X) := by
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    have h := hp k
    change (WithTerminal.incl : D ⥤ _).essImage (nerveEquiv (p.app _ k))
    cases hk : nerveEquiv (p.app _ k) with
    | of Y => exact WithTerminal.incl.obj_mem_essImage Y
    | star => exact (h hk).elim
  let G := Functor.essImage.liftFunctor F WithTerminal.incl hF
  let i : G ⋙ WithTerminal.incl ≅ F := Functor.essImage.liftFunctorCompIso F WithTerminal.incl hF
  let s : Cocone F :=
    (Cocone.precompose i.inv).obj (WithTerminal.incl.mapCocone (colimit.cocone G))
  obtain ⟨f, -⟩ := hu s.pt (fun k => s.ι.app (Truncated.HomotopyCategory.mk k)) fun {k k'} e => by
    rw [← SatakeTheory.IndCompletion.homotopyFunctor_map]
    exact s.w _
  exact WithTerminal.false_of_from_star f

attribute [local instance] uliftCategory in
/-- The category of the types with an involution without fixed point has small filtered colimits. -/
theorem hasFilteredColimitsOfSize_freeInvol :
    HasFilteredColimitsOfSize.{0, 0} FoundationalLemmas.GoodTypes.FreeInvol :=
  ⟨fun J _ _ => by
    have : IsFiltered (ULift.{1} J) := IsFiltered.of_equivalence ULift.equivalence
    have :=
      FoundationalLemmas.GoodTypes.FreeInvol.hasColimitsOfShape_of_isFiltered (J := ULift.{1} J)
    exact hasColimitsOfShape_of_equivalence ULift.equivalence.symm⟩

/-- The involutions without fixed point have the colimits of all small filtered diagrams. -/
theorem exists_isColimitCocone_nerve_freeInvol {K : SSet.{1}} (hK : ∀ n, Small.{0} (K.obj n))
    (hfil : SSet.IsCardinalFiltered.{0} Cardinal.aleph0 K)
    (p : K ⟶ nerve FoundationalLemmas.GoodTypes.FreeInvol) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  have := hasFilteredColimitsOfSize_freeInvol
  exists_isColimitCocone_nerve_of_isCardinalFiltered.{0, 0, 1} hK hfil p

end InfinityCat
