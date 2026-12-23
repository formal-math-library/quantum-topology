import Canon.AlgebraicTopology.Spectrum.Excisive
import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesPointCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.ColimitsOfCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CriterionInputs
import Canon.Bridge.Proofs.InfinityCat.IndExtension.Product
import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.FinitePushouts
import Canon.Lemmas.InfinityCat.CompactObjects.ArrowCompact
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.PointwiseFinal

/-!
# Pointed finite spaces are compact

A finite space is built from points by finite colimits, so it is compact.  Filtered colimits of
pointed spaces are computed in the arrows of spaces, where an arrow between compact objects is
compact, so a pointed finite space is a compact pointed space.

See more: Lurie, *Higher algebra*, Notation 1.4.2.5 and Proposition 1.4.2.24.

## Main results

* `InfinityFoundations.isCardinalCompact_of_isFiniteSpace`: finite spaces.
* `InfinityFoundations.isCardinalCompact_pointed`: pointed finite spaces.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open scoped Cardinal

noncomputable section

namespace InfinityCat

/-- A filtered colimit of final objects is final. -/
theorem isStronglyFinal_of_isCardinalFiltered {X K : SSet.{u}} [Quasicategory X]
    (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hh : IsColimitCocone h x) (ht : ∀ k, IsStronglyFinal ((ι₀ ≫ h).app _ k)) :
    IsStronglyFinal x := by
  obtain ⟨k₀⟩ := hK.nonempty_vertex le_rfl
  have ht' := fun k => (isStronglyFinal_iff_isHomTerminal _).1 (ht k)
  obtain ⟨H, hH₀, hH₁⟩ := exists_transformation_const_of_isHomTerminal (ht' k₀) (ι₀ ≫ h) ht'
  obtain ⟨h', hh', hc⟩ := (isColimitCocone_const_of_isCardinalFiltered hK
    ((ι₀ ≫ h).app _ k₀)).exists_of_areNaturallyEquivalent_of_apex (p' := ι₀ ≫ h)
      ⟨H, hH₀, hH₁, fun k => isInvertibleEdge_of_edge_eq
        (f := MapEdge.component H hH₀ hH₁ k) rfl
        (((congrArg IsStronglyFinal (const_app_vertex _ k)).mpr (ht k₀)).isInvertibleEdge
          (ht k) _)⟩
  obtain ⟨e, he⟩ := hc.exists_isInvertibleEdge hh hh'
  exact (ht k₀).of_edge_from he

/-- A final object is compact if another final object is. -/
theorem IsStronglyFinal.isCardinalCompact {X : SSet.{u}} [Quasicategory X] {x t : X _⦋0⦌}
    (hx : IsStronglyFinal x) (ht : IsStronglyFinal t) {κ : Cardinal.{w}}
    (hc : SSet.IsCardinalCompact.{w} κ t) : SSet.IsCardinalCompact.{w} κ x := by
  obtain ⟨e⟩ := ht.nonempty_edge x
  obtain ⟨I⟩ := (hx.isInvertibleEdge ht e).nonempty_invStruct
  have := isIso_homMk_of_invStruct I
  exact isCardinalCompact_of_retract
    (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).retract hc

end InfinityCat

namespace InfinityFoundations

open InfinityCat

/-- Finite spaces are compact. -/
theorem isCardinalCompact_of_isFiniteSpace {x : (spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hx : IsFiniteSpace x) : SSet.IsCardinalCompact.{u} ℵ₀ x := by
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  induction hx with
  | final x hx =>
    exact ((isStronglyFinal_iff_isHomTerminal _).2 hx).isCardinalCompact
      ((isStronglyFinal_iff_isHomTerminal _).2 SpacesNerve.isHomTerminal_point)
      ((isCardinalCompact_point le_rfl).app_of_iso SpacesNerve.iso)
  | colimit p c _ hc ih =>
    refine (isColimitCocone_of_sset hc).isCardinalCompact Cardinal.isRegular_aleph0
      (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0) fun j => ?_
    rw [ι₀_coconeCylinder]
    exact ih j

/-- The quasicategory of spaces has small colimits. -/
theorem hasColimitsOfShape_spaces_of_small {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (spaces.{u} : SSet.{u + 1}) :=
  (SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hK).of_iso SpacesNerve.iso

/-- **Pointed finite spaces are compact pointed spaces.** -/
theorem isCardinalCompact_pointed {x : (pointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hx : IsFiniteSpace ((homOfVertex x.1).app _ (stdSimplex.obj₀Equiv.symm 1))) :
    SSet.IsCardinalCompact.{u} ℵ₀ x := by
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  let P : Set (((ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})) _⦋0⦌) :=
    {f | IsHomTerminal _ ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
  refine isCardinalCompact_fullSubcomplex (P := P) (fun K hK _ p => ?_)
    (fun K hK p c hfil hc hp => ?_) x ?_
  · obtain ⟨h, y, hp, hh⟩ := hasColimitsOfShape_functors (D := Δ[1])
      (hasColimitsOfShape_spaces_of_small hK) p
    obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq h y hp hh.1
    exact ⟨c, IsColimitCocone.sset (hc.symm ▸ hh)⟩
  · refine (isStronglyFinal_iff_isHomTerminal _).1 ?_
    have h := (isColimitCocone_of_sset hc).evalAt (fun k => hasColimitsOfShape_spaces_of_small hK _)
      (stdSimplex.obj₀Equiv.symm 0)
    rw [← evalAt_app_eq_homOfVertex_app]
    refine isStronglyFinal_of_isCardinalFiltered hfil h fun k => ?_
    rw [← Category.assoc, ι₀_coconeCylinder]
    exact (congrArg IsStronglyFinal (evalAt_app_eq_homOfVertex_app _ _)).mpr
      ((isStronglyFinal_iff_isHomTerminal _).2 (hp k))
  · rw [← (homVertexEquiv Δ[1] _).apply_symm_apply x.1]
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}) _⦋0⦌) :=
      ⟨fun x => x.2⟩
    obtain ⟨y, hy⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
      (hasColimitsOfShape_spaces_of_small
        (K := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})) fun n => inferInstance)
    have h₀ := isCardinalCompact_of_isFiniteSpace
      (.final _ ((vertex_mem_fullSubcomplex_iff (P := P) x.1).1 x.2))
    exact isCardinalCompact_of_ends Cardinal.isRegular_aleph0
      (fun K hK _ => hasColimitsOfShape_spaces_of_small hK) hy _
      (Fin.forall_fin_two.2 ⟨h₀, isCardinalCompact_of_isFiniteSpace hx⟩)

end InfinityFoundations
