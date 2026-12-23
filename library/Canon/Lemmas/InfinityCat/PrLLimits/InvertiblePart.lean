import Canon.Lemmas.InfinityCat.InitialOverInvertible
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PrLLimits.InvertibleArrows
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.FullPart
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The invertible arrows as a model of a functor

The invertible arrows out of the values of `F : C ⟶ D` lie over `C` by a trivial fibration, with
the identity arrows as a section, and over `D` by an isofibration: they replace `F` by an
isofibration, so that homotopy pullbacks along `F` are strict ones.

## Main definitions and results

* `InfinityCat.arrowsFrom.invertiblePart`, `InfinityCat.arrowsFrom.idArrowPart`
* `InfinityCat.IsIsofibration.comp_fullSubcomplex_ι`: isofibrations restrict to full parts
  closed under invertible edges.
* `InfinityCat.arrowsFrom.trivialFibrations_invertiblePart_base`
* `InfinityCat.arrowsFrom.isIsofibration_invertiblePart_π`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- An isofibration restricts to an isofibration on a full part closed under invertible edges. -/
theorem IsIsofibration.comp_fullSubcomplex_ι {M A : SSet.{u}} {r : M ⟶ A} (hr : IsIsofibration r)
    {P : Set (M _⦋0⦌)} (hP : ∀ {x y : M _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ P → y ∈ P) :
    IsIsofibration ((fullSubcomplex M P).ι ≫ r) := by
  obtain ⟨hM, hA, hi, hlift⟩ := hr
  refine ⟨inferInstance, hA,
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem hi.mem⟩,
    fun x y e he => ?_⟩
  obtain ⟨z, g, ⟨I⟩, hge⟩ := hlift x.1 y e he
  have hx : x.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hz : z ∈ P := hP g (isInvertibleEdge_of_invStruct I) hx
  have hmem := mem_fullSubcomplex_of_edge g hx hz
  refine ⟨⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩, Edge.mk ⟨g.edge, hmem⟩
    (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq), ?_, hge⟩
  exact IsInvertibleEdge.nonempty_invStruct (isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (X := (fullSubcomplex M P : SSet.{u})) ⟨g.edge, hmem⟩) rfl
    (isInvertibleEdge_fullSubcomplex (P := P) ⟨g.edge, hmem⟩
      (isInvertibleEdge_of_edge_eq (f := g) rfl (isInvertibleEdge_of_invStruct I))))

namespace arrowsFrom

variable {C D : SSet.{u}} {F : C ⟶ D}

/-- The full part of the arrows out of values on the invertible arrows. -/
noncomputable abbrev invertiblePart (F : C ⟶ D) : (arrowsFrom F).Subcomplex :=
  fullSubcomplex (arrowsFrom F) (invertibleVertices F)

/-- The identity arrows, as a map to the invertible arrows. -/
noncomputable def idArrowPart (F : C ⟶ D) : C ⟶ (invertiblePart F : SSet.{u}) :=
  Subcomplex.lift (idArrow F) (range_le_fullSubcomplex _ idArrow_mem_invertibleVertices)

/-- The identity arrows are a section over the source. -/
theorem idArrowPart_base :
    idArrowPart F ≫ (invertiblePart F).ι ≫ base F = 𝟙 C := by
  rw [idArrowPart, Subcomplex.lift_ι_assoc, idArrow_base]

/-- The identity arrows end at the values. -/
theorem idArrowPart_π : idArrowPart F ≫ (invertiblePart F).ι ≫ π F = F := by
  rw [idArrowPart, Subcomplex.lift_ι_assoc, idArrow_π]

variable [Quasicategory C] [Quasicategory D]

omit [Quasicategory C] in
/-- An invertible edge out of an invertible arrow ends at an invertible arrow. -/
theorem mem_invertibleVertices_of_invertible {v v' : (arrowsFrom F) _⦋0⦌} (e : Edge v v')
    (he : IsInvertibleEdge e) (hv : v ∈ invertibleVertices F) : v' ∈ invertibleVertices F := by
  obtain ⟨I⟩ := ((he.map (base F)).map F).nonempty_invStruct
  obtain ⟨J⟩ := (he.map (π F)).nonempty_invStruct
  obtain ⟨K⟩ := IsInvertibleEdge.nonempty_invStruct hv
  have := SSet.isIso_homMk_of_invStruct I
  have := SSet.isIso_homMk_of_invStruct J
  have := SSet.isIso_homMk_of_invStruct K
  have : IsIso (HomotopyCategory.homMk (arrowsFromEdge v').toTruncated) := by
    rw [← IsIso.inv_hom_id_assoc (HomotopyCategory.homMk ((e.map (base F)).map F).toTruncated)
      (HomotopyCategory.homMk (arrowsFromEdge v').toTruncated), homMk_map_base_comp_arrowsFromEdge e]
    infer_instance
  obtain ⟨L⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ this
  exact ⟨L.inv, L.inv, ⟨L.homInvId⟩, ⟨L.invHomId⟩⟩

/-- The invertible arrows lie over the source by a trivial fibration. -/
theorem trivialFibrations_invertiblePart_base :
    trivialFibrations ((invertiblePart F).ι ≫ base F) := by
  have hb := (isIsofibration_arrowEnd_zero D).of_isPullback
    (IsPullback.of_hasPullback F (arrowEnd D 0)).flip
  have : InnerFibration (base F) := hb.2.2.1
  have : Quasicategory (arrowsFrom F) := hb.1
  have hP : ∀ v ∈ invertibleVertices F, IsInitialOver (base F) v := fun v hv => by
    obtain ⟨e, he⟩ := exists_invertibleEdge_idArrow hv
    exact (isInitialOver_base_idArrow _).of_invertible_edge e he
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_fullSubcomplex_of_isInitialOver hP (fun c =>
    ⟨(idArrow F).app _ c, idArrow_mem_invertibleVertices c,
      congrArg (fun φ : C ⟶ C => φ.app _ c) idArrow_base⟩) n

/-- The invertible arrows lie over the target by an isofibration. -/
theorem isIsofibration_invertiblePart_π :
    IsIsofibration ((invertiblePart F).ι ≫ π F) :=
  (isIsofibration_π F).comp_fullSubcomplex_ι mem_invertibleVertices_of_invertible

end arrowsFrom

end InfinityCat
