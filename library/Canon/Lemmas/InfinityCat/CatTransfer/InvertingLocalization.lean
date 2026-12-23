import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Restriction along a localization on the spaces of inverting maps

Let `i : X ⟶ L` invert a class `S` of edges and have the lifting property of the localizations.
Restriction along `i` is an equivalence from the core of the infinity-category of maps out of
`L`, here the maps that invert a class of invertible edges, to the space of maps out of `X` that
invert `S`.

## Main results

* `InfinityCat.CatTransfer.isEquivalence_invertingRestrict_of_liftsInverting`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open InfinityCat.LocalizationExistence
open SSet (yonedaEquiv)

namespace InfinityCat.CatTransfer

variable {X L T : SSet.{u}} {S : X _⦋1⦌ → Prop}

/-- The value of the map of a vertex of maps at an edge. -/
theorem homOfVertex_app_edge (v : ((ihom X).obj T) _⦋0⦌) (c : X _⦋1⦌) :
    (homOfVertex v).app _ c = v.app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c := by
  exact congrArg (fun θ => v.app _ θ c)
    (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- A vertex inverts a class exactly when its map does. -/
theorem invertsEdges_homOfVertex_iff (v : ((ihom X).obj T) _⦋0⦌) :
    InvertsEdges S (homOfVertex v) ↔ v ∈ invertingVertices S T := by
  exact forall_congr' fun c => imp_congr_right fun _ => by rw [homOfVertex_app_edge]

variable [Quasicategory L] [Quasicategory T] {S' : L _⦋1⦌ → Prop}

/-- Restriction along a localization is an equivalence on the spaces of maps, when the class on
the target consists of invertible edges. -/
theorem isEquivalence_invertingRestrict_of_liftsInverting (i : X ⟶ L) (hS : InvertsEdges S i)
    (hi : LiftsInverting S i) (hSS' : ∀ c, S c → S' (i.app _ c))
    (hS' : ∀ c, S' c → L.IsInvertibleEdge c)
    [KanComplex (invertingMaps S T : SSet.{u})] [KanComplex (invertingMaps S' T : SSet.{u})] :
    IsEquivalence (invertingRestrict (T := T) i hSS') := by
  obtain ⟨P, hP, hPe⟩ := exists_isEquivalence_restriction (E := T)
    (isLocalizationAt_of_liftsInverting i hS hi)
  refine isEquivalence_of_trivialFibration _ fun n => ⟨fun {u v} sq => ?_⟩
  let K := invertingMaps S T
  let K' := invertingMaps S' T
  obtain ⟨w, hwu, hwv⟩ := hi T n (u ≫ K'.ι) (v ≫ K.ι) (congrArg (· ≫ K.ι) sq.w) fun k =>
    (invertsEdges_homOfVertex_iff _).2 ((vertex_mem_fullSubcomplex_iff _).1 (v.app _ k).2.2)
  have hedge : ∀ z : (Δ[n] : SSet.{u}) _⦋1⦌, ((ihom L).obj T).IsInvertibleEdge (w.app _ z) := by
    intro z
    let e : Edge (X := (ihom L).obj T) _ _ := Edge.mk' (w.app _ z)
    refine (isInvertibleEdge_iff_edge e).1 (hPe.isInvertibleEdge_of_map e ?_)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (P.app _ (w.app _ z))) rfl
      (isInvertibleEdge_fullSubcomplex _ ((isInvertibleEdge_iff_edge _).2 ?_))
    have h : (P.app _ (w.app _ z)).1 = (v.app _ z).1 := by
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hwv (op ⦋1⦌)) z
      rw [← hP] at h₂
      exact h₂
    refine h ▸ ?_
    have h' := (v.app _ z).2.1 (𝟙 _)
    rw [isInvertibleEdge_iff_edge, op_id, Functor.map_id_apply] at h'
    exact h'
  have hrange : Subcomplex.range w ≤ K' := by
    rintro d _ ⟨z, rfl⟩
    refine ⟨fun e => ?_, fun k c hc => ?_⟩
    · exact (isInvertibleEdge_iff_edge _).2 (NatTrans.naturality_apply w e.op z ▸ hedge _)
    · rw [← homOfVertex_app_edge]
      exact isInvertibleEdge_app _ (hS' c hc)
  exact ⟨⟨⟨Subcomplex.lift w hrange, (cancel_mono K'.ι).1 hwu, (cancel_mono K.ι).1 hwv⟩⟩⟩

end InfinityCat.CatTransfer
