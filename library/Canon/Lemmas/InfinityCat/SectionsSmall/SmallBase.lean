import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorFibre
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace

/-!
# Small fillers of coCartesian sections over a small quasicategory

The coCartesian sections over a small quasicategory of a coCartesian fibration are those of its
base change, whose total space has small fillers when the fibres have; they form a full part of
the lifts of the identity to it, so they have small fillers too.  The base of the fibration may be
large.

See more: Lurie, *Higher topos theory*, Proposition 5.4.7.11.

## Main results

* `InfinityCat.hasSmallFillers_coCartesianSections_of_small`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K X S : SSet.{u}} {q : X ⟶ S}

/-- The coCartesian sections over a small quasicategory have small fillers when the fibres
have. -/
theorem hasSmallFillers_coCartesianSections_of_small [Quasicategory K]
    (hq : IsCoCartesianFibration q) (v : K ⟶ S) (hK : ∀ d, Small.{w} (K.obj d))
    (hfib : ∀ k, HasSmallFillers.{w} (fibre q (v.app _ k) : SSet.{u})) :
    HasSmallFillers.{w} (coCartesianSections q (fst K Δ[0] ≫ v) : SSet.{u}) := by
  let sq := IsPullback.of_hasPullback q v
  let p := pullback.snd q v
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hp.1
  have : Quasicategory (pullback q v) := quasicategory_of_innerFibration p
  have hE : HasSmallFillers.{w} (pullback q v) := hp.hasSmallFillers hK fun k =>
    HasSmallFillers.of_iso (fibreIsoOfIsPullback sq k) (hfib k)
  have hlifts := hasSmallFillers_functorFibre p hE (hasSmallFillers_of_small hK) hK
    (homVertexEquiv K K (𝟙 K))
  let P : Set (((ihom K).obj (pullback q v)) _⦋0⦌) := {s | ∀ e : K _⦋1⦌,
    IsCoCartesianEdge p (((homVertexEquiv K _).symm s).app _ e)}
  have hfull : HasSmallFillers.{w} (fullSections p (𝟙 K) P : SSet.{u}) :=
    hlifts.of_full_mono (Subcomplex.homOfLE (inf_le_left : fullSections p (𝟙 K) P ≤ _))
      fun d x hx => ⟨⟨x.1, x.2, fun f => by
        obtain ⟨y, hy⟩ := hx f
        have h := (vertex_mem_fullSubcomplex_iff _).1 y.2.2
        exact Set.mem_of_eq_of_mem (congrArg Subtype.val hy).symm h⟩, rfl⟩
  have hsec := hfull.of_iso (fullSectionsIsoCoCartesianSections p (𝟙 K)).symm
  obtain ⟨ψ, hψ, -⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq
    (fst K (Δ[0] : SSet.{u}) ≫ 𝟙 K)
  have h := HasSmallFillers.of_iso (asIso ψ).symm hsec
  rwa [Category.comp_id] at h

end InfinityCat
