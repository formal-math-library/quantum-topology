/-
Graph manifolds with finite first homology are made of the pieces of reduced trees.
-/
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.FurtherProofs.GraphManifold.Drop
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CompactPiece
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.PieceStep
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.ProjectiveSum
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.ToriTree
import Canon.Lemmas.FurtherProofs.GraphManifold.SolidSide
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily
import Canon.Manifold3.GraphManifold

/-!
# The tree of a graph manifold

The JSJ tori cut a graph manifold into Seifert fibred pieces.  If the first homology is finite, then
the pieces make a tree, and each of them is made of pairs of pants times the circle and solid tori.
So the manifold is made of the pieces of a closed tree, which is reduced because the tori are
incompressible.

## Main results

* `GraphManifold.exists_isReduced_of_family`: any family of tori, in the lowest universe.
* `GraphManifold.exists_isReduced_realises`: graph manifolds.
-/

open Topology Manifold3 Set Function
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- A closed manifold whose pieces are Seifert fibred, in the lowest universe. -/
theorem exists_isReduced_of_family {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hirr : IsIrreducible Y)
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ x, Circle.exp (f x) = Θ x) {𝒯 : Set (Set Y)}
    (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (h : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T)
    (hS : ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x))) :
    ∃ c : ClosedCode, c.IsReduced ∧ c.Realises Y := by
  have : IsManifold (𝓡 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have hor : Manifold.IsOrientableB (𝓡 3) Y := ⟨o⟩
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨x⟩ := (inferInstance : Nonempty Y)
    obtain ⟨S⟩ := hS x (by simp)
    obtain ⟨c, hc, hred | ⟨A, B, G, hA, hB, hG, rfl⟩⟩ := exists_realises_of_seifertFibration o hlog
      ((S.map (Homeomorph.setCongr (by
        rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
          PreconnectedSpace.connectedComponent_eq_univ]))).map (Homeomorph.Set.univ Y))
    · exact ⟨c, hred, hc⟩
    · have h1 : |G.1 0 0| = 1 := by
        have h0 := abs_pos.2 (hc.ne_zero_of_isIrreducible hor hirr hA hB)
        omega
      obtain ⟨D, hD⟩ := hc.rotate.exists_drop h1
      exact ⟨_, .inl ⟨rfl, rfl⟩, hD⟩
  · have hinj : ∀ T ∈ 𝒯, IsPi1Injective T := fun T hT => by
      obtain ⟨⟨φ⟩, h2, hinc⟩ := h T hT
      have hconn : IsConnected T :=
        isConnected_iff_connectedSpace.2 (φ.symm.surjective.connectedSpace φ.symm.continuous)
      exact (hinc.toOther h2 hconn).isPi1Injective
    refine exists_realises_of_tori hlog hfin hdis hne (fun T hT => ⟨(h T hT).1, (h T hT).2.1⟩)
      fun x hx J c W hW hc j₀ hj => ?_
    have := hfin.to_subtype
    have hinj' : ∀ j, IsPi1Injective (range fun k => c j (k, 0)) := fun j =>
      hc j ▸ hinj _ j.1.2
    obtain ⟨S⟩ := hS x hx
    have : Nonempty J := ⟨j₀⟩
    obtain ⟨S'⟩ := hW.nonempty_seifertFibration hor hirr
      (isConnected_connectedComponentIn_iff.2 hx) hinj' S
    obtain ⟨t, f, ht, htf, hf⟩ := exists_realisesOn_of_hasEnds o hlog hW S' j₀ fun j hjj => by
      obtain ⟨s, f, hs, hs', hsf, hf⟩ := hj j hjj
      exact ⟨s, f, hs, hs', hsf, hf.trans (hW.frontier_eq j)⟩
    refine ⟨t, f, ht, ?_, htf, ?_⟩
    · rintro rfl
      exact htf.not_isPi1Injective (hf ▸ hinj' j₀)
    · rw [hf, frontier_compl, hW.frontier_interior]

/-- **Graph manifolds are made of the pieces of reduced trees.** -/
theorem exists_isReduced_realises {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : IsRationalHomologySphere (𝓡 3) Y)
    (hirr : IsIrreducible Y) (hgraph : IsGraphManifold Y) :
    ∃ c : ClosedCode, c.IsReduced ∧ c.Realises Y := by
  obtain ⟨-, -, 𝒯, ⟨⟨hfin, hdis, h, -⟩, -⟩, hS⟩ := hgraph
  obtain ⟨-, -, _, -, _, hfinite⟩ := id hY
  obtain ⟨o⟩ := hor
  obtain ⟨Y', _, _, _, o', Φ, -⟩ := Manifold.exists_type_zero_diffeomorph o
  let e : Y ≃ₜ Y' := Φ.toHomeomorph.symm
  have := e.compactSpace
  have := e.t2Space
  have : ConnectedSpace Y' := e.surjective.connectedSpace e.continuous
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hlog : ∀ Θ : C(Y', Circle), ∃ f : C(Y', ℝ), ∀ x, Circle.exp (f x) = Θ x := fun Θ => by
    obtain ⟨f, hf⟩ := exists_exp_eq (Y := Y) Nat.card_pos.ne' (Θ.comp e)
    exact ⟨f.comp e.symm, fun x => (hf _).trans (congrArg Θ (e.apply_symm_apply x))⟩
  have hgeo := GeometricDecompositionReduction.IsGeometricFamily.image
    ⟨hfin, hdis, h, fun x hx => .inl (hS x hx)⟩ e
  obtain ⟨c, hc, hcY⟩ := exists_isReduced_of_family o'
    (forall_bicollar_exists_ball_of_homeomorph e hirr) hlog hgeo.1 hgeo.2.1 hgeo.2.2.1
    fun x hx => by
      have hU : (⋃₀ (image e '' 𝒯))ᶜ = e '' (⋃₀ 𝒯)ᶜ := by
        rw [image_compl_eq e.bijective, image_sUnion]
      obtain ⟨y, rfl⟩ := e.surjective x
      have hy : y ∉ ⋃₀ 𝒯 := fun hy => hx (by rw [← image_sUnion]; exact mem_image_of_mem e hy)
      obtain ⟨S⟩ := hS y hy
      exact ⟨S.map ((e.image _).trans (Homeomorph.setCongr (by
        rw [hU, e.image_connectedComponentIn hy])))⟩
  exact ⟨c, hc, hcY.congr e.symm⟩

end FurtherProofs.GraphManifold
