/-
A parametrised boundary is moved to a landed one.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Landing
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CentreOrientation
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.BetaBody

/-!
# Landed parametrisations

The points of the start that are neither feet nor carried onto a circle above form a non-empty
open set.  An orientation preserving parametrisation of the start is therefore carried by an
isotopy to a landed one.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.LandedExistence`, over
fewer files.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_isLanded`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Metric
open FurtherProofs.ImmersedCurves BorderedFloer

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} [IsEmpty N.carrier] {f : W.carrier → ℝ}
  {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ} {top : W.carrier}
  {Θ : ℝ → W.carrier → W.carrier}

/-- **Landing**: an orientation preserving parametrisation of the start is carried by an isotopy
of the start to a landed one, which still preserves orientation. -/
theorem IsMiddleFlow.exists_isLanded [PreconnectedSpace M.carrier]
    (F : IsMiddleFlow W f v δ low high top c v' Θ) (ψ : Z.Surface ≃ₜ M.carrier)
    (hor : PreservesBoundaryOrientation Z W.orientation
      fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) :
    ∃ G : I → M.carrier ≃ₜ M.carrier, Continuous (fun p : I × M.carrier => G p.1 p.2) ∧
      (∀ x, G 0 x = x) ∧
      IsLanded W f v δ low high c Θ (ψ.trans (G 1)) ∧
      PreservesBoundaryOrientation Z W.orientation
        fun x => W.inCollar (Manifold.halfLineMk 0, G 1 (ψ x)) := by
  obtain ⟨H, hH, hH0, hdisc, hcore⟩ := Z.exists_isotopy_regular ψ
  obtain ⟨n, e, b, hs⟩ := F.exists_isUpperSlabs
  -- where the disc may land
  set O : Set M.carrier := {x | x ∉ columnFeet W f δ low Θ ∧
    column W f δ c Θ c x ∉ ⋃ i, range (b i)}
  have hcl : IsClosed (⋃ i, range (b i)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hs.contMDiff_circle i).continuous).isClosed
  have hcol : ContinuousOn (fun x => column W f δ c Θ c x) (columnFeet W f δ low Θ)ᶜ :=
    F.continuousOn_column.comp (g := fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2)
      (f := fun x => ((c : ℝ), x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => F.middle_mem_domain hx ⟨F.middle_pos.le, le_rfl⟩
  have hO : IsOpen O :=
    hcol.isOpen_inter_preimage F.finite_columnFeet.isClosed.isOpen_compl hcl.isOpen_compl
  have hOne : O.Nonempty := by
    obtain ⟨x, hx⟩ : (columnFeet W f δ low Θ)ᶜ.Nonempty := by
      have : Infinite (ball (0 : ℂ) 1) :=
        (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).to_subtype
      have : Infinite M.carrier := Infinite.of_injective
        (fun z : ball (0 : ℂ) 1 => ψ (Z.discEmb z))
        (ψ.injective.comp Z.isOpenEmbedding_discEmb.injective)
      exact F.finite_columnFeet.infinite_compl.nonempty
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (F.eventually_exists_column_eq hx)
    obtain ⟨q, hqU, hq⟩ :=
      mem_closure_iff_nhds.1 (hs.middle_subset_closure (F.f_column_middle hx)) U hU
    obtain ⟨y, hy, hyq⟩ := hUsub ⟨hqU, hq.1⟩
    exact ⟨y, hy, hyq ▸ hq.2⟩
  obtain ⟨H', hH', hH'0, hdisc', hcore', hland, hcfeet⟩ :=
    Z.exists_isotopy_landing (ψ.trans (H 1)) hdisc hcore F.finite_columnFeet hO hOne
  set G : I → M.carrier ≃ₜ M.carrier := fun t => (H t).trans (H' t)
  have hG : Continuous fun p : I × M.carrier => G p.1 p.2 :=
    hH'.comp (continuous_fst.prodMk hH)
  have hG0 : ∀ x, G 0 x = x := fun x => (hH'0 _).trans (hH0 x)
  have hor' : PreservesBoundaryOrientation Z W.orientation
      fun x => W.inCollar (Manifold.halfLineMk 0, G 1 (ψ x)) :=
    (preservesBoundaryOrientation_isotopy_iff ψ G hG 0 1).1 (by simpa only [hG0] using hor)
  refine ⟨G, hG, hG0, ⟨hdisc', hcore', fun z hz => (hland z hz).2, fun z hz p hp hph hlim => ?_,
    hcfeet, ?_⟩, hor'⟩
  · exact (hland z hz).1.2 (hs.iUnion_range_circle.superset
      (show column W f δ c Θ c _ ∈ {q | f q = c ∧ _} from
        ⟨F.f_column_middle (hland z hz).2, p, hp, hph, hlim⟩))
  · exact F.isPositiveFrame_centre (ψ.trans (G 1)) (hdisc' 0 (by norm_num)) hor'

end BorderedFloer

end FurtherProofs.ImmersedCurves
