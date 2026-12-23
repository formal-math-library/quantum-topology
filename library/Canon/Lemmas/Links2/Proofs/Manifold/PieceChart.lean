import Canon.CobordismLow.Framed.Surface
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Manifold.RegularCut

/-!
# Parametrised pieces of a subset of a manifold

`Manifold.PieceChart I J K` parametrises a piece of a subset `K` of a manifold by an open part of
any model with corners `I`, with a smooth retraction.  For the model `ℝ^d` and a subset of a normed
space this is the official chart `CobordismLow.SubmanifoldChart d K` of a submanifold, except that
the official retraction is required to map its whole domain to the parameters, not only the points
of `K`.  This holds on a smaller domain with the same points of `K`, so that the submanifolds
without boundary are the same.

## Main results

* `Published2.Links.PieceChart.equiv`: the official charts are those charts of the proofs for which
  the retraction has its values in the parameters.
* `Published2.Links.PieceChart.shrink`: every chart of the proofs becomes one on a smaller domain.
* `Published2.Links.PieceChart.isSubmanifold_iff`: the submanifolds are the same.
* `Published2.Links.PieceChart.isEmbeddedSubmanifold`: for every model with corners, a subset with
  such charts is an embedded submanifold in the official sense.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PieceChart

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V}

/-- The official charts of a subset of a normed space are the charts of the proofs, for the model
`ℝ^d`, the retraction of which maps its whole domain to the parameters. -/
def equiv : CobordismLow.SubmanifoldChart d S ≃
    {c : _root_.Manifold.PieceChart 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, V) S //
      MapsTo c.coord c.source c.domain} where
  toFun c :=
    ⟨{ source := c.source
       domain := c.domain
       coord := c.coord
       param := c.param
       isOpen_source := c.isOpen_source
       isOpen_domain := c.isOpen_domain
       contMDiffOn_coord := c.contDiffOn_coord.contMDiffOn
       contMDiffOn_param := by simpa using c.contDiffOn_param.contMDiffOn
       coord_mem := fun x hx => ⟨c.coord_mem x hx.2, by simp⟩
       param_mem := fun z hz => c.param_mem z hz.1
       param_coord := c.param_coord
       coord_param := fun z hz => c.coord_param z hz.1 }, c.coord_mem⟩
  invFun c :=
    { domain := c.1.domain
      source := c.1.source
      param := c.1.param
      coord := c.1.coord
      isOpen_domain := c.1.isOpen_domain
      isOpen_source := c.1.isOpen_source
      contDiffOn_param := by simpa using c.1.contMDiffOn_param.contDiffOn
      contDiffOn_coord := c.1.contMDiffOn_coord.contDiffOn
      param_mem := fun z hz => c.1.param_mem z ⟨hz, by simp⟩
      coord_mem := c.2
      coord_param := fun z hz => c.1.coord_param z ⟨hz, by simp⟩
      param_coord := c.1.param_coord }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every chart of the proofs, for the model `ℝ^d`, is an official chart after its domain in the
normed space has been made smaller. -/
def shrink (c : _root_.Manifold.PieceChart 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, V) S) :
    CobordismLow.SubmanifoldChart d S :=
  equiv.symm
    ⟨{ c with
        source := c.source ∩ c.coord ⁻¹' c.domain
        isOpen_source :=
          c.contMDiffOn_coord.continuousOn.isOpen_inter_preimage c.isOpen_source c.isOpen_domain
        contMDiffOn_coord := c.contMDiffOn_coord.mono inter_subset_left
        coord_mem := fun x hx => c.coord_mem x ⟨hx.1, hx.2.1⟩
        param_mem := fun z hz =>
          ⟨(c.param_mem z hz).1, (c.param_mem z hz).2, by
            rw [mem_preimage, c.coord_param z hz]
            exact hz.1⟩
        param_coord := fun x hx => c.param_coord x ⟨hx.1, hx.2.1⟩ }, fun _ hx => hx.2⟩

/-- The smaller domain contains the same points of the subset. -/
theorem inter_source_shrink (c : _root_.Manifold.PieceChart 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, V) S) :
    S ∩ (shrink c).source = S ∩ c.source :=
  Subset.antisymm (inter_subset_inter_right _ inter_subset_left)
    fun x hx => ⟨hx.1, hx.2, (c.coord_mem x hx).1⟩

/-- **Charts of submanifolds.** A subset of a normed space is a submanifold of dimension `d` without
boundary in the official sense exactly when each of its points lies in a piece that is parametrised
in the sense of the proofs, with the model `ℝ^d`. -/
theorem isSubmanifold_iff : CobordismLow.IsSubmanifold d S ↔
    ∀ p ∈ S, ∃ c : _root_.Manifold.PieceChart 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, V) S, p ∈ c.source := by
  refine forall₂_congr fun p hp => ⟨fun ⟨c, hc⟩ => ⟨(equiv c).1, hc⟩, fun ⟨c, hc⟩ => ⟨shrink c, ?_⟩⟩
  exact ((inter_source_shrink c).symm.subset ⟨hp, hc⟩).2

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {K : Set M}

/-- A subset of a manifold with corners that is covered by parametrised pieces is an embedded
submanifold in the official sense, with the charts that these pieces give, for every model with
corners. -/
theorem isEmbeddedSubmanifold
    (h : ∀ x : K, ∃ c : _root_.Manifold.PieceChart I J K, (x : M) ∈ c.source) :
    letI := _root_.Manifold.PieceChart.chartedSpace h
    haveI := _root_.Manifold.PieceChart.isManifold h
    _root_.Manifold.IsEmbeddedSubmanifold I J ((↑) : K → M) :=
  letI := _root_.Manifold.PieceChart.chartedSpace h
  haveI := _root_.Manifold.PieceChart.isManifold h
  ⟨.subtypeVal, _root_.Manifold.PieceChart.contMDiff_val h,
    _root_.Manifold.PieceChart.injective_mfderiv_val h⟩

end Published2.Links.PieceChart

end
