/-
Flat connections with the smallest stabiliser are open among the flat connections.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatSections
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.HolonomyFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliBase
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliHolonomy
import Canon.Lemmas.Goldman.Symplectic.CentraliserOpen

/-!
# Openness of the smallest stabiliser

For a compact group the flat connections with the smallest stabiliser are open among the flat
connections: in a smooth family of flat connections they have an open set of parameters. Their
holonomies have the centre as centraliser, which is an open condition.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.isOpen_hasSmallestStabiliser`
-/

open Bundle MulOpposite Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {P : SurfaceBundle I G}

/-- In a smooth family of flat connections those with the smallest stabiliser have an open set of
parameters. -/
theorem isOpen_hasSmallestStabiliser {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    (hflat : ∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) :
    IsOpen {v | P.HasSmallestStabiliser (γ v)} := by
  obtain ⟨C, _, x, g, q, hq, hx, -⟩ := SurfaceBundle.exists_baseData P
  have hloc : ∀ v y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection (γ v) U s := fun v y => by
    obtain ⟨U, s, hs, hy, -, -⟩ := SurfaceBundle.exists_isHorizontalSection (hflat v) (q y)
    exact ⟨U, s, hq y ▸ hy, hs⟩
  choose τ hτ using fun v => SurfaceBundle.exists_isFlatTransport hq (hloc v)
  have e : {v | P.HasSmallestStabiliser (γ v)} = ⋂ c, (fun v => (τ v).loopHom (x c)) ⁻¹'
      Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G := Set.ext fun v => by
    rw [mem_iInter]
    exact stabiliser_eq_central_iff_centralLocus hq (hτ v) (hloc v) fun y => (hx y).exists
  let := LieGroup.modelChartedSpace I G
  have := LieGroup.lieGroup_model I G
  rw [e]
  refine isOpen_iInter_of_finite fun c => ?_
  let _ := Goldman.homTopology (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ G
  refine (Goldman.isOpen_centralLocus_of_compact (E := E) _).preimage
    (continuous_induced_rng.2 (continuous_pi fun a => ?_))
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective a.unop
  refine (SurfaceBundle.contMDiff_flatTransport hq hτ (fun y => ?_) l).continuous.congr fun v => ?_
  · obtain ⟨U, -, hy, -, hU⟩ := SurfaceBundle.exists_horizontalFamily hγ hflat y
    obtain ⟨s, hs, -, hh⟩ := hU (q y) (hq y)
    exact ⟨U, hy, s, hs, hh⟩
  · show (τ v).toFun l = (τ v).loopHom (x c) a
    rw [← op_unop a, ← hl, PathTransport.loopHom_apply]

end FurtherTheorems.ChernSimonsMomentMap
