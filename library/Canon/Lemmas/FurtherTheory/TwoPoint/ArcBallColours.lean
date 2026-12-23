/-
The colours of the marks of arc balls.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.CGP.GluingExists.EndGerm
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.RibbonGraph.NearFace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The colours at the ends of arc balls

The graph of a decorated cobordism reaches each marked point of its outgoing end by ribbons of the
colour of the point.  In arc balls these ribbons run on the axis, so a marked point is at a pole
of one of the spheres and has the colour of the band that starts at that pole.

## Main results

* `FurtherTheory.TwoPoint.exists_pole_colour`: the pole and the colour of a marked point of arc
  balls.
-/

open CategoryTheory DGGPR RibbonGraphB RibbonGraphB.Diagram Set Filter
open DefectTQFT DefectTQFT.FRS Manifold
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.TwoPoint

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- On the line of the collar at a marked point of the outgoing end the graph has, arbitrarily
near the end, a ribbon point of the colour of the marked point. -/
theorem exists_colour_near_top {R S : DecoratedSurface C} (B : DecoratedCobordism R S)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Ioo (0 : ℝ) ε, ∃ z ∈ B.graph.figure.1,
      z.1 = B.toBordismB.outCollar (halfLineMk u, p.pt) ∧ z.2.2.2 = p.colour := by
  obtain ⟨a, ha, hn, hcol, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, -, hprod⟩ :=
    B.graph.marks_top p hp
  obtain ⟨η', hη', hvert, -, hex⟩ := B.graph.diagram.exists_nearFace true
  have hbij : ∀ x ∈ B.graph.nhd, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.graph.chart hn) x) := fun x hx => by
    obtain ⟨L, hL, -⟩ := B.graph.preservesAt_chart hn x hx
    exact (funext hL : ⇑L = _) ▸ L.injective
  obtain ⟨η, κ, -, hηle, -, -, -, -, hκpos, -, hsmall, hval⟩ :=
    CGP.exists_height_of_product hU haU hδ hk hk01 hlim hprod
      B.toBordismB.isLocalDiffeomorph_outCollar B.toBordismB.injective_outCollar
      B.graph.isOpen_nhd (B.graph.contMDiffOn_chart hn) hbij (B.graph.injOn_chart hn) hη'.1
  obtain ⟨z, hz, hzε⟩ := hsmall ε hε
  obtain ⟨hlo, hhi⟩ : 1 - η < z ∧ z < 1 := by
    rw [CGP.mem_nearLevel_iff, if_pos rfl] at hz
    exact ⟨hz.2.2, hz.2.1⟩
  obtain ⟨ρ, σ, hσ, hρσ⟩ := hex a ha (1 - z) ⟨by linarith, by linarith⟩
  have hpos : B.graph.diagram.strand ρ σ = (a.1.1, a.1.2, z) := by
    rw [hρσ]
    simp [RibbonGraphB.level, RibbonGraphB.outward]
  have hcube : B.graph.diagram.strand ρ σ ∈ openCube :=
    B.graph.diagram.strand_mem_openCube ρ σ (Ioo_subset_Icc_self hσ) fun e _ he => by
      cases e <;> simp [RibbonGraphB.level] at he <;> linarith [hσ.1, hσ.2]
  obtain ⟨a', ha', h1, h2, -, hcolρ, -, -, -⟩ := hvert ρ σ (Ioo_subset_Icc_self hσ) hcube (by
    rw [hpos]
    simp [depth, RibbonGraphB.level, RibbonGraphB.outward]
    linarith)
  obtain rfl : a' = a := B.graph.top.position_injective a' ha' a ha
    (Prod.ext (h1.symm.trans (congrArg Prod.fst hpos))
      (h2.symm.trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpos)))
  have hmem : (B.graph.diagram.strand ρ σ,
      (1 * outward (B.graph.diagram.graph.dir ρ)) • deriv (B.graph.diagram.strand ρ) σ,
      (1 : ℝ) • B.graph.diagram.framing ρ σ + (0 : ℝ) • deriv (B.graph.diagram.strand ρ) σ,
      B.graph.diagram.colouring.ribbon ρ) ∈ B.graph.diagram.figure.1 :=
    ⟨ρ, σ, Ioo_subset_Icc_self hσ, 1, one_pos, 1, one_pos, 0, rfl⟩
  refine ⟨κ z, ⟨hκpos z hz, hzε⟩, _,
    (CobordismGraph.mem_figure_fst_iff _ _).2 ⟨hn, _, hmem, hcube, rfl⟩, ?_, hcolρ.trans hcol⟩
  show B.graph.chart hn (B.graph.diagram.strand ρ σ) = _
  rw [hpos, (hval a'.1 haU z hz).2, hg]

variable {S : DecoratedSurface C} {J : Type} {coord : S.surface.carrier → J × (ℝ × ℝ × ℝ)}
  {colour : J → Bool → C} {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
  {B : DecoratedCobordism DecoratedSurface.empty S}

/-- **Marks of arc balls**: a marked point lies on the axis of its sphere, above or below the
centre, and has the colour of the band that runs from there. -/
theorem exists_pole_colour (hB : IsArcBalls coord colour coupon B)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    ∃ i b, ∃ r ∈ Icc (1 / 4 : ℝ) 1,
      coord p.pt = (i, (0, 0, side b * r)) ∧ p.colour = colour i b := by
  obtain ⟨-, Ψ, hopen, -, -, hs, -, hout, hfig, -⟩ := hB
  let q : ℝ → B.toBordismB.carrier := fun u => B.toBordismB.outCollar (halfLineMk u, p.pt)
  have hq : Continuous q := B.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    (continuous_halfLineMk.prodMk continuous_const)
  have hf : Continuous fun u => (Ψ (q u)).2 := hs.continuous.comp hq
  have hends : Ψ (q 0) = coord p.pt := hout p.pt
  have hfreq : ∃ᶠ u in 𝓝[>] (0 : ℝ), ∃ i b, ∃ r ∈ Ico (1 / 4 : ℝ) 1,
      Ψ (q u) = (i, (0, 0, side b * r)) ∧ p.colour = colour i b := by
    rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
    intro ε hε
    obtain ⟨u, hu, z, hz, hpt, hcol⟩ := exists_colour_near_top B hp hε
    rw [hfig] at hz
    obtain ⟨i, b, r, hr, -, -, -, -, -, hΨ, hc, -⟩ := hz
    exact ⟨u, hu, i, b, r, hr, by rw [show q u = z.1 from hpt.symm, hΨ],
      hcol.symm.trans hc⟩
  have hidx : ∀ᶠ u in 𝓝[>] (0 : ℝ), (Ψ (q u)).1 = (coord p.pt).1 :=
    nhdsWithin_le_nhds (hq.continuousAt.eventually
      ((hopen (coord p.pt).1).mem_nhds (congrArg Prod.fst hends)))
  have hboth : ∃ b, ∃ᶠ u in 𝓝[>] (0 : ℝ), ∃ r ∈ Ico (1 / 4 : ℝ) 1,
      (Ψ (q u)).2 = (0, 0, side b * r) ∧ p.colour = colour (coord p.pt).1 b := by
    by_contra hne
    push Not at hne
    refine hfreq ?_
    filter_upwards [hidx, hne true, hne false] with u hu ht hF
    rintro ⟨i, b, r, hr, hΨ, hcol⟩
    obtain rfl : i = (coord p.pt).1 := (congrArg Prod.fst hΨ).symm.trans hu
    cases b
    · exact hF r hr (congrArg Prod.snd hΨ) hcol
    · exact ht r hr (congrArg Prod.snd hΨ) hcol
  obtain ⟨b, hb⟩ := hboth
  obtain ⟨_, r₀, -, -, hcol⟩ := hb.exists
  have hclosed : IsClosed
      ((fun r : ℝ => ((0, 0, side b * r) : ℝ × ℝ × ℝ)) '' Icc (1 / 4 : ℝ) 1) :=
    (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨r, hr, hrp⟩ := hclosed.mem_of_frequently_of_tendsto
    (hb.mono fun u ⟨r, hr, hΨ, _⟩ => ⟨r, Ico_subset_Icc_self hr, hΨ.symm⟩)
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact ⟨(coord p.pt).1, b, r, hr,
    Prod.ext rfl ((congrArg Prod.snd hends).symm.trans hrp.symm), hcol⟩

end FurtherTheory.TwoPoint

end
