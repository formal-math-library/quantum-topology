/-
Product pieces of a bifold as parts of its orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GramMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OverCharts

/-!
# Product pieces as parts of the orbifold

A product piece of a bifold of dimension four is an isometry of a part of the cylinder over a bifold
of dimension three.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.exists_isLift`: the lifts of a piece.
* `FurtherProofs.Orbifold.Official.IsPiece.isIsometry`: a piece is an isometry.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index}

namespace IsPiece

variable (h : IsPiece g g' T c k)
include h

/-- **The lifts of a piece.** -/
theorem exists_isLift {t : ℝ} (ht : t ∈ T) (m : Bifold A') :
    ∃ (i : charts A') (p : Coord 4) (e : OpenPartialHomeomorph (ℝ × Over A') (Over A)),
      i = Over.index (lift m : Over A') ∧ p = timeCons t (Over.coord (lift m : Over A')) ∧
      OrbifoldSpace.IsLift (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (I := 𝓘(ℝ, Coord 4)) h.map (t, m) e ∧
        ∃ U, A.IsLift (k i) (chosen (k i) p).index U (toChosen (k i) p) ∧ ∀ q ∈ e.source,
          Over.index q.2 = i ∧ timeCons q.1 (Over.coord q.2) ∈ U ∧
            e q = Over.mk (chosen (k i) p).index
              (toChosen (k i) p (timeCons q.1 (Over.coord q.2))) := by
  obtain ⟨i, hi⟩ : ∃ i, i = Over.index (lift m : Over A') := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Over.coord (lift m : Over A') := ⟨_, rfl⟩
  have hxi : x ∈ A'.domain i := hx ▸ hi ▸ Over.coord_mem _
  obtain ⟨p, hp⟩ : ∃ p, p = timeCons t x := ⟨_, rfl⟩
  have hpi : p ∈ A.domain (k i) := hp ▸ h.timeCons_mem ht hxi
  obtain ⟨E, hE, hpE, hEp, hEl, hEa⟩ := exists_chosenChart hpi
  let δ := (Over.diffeomorph A' i).toOpenPartialHomeomorph
  let e : OpenPartialHomeomorph (ℝ × Over A') (Over A) :=
    ((OpenPartialHomeomorph.refl ℝ).prod δ.symm).trans
      (timeEquiv.toHomeomorph.toOpenPartialHomeomorph.trans E)
  have he (q : ℝ × Over A') : e q = E (timeCons q.1 (Over.coord q.2)) := rfl
  have hs {q : ℝ × Over A'} (hq : q ∈ e.source) : Over.index q.2 = i ∧
      timeCons q.1 (Over.coord q.2) ∈ E.source := ⟨hq.1.2, hq.2.2⟩
  refine ⟨i, p, e, hi, by rw [hp, hx], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, E.source, hEl, fun q hq =>
    ⟨(hs hq).1, (hs hq).2, (he q).trans (hEa _)⟩⟩
  · exact hE.contMDiffOn.comp (timeEquiv.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space
      (Over.contMDiff_coord.comp contMDiff_snd))).contMDiffOn fun q hq => (hs hq).2
  · have h1 : ContMDiffOn 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) ∞
        (fun y => ((E.symm y) 0, Over.mk i (spacePart (E.symm y)))) e.target := by
      have h2 : ContMDiffOn 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℝ × Coord 3) ∞
          (fun y => timeEquiv.symm (E.symm y)) e.target :=
        timeEquiv.symm.contDiff.contMDiff.comp_contMDiffOn
          (hE.contMDiffOn_symm.mono fun y hy => hy.1.1)
      exact (contDiff_fst.contMDiff.comp_contMDiffOn h2).prodMk
        ((Over.contMDiffOn_mk i).comp (contDiff_snd.contMDiff.comp_contMDiffOn h2)
          fun y hy => hy.2.2)
    exact h1
  · exact ⟨⟨mem_univ _, hi.symm⟩, mem_univ _, by
      show timeCons t (Over.coord (lift m : Over A')) ∈ E.source
      rwa [← hx, ← hp]⟩
  · show E (timeCons t (Over.coord (lift m : Over A'))) = lift (X := Bifold A) (c (t, m))
    rw [← hx, ← hp, hEp, chosen, hp, h.chart_timeCons i ht hxi]
    have h1 : A'.chart i x = m := by
      rw [hi, hx, chart_coord, proj_lift]
    rw [h1]
  · intro q hq
    have h1 := hEl.2.1 (hs hq).2
    rw [h.domain_eq] at h1
    exact ⟨h1.1, mem_univ _⟩
  · intro q hq
    have h1 := hEl.2.1 (hs hq).2
    rw [h.domain_eq] at h1
    rw [he, hEa]
    refine (proj_mk_of_isLift hEl (hs hq).2).trans ((h.chart_timeCons i h1.1 h1.2).trans ?_)
    rw [← (hs hq).1]
    rfl
  · intro q hq
    have h1 := hEl.2.1 (hs hq).2
    have h2 := hEl.2.2.1 (hs hq).2
    have h3 : e q ∈ (regular : Set (Over A)) ↔
        IsFree (A.axes (k i)) (timeCons q.1 (Over.coord q.2)) := by
      rw [he, hEa, mem_regular_iff, Over.index_mk, Over.coord_mk h2, ← not_iff_not,
        ← A.chart_mem_iff _ _ h2, ← A.chart_mem_iff _ _ h1, hEl.2.2.2.2 _ (hs hq).2]
    have h4 : q.2 ∈ (regular : Set (Over A')) ↔ IsFree (A'.axes i) (Over.coord q.2) := by
      rw [mem_regular_iff, (hs hq).1]
    rw [h3, h.axes_eq, WebProductCylinder.isFree_map]
    exact h4.symm.trans ⟨fun h5 => ⟨mem_univ _, h5⟩, And.right⟩

/-- **A piece is an isometry** of a part of the cylinder. -/
theorem isIsometry (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ho' : A'.IsOriented)
    (hA' : ∀ i, Convex ℝ (A'.domain i)) :
    (metricFrame g' ho' hA').cylinder.IsIsometry (metricFrame g ho hA) h.map := by
  rintro ⟨t, m⟩ hm
  obtain ⟨i, p, e, hi, hp, he, U, hU, hq⟩ := h.exists_isLift hm.1 m
  refine ⟨e, he, he.contMDiffOn, he.contMDiffOn_symm, fun q hqe => ?_⟩
  obtain ⟨hqi, hqU, -⟩ := hq q hqe
  have h1 := hU.2.1 hqU
  rw [h.domain_eq] at h1
  have h2 : Over.mk i (Over.coord q.2) = q.2 := by rw [← hqi, Over.mk_coord]
  obtain ⟨r, hr⟩ : ∃ r, r = timeCons q.1 (Over.coord q.2) := ⟨_, rfl⟩
  let θ : Coord 4 → ℝ × Over A' := fun z => (z 0, Over.mk i (spacePart z))
  have hθr : θ r = q := by
    rw [hr]
    exact Prod.ext rfl h2
  have hθ : ContMDiffAt 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) ∞ θ r := by
    have h4 : ContMDiffAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℝ × Coord 3) ∞ timeEquiv.symm r :=
      timeEquiv.symm.contDiff.contMDiff r
    exact ((contDiff_fst.contMDiff _).comp r h4).prodMk
      (((Over.contMDiffOn_mk i).contMDiffAt ((A'.isOpen_domain i).mem_nhds (hr ▸ h1.2))).comp r
        ((contDiff_snd.contMDiff _).comp r h4))
  have h3 : (metricFrame g' ho' hA').cylinder.cover.HasGram θ r
      (productGram (g'.gram i (Over.coord q.2))) := hr ▸ (hasGram g' ho' hA' h1.2).cylinder q.1
    (((Over.contMDiffOn_mk i).contMDiffAt ((A'.isOpen_domain i).mem_nhds h1.2)).mdifferentiableAt
      (by simp))
  have h4 := hasGram g ho hA (hU.2.2.1 hqU)
  have h5 : (jacobian (toChosen (k i) p) r)ᵀ * g.gram (chosen (k i) p).index (toChosen (k i) p r) *
      jacobian (toChosen (k i) p) r = productGram (g'.gram i (Over.coord q.2)) := by
    rw [hr, g.gram_lift _ _ U _ hU _ hqU]
    exact h.gram_timeCons i h1.1 h1.2
  have h6 : e ∘ θ =ᶠ[𝓝 r] Over.mk (chosen (k i) p).index ∘ toChosen (k i) p := by
    have h7 : ∀ᶠ z in 𝓝 r, θ z ∈ e.source :=
      hθ.continuousAt.eventually_mem (e.open_source.mem_nhds (hθr.symm ▸ hqe))
    have h8 : ∀ᶠ z in 𝓝 r, (timeEquiv.symm z).2 ∈ A'.domain i :=
      (continuous_snd.comp timeEquiv.symm.continuous).continuousAt.eventually_mem
        ((A'.isOpen_domain i).mem_nhds (hr ▸ h1.2))
    filter_upwards [h7, h8] with z hz hz'
    refine (hq _ hz).2.2.trans (congrArg (fun z => Over.mk _ (toChosen (k i) p z)) ?_)
    exact (congrArg (timeCons (z 0)) (Over.coord_mk hz')).trans (timeEquiv.apply_symm_apply z)
  have h7 := h3.exists_turn (hr ▸ h4) h5 (ho _ _ U _ hU _ (hr ▸ hqU)) (f := e)
    (hθr.symm ▸ (he.contMDiffAt hqe).mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp))
    ((hU.2.2.2.1.contDiffAt (hU.1.mem_nhds (hr ▸ hqU))).differentiableAt (by simp))
    (((Over.contMDiffOn_mk _).contMDiffAt ((A.isOpen_domain _).mem_nhds
      (hU.2.2.1 (hr ▸ hqU)))).mdifferentiableAt (by simp)) h6
  exact hθr ▸ h7

end IsPiece

end FurtherProofs.Orbifold.Official
