/-
A bend of stages is a stabilisation with long necks.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.LongNeck
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.BendEdge
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.NeckModuli
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GenericChoice
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GoodCentres

/-!
# Bends are stabilisations with long necks

When the stretched path of a generic path is regular in all classes, for each disc off the circles
and each short neck, a bend of stages is a stabilisation at one disc with arbitrarily short necks
whose stretched paths are regular.  A path is taken that is good for a dense sequence of centres and
a sequence of necks; the centres that are not in general position for it form a closed null set, so
the sequence contains one that is.

## Main definitions

* `FurtherProofs.FloerNaturality.HasGoodNecks X`: stretched paths are regular.
* `FurtherProofs.FloerNaturality.HasLongNecks m z P`: a disc has arbitrarily long necks.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasLongNecks_of_isBendChart`: bends are stabilisations
  with arbitrarily long necks.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis FloerTheory.StageEdges
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Placement
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- For every disc off the circles and every short neck the stretched path of a generic path is
regular in all classes. -/
def HasGoodNecks (X : BasedThreeManifold) [Fact (1 ≤ (3 : ℝ≥0∞))] : Prop :=
  ∀ (D : AnalyticDiagram X.orientation) (hd : 0 < D.genus + 1 - 1)
    (z : OpenPartialHomeomorph D.Surface ℂ) (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})),
    (∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal) →
    ∀ {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 16)),
      ∃ G : Set (data D hd).PathsOf, IsGδ G ∧ Dense G ∧ ∀ J ∈ G,
        (neckModel hd hzm hz hdisj hr).IsMinusRegular 3 (neckPath J.1 hd hzm hz hdisj hr)

/-- The disc `z` on the surface of the vertex `m`, in the region of the basepoint, *has long necks*
to vertices with the property `P`: for arbitrarily short necks the stretched stabilisation at the
disc is the diagram of such a vertex, its neck is long and its path is regular. -/
def HasLongNecks (m : FloerVertex X f s) (z : OpenPartialHomeomorph m.diagram.Surface ℂ)
    (P : FloerVertex X f s → Prop) : Prop :=
  ∃ (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω m.diagram.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1) ((⋃ i, range (m.diagram.lower i)) ∪
      (⋃ i, range (m.diagram.upper i)) ∪ {m.diagram.basepoint}))
    (hnear : ∀ p : Fin (m.diagram.genus + 1 - 1) → m.diagram.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ m.diagram.nearDiagonal),
    m.diagram.IsAdmissibleFor .minus s ∧
    (steepDatum hzm hz hdisj hnear m.mem_generic.1).IsGeneralPosition s ∧
    z.symm 0 ∈ connectedComponentIn
      ((⋃ i, range (m.diagram.lower i)) ∪ ⋃ i, range (m.diagram.upper i))ᶜ m.diagram.basepoint ∧
    ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (m' : FloerVertex X f s) (hd' : 0 < m'.diagram.genus + 1 - 1)
      (J' : m'.diagram.StructurePath), P m' ∧
      IsStretchedStabilisation (steepDatum hzm hz hdisj hnear m.mem_generic.1) ε m'.diagram J' ∧
      IsLongNeck (steepDatum hzm hz hdisj hnear m.mem_generic.1) ε s J' ∧
      AnalyticBridge.IsRegular m'.diagram hd' J'

/-- Necks to vertices with one property are necks to vertices with a weaker one. -/
theorem HasLongNecks.mono {m : FloerVertex X f s} {z : OpenPartialHomeomorph m.diagram.Surface ℂ}
    {P Q : FloerVertex X f s → Prop} (h : HasLongNecks m z P) (hPQ : ∀ m', P m' → Q m') :
    HasLongNecks m z Q :=
  let ⟨hzm, hz, hdisj, hnear, hadm, hgen, hreg, hε⟩ := h
  ⟨hzm, hz, hdisj, hnear, hadm, hgen, hreg,
    hε.mono fun _ ⟨m', hd', J', hP, h'⟩ => ⟨m', hd', J', hPQ m' hP, h'⟩⟩

section Neck

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1)

/-- A stretched stabilisation is regular in all classes when the path of its model is. -/
theorem isMinusRegular_of_isPlacedBy {z : OpenPartialHomeomorph D.Surface ℂ}
    {hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface} {hz : closedBall (0 : ℂ) 1 ⊆ z.target}
    {hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})}
    {hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal}
    {hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
    {ε : Ioo (0 : ℝ) (1 / 4)} (hε : ε.1 ∈ Ioc (0 : ℝ) (1 / 16))
    {h : (steepDatum hzm hz hdisj hnear hJ).ConnectedSum ε ≃ₜ D'.Surface}
    (e : D'.genus = D.genus + 1) (hp : (steepDatum hzm hz hdisj hnear hJ).IsPlacedBy ε D' J' h)
    (hreg : (neckModel hd hzm hz hdisj hε).IsMinusRegular 3 (neckPath J hd hzm hz hdisj hε))
    (hd' : 0 < D'.genus + 1 - 1) : (pointed D' hd').IsMinusRegular 3 J' := by
  rintro x' y' φ' u' hu' ⟨t, ht⟩
  have e' : D'.genus + 1 - 1 = D.genus + 1 := by omega
  obtain ⟨g, hgen⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  obtain ⟨x, rfl⟩ := g.surjective x'
  obtain ⟨y, rfl⟩ := g.surjective y'
  obtain ⟨x'', hx, hcx⟩ := exists_appendsCrossing_id e' ((hgen x _).2 rfl)
  obtain ⟨y'', hy, hcy⟩ := exists_appendsCrossing_id e' ((hgen y _).2 rfl)
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_curves hp
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass e' hp.1 hp.2.1 hp.2.2.1 hπ hρ hcx hcy (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨F, -, hF⟩ := exists_model_isCarriedClass hd hnear hJ hε
  obtain ⟨Ψ₀, hΨ₀⟩ := hF x y x'' y'' hx hy
  obtain ⟨ψ, rfl⟩ := (Ψ₀.trans Ψ).surjective φ'
  obtain ⟨v, hv, hvc, hvr⟩ := (hΨ (Ψ₀ ψ)).exists_disc u' hu'
  obtain ⟨u, hu, huc, hur⟩ := (hΨ₀ ψ).exists_disc v hv
  refine hvr (hur (hreg _ _ ψ u hu ?_))
  by_contra! hc
  exact ht ((hvc t ⟨-Complex.I, by simp⟩ (huc _ _ ((hc _).trans (hc _).symm))).trans
    (hu'.2.1.1 _ rfl))

include hd in
/-- **Long necks** at a disc in the region of the basepoint identify the moduli spaces, when its
centre is off a finite set. -/
theorem exists_finite_isLongNeck (hadm : D.IsAdmissibleFor Flavour.minus s)
    (hJ : J ∈ GenericPaths D) : ∃ F : Set D.Surface, F.Finite ∧
      ∀ (z : OpenPartialHomeomorph D.Surface ℂ)
        (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
        (hdisj : Disjoint (z.symm '' closedBall 0 1)
          ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
        (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
          (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal),
        z.symm 0 ∉ F → z.symm 0 ∈ connectedComponentIn
          ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ D.basepoint →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath),
          IsStretchedStabilisation (steepDatum hzm hz hdisj hnear hJ.1) ε D' J' →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' →
            IsLongNeck (steepDatum hzm hz hdisj hnear hJ.1) ε s J' := by
  obtain ⟨F, hF, h⟩ := exists_finite_hasDiagramDiscs hd hadm hJ
  refine ⟨F, hF, fun z hzm hz hdisj hnear hzF hreg => ?_⟩
  obtain ⟨c₀, hc₀, hev⟩ := h hzm hz hdisj hnear hzF hreg
  obtain ⟨r, hr0, hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  filter_upwards [Ioc_mem_nhdsGT hr0] with ε hε D' J' hstr hJ'
  refine ⟨hstr, hJ', fun ε' h0 h1 => ?_⟩
  obtain ⟨hε', ⟨l, hl, hl4⟩, hdiscs⟩ := hr ⟨h0, h1.trans hε.2⟩
  have hε₄ : ε' ∈ Ioo (0 : ℝ) (1 / 4) := ⟨h0, hε'.2.trans_lt (by norm_num)⟩
  exact ⟨⟨ε', hε₄⟩, rfl, fun x hx y hy x' y' hxx hyy => ⟨fun φ _ _ _ => hJ.2.2 x y φ,
    hasRegularLowDiscs_of_hasDiagramDiscs hd hnear hJ.1 (ε := ⟨ε', hε₄⟩) hε' hdiscs x' ⟨x, hx, hxx⟩
      y' ⟨y, hy, hyy⟩,
    exists_homeomorph_of_hasDiagramDiscs hd hnear hJ.1 (ε := ⟨ε', hε₄⟩) hε' hdiscs
      (isLowRegular_of_mem_genericPaths hd hJ _) hc₀ hl hl4 hx hy x' y' hxx hyy⟩⟩

end Neck

section Bend

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hgood : HasGoodNecks X)
    {A B : MOV.Stage X.toClosed} {n n' : FloerVertex X f s} (hn : A.IsOver n.diagram)
    (hn' : B.IsOver n'.diagram) (hadm : n.diagram.IsAdmissibleFor .minus s)
    {ψ : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))} {q : A.diagram.Surface}
    {g : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hψ : MOV.IsBendChart ∅ A.side B.side ψ) (hq : A.map q = ψ.symm 0)
    (hlow : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)))
    (hupp : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.upper i)))
    (hbase : Disjoint ψ.source (range (A.map ∘ A.diagram.w)))
    (hm : ∃ m, q ∈ connectedComponentIn
      (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m))
    (hg : A.diagram.IsStabilisationMap B.diagram q g)
    (hw : range B.diagram.w = g '' range A.diagram.w)
    (hoff : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → B.map (g x) = A.map x)
include hgood hn hn' hadm hψ hq hlow hupp hbase hm hg hw hoff

/-- **A bend of stages is a stabilisation with arbitrarily long necks** at one disc. -/
theorem exists_hasLongNecks_of_isBendChart :
    ∃ (m : FloerVertex X f s) (z : OpenPartialHomeomorph m.diagram.Surface ℂ),
      A.IsOver m.diagram ∧ HasLongNecks m z (fun m' => B.IsOver m'.diagram) ∧
      ∃ c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3)),
        c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier ∧ closedBall 0 1 ⊆ c.target ∧
        c.symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 128 ∧
        (∀ x, x ∈ z.symm '' closedBall 0 1 ↔ m.diagram.inclusion x ∈ c.symm '' closedBall 0 1) ∧
        ∀ x ∉ c.symm '' closedBall 0 1, x ∈ B.side ↔ x ∈ A.side := by
  by_contra hgoal
  obtain ⟨m, hm⟩ := hm
  obtain ⟨c, hc, hcs, hct, hcψ, hc0, hcU, hcin, hcV⟩ := exists_flatBall hψ
  have hside := isSide_of_isOver hn
  have hgn := hn.isDiagramOverStage.genus_pos
  have hR : (1 : ℝ) < 9 / 8 := by norm_num
  have hball : ball (0 : EuclideanSpace ℝ (Fin 3)) (9 / 8) ⊆ c.target :=
    ball_subset_closedBall.trans hct
  have hcsrc : ∀ x ∈ c.symm '' ball 0 (9 / 8), x ∈ ψ.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact hcs ▸ c.map_target (hball hv)
  have hfr : frontier A.side = closure A.side \ A.side := A.isOpen_side.frontier_eq
  have hout : ∀ x, n.diagram.inclusion x ∈ c.symm '' ball 0 (9 / 8) →
      x ∉ (⋃ i, range (n.diagram.lower i)) ∪ (⋃ i, range (n.diagram.upper i)) ∪
        {n.diagram.basepoint} := fun x hx hxC => by
    have hxψ := hcsrc _ hx
    rcases hxC with (hxC | hxC) | hxC
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxC
      obtain ⟨j, hj⟩ := hn.lower_eq.le (mem_range_self i)
      exact disjoint_left.1 (hlow j) hxψ (hj.ge (mem_range_self t))
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxC
      obtain ⟨j, hj⟩ := hn.upper_eq.le (mem_range_self i)
      exact disjoint_left.1 (hupp j) hxψ (hj.ge (mem_range_self t))
    · refine disjoint_left.1 hbase hxψ ?_
      rw [range_comp, mem_singleton_iff.1 hxC]
      exact hn.basepoint_eq.ge rfl
  -- data with a holomorphic disc
  obtain ⟨D, z, hDA, hzm, hz, hmem, hdisj, hnear, hrig⟩ := exists_discDiagram n.diagram (by omega)
    hc hR hball (fun x hx => by
      rw [mem_range_inclusion_iff hn, ← hcU x hx, hfr]
      rfl) hout
  have hD := hDA A hn
  have hDadm : ∀ f, n.diagram.IsAdmissibleFor f s → D.IsAdmissibleFor f s := fun f h =>
    hD.isAdmissibleFor ((hn.isDiagramOverStage.isAdmissibleFor_iff hside).1 h)
  have hDg := hD.isDiagramOverStage.genus_pos
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hz00 : D.inclusion (z.symm 0) = A.map q := by
    obtain ⟨v, hv, he⟩ := (hmem 0 zero_le_one _).1 (mem_image_of_mem _ (mem_closedBall_self le_rfl))
    rw [closedBall_zero, mem_singleton_iff] at hv
    rw [← he, hv, hc0, hq]
  -- a path which is good for a dense sequence of centres and a sequence of necks
  let a : ℕ → ball (0 : ℂ) 1 := TopologicalSpace.denseSeq _
  choose z' hzm' hz' hz0 hzc hzb using fun k =>
    exists_chart_centre hzm hz (mem_ball_zero_iff.1 (a k).2)
  let r : ℕ → ℝ := fun j => 1 / 16 / (j + 1)
  have hr : ∀ j, r j ∈ Ioc (0 : ℝ) (1 / 16) := fun j =>
    ⟨by positivity, div_le_self (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have hr0 : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_const_div_atTop_nhds_zero_nat (1 / 16 : ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
      fun j => by simp [r], Eventually.of_forall fun j => (hr j).1⟩
  have hdisj' : ∀ k, Disjoint ((z' k).symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}) :=
    fun k => (hzc k).symm ▸ hdisj
  have hnear' : ∀ k (p : Fin (D.genus + 1 - 1) → D.Surface),
      (∃ i, p i ∈ (z' k).symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal :=
    fun k => (hzc k).symm ▸ hnear
  choose G hG hG' hGr using fun t : ℕ × ℕ => hgood D hd (z' t.1) (hzm' t.1) (hz' t.1) (hdisj' t.1)
    (hnear' t.1) (hr t.2)
  obtain ⟨⟨J, hJp⟩, hJ, hJG⟩ := exists_mem_genericPaths_forall_mem hd hG hG'
  -- a centre in general position
  obtain ⟨F, hF, hlong⟩ := exists_finite_isLongNeck hd (hDadm _ hadm) hJ
  obtain ⟨b, hb, hb0, hgen⟩ := exists_isClosed_isGeneralPosition hd (hDadm _ hadm) hJ hzm hz
    (hdisj.mono_right subset_union_left)
  obtain ⟨k, hk⟩ : ∃ k, (a k).1 ∉ b ∪ z '' F := by
    have hcl : IsClosed (b ∪ z '' F) := hb.union (hF.image z).isClosed
    obtain ⟨v, hv, hvn⟩ : ∃ v ∈ ball (0 : ℂ) 1, v ∉ b ∪ z '' F := by
      by_contra! h
      exact (isOpen_ball.measure_pos MeasureTheory.volume ⟨0, mem_ball_self one_pos⟩).ne'
        (MeasureTheory.measure_mono_null h
          (MeasureTheory.measure_union_null hb0 ((hF.image z).measure_zero _)))
    exact (TopologicalSpace.denseRange_denseSeq (ball (0 : ℂ) 1)).exists_mem_open
      (hcl.isOpen_compl.preimage continuous_subtype_val) ⟨⟨v, hv⟩, hvn⟩
  rw [mem_union, not_or] at hk
  have hak : (a k).1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (a k).2
  have hreg : (z' k).symm 0 ∈ connectedComponentIn
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ D.basepoint := by
    have hsub : z.symm '' closedBall 0 1 ⊆
        ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ :=
      fun x hx hxC => disjoint_left.1 hdisj hx (Or.inl hxC)
    rw [connectedComponentIn_eq (mem_component_basepoint hD hm hz00), hz0]
    exact IsPreconnected.subset_connectedComponentIn
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (z.continuousOn_symm.mono hz))
      (mem_image_of_mem _ (mem_closedBall_self zero_le_one)) hsub (mem_image_of_mem _ hak)
  have hmap : ∀ x, A.map x ∉ c.symm '' closedBall 0 1 → B.map (g x) = A.map x := fun x hx =>
    hoff x fun hxψ => by
      by_contra hlt
      exact hx (hcin _ (hcs ▸ hxψ) (A.placed.range_eq.le (mem_range_self x)) (not_le.1 hlt))
  have hsum := eventually_exists_over (hzm' k) (hz' k) (hdisj' k) (hnear' k) hJ.1 hrig hD hn' hg hw
    hc ((closedBall_subset_closedBall hR.le).trans hct) (by
      rw [hzb]
      exact ⟨_, mem_image_of_mem _ (mem_ball_self one_pos), hz00⟩)
    (fun x => by rw [hzc]; exact hmem 1 le_rfl x) hmap hcV
  have hgen' : (steepDatum (hzm' k) (hz' k) (hdisj' k) (hnear' k) hJ.1).IsGeneralPosition s :=
    fun x y φ hφ u hu ζ hζ ⟨p, hp, i, hi⟩ => by
      have h := hgen _ hak hk.1 x y φ hφ u hu ζ hζ ⟨p, hp, i, hi.trans (hz0 k)⟩
      rw [← hz0] at h
      exact h
  refine hgoal ⟨⟨D, J, (singleton_eq_singleton_iff.1
      (hD.basepoint_eq.symm.trans hn.basepoint_eq)).trans n.inclusion_basepoint,
      hDadm f n.isAdmissible, hJ⟩, z' k, hD, ⟨hzm' k, hz' k, hdisj' k, hnear' k, hDadm _ hadm,
    hgen', hreg, hr0.frequently ((hr0.eventually (hsum.and (hlong (z' k) (hzm' k) (hz' k) (hdisj' k)
      (hnear' k) (fun h => hk.2 ⟨_, h, by rw [hz0, z.right_inv (hz hak)]⟩) hreg))).mono
        fun j ⟨⟨D', J', hstr, hsym, hB⟩, hε⟩ => ?_).frequently⟩,
    c, hc, (closedBall_subset_closedBall hR.le).trans hct,
    (image_mono (closedBall_subset_closedBall hR.le)).trans hcψ, fun x => ?_, hcV⟩
  · rw [← hmem 1 le_rfl x, ← hzc k]
  · have hd' : 0 < D'.genus + 1 - 1 := by have := hB.isDiagramOverStage.genus_pos; omega
    obtain ⟨J₁, hJ₁⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D'
    refine ⟨⟨D', J₁, (singleton_eq_singleton_iff.1
        (hB.basepoint_eq.symm.trans hn'.basepoint_eq)).trans n'.inclusion_basepoint,
        hB.isAdmissibleFor (hn'.stage_isAdmissibleFor (isSide_of_isOver hn')), hJ₁⟩, hd', J', hB,
      hstr, hε D' J' hstr hsym, hsym, ?_⟩
    obtain ⟨e, hε4, p, hp⟩ := hstr
    exact isMinusRegular_of_isPlacedBy hd (hr j) e hp (hGr (k, j) _ (hJG (k, j))) hd'

end Bend

end FurtherProofs.FloerNaturality

end
