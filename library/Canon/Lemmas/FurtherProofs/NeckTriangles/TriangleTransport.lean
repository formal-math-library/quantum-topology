/-
Regular triangles under a local diffeomorphism that carries one family of structures to another.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Regular
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections

/-!
# Regular triangles under a local intertwiner

Let `Θ` be a diffeomorphism of an open subset of `X` onto one of `X'` that carries the three tori
to the three tori and, near the graph of a triangle, the family of structures `J` over the triangle
to `J'`.  A regular triangle of `J` with values in the source of `Θ` is a section of a chart family
with values near its graph: a given chart family is shifted along the fibres by a smooth field
close to the section, real on the edges and zero near the vertices.  So `Θ` carries the shifted
family to one along the image of the triangle, in which the equation has the same coefficients
near the section, and the image is regular for `J'`.

## Main results

* `FurtherProofs.NeckTriangles.exists_field_near`: a smooth field close to a section.
* `FurtherProofs.NeckTriangles.exists_recentred_triangleChart`: the shifted chart family.
* `FurtherProofs.NeckTriangles.comp_intertwiner_triangleChart`: the image of a chart family.
* `FurtherProofs.NeckTriangles.isRegularTriangle_of_intertwines`: the image of a regular
  triangle is regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Punctured

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section of the strip without the origin is the uniform limit of smooth fields that vanish
near the ends and are real on the edges. -/
theorem exists_field_near (hp : 2 < p) (hp' : p ≠ ⊤) (ξ : PuncturedSections d isSpaced_zero p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ × ℝ → Fin d → ℂ) (T a : ℝ), ContDiff ℝ ∞ f ∧ 0 < a ∧
      (∀ q : ℝ × ℝ, T ≤ |q.2| ∨ ‖q‖ ≤ a → f q = 0) ∧
      (∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → f q ∈ CR.realSubspace d) ∧
      ∀ q ∈ triangleStrip, ‖f q - rep ξ q‖ < ε := by
  obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' ξ (half_pos hε)
  have hs0 : cornerSize 0 (Complex.equivRealProdCLM.symm (0 : ℝ × ℝ)) = 0 := by
    simp [cornerSize, cornerExp]
  obtain ⟨a, ha, hsmall⟩ := Metric.eventually_nhds_iff.1
    (((contDiff_cornerSize 0).continuous.tendsto (0 : ℝ × ℝ)).eventually (eventually_lt_nhds
      (show cornerSize 0 (Complex.equivRealProdCLM.symm (0 : ℝ × ℝ)) <
        Real.exp (-(2 * Real.pi * T)) by rw [hs0]; exact Real.exp_pos _)))
  have hfar : ∀ q ∈ triangleStrip, T < |q.2| ∨ ‖q‖ < a → ‖rep ξ q‖ < ε := fun q hq h =>
    (hT q (puncturedStrip_zero ▸ hq) (h.imp le_of_lt fun h' => ⟨0, Finset.mem_singleton_self 0,
      (hsmall (by rwa [dist_zero_right])).le⟩)).trans_lt (half_lt_self hε)
  have hcont : ContinuousOn (rep ξ) triangleStrip :=
    puncturedStrip_zero ▸ continuousOn_rep ξ
  have himp : ∀ (P : Prop) {S : Set (Fin d → ℂ)}, Convex ℝ S → Convex ℝ {w | P → w ∈ S} :=
    fun P S hS => by
      by_cases h : P <;> simp [h, hS, convex_univ]
  have hclosed : IsClosed (strip : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_univ
  let t : ℝ × ℝ → Set (Fin d → ℂ) := fun q => {w | q ∈ triangleStrip → w ∈ ball (rep ξ q) ε} ∩
    {w | q ∈ triangleStrip ∧ (q.1 = 0 ∨ q.1 = 1) → w ∈ (CR.realSubspace d : Set (Fin d → ℂ))} ∩
    {w | T + 1 ≤ |q.2| ∨ ‖q‖ ≤ a / 2 → w ∈ ({0} : Set (Fin d → ℂ))}
  have hloc : ∀ q, ∃ c, ∀ᶠ y in 𝓝 q, c ∈ t y := fun q => by
    by_cases hq : T < |q.2| ∨ ‖q‖ < a
    · refine ⟨0, ?_⟩
      have ho : IsOpen {y : ℝ × ℝ | T < |y.2| ∨ ‖y‖ < a} :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).union
          (isOpen_lt continuous_norm continuous_const)
      filter_upwards [ho.mem_nhds hq] with y hy
      refine ⟨⟨fun hyt => ?_, fun _ => zero_mem _⟩, fun _ => rfl⟩
      rw [mem_ball, dist_zero_left]
      exact hfar y hyt hy
    simp only [not_or, not_lt] at hq
    have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 q, ¬(T + 1 ≤ |y.2| ∨ ‖y‖ ≤ a / 2) := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
          (show |q.2| < T + 1 by linarith [hq.1]),
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (show a / 2 < ‖q‖ by linarith [hq.2])] with y h₁ h₂ h
      rcases h with h | h
      · exact absurd h₁ (not_lt.2 h)
      · exact absurd h₂ (not_lt.2 h)
    by_cases hqs : q ∈ triangleStrip
    · refine ⟨rep ξ q, ?_⟩
      have hball := eventually_nhdsWithin_iff.1 ((hcont q hqs).eventually
        (Metric.ball_mem_nhds (rep ξ q) hε))
      have hedge : ∀ᶠ y : ℝ × ℝ in 𝓝 q, y.1 = 0 ∨ y.1 = 1 → q.1 = 0 ∨ q.1 = 1 := by
        by_cases he : q.1 = 0 ∨ q.1 = 1
        · exact Eventually.of_forall fun _ _ => he
        · have ho : IsOpen {y : ℝ × ℝ | y.1 ≠ 0 ∧ y.1 ≠ 1} :=
            (isOpen_ne_fun continuous_fst continuous_const).inter
              (isOpen_ne_fun continuous_fst continuous_const)
          filter_upwards [ho.mem_nhds (not_or.1 he)] with y hy hy'
          exact absurd hy' (not_or.2 hy)
      filter_upwards [hball, hedge, hnear] with y h₁ h₂ h₃
      refine ⟨⟨fun hy => ?_, fun hy => rep_mem_edge ξ (h₂ hy.2)⟩, fun h => absurd h h₃⟩
      rw [mem_ball, dist_comm]
      exact h₁ hy
    · refine ⟨0, ?_⟩
      have hqn : q ∉ strip := fun h => hqs ⟨h, fun h0 => by
        rw [mem_singleton_iff.1 h0, norm_zero] at hq
        linarith [hq.2]⟩
      filter_upwards [hclosed.isOpen_compl.mem_nhds hqn, hnear] with y h₁ h₃
      exact ⟨⟨fun hy => absurd hy.1 h₁, fun _ => zero_mem _⟩, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ × ℝ)
    (fun q => ((himp _ (convex_ball _ _)).inter (himp _ (CR.realSubspace d).convex)).inter
      (himp _ (convex_singleton 0))) hloc
  refine ⟨g, T + 1, a / 2, g.contMDiff.contDiff, half_pos ha, fun q hq => (hg q).2 hq,
    fun q hq he => (hg q).1.2 ⟨hq, he⟩, fun q hq => ?_⟩
  rw [← dist_eq_norm]
  exact (hg q).1.1 hq

/-- A smooth field that vanishes near the ends and is real on the edges is a section. -/
theorem exists_section_of_field (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiff ℝ ∞ f)
    {T a : ℝ} (ha : 0 < a) (h0 : ∀ q : ℝ × ℝ, T ≤ |q.2| ∨ ‖q‖ ≤ a → f q = 0)
    (hre : ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → f q ∈ CR.realSubspace d) :
    ∃ η : PuncturedSections d isSpaced_zero p, (∀ q ∈ triangleStrip, rep η q = f q) ∧
      ⇑(η : Lp (TR.Jet d) p (puncturedMeasure {0})) =ᵐ[puncturedMeasure {0}] fun x =>
        (f x, scale {0} x • fderiv ℝ f x (1, 0), scale {0} x • fderiv ℝ f x (0, 1)) := by
  obtain ⟨Rc, hRc, hcorner⟩ := exists_corner_small ha
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨K, hK, hdec⟩ := exists_hasPuncturedDecay_of_ends isSpaced_zero (f := f) (δ := 1)
    (R₀ := max T Rc + 1) (K₀ := 0) hf1.contDiffOn
    (fun q hq he => hre q (puncturedStrip_zero ▸ hq) he) one_pos
    (fun q hq hT => by
      have hev : f =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
          (show T < |q.2| by linarith [le_max_left T Rc])] with y hy
        exact h0 y (Or.inl (le_of_lt hy))
      have hev' := hev.filter_mono (nhdsWithin_le_nhds (s := strip))
      rw [hev.eq_of_nhds, hev'.fderivWithin_eq hev.eq_of_nhds]
      simp)
    (fun c hc y hy hT => by
      obtain rfl := Finset.mem_singleton.1 hc
      have hev : (fun w => f (holoMap (cornerInv 0) w)) =ᶠ[𝓝[strip] y] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds
            (show y.2 < -Rc by linarith [le_max_right T Rc]))] with w hws hw
        obtain ⟨h₁, h₂, -⟩ := cornerInv_point hws.1 ((show w.2 < -Rc from hw).trans_le (by simpa))
        exact h0 _ (Or.inr (hcorner _ h₁ (by rw [h₂]; exact hw)).le)
      rw [hev.eq_of_nhdsWithin hy, hev.fderivWithin_eq (hev.eq_of_nhdsWithin hy)]
      simp)
  obtain ⟨η, hη⟩ := exists_section_of_decay (hC := isSpaced_zero) (p := p) hp' hK one_pos hdec
  have hopen : openStrip ⊆ puncturedStrip ({0} : Finset ℝ) :=
    interior_strip_eq_openStrip ▸ interior_strip_subset
  refine ⟨η, fun q hq => hη (puncturedStrip_zero ▸ hq), ?_⟩
  filter_upwards [jet_ae_eq_fderiv η (hf1.contDiffOn.congr (hη.mono hopen)),
    ae_mem_interior {0}] with x hx hxi
  have hxo : x ∈ openStrip := interior_strip_eq_openStrip ▸ hxi
  have hev : rep η =ᶠ[𝓝 x] f :=
    eventually_of_mem (isOpen_openStrip.mem_nhds hxo) (hη.mono hopen)
  rw [hx, hev.fderiv_eq, hev.eq_of_nhds]

/-- Two equations whose expressions agree almost everywhere at two points take equal values
there. -/
theorem puncturedMap_eq_of_ae {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {C : Finset ℝ} {hC : IsSpaced C}
    {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P} {a' : TR.LeadCoeff d Q} {b' : TR.ZeroCoeff d Q}
    {z : P × PuncturedSections d hC p} {w : Q × PuncturedSections d hC p}
    (h : (fun x => TR.jetExpr a (scaledZero C b) x
        (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) =ᵐ[puncturedMeasure C]
      fun x => TR.jetExpr a' (scaledZero C b') x
        (w.1, (w.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) :
    puncturedMap a b z = puncturedMap a' b' w := by
  unfold puncturedMap
  by_cases hm : MemLp (fun x => TR.jetExpr a (scaledZero C b) x
      (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) p (puncturedMeasure C)
  · rw [dif_pos hm, dif_pos (hm.ae_eq h)]
    exact MemLp.toLp_congr _ _ h
  · rw [dif_neg hm, dif_neg fun hw => hm (hw.ae_eq h.symm)]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X}
  {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **Recentring.**  A triangle that is a section of a chart family is a section of one of any small
radius with values near its graph, and stays regular. -/
theorem exists_recentred_triangleChart [TopologicalSpace.MetrizableSpace X]
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    {ξ : PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsTriangleSection Φ ρ (rep ξ) u) {N : Set X} (hN : IsOpen N) (huN : ∀ z, u z ∈ N)
    {O : Set (ℂ × X)} (hO : IsOpen O) (huO : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), u z) ∈ O) :
    ∃ ρ₀ > 0, ∀ ρ' ∈ Ioc 0 ρ₀, ∃ Φ' Ψ' V' W' R',
      IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R' ∧ MapsTo Φ' V' N ∧
      (∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ', (trianglePoint q, Φ' (q, w)) ∈ O) ∧
      ∃ ξ' : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ' ρ' (rep ξ') u ∧
        ∀ J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X,
          IsRegularZero (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ) →
          IsRegularZero (triangleLead Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (triangleZero Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ') := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  -- a tube about the graph
  obtain ⟨θ, hθ, hsub⟩ := (isCompact_range (f := fun z : closedBall (0 : ℂ) 1 => ((z : ℂ), u z))
    (continuous_subtype_val.prodMk u.continuous)).exists_thickening_subset_open
    (hO.inter (isOpen_univ.prod hN)) (range_subset_iff.2 fun z => ⟨huO z, mem_univ _, huN z⟩)
  have hgraph : ∀ q ∈ triangleStrip, ∀ z, dist z (stripForm u q) < θ →
      (trianglePoint q, z) ∈ O ∧ z ∈ N := fun q hq z hz => by
    have hm : (trianglePoint q, z) ∈ O ∩ univ ×ˢ N := hsub (mem_thickening_iff.2
      ⟨(trianglePoint q, stripForm u q), ⟨⟨trianglePoint q, (trianglePoint_mem hq).1⟩,
        Prod.ext rfl (StripDisc.diskExtension_apply (trianglePoint_mem hq).1).symm⟩, by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hθ hz⟩)
    exact ⟨hm.1, hm.2.2⟩
  obtain ⟨⟨r, hr, hle⟩, hval⟩ := hu
  set r₁ := (max r 0 + ρ) / 2
  have hr₁ : max r 0 < r₁ ∧ r₁ < ρ := by
    have := max_lt hr h.radius_pos
    constructor <;> simp only [r₁] <;> linarith
  obtain ⟨δ, hδ, hdist⟩ := h.exists_dist_chart_le hr₁.2 (half_pos hθ)
  refine ⟨min (δ / 2) ((r₁ - max r 0) / 2), lt_min (half_pos hδ) (by linarith [hr₁.1]),
    fun ρ' hρ' => ?_⟩
  have hρ0 : 0 < ρ' := hρ'.1
  obtain ⟨f, T, a, hf, ha, hf0, hfre, hclose⟩ := exists_field_near hp hp' ξ (half_pos hρ0)
  obtain ⟨η, hrepη, hjet⟩ := exists_section_of_field hp' hf ha hf0 hfre
  obtain ⟨Rc, hRc, hcorner⟩ := exists_corner_small ha
  set R' := max R (max T Rc)
  have hflat : ∀ q : ℝ × ℝ, R' < |q.2| → f q = 0 := fun q hq =>
    hf0 q (Or.inl (((le_max_left T Rc).trans (le_max_right R _)).trans hq.le))
  have hdeep : ∀ q ∈ triangleStrip, (cornerCoord q).2 < -R' → f q = 0 := fun q hq hlt =>
    hf0 q (Or.inr (hcorner q hq (hlt.trans_le (neg_le_neg
      ((le_max_right T Rc).trans (le_max_right R _))))).le)
  have hR : R ≤ R' := le_max_left _ _
  -- the shifted family
  set g := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, f a.1 + a.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((hf.comp contDiff_fst).add contDiff_snd)
  set D : Set ((ℝ × ℝ) × (Fin d → ℂ)) := V ∩ Φ ⁻¹' N
  have hDo : IsOpen D := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hN
  set V' := g ⁻¹' D
  set Φ' := fun a => Φ (g a)
  have hmd : ∀ a ∈ V', MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g a) :=
    fun a ha => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha.1)).mdifferentiableAt
      (by simp)
  have hcoef := fun (a : (ℝ × ℝ) × (Fin d → ℂ)) (ha : a ∈ V') =>
    TR.chart_shift_coefficients hf a.1 a.2 (hmd a ha) (h.isInvertible _ ha.1)
  have hin : ∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ',
      (q, w) ∈ V' ∧ ‖f q + w‖ < ρ ∧ (trianglePoint q, Φ' (q, w)) ∈ O := by
    intro q hq w hw
    have h1 := hclose q hq
    have h2 := mem_ball_zero_iff.1 hw
    have h3 : ρ' ≤ δ / 2 ∧ ρ' ≤ (r₁ - max r 0) / 2 := le_min_iff.1 hρ'.2
    have h4 : ‖rep ξ q‖ ≤ max r 0 := (hle q hq).trans (le_max_left _ _)
    have hd : ‖f q + w - rep ξ q‖ ≤ ‖f q - rep ξ q‖ + ‖w‖ := by
      rw [add_sub_right_comm]
      exact norm_add_le _ _
    have hn : ‖f q + w‖ ≤ r₁ := by
      linarith [norm_le_norm_add_norm_sub' (f q + w) (rep ξ q)]
    have hdd := hdist q hq _ (mem_closedBall_zero_iff.2 hn) _
      (mem_closedBall_zero_iff.2 (h4.trans hr₁.1.le)) (by rw [dist_eq_norm]; linarith)
    rw [← hval q hq] at hdd
    obtain ⟨hmO, hmN⟩ := hgraph q hq _ (hdd.trans_lt (half_lt_self hθ))
    exact ⟨⟨h.subset_source ⟨hq, mem_ball_zero_iff.2 (hn.trans_lt hr₁.2)⟩, hmN⟩,
      hn.trans_lt hr₁.2, hmO⟩
  have hreal : ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → ∀ w : Fin d → ℂ,
      (f q + w ∈ realVectors d ↔ w ∈ realVectors d) := fun q hq he w =>
    forall_congr' fun k => by simp [CR.mem_realSubspace.1 (hfre q hq he) k]
  have hneg : ∀ {t : ℝ}, t < -R' → R' < |t| := fun ht => lt_abs.2 (Or.inr (by linarith))
  have hchart : IsTriangleChart Tα Tβ Tγ x y v Φ' (fun b => Ψ b - f b.1) V'
      (W ∩ (univ : Set (ℝ × ℝ)) ×ˢ N) ρ' R' := by
    refine {
      radius_pos := hρ0
      time_nonneg := h.time_nonneg.trans hR
      isOpen_source := hDo.preimage hg.continuous
      isOpen_target := h.isOpen_target.inter (isOpen_univ.prod hN)
      subset_source := fun a ha => (hin _ ha.1 _ ha.2).1
      contMDiffOn := h.contMDiffOn.comp hg.contMDiff.contMDiffOn fun a ha => ha.1
      isInvertible := fun a ha => ?_
      contMDiffOn_inverse := (h.contMDiffOn_inverse.mono inter_subset_left).sub
        ((hf.contMDiff.comp contMDiff_fst).contMDiffOn)
      left_inv := fun a ha => ?_
      right_inv := fun a ha => ?_
      static_pos := fun a t ha h1 h2 => ?_
      static_neg := fun a t ha h1 h2 => ?_
      static_corner := fun a q ha has hqs h1 h2 he => ?_
      zero_pos := fun q hq h1 => ?_
      zero_neg := fun q hq h1 => ?_
      zero_corner := fun q hq h1 => ?_
      edge_one := fun t w hw => ?_
      edge_lower := fun t ht w hw => ?_
      edge_upper := fun t ht w hw => ?_ }
    · rw [(hcoef a ha fun _ _ => 0).1]
      exact h.isInvertible _ ha.1
    · obtain ⟨h1, h2⟩ := h.left_inv _ ha.1
      exact ⟨⟨h1, mem_univ _, ha.2⟩, by
        show Ψ (a.1, Φ (g a)) - f a.1 = a.2
        rw [show Ψ (a.1, Φ (g a)) = f a.1 + a.2 from h2, add_sub_cancel_left]⟩
    · obtain ⟨h1, h2⟩ := h.right_inv _ ha.1
      have e : f a.1 + (Ψ a - f a.1) = Ψ a := add_sub_cancel _ _
      refine ⟨?_, by show Φ (a.1, _) = _; rw [e]; exact h2⟩
      show (a.1, f a.1 + (Ψ a - f a.1)) ∈ D
      rw [e]
      exact ⟨h1, by rw [mem_preimage, h2]; exact ha.2.2⟩
    · have e₁ : f a.1 = 0 := hflat _ (h1.trans_le (le_abs_self _))
      have e₂ : f (a.1.1, t) = 0 := hflat _ (h2.trans_le (le_abs_self _))
      obtain ⟨h3, h4⟩ := h.static_pos _ t ha.1 (hR.trans_lt h1) (hR.trans_lt h2)
      simp only [Φ', V', g, mem_preimage, e₁, e₂, zero_add] at *
      exact ⟨⟨h3, by rw [mem_preimage, ← h4]; exact ha.2⟩, h4⟩
    · have e₁ : f a.1 = 0 := hflat _ (hneg h1)
      have e₂ : f (a.1.1, t) = 0 := hflat _ (hneg h2)
      obtain ⟨h3, h4⟩ := h.static_neg _ t ha.1 (h1.trans_le (neg_le_neg hR))
        (h2.trans_le (neg_le_neg hR))
      simp only [Φ', V', g, mem_preimage, e₁, e₂, zero_add] at *
      exact ⟨⟨h3, by rw [mem_preimage, ← h4]; exact ha.2⟩, h4⟩
    · have e₁ : f a.1 = 0 := hdeep _ has h1
      have e₂ : f q = 0 := hdeep _ hqs h2
      obtain ⟨h3, h4⟩ := h.static_corner _ q ha.1 has hqs (h1.trans_le (neg_le_neg hR))
        (h2.trans_le (neg_le_neg hR)) he
      simp only [Φ', V', g, mem_preimage, e₁, e₂, zero_add] at *
      exact ⟨⟨h3, by rw [mem_preimage, ← h4]; exact ha.2⟩, h4⟩
    · have e₁ : f q = 0 := hflat _ (h1.trans_le (le_abs_self _))
      simp only [Φ', V', g, mem_preimage, e₁, zero_add] at *
      exact h.zero_pos q hq.1 (hR.trans_lt h1)
    · have e₁ : f q = 0 := hflat _ (hneg h1)
      simp only [Φ', V', g, mem_preimage, e₁, zero_add] at *
      exact h.zero_neg q hq.1 (h1.trans_le (neg_le_neg hR))
    · simp only [Φ', g, hdeep q hq h1, zero_add]
      exact h.zero_corner q hq (h1.trans_le (neg_le_neg hR))
    · have hp : ((1, t) : ℝ × ℝ) ∈ triangleStrip := by simp [triangleStrip, strip, Prod.ext_iff]
      exact (h.edge_one t _ (mem_ball_zero_iff.2 (hin _ hp w hw).2.1)).trans
        (hreal _ hp (Or.inr rfl) w)
    · have hp : ((0, t) : ℝ × ℝ) ∈ triangleStrip := by
        simp [triangleStrip, strip, Prod.ext_iff, ht.ne]
      exact (h.edge_lower t ht _ (mem_ball_zero_iff.2 (hin _ hp w hw).2.1)).trans
        (hreal _ hp (Or.inl rfl) w)
    · have hp : ((0, t) : ℝ × ℝ) ∈ triangleStrip := by
        simp [triangleStrip, strip, Prod.ext_iff, ht.ne']
      exact (h.edge_upper t ht _ (mem_ball_zero_iff.2 (hin _ hp w hw).2.1)).trans
        (hreal _ hp (Or.inl rfl) w)
  have hbound : ∀ q, ‖rep (ξ - η) q‖ ≤ ρ' / 2 := fun q => by
    by_cases hq : q ∈ triangleStrip
    · rw [map_sub, Pi.sub_apply, hrepη q hq, norm_sub_rev]
      exact (hclose q hq).le
    · rw [rep_of_notMem _ (puncturedStrip_zero ▸ hq), norm_zero]
      positivity
  refine ⟨Φ', _, V', _, R', hchart, fun a ha => ha.2, fun q hq w hw => (hin q hq w hw).2.2, ξ - η,
    ⟨⟨ρ' / 2, half_lt_self hρ0, fun q _ => hbound q⟩, fun q hq => ?_⟩, fun J hreg => ?_⟩
  · show _ = Φ (q, f q + rep (ξ - η) q)
    rw [map_sub, Pi.sub_apply, hrepη q hq, add_sub_cancel]
    exact hval q hq
  set A := triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J
  set B := triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J
  set A' := triangleLead Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J
  set B' := triangleZero Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J
  set w : EuclideanSpace ℝ (Fin 0) × PuncturedSections d isSpaced_zero p := (0, η)
  have hev : puncturedMap A' B' =ᶠ[𝓝 (0, ξ - η)] fun z => puncturedMap A B (z + w) := by
    filter_upwards [(isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' isOpen_univ
      ρ').mem_nhds ⟨mem_univ _, ρ' / 2, half_lt_self hρ0, hbound⟩] with z hz
    obtain ⟨s, hs, hle⟩ := hz.2
    refine puncturedMap_eq_of_ae ?_
    filter_upwards [hjet, Lp.coeFn_add (z.2 : Lp (TR.Jet d) p (puncturedMeasure {0}))
      (η : Lp (TR.Jet d) p (puncturedMeasure {0})), rep_ae_eq z.2, ae_mem_puncturedStrip {0}]
      with q h₁ h₂ h₃ h₄
    set j := (z.2 : Lp (TR.Jet d) p (puncturedMeasure {0})) q
    have hsum : ((z + w).2 : Lp (TR.Jet d) p (puncturedMeasure {0})) q = j +
        (f q, scale {0} q • fderiv ℝ f q (1, 0), scale {0} q • fderiv ℝ f q (0, 1)) := by
      rw [← h₁]
      exact h₂
    have hjV : (q, j.1) ∈ V' := (hin q (puncturedStrip_zero ▸ h₄) _ (mem_ball_zero_iff.2
      (((congrArg (fun v => ‖v‖) h₃).trans_le (hle q)).trans_lt hs))).1
    obtain ⟨-, hA, hB⟩ := hcoef (q, j.1) hjV fun _ => J (trianglePoint q)
    have hA' : A' q (z.1, j.1) = A q ((z + w).1, f q + j.1) := hA
    have hB' : B' q (z.1, j.1) = B q ((z + w).1, f q + j.1) + fderiv ℝ f q (1, 0) +
        A q ((z + w).1, f q + j.1) (fderiv ℝ f q (0, 1)) := hB
    simp only [TR.jetExpr, hsum]
    simp only [scaledZero, hA', hB', Prod.fst_add, Prod.snd_add, map_add, map_smul, smul_add,
      add_comm j.1]
    abel
  have hzw : ((0, ξ - η) : EuclideanSpace ℝ (Fin 0) × PuncturedSections d isSpaced_zero p) + w =
      (0, ξ) := by simp [w]
  refine ⟨?_, ?_⟩
  · rw [hev.eq_of_nhds, hzw]
    exact hreg.1
  · rw [hev.fderiv_eq, fderiv_comp_add_right, hzw]
    exact hreg.2

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] {Tα' Tβ' Tγ' : Set X'}
  {Θ : OpenPartialHomeomorph X X'}
  (hΘ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source)
  (hΘ' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target)
  (hα : ∀ z ∈ Θ.source, Θ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z ∈ Θ.source, Θ z ∈ Tβ' ↔ z ∈ Tβ)
  (hγ : ∀ z ∈ Θ.source, Θ z ∈ Tγ' ↔ z ∈ Tγ)

include hΘ hΘ' hα hβ hγ

/-- The image of a chart family along a triangle with values in the source of a local
diffeomorphism. -/
theorem comp_intertwiner_triangleChart (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hV : MapsTo Φ V Θ.source) :
    IsTriangleChart Tα' Tβ' Tγ' (Θ x) (Θ y) (Θ v) (Θ ∘ Φ) (fun q => Ψ (q.1, Θ.symm q.2)) V
      ((univ : Set (ℝ × ℝ)) ×ˢ Θ.target ∩
        (fun q : (ℝ × ℝ) × X' => (q.1, Θ.symm q.2)) ⁻¹' W) ρ R where
  radius_pos := h.radius_pos
  time_nonneg := h.time_nonneg
  isOpen_source := h.isOpen_source
  isOpen_target :=
    (continuousOn_fst.prodMk (Θ.continuousOn_symm.comp continuousOn_snd
      fun _ hq => hq.2)).isOpen_inter_preimage (isOpen_univ.prod Θ.open_target) h.isOpen_target
  subset_source := h.subset_source
  contMDiffOn := hΘ.comp h.contMDiffOn hV
  isInvertible q hq := by
    have hd : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
      ⟨hΘ.mdifferentiableOn (by simp), hΘ'.mdifferentiableOn (by simp)⟩
    have hm := ((h.contMDiffOn q hq).contMDiffAt (h.isOpen_source.mem_nhds hq))
    obtain ⟨L, -, hf, -⟩ :=
      TR.fibreDeriv_comp_intertwiner hd (hV hq) (hm.mdifferentiableAt (by simp))
    rw [hf]
    exact ContinuousLinearMap.isInvertible_equiv.comp (h.isInvertible q hq)
  contMDiffOn_inverse := h.contMDiffOn_inverse.comp
    (contMDiffOn_fst.prodMk (hΘ'.comp contMDiffOn_snd fun _ hq => hq.1.2)) fun _ hq => hq.2
  left_inv q hq := by
    have e : Θ.symm (Θ (Φ q)) = Φ q := Θ.left_inv (hV hq)
    refine ⟨⟨⟨mem_univ _, Θ.map_source (hV hq)⟩, ?_⟩, ?_⟩
    · show (q.1, Θ.symm (Θ (Φ q))) ∈ W
      rw [e]
      exact (h.left_inv q hq).1
    · show Ψ (q.1, Θ.symm (Θ (Φ q))) = q.2
      rw [e]
      exact (h.left_inv q hq).2
  right_inv q hq := by
    obtain ⟨h1, h2⟩ := h.right_inv _ hq.2
    exact ⟨h1, (congrArg Θ h2).trans (Θ.right_inv hq.1.2)⟩
  static_pos q t hq h1 h2 :=
    ⟨(h.static_pos q t hq h1 h2).1, congrArg Θ (h.static_pos q t hq h1 h2).2⟩
  static_neg q t hq h1 h2 :=
    ⟨(h.static_neg q t hq h1 h2).1, congrArg Θ (h.static_neg q t hq h1 h2).2⟩
  static_corner q r hq hqs hrs h1 h2 he :=
    ⟨(h.static_corner q r hq hqs hrs h1 h2 he).1,
      congrArg Θ (h.static_corner q r hq hqs hrs h1 h2 he).2⟩
  zero_pos q hq hR := congrArg Θ (h.zero_pos q hq hR)
  zero_neg q hq hR := congrArg Θ (h.zero_neg q hq hR)
  zero_corner q hq hR := congrArg Θ (h.zero_corner q hq hR)
  edge_one t w hw :=
    have hq : (((1 : ℝ), t), w) ∈ V :=
      h.subset_source ⟨by simp [triangleStrip, strip, Prod.ext_iff], hw⟩
    (hα _ (hV hq)).trans (h.edge_one t w hw)
  edge_lower t ht w hw :=
    have hq : (((0 : ℝ), t), w) ∈ V :=
      h.subset_source ⟨by simp [triangleStrip, strip, Prod.ext_iff, ht.ne], hw⟩
    (hβ _ (hV hq)).trans (h.edge_lower t ht w hw)
  edge_upper t ht w hw :=
    have hq : (((0 : ℝ), t), w) ∈ V :=
      h.subset_source ⟨by simp [triangleStrip, strip, Prod.ext_iff, ht.ne'], hw⟩
    (hγ _ (hV hq)).trans (h.edge_upper t ht w hw)

/-- **The image of a regular triangle under a local intertwiner is regular.** -/
theorem isRegularTriangle_of_intertwines [TopologicalSpace.MetrizableSpace X] (hp : 2 < p)
    (hp' : p ≠ ⊤) {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ z, u z ∈ Θ.source) {O : Set (ℂ × X)} (hO : IsOpen O)
    (huO : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), u z) ∈ O)
    (hJ : ∀ z ∈ puncturedTriangle, ∀ q ∈ Θ.source, (z, q) ∈ O → ∀ w,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ q (J z q w) =
        J' z (Θ q) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ q w))
    (h : IsRegularTriangle p J Tα Tβ Tγ x y v u) (u' : C(closedBall (0 : ℂ) 1, X'))
    (hu' : ∀ z, u' z = Θ (u z)) : IsRegularTriangle p J' Tα' Tβ' Tγ' (Θ x) (Θ y) (Θ v) u' := by
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hΦ₀, ξ₀, hsec₀, hreg₀⟩ := h
  obtain ⟨ρ, hρ, hc⟩ := exists_recentred_triangleChart hΦ₀ hp hp' hsec₀ Θ.open_source hu hO huO
  obtain ⟨Φ, Ψ, V, W, R, hΦ, hV, hΦO, ξ, hsec, hregs⟩ := hc ρ ⟨hρ, le_rfl⟩
  have hd : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
    ⟨hΘ.mdifferentiableOn (by simp), hΘ'.mdifferentiableOn (by simp)⟩
  refine ⟨_, _, _, _, ρ, R, comp_intertwiner_triangleChart hΘ hΘ' hα hβ hγ hΦ hV, ξ,
    ⟨hsec.1, fun q hq => ?_⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg Θ (hsec.2 q hq))
    simp only [stripForm, diskExtension]
    split_ifs <;> exact hu' _
  obtain ⟨hz, hsurj⟩ := hregs J hreg₀
  have hev : puncturedMap (triangleLead (Θ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (triangleZero (Θ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J') =ᶠ[𝓝 (0, ξ)]
      puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) := by
    filter_upwards [(isOpen_puncturedDomain (d := d) (hC := isSpaced_zero) hp hp' isOpen_univ
      ρ).mem_nhds (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos (mem_univ _) hsec)]
      with z hz'
    obtain ⟨s, hs, hle⟩ := hz'.2
    refine puncturedMap_eq_of_ae ?_
    filter_upwards [rep_ae_eq z.2, ae_mem_puncturedStrip {0}] with q h₃ h₄
    have hq : q ∈ triangleStrip := puncturedStrip_zero ▸ h₄
    set j := (z.2 : Lp (TR.Jet d) p (puncturedMeasure {0})) q
    have hj : j.1 ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2
      (((congrArg (fun v => ‖v‖) h₃).trans_le (hle q)).trans_lt hs)
    have hqV : (q, j.1) ∈ V := hΦ.subset_source ⟨hq, hj⟩
    obtain ⟨hA, hB⟩ := TR.chart_comp_intertwiner_coefficients hd
      (J := fun _ => J (trianglePoint q)) (J' := fun _ => J' (trianglePoint q)) (hV hqV)
      (hJ _ (trianglePoint_mem hq) _ (hV hqV) (hΦO q hq _ hj))
      ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
    show j.2.1 + GLUB.chartA (Θ ∘ Φ) (fun _ => J' (trianglePoint q)) (q, j.1) j.2.2 +
      scale {0} q • GLUB.chartB (Θ ∘ Φ) (fun _ => J' (trianglePoint q)) (q, j.1) = _
    rw [hA, hB]
    rfl
  refine ⟨hev.eq_of_nhds.trans hz, ?_⟩
  rw [hev.fderiv_eq]
  exact hsurj

end FurtherProofs.NeckTriangles
