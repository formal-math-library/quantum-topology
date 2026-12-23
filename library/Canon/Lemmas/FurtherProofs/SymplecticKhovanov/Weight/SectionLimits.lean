/-
Limits of discs over the bigon with one pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonPlace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ResidueLimit

/-!
# Limits of discs over the bigon

Let discs over translates of the bigon, with one pole on a segment, converge on bounded parts of the
strip.  If the times of the translates are bounded, then the limit is again such a disc.  If they
are not, then the limit lies over a corner and has no pole.

## Main definitions

* `SeidelSmith.IsOverBigon θ u`: the disc `u` lies over the bigon, moved by the time `θ`.

## Main results

* `SeidelSmith.IsOverBigon.mem_poleDiscs`, `SeidelSmith.IsOverBigon.notMem_zeros`: the limits.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {X : Type*} [TopologicalSpace X]

/-- The disc `u` lies over the bigon of the second plane, moved by the time `θ`. -/
def IsOverBigon (θ : ℝ) (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) : Prop :=
  ∀ q ∈ HeegaardFloer.strip, (stripForm u q).2 = (rightCorner, stripForm planeBigon (q.1, q.2 + θ))

namespace IsOverBigon

variable {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X × PlanePair)} {v : C(closedBall (0 : ℂ) 1, X × PlanePair)}
  {θ : ℕ → ℝ} {θ₀ : ℝ}

theorem bigonPlace_eq (hv : IsOverBigon θ₀ v) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    (stripForm v q).2.2 ∈ bigonDomain ∧
      bigonPlace (stripForm v q) = q.1 + (q.2 + θ₀) * Complex.I := by
  have h := bigonCoordinate_planeBigon (q := (q.1, q.2 + θ₀)) ⟨hq.1, mem_univ _⟩
  rw [bigonPlace, hv q hq]
  exact ⟨h.1, h.2.trans (by push_cast; rfl)⟩

theorem bigonTime_eq (hv : IsOverBigon θ₀ v) : bigonTime v = θ₀ := by
  rw [bigonTime, (hv.bigonPlace_eq PointCondition.centre_mem_strip).2]
  simp [PointCondition.centre]

theorem translate (hv : IsOverBigon θ₀ v) (t : ℝ) : IsOverBigon (θ₀ + t) (translate t v) := by
  intro q hq
  rw [Continuation.stripForm_translate _ _ hq, hv (q.1, q.2 + t) ⟨hq.1, mem_univ _⟩, add_assoc,
    add_comm t]

variable (hu : ∀ n, IsOverBigon (θ n) (u n)) (h : TendstoOnParts e u v) (he : Topology.IsInducing e)
include hu h he

theorem tendsto_snd {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    Tendsto (fun n => (rightCorner, stripForm planeBigon (q.1, q.2 + θ n))) atTop
      (𝓝 (stripForm v q).2) := by
  have h1 : Tendsto (fun n => stripForm (u n) q) atTop (𝓝 (stripForm v q)) :=
    he.tendsto_nhds_iff.2 (Metric.tendsto_nhds.2 fun ε hε =>
      (h |q.2| ε hε).mono fun n hn => hn q ⟨hq.1, abs_le.1 le_rfl⟩)
  exact ((continuous_snd.tendsto _).comp h1).congr fun n => hu n q hq

/-- Limits of discs over the bigon. -/
theorem of_tendstoOnParts (hθ : Tendsto θ atTop (𝓝 θ₀)) : IsOverBigon θ₀ v := by
  intro q hq
  refine tendsto_nhds_unique (tendsto_snd hu h he hq) (tendsto_const_nhds.prodMk_nhds ?_)
  refine ((StripDisc.continuousOn_stripForm planeBigon (q.1, q.2 + θ₀)
    ⟨hq.1, mem_univ _⟩).tendsto).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds (hθ.const_add q.2), .of_forall fun n => ⟨hq.1, mem_univ _⟩⟩)

/-- Limits of discs over the bigon that move off. -/
theorem eq_corners (hθ : Tendsto (fun n => |θ n|) atTop atTop) :
    ∃ b, ∀ z, (v z).2 = corners (true, b) := by
  have key : ∀ {b : Bool} {l : Filter (ℝ × ℝ)}, Tendsto (stripForm planeBigon) l (𝓝 (corner b)) →
      ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
        (∀ q ∈ HeegaardFloer.strip, Tendsto (fun n => (q.1, q.2 + θ (k n))) atTop l) →
          ∀ z, (v z).2 = corners (true, b) := by
    refine fun {b l} hl k hk hkl z => StripPath.denseRange_stripPoint.induction_on z
      (isClosed_eq (continuous_snd.comp v.continuous) continuous_const) fun a => ?_
    have hq : ((a.2 : ℝ), a.1) ∈ HeegaardFloer.strip := ⟨a.2.2, mem_univ _⟩
    have h1 := tendsto_nhds_unique ((tendsto_snd hu h he hq).comp hk)
      (tendsto_const_nhds.prodMk_nhds (hl.comp (hkl _ hq)))
    rwa [← StripPath.stripArc_eq_stripForm] at h1
  have hbot := GLUB.tendsto_stripForm_atBot isWhitneyDisk_planeBigon
  have htop := GLUB.tendsto_stripForm_atTop isWhitneyDisk_planeBigon
  by_cases hf : ∃ᶠ n in atTop, 0 ≤ θ n
  · obtain ⟨k, hk, hk0⟩ := extraction_of_frequently_atTop hf
    have h1 : Tendsto (θ ∘ k) atTop atTop :=
      (hθ.comp hk.tendsto_atTop).congr fun n => abs_of_nonneg (hk0 n)
    exact ⟨true, key htop k hk.tendsto_atTop fun q hq => tendsto_inf.2 ⟨tendsto_comap_iff.2
      (tendsto_atTop_add_const_left _ _ h1), tendsto_principal.2 (.of_forall fun n =>
        ⟨hq.1, mem_univ _⟩)⟩⟩
  · have h1 : Tendsto θ atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp hθ).congr' ?_
      filter_upwards [not_frequently.1 hf] with n hn
      simp [abs_of_neg (not_le.1 hn)]
    exact ⟨false, key hbot id tendsto_id fun q hq => tendsto_inf.2 ⟨tendsto_comap_iff.2
      (tendsto_atBot_add_const_left _ _ h1), tendsto_principal.2 (.of_forall fun n =>
        ⟨hq.1, mem_univ _⟩)⟩⟩

omit hu h he in
/-- The pole of a disc over the bigon. -/
theorem pole_eq (hv : IsOverBigon θ₀ v) {O : Set (X × PlanePair)} {f : X × PlanePair → ℂ} {a r : ℂ}
    (ha : HasResidue O f (stripForm v) a r) {s τ : ℝ}
    (hs : bigonPlace (stripForm v (Complex.equivRealProdCLM a)) = s + τ * Complex.I) :
    a = s + (τ - θ₀ : ℝ) * Complex.I := by
  rw [(hv.bigonPlace_eq ⟨Ioo_subset_Icc_self ha.re_mem, mem_univ _⟩).2] at hs
  have h1 := congrArg Complex.re hs
  have h2 := congrArg Complex.im hs
  exact Complex.ext (by simpa using h1) (by simpa [eq_sub_iff_add_eq] using h2)

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {O : Set (X × PlanePair)}
  {f : X × PlanePair → ℂ} {Tα Tβ : Set (X × PlanePair)} {x y : X × PlanePair} {τ s₀ s₁ : ℝ}
  {P : Set (ℝ × ℝ)} (hf : IsPoleFunction A O f)
  (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A)
  (hJ : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (u n))
  (hv : IsDiscBetween Tα Tβ A x y v) (hT : ∀ p ∈ Tα ∪ Tβ, ¬(p ∈ O ∧ f p = 0))
  (hp : ∀ n, u n ∈ poleDiscs O f bigonPlace τ P)
include hf hA hJ hv hT hp

/-- **Limits of discs over the bigon with one pole.** -/
theorem mem_poleDiscs (hθ : Tendsto θ atTop (𝓝 θ₀)) (hP : IsClosed P)
    (hPs : ∀ p ∈ P, p.1 ∈ Icc s₀ s₁) (h0 : 0 < s₀) (h1 : s₁ < 1) :
    v ∈ poleDiscs O f bigonPlace τ P := by
  choose a s r hsr hres hg using hp
  obtain ⟨s', hs', k, hk, hks⟩ := isCompact_Icc.tendsto_subseq fun n => hPs _ (hsr n)
  set c : ℂ := s' + (τ - θ₀ : ℝ) * Complex.I with hc
  have hcs : c.re = s' := by simp [hc]
  have hak : Tendsto (a ∘ k) atTop (𝓝 c) := by
    refine Tendsto.congr (fun n => ((hu (k n)).pole_eq (hres (k n)) (hg (k n))).symm) ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp hks).add (((Complex.continuous_ofReal.tendsto
      _).comp ((hθ.comp hk.tendsto_atTop).const_sub τ)).mul_const _)
  obtain ⟨r', hr', hlim⟩ := (h.comp hk.tendsto_atTop).exists_hasResidue he hf hA
    (fun n => hJ (k n)) hv hT (c := c) (by rw [hcs]; exact ⟨h0.trans_le hs'.1, hs'.2.trans_lt h1⟩)
      hak fun n => hres (k n)
  have hre : Tendsto (r ∘ k) atTop (𝓝 r'.re) := (Complex.continuous_re.tendsto r').comp hlim
  have hr0 : r' = r'.re :=
    tendsto_nhds_unique hlim ((Complex.continuous_ofReal.tendsto _).comp hre)
  refine ⟨c, s', r'.re, hP.mem_of_tendsto (hks.prodMk_nhds hre) (.of_forall fun n => hsr (k n)),
    hr0 ▸ hr', ?_⟩
  rw [((of_tendstoOnParts hu h he hθ).bigonPlace_eq ⟨Ioo_subset_Icc_self hr'.re_mem,
    mem_univ _⟩).2]
  refine Complex.ext ?_ ?_ <;> simp [hc]

/-- **Limits of discs over the bigon that move off** have no pole. -/
theorem notMem_zeros (hθ : Tendsto (fun n => |θ n|) atTop atTop) (z : closedBall (0 : ℂ) 1) :
    ¬(v z ∈ O ∧ f (v z) = 0) := by
  choose a s r hsr hres hg using hp
  refine h.forall_notMem_zeros he hf hA hJ hv hT (fun c hc => ?_) z
  have h1 : ∀ᶠ w : ℂ in 𝓝 c, w.re ∈ Icc (0 : ℝ) 1 ∧ |w.im| < |c.im| + 1 :=
    ((Complex.continuous_re.tendsto _).eventually (Icc_mem_nhds hc.1 hc.2)).and
      ((Complex.continuous_im.abs.tendsto _).eventually (gt_mem_nhds (lt_add_one |c.im|)))
  filter_upwards [(hθ.eventually_gt_atTop (|τ| + |c.im| + 1)).prod_mk h1] with p hp h0
  have h2 := congrArg Complex.im ((hu p.1).pole_eq (hres p.1) (hg p.1))
  rw [← ((hres p.1).eq_zero_iff _ hp.2.1).1 h0] at h2
  have h3 : θ p.1 = τ - p.2.im := by simp [h2]
  have h4 := abs_sub τ p.2.im
  rw [← h3] at h4
  linarith [hp.1, hp.2.2]

end IsOverBigon

end SeidelSmith
