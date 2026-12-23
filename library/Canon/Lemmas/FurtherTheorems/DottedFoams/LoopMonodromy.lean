/-
The holonomies of a connection around an annulus in two lifts of its bundle.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.GaugeAnalysis.WebFrameHolonomy
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlitCover

/-!
# Holonomy and the monodromy of two lifts

A loop that runs once round an annulus has in two lifts of a bundle the same holonomy up to
conjugation, times the monodromy of the two lifts.  So the real part of the holonomy changes sign
when a lift is exchanged for one that is not isomorphic to it.

## Main results

* `FurtherTheorems.DottedFoams.SlitCover.re_eq_of_isMonodromy`: the real parts of the holonomies.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking FarTopology.Excision

noncomputable section

namespace FurtherTheorems.DottedFoams

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A}
  {R R' O : Set M} {L : SpinLift P R} {L' : SpinLift P R'}

/-- Transports in two lifts are paired by a comparison to one continuous path. -/
theorem exists_pairing {w : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n →
    Coord n → ℍ[ℝ]} (hw : IsComparison L L' O w) (hO : O ⊆ R) (hO' : O ⊆ R')
    {α : L.pieces → Coord n → Coord n →L[ℝ] ℍ[ℝ]} {α' : L'.pieces → Coord n → Coord n →L[ℝ] ℍ[ℝ]}
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c) {a b : ℝ} (hcO : ∀ t ∈ Icc a b, c t ∈ O)
    {g : ℝ → L.pieces → Coord n → ℍ[ℝ]} {g' : ℝ → L'.pieces → Coord n → ℍ[ℝ]}
    (hg : (spinFrames L).IsTransport α c a b g) (hg' : (spinFrames L').IsTransport α' c a b g') :
    ∃ e : ℝ → ℍ[ℝ], ContinuousOn e (Icc a b) ∧ ∀ t ∈ Icc a b, ∀ (p : L.pieces) (q : L'.pieces),
      ∀ x ∈ p.1.2, ∀ y ∈ q.1.2, A.chart p.1.1 x = c t → A.chart q.1.1 y = c t →
        e t = star (g' t q y) * w p.1 q.1 x y * g t p x := by
  classical
  let e : ℝ → ℍ[ℝ] := fun t => if h : ∃ (p : L.pieces) (q : L'.pieces), ∃ x ∈ p.1.2, ∃ y ∈ q.1.2,
      A.chart p.1.1 x = c t ∧ A.chart q.1.1 y = c t then
    star (g' t h.choose_spec.choose h.choose_spec.choose_spec.choose_spec.2.choose) *
      w h.choose.1 h.choose_spec.choose.1 h.choose_spec.choose_spec.choose
        h.choose_spec.choose_spec.choose_spec.2.choose *
      g t h.choose h.choose_spec.choose_spec.choose else 0
  have he : ∀ t ∈ Icc a b, ∀ (p : L.pieces) (q : L'.pieces), ∀ x ∈ p.1.2, ∀ y ∈ q.1.2,
      A.chart p.1.1 x = c t → A.chart q.1.1 y = c t →
        e t = star (g' t q y) * w p.1 q.1 x y * g t p x := by
    intro t ht p q x hx y hy hpx hqy
    have h : ∃ (p : L.pieces) (q : L'.pieces), ∃ x ∈ p.1.2, ∃ y ∈ q.1.2,
      A.chart p.1.1 x = c t ∧ A.chart q.1.1 y = c t := ⟨p, q, x, hx, y, hy, hpx, hqy⟩
    obtain ⟨hy', hpx', hqy'⟩ := h.choose_spec.choose_spec.choose_spec.2.choose_spec
    have hx' := h.choose_spec.choose_spec.choose_spec.1
    simp only [e, dif_pos h]
    generalize h.choose_spec.choose_spec.choose_spec.2.choose = y' at hy' hqy'
    generalize h.choose_spec.choose_spec.choose = x' at hx' hpx'
    generalize h.choose_spec.choose = q' at hy' hqy'
    generalize h.choose = p' at hx' hpx'
    rw [hg.1 t ht p' p x' hx' x hx hpx' hpx, hg'.1 t ht q' q y' hy' y hy hqy' hqy,
      hw.eq_lift_mul p'.2 p.2 q'.2 q.2 hx' hx hy' hy (hpx'.trans hpx.symm) (hpx'.trans hqy'.symm)
        (hpx'.trans hqy.symm) (hpx' ▸ hcO t ht)]
    change _ = star (L'.lift q'.1 q.1 y' y * g' t q' y') *
      (L'.lift q'.1 q.1 y' y * w p'.1 q'.1 x' y' * star (L.lift p'.1 p.1 x' x)) *
        (L.lift p'.1 p.1 x' x * g t p' x')
    have k1 := (ParallelFrame.unit_mul_star (L.liftsRotation p'.1 p'.2 p.1 p.2 x' hx' x hx
      (hpx'.trans hpx.symm)).1).2
    have k2 := (ParallelFrame.unit_mul_star (L'.liftsRotation q'.1 q'.2 q.1 q.2 y' hy' y hy
      (hqy'.trans hqy.symm)).1).2
    rw [star_mul]
    calc star (g' t q' y') * w p'.1 q'.1 x' y' * g t p' x'
        = star (g' t q' y') * (star (L'.lift q'.1 q.1 y' y) * L'.lift q'.1 q.1 y' y) *
          w p'.1 q'.1 x' y' * (star (L.lift p'.1 p.1 x' x) * L.lift p'.1 p.1 x' x) *
            g t p' x' := by rw [k1, k2, mul_one, mul_one]
      _ = _ := by simp only [mul_assoc]
  refine ⟨e, fun t ht => ?_, he⟩
  obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L (hO (hcO t ht))
  obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' (hO' (hcO t ht))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hc.continuous.continuousAt.preimage_mem_nhds (hσ.eventually.and hτ.eventually))
  set a' := max a (t - ε)
  set b' := min b (t + ε)
  have hs : ∀ r ∈ Icc a' b', Presents L p σ (c r) ∧ Presents L' q τ (c r) := fun r hr => hball (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [le_max_right a (t - ε), min_le_right b (t + ε), hr.1, hr.2])
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsec : ∀ θ : ChartSection A, (∀ r ∈ Icc a' b', c r ∈ θ.baseSet) →
      ContDiffOn ℝ 1 (fun r => θ.toFun (c r)) (Icc a' b') := fun θ hθ r hr =>
    ((contMDiffAt_iff_contDiffAt.1 ((θ.contMDiffOn_toFun.contMDiffAt
      (θ.isOpen_baseSet.mem_nhds (hθ r hr))).comp r (hc r))).of_le (by simp)).contDiffWithinAt
  have ht' : t ∈ Icc a' b' := ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  have h1 := (hg.2 a' b' ⟨p, hσ.mem_pieces⟩ _ (le_max_left _ _) (min_le_left _ _)
    (hsec σ fun r hr => (hs r hr).1.mem_baseSet)
    fun r hr => ⟨(hs r hr).1.toFun_mem, (hs r hr).1.chart_eq⟩).1
  have h2 := (hg'.2 a' b' ⟨q, hτ.mem_pieces⟩ _ (le_max_left _ _) (min_le_left _ _)
    (hsec τ fun r hr => (hs r hr).2.mem_baseSet)
    fun r hr => ⟨(hs r hr).2.toFun_mem, (hs r hr).2.chart_eq⟩).1
  have h3 : ContinuousOn (fun r => w p q (σ.toFun (c r)) (τ.toFun (c r))) (Icc a' b') :=
    fun r hr => (hw.continuousWithinAt (hs r hr).1 (hs r hr).2 (hcO r (hsub hr))).comp
      hc.continuous.continuousWithinAt fun r' hr' => hcO r' (hsub hr')
  refine ((((h2.star.mul h3).mul h1).congr fun r hr => he r (hsub hr) ⟨p, hσ.mem_pieces⟩
    ⟨q, hτ.mem_pieces⟩ _ (hs r hr).1.toFun_mem _ (hs r hr).2.toFun_mem (hs r hr).1.chart_eq
      (hs r hr).2.chart_eq) t ht').mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hε)) ?_)
  rintro r ⟨hr, hr'⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
  exact ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩

variable {K : SlitCover R} {L₁ L₂ : SpinLift P R} {σ : ℝ}

/-- **The holonomies in two lifts** around a loop that passes once through each of the two sets of
the cover have the same real part, times the monodromy of the lifts. -/
theorem SlitCover.re_eq_of_isMonodromy (h : K.IsMonodromy L₁ L₂ σ) (hσ : σ = 1 ∨ σ = -1)
    {B : FrameOneForm A} (hB : P.IsConnection B) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hper : c (2 * Real.pi) = c 0) {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi))
    (h₁ : ∀ t ∈ Icc 0 s, c t ∈ K.slit true) (h₂ : ∀ t ∈ Icc s (2 * Real.pi), c t ∈ K.slit false)
    (h0 : c 0 ∈ K.part true) (hs' : c s ∈ K.part false) {p q : A.Index × Set (Coord n)}
    {x y : Coord n} {v v' : ℍ[ℝ]} (hp : p ∈ L₁.pieces) (hq : q ∈ L₂.pieces) (hx : x ∈ p.2)
    (hy : y ∈ q.2) (hpx : A.chart p.1 x = c 0) (hqy : A.chart q.1 y = c 0)
    (hv : IsSpinHolonomy L₁ B c p x v) (hv' : IsSpinHolonomy L₂ B c q y v') :
    v'.re = σ * v.re := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨g, hg, hg0, hg1⟩ := (isSpinHolonomy_iff hp).1 hv
  obtain ⟨g', hg', hg0', hg1'⟩ := (isSpinHolonomy_iff hq).1 hv'
  have hπ := Real.two_pi_pos.le
  have hcR : ∀ t ∈ Icc 0 (2 * Real.pi), c t ∈ R := fun t ht => by
    rcases le_total t s with h | h
    · exact K.slit_subset _ (h₁ t ⟨ht.1, h⟩)
    · exact K.slit_subset _ (h₂ t ⟨h, ht.2⟩)
  have hreg : ∀ {i x}, x ∈ A.domain i → A.IsRegularPoint i x := isRegularPoint_of_mem_domain
  have hr₁ := ((L₁.isOpen_piece p hp).2 x hx).1
  have hr₂ := ((L₂.isOpen_piece q hq).2 y hy).1
  obtain ⟨U, hU, hU1⟩ := FrameSystem.exists_transport (F := rotationFrames P)
    (isPotential_formPotential hB) hc hπ (fun t _ => by
      obtain ⟨i, x, hx, e⟩ := A.exists_chart (c t)
      exact ⟨i, x, hreg hx, e⟩) hr₁ hpx
  set T := P.transition p.1 q.1 x y
  set k₀ := u true p q x y
  have h0' := K.part_subset true true h0
  have hk : LiftsRotation k₀ T :=
    (hu true).liftsRotation p hp q hq x hx y hy (hpx.trans hqy.symm) (hpx ▸ h0')
  have hTT : T * star T = 1 := (ParallelFrame.lifts_star hk).2
  have hl₁ : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ o : L₁.pieces, ∀ z ∈ o.1.2, A.chart o.1.1 z = c t →
      LiftsRotation (g t o z) (U t o.1.1 z) := fun t ht o z hz hoz =>
    liftsRotation_transport L₁ hB hc hcR hU hg (p := ⟨p, hp⟩) hx hpx hU1 hg0 ht hz hoz
  have hU0 : U 0 q.1 y * star T = 1 := by
    rw [hU.1 0 ⟨le_rfl, hπ⟩ p.1 q.1 x hr₁ y hr₂ hpx hqy, hU1, mul_one]
    exact hTT
  have hl₂ : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ o : L₂.pieces, ∀ z ∈ o.1.2, A.chart o.1.1 z = c t →
      LiftsRotation (g' t o z) (U t o.1.1 z * star T) := fun t ht o z hz hoz =>
    liftsRotation_transport L₂ hB hc hcR (hU.mul_const (star T)) hg' (p := ⟨q, hq⟩) hy hqy hU0
      hg0' ht hz hoz
  have hE : ∀ a, ∀ t ∈ Icc 0 (2 * Real.pi), c t ∈ K.slit a → ∀ (o : L₁.pieces) (o' : L₂.pieces),
      ∀ z ∈ o.1.2, ∀ z' ∈ o'.1.2, A.chart o.1.1 z = c t → A.chart o'.1.1 z' = c t →
        LiftsRotation (star (g' t o' z') * u a o.1 o'.1 z z' * g t o z) T := by
    intro a t ht hm o o' z hz z' hz' e e'
    have k := ParallelFrame.lifts_mul
      ((hu a).liftsRotation o.1 o.2 o'.1 o'.2 z hz z' hz' (e.trans e'.symm) (e ▸ hm))
      (hl₁ t ht o z hz e)
    have hV := hU.1 t ht o.1.1 o'.1.1 z ((L₁.isOpen_piece _ o.2).2 z hz).1 z'
      ((L₂.isOpen_piece _ o'.2).2 z' hz').1 e e'
    change U t o'.1.1 z' = P.transition o.1.1 o'.1.1 z z' * U t o.1.1 z at hV
    rw [← hV] at k
    have hV' := (ParallelFrame.lifts_star (ParallelFrame.lifts_star k).1).2
    have k' := ParallelFrame.lifts_mul (ParallelFrame.lifts_star (hl₂ t ht o' z' hz' e')).1 k
    rw [star_star] at hV'
    rwa [star_mul, star_star, mul_assoc, hV', mul_one, ← mul_assoc] at k'
  have hconst : ∀ a t₁ t₂, t₁ ≤ t₂ → 0 ≤ t₁ → t₂ ≤ 2 * Real.pi →
      (∀ t ∈ Icc t₁ t₂, c t ∈ K.slit a) → ∃ k : ℍ[ℝ], ∀ t, t = t₁ ∨ t = t₂ →
        ∀ (o : L₁.pieces) (o' : L₂.pieces), ∀ z ∈ o.1.2, ∀ z' ∈ o'.1.2, A.chart o.1.1 z = c t →
          A.chart o'.1.1 z' = c t → star (g' t o' z') * u a o.1 o'.1 z z' * g t o z = k := by
    intro a t₁ t₂ h₁₂ ht₁ ht₂ hm
    have hsub : Icc t₁ t₂ ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc ht₁ ht₂
    obtain ⟨e, he, he'⟩ := exists_pairing (hu a) (K.slit_subset a) (K.slit_subset a) hc hm
      (hg.mono ht₁ ht₂) (hg'.mono ht₁ ht₂)
    have hval : ∀ t ∈ Icc t₁ t₂, e t = k₀ ∨ e t = -k₀ := fun t ht => by
      obtain ⟨o, ho, z, hz, hoz⟩ := L₁.exists_piece _ (hcR t (hsub ht))
      obtain ⟨o', ho', z', hz', hoz'⟩ := L₂.exists_piece _ (hcR t (hsub ht))
      rw [he' t ht ⟨o, ho⟩ ⟨o', ho'⟩ z hz z' hz' hoz hoz']
      exact CircleModel.eq_or_neg_of_lifts (hE a t (hsub ht) (hm t ht) ⟨o, ho⟩ ⟨o', ho'⟩ z hz z'
        hz' hoz hoz') hk
    have hkk := (ParallelFrame.unit_mul_star hk.1).2
    have hε : ∀ t ∈ Icc t₁ t₂, ((star k₀ * e t).re = 1 ∨ (star k₀ * e t).re = -1) ∧
        e t = (star k₀ * e t).re • k₀ := fun t ht => by
      rcases hval t ht with e | e <;> rw [e] <;> simp [hkk]
    have hs : (star k₀ * e t₁).re = (star k₀ * e t₂).re := sign_eq_of_isPreconnected
      isPreconnected_Icc (Quaternion.continuous_re.comp_continuousOn (continuousOn_const.mul he))
      (fun t ht => (hε t ht).1) ⟨le_rfl, h₁₂⟩ ⟨h₁₂, le_rfl⟩
    refine ⟨e t₁, ?_⟩
    rintro t (rfl | rfl) o o' z hz z' hz' hoz hoz'
    · exact (he' t ⟨le_rfl, h₁₂⟩ o o' z hz z' hz' hoz hoz').symm
    · rw [← he' t ⟨h₁₂, le_rfl⟩ o o' z hz z' hz' hoz hoz', (hε t ⟨h₁₂, le_rfl⟩).2,
        (hε t₁ ⟨le_rfl, h₁₂⟩).2, hs]
  obtain ⟨k₁, hk₁⟩ := hconst true 0 s hs.1 le_rfl hs.2 h₁
  obtain ⟨k₂, hk₂⟩ := hconst false s (2 * Real.pi) hs.2 hs.1 le_rfl h₂
  obtain ⟨o, ho, z, hz, hoz⟩ := L₁.exists_piece _ (hcR s hs)
  obtain ⟨o', ho', z', hz', hoz'⟩ := L₂.exists_piece _ (hcR s hs)
  have e₁ := hk₁ 0 (Or.inl rfl) ⟨p, hp⟩ ⟨q, hq⟩ x hx y hy hpx hqy
  have e₂ := hk₁ s (Or.inr rfl) ⟨o, ho⟩ ⟨o', ho'⟩ z hz z' hz' hoz hoz'
  have e₃ := hk₂ s (Or.inl rfl) ⟨o, ho⟩ ⟨o', ho'⟩ z hz z' hz' hoz hoz'
  have e₄ := hk₂ (2 * Real.pi) (Or.inr rfl) ⟨p, hp⟩ ⟨q, hq⟩ x hx y hy (hpx.trans hper.symm)
    (hqy.trans hper.symm)
  rw [hg0, hg0', star_one, one_mul, mul_one] at e₁
  rw [h false o ho o' ho' z hz z' hz' (hoz.trans hoz'.symm) (hoz ▸ hs'), cond_false,
    mul_smul_comm, smul_mul_assoc, e₂, ← e₁] at e₃
  rw [h true p hp q hq x hx y hy (hpx.trans hqy.symm) (hpx ▸ h0), cond_true, one_smul, hg1, hg1',
    ← e₃] at e₄
  have hv1 : ‖v'‖ = 1 := hg1' ▸ (hl₂ _ ⟨hπ, le_rfl⟩ ⟨q, hq⟩ y hy (hqy.trans hper.symm)).1
  have e₅ : k₀ * v * star k₀ = σ • v' := by
    calc k₀ * v * star k₀ = v' * star v' * k₀ * v * star k₀ := by
          rw [(ParallelFrame.unit_mul_star hv1).1, one_mul]
      _ = v' * (star v' * k₀ * v) * star k₀ := by simp only [mul_assoc]
      _ = σ • (v' * (k₀ * star k₀)) := by
          rw [e₄, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = σ • v' := by rw [(ParallelFrame.unit_mul_star hk.1).1, mul_one]
  have e₆ := congrArg (fun a : ℍ[ℝ] => a.re) e₅
  simp only [CylinderExamples.re_conj hk.1, Quaternion.re_smul, smul_eq_mul] at e₆
  rcases hσ with rfl | rfl <;> linarith

end FurtherTheorems.DottedFoams

end
