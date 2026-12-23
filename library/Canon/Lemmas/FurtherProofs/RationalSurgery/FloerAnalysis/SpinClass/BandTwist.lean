/-
The transition between lifts of one field that leave out different points of a band.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Bands
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TurnFunctions

/-!
# Lifts that leave out different points

Spinors on the band less a rectangle about one point that lift the field and turn along the edges
as lifts over the caps do determine, up to an exponential, a phase of the point.  So their factor
to spinors that do so for a second point is, off both rectangles, an exponential times the
exponential of the turning function of the two points.

## Main definitions

* `FloerAnalysis.SpinClass.LowerFlow.Bands.caps`, `FloerAnalysis.SpinClass.LowerFlow.Bands.turn`.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.HasEdgeTurns`: the turns of the lifts over the caps.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.hasEdgeTurns_of_caps`: lifts over the caps have them.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_log_twist`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L) (i : Fin g)

/-- The open rectangle of a band about an angle. -/
def openRect (θ η : ℝ) : Set M := F.openRect i (B.R i) (B.ε i) θ η

/-- The two caps of the edges of a band. -/
def caps : Set M :=
  F.capSet i (B.R i) (sideLoop (B.R i) (B.ε i)) ∪ F.capSet i (B.R i) (sideLoop (B.R i) (-B.ε i))

/-- The turning functions of two families of points of the bands, on the manifold. -/
def turn (θp θq : Fin g → ℝ) (q : M) : ℝ :=
  ∑ j, open scoped Classical in if q ∈ B.band j then
    B.descend j (bandTurn (B.o j) (B.ε j) (θp j) (θq j)) q else 0

omit [CompactSpace M] [T2Space M] in
/-- On a band it is the turning function of the band. -/
theorem turn_param (θp θq : Fin g → ℝ) {p : ℝ × ℝ} (hp : p ∈ B.strip i) :
    B.turn θp θq (B.param i p) = bandTurn (B.o i) (B.ε i) (θp i) (θq i) p := by
  rw [turn, Finset.sum_eq_single i]
  · rw [if_pos (show B.param i p ∈ B.band i from mem_image_of_mem _ hp),
      B.descend_param i (periodic_bandTurn _ _ _ _) hp]
  · intro j _ hj
    exact if_neg (disjoint_right.1 (B.disjoint hj) (mem_image_of_mem _ hp))
  · simp

omit [CompactSpace M] [T2Space M] in
/-- Off the bands it is zero. -/
theorem turn_of_forall_notMem (θp θq : Fin g → ℝ) {q : M} (h : ∀ j, q ∉ B.band j) :
    B.turn θp θq q = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (h j)

omit [CompactSpace M] [T2Space M] in
/-- Near the angle of the point only the edges are outside its rectangle. -/
theorem abs_eq_of_notMem_openRect {a η : ℝ} {p : ℝ × ℝ} (hp : p ∈ B.strip i) (n : ℤ)
    (h : B.param i p ∉ B.openRect i a η) (hn : |p.2 - (a + n * (2 * π))| < η) :
    |p.1| = B.ε i := by
  by_contra he
  have hlt : |p.1| < B.ε i := lt_of_le_of_ne (abs_le.2 hp.1) he
  refine h ⟨(p.1, p.2 + (-n : ℤ) * (2 * π)), ⟨abs_lt.1 hlt, ?_, ?_⟩,
    B.param_add_int i p.1 p.2 (-n)⟩
  · push_cast; linarith [(abs_lt.1 hn).1]
  · push_cast; linarith [(abs_lt.1 hn).2]

omit [CompactSpace M] [T2Space M] in
/-- A function of the parameters continuous off the angles of two points, and on the edges equal
to a continuous one, is continuous off the rectangles about the points. -/
theorem continuousOn_of_cut {Y : Type*} [TopologicalSpace Y] {G G₀ : ℝ × ℝ → Y}
    {S : Set (ℝ × ℝ)} {a b η : ℝ} (hη : 0 < η) (hS : S ⊆ B.strip i)
    (hSa : ∀ p ∈ S, B.param i p ∉ B.openRect i a η) (hSb : ∀ p ∈ S, B.param i p ∉ B.openRect i b η)
    (hc : ∀ p, ¬IsAngle a p.2 → ¬IsAngle b p.2 → ContinuousAt G p) (h₀ : Continuous G₀)
    (he : ∀ p, |p.1| = B.ε i → G p = G₀ p) : ContinuousOn G S := by
  intro p hp
  have key : ∀ c, (∀ p ∈ S, B.param i p ∉ B.openRect i c η) → IsAngle c p.2 →
      ContinuousWithinAt G S p := by
    intro c hSc hang
    obtain ⟨n, hn⟩ := hang
    have hev : ∀ᶠ q in 𝓝[S] p, G q = G₀ q := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds p.2 hη))] with q hq hd
      exact he q (B.abs_eq_of_notMem_openRect i (hS hq) n (hSc q hq)
        (by rw [← hn]; exact hd))
    exact h₀.continuousWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)
  by_cases ha : IsAngle a p.2
  · exact key a hSa ha
  by_cases hb : IsAngle b p.2
  · exact key b hSb hb
  exact (hc p ha hb).continuousWithinAt

omit [CompactSpace M] [T2Space M] in
/-- Off the rectangles about two points, a point is on an edge or off the angles of the points. -/
theorem edge_or_not_isAngle {a b η : ℝ} (hη : 0 < η) {p : ℝ × ℝ} (hp : p ∈ B.strip i)
    (ha : B.param i p ∉ B.openRect i a η) (hb : B.param i p ∉ B.openRect i b η) :
    |p.1| = B.ε i ∨ (¬IsAngle a p.2 ∧ ¬IsAngle b p.2) := by
  rw [or_iff_not_imp_left]
  refine fun hne => ⟨fun ⟨n, hn⟩ => hne ?_, fun ⟨n, hn⟩ => hne ?_⟩
  · exact B.abs_eq_of_notMem_openRect i hp n ha (by simpa [hn] using hη)
  · exact B.abs_eq_of_notMem_openRect i hp n hb (by simpa [hn] using hη)

omit [CompactSpace M] in
/-- The band and its rectangles. -/
theorem band_spec {θ η : ℝ} (hη0 : 0 < η) (hη : η < π) :
    IsCompact (B.band i) ∧ B.band i ⊆ F.level ∧
      (∃ U, IsOpen U ∧ B.openRect i θ η = U ∩ F.level) ∧
      IsClosed (B.band i \ B.openRect i θ η) := by
  obtain ⟨hc, hl, -, -, -, ⟨U, hU, hUe⟩, -⟩ := F.exists_band_disc i (B.isRadius i) (B.ε_pos i)
    (B.ε_le i) (B.crossing i) (B.inj i) (θ₀ := θ) hη0 hη
  refine ⟨hc, hl, ⟨U, hU, hUe⟩, ?_⟩
  rw [show B.band i \ B.openRect i θ η = B.band i \ U by
    ext q
    exact ⟨fun h => ⟨h.1, fun hq => h.2 (hUe.ge ⟨hq, hl h.1⟩)⟩,
      fun h => ⟨h.1, fun hq => h.2 (hUe.le hq).1⟩⟩]
  exact hc.isClosed.sdiff hU

omit [CompactSpace M] in
/-- The caps, away from zeros and exiting beside the circle. -/
theorem caps_spec (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty) :
    IsCompact (B.caps i) ∧ ∀ q ∈ B.caps i, q ∈ F.below ∧ w q ≠ 0 ∧
      (q ∈ F.crossing → F.exit q ∈ B.band i \ F.circle i) := by
  have hR := B.isRadius i
  have h : ∀ δ, |δ| = B.ε i → IsCompact (F.capSet i (B.R i) (sideLoop (B.R i) δ)) ∧
      ∀ q ∈ F.capSet i (B.R i) (sideLoop (B.R i) δ), q ∈ F.below ∧ w q ≠ 0 ∧
        (q ∈ F.crossing → F.exit q ∈ B.band i \ F.circle i) := fun δ hδ =>
    capSet_spec hR (B.ε_le i) (B.crossing i)
      ((continuous_sideLoop (B.R i)).comp (continuous_const.prodMk continuous_id))
      (fun θ => congrArg Prod.fst ((periodic_sideLoop (B.R i) δ) θ))
      (fun θ e => (B.ε_pos i).ne' (by rw [← hδ, show δ = 0 from e, abs_zero]))
      (fun θ => hδ.le) (fun θ => by
        simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR.1])
      (fun θ => by simp [sideLoop, hR.1.ne'])
      (B.inj i) hC hne fun δ θ hd => mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩
  have h1 := h _ (abs_of_pos (B.ε_pos i))
  have h2 := h (-B.ε i) (by rw [abs_neg, abs_of_pos (B.ε_pos i)])
  exact ⟨h1.1.union h2.1, fun q hq => hq.elim (h1.2 q) (h2.2 q)⟩

/-- The velocity of the angle, read on the band. -/
def bandVector : M → ℝ × ℂ :=
  B.descend i fun p => F.levelVector i L (sideLoop (B.R i) p.1 p.2) (sideVel (B.R i) p.2)

omit [CompactSpace M] [T2Space M] in
theorem periodic_levelVector_side (δ : ℝ) :
    Periodic (fun θ => F.levelVector i L (sideLoop (B.R i) δ θ) (sideVel (B.R i) θ)) (2 * π) :=
  fun θ => by
    have h := periodic_sideLoop (B.R i) δ θ
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]

omit [CompactSpace M] in
/-- The parameters are those of the saddle. -/
theorem sideLoop_mem {p : ℝ × ℝ} (hp : p ∈ B.strip i) :
    axes (sideLoop (B.R i) p.1 p.2) ∈ (F.e i).target ∧
      F.point i (sideLoop (B.R i) p.1 p.2) ∈ F.crossing := by
  have hn : ‖(sideLoop (B.R i) p.1 p.2).2‖ ≤ B.R i := by
    simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos (B.isRadius i).1]
  have h1 : |(sideLoop (B.R i) p.1 p.2).1| ≤ B.ε i := abs_le.2 hp.1
  exact ⟨(mem_target_of_small (B.isRadius i) (h1.trans (B.ε_le i)) hn).2.1,
    (exists_cylinder (B.isRadius i) (B.ε_le i) (B.crossing i) h1 hn
      (by simp [sideLoop, (B.isRadius i).1.ne'])).1⟩

omit [CompactSpace M] in
theorem continuousOn_bandVector (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {X : Set M} (hX : IsClosed X) (hXb : X ⊆ B.band i) : ContinuousOn (B.bandVector i) X := by
  refine B.continuousOn_descend i (B.periodic_levelVector_side i) hX hXb
    (ContinuousOn.mono ?_ inter_subset_left)
  rw [continuousOn_iff_continuous_domRestrict]
  exact F.continuous_levelVector i L hLc
    ((continuous_sideLoop (B.R i)).comp continuous_subtype_val)
    ((continuous_sideVel (B.R i)).comp (continuous_snd.comp continuous_subtype_val))
    fun p => B.sideLoop_mem i p.2

/-- The spinors turn along the edges of the band against the carried velocity of the angle as
lifts of the field over the caps of the edges. -/
def HasEdgeTurns (s : M → ℂ × ℂ) : Prop :=
  ∀ σ : ℤ, σ = 1 ∨ σ = -1 → Winds (fun θ => normal (s (B.param i (σ * B.ε i, θ)))
    (F.levelVector i L (sideLoop (B.R i) (σ * B.ε i) θ) (sideVel (B.R i) θ))) (-(σ * B.o i))

omit [CompactSpace M] in
/-- **Lifts over the caps turn so.** -/
theorem hasEdgeTurns_of_caps (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {s : M → ℂ × ℂ} (hs : ContinuousOn s (B.caps i))
    (hsp : ∀ q ∈ B.caps i, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) : B.HasEdgeTurns i s := by
  intro σ hσ
  set δ : ℝ := σ * B.ε i with hσe
  have hδ : |δ| = B.ε i := by
    rcases hσ with rfl | rfl <;> simp [δ, abs_of_pos (B.ε_pos i)]
  have hsub : F.capSet i (B.R i) (sideLoop (B.R i) δ) ⊆ B.caps i := by
    rcases hσ with rfl | rfl
    · exact (show δ = B.ε i by simp [δ]) ▸ subset_union_left
    · exact (show δ = -B.ε i by simp [δ]) ▸ subset_union_right
  have hs2 : (σ : ℝ) * (σ : ℝ) = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h := winds_cap (B.isRadius i) (B.ε_le i) (B.crossing i) L hLc hLi (B.o_eq i) hσ
    (B.det_pos i) (z := sideLoop (B.R i) δ) (U := sideVel (B.R i))
    ((continuous_sideLoop (B.R i)).comp (continuous_const.prodMk continuous_id))
    (continuous_sideVel _) (fun θ => congrArg Prod.fst (periodic_sideLoop (B.R i) δ θ))
    (fun θ => congrArg Prod.snd (periodic_sideLoop (B.R i) δ θ))
    (fun θ => by
      show 0 < (σ : ℝ) * δ
      rw [hσe, ← mul_assoc, hs2, one_mul]
      exact B.ε_pos i)
    (fun θ => hδ.le) (fun θ => by
      simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos (B.isRadius i).1])
    one_ne_zero (fun θ => by simpa using cross_sideVel (B.isRadius i).1 δ θ) (k := 1)
    ⟨fun θ => (Real.log (B.R i) : ℂ) + θ * Complex.I, by fun_prop, fun θ => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (B.isRadius i).1]
      rfl, by push_cast; ring⟩
    (hs.mono hsub) fun q hq => hsp q (hsub hq)
  rw [mul_one] at h
  simpa only [F.exitMap_sideLoop, Bands.param] using h

omit [CompactSpace M] [T2Space M] in
/-- Spinors equal on the edges turn alike. -/
theorem HasEdgeTurns.congr {s t : M → ℂ × ℂ} (h : B.HasEdgeTurns i s)
    (he : ∀ δ, |δ| = B.ε i → ∀ θ, t (B.param i (δ, θ)) = s (B.param i (δ, θ))) :
    B.HasEdgeTurns i t := fun σ hσ => by
  have hδ : |(σ : ℝ) * B.ε i| = B.ε i := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (B.ε_pos i)]
  simpa only [he _ hδ] using h σ hσ

variable {η : ℝ}

omit [CompactSpace M] in
/-- A logarithm of the normal coordinate over the phase of the point left out. -/
theorem exists_log_normal (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) (hη0 : 0 < η) (hη : η < π) (a : ℝ) {s : M → ℂ × ℂ}
    (hs : ContinuousOn s (B.band i \ B.openRect i a η))
    (hsp : ∀ q ∈ B.band i \ B.openRect i a η, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0)
    (hturn : B.HasEdgeTurns i s) :
    ∃ l : M → ℂ, ContinuousOn l (B.band i \ B.openRect i a η) ∧
      ∀ q ∈ B.band i \ B.openRect i a η,
        normal (s q) (B.bandVector i q) ≠ 0 ∧ Complex.exp (l q) *
          B.descend i (pointPhase (B.o i) (B.ε i) a) q = normal (s q) (B.bandVector i q) := by
  obtain ⟨-, hl, -, hcl⟩ := B.band_spec i (θ := a) hη0 hη
  set X := B.band i \ B.openRect i a η with hX
  set G := pointPhase (B.o i) (B.ε i) a with hG
  have hGd : ∀ p ∈ B.strip i, B.descend i G (B.param i p) = G p := fun p hp =>
    B.descend_param i (periodic_pointPhase _ _ _) hp
  have hGc : ContinuousOn (B.descend i G) X := by
    refine B.continuousOn_descend i (periodic_pointPhase _ _ _) hcl sdiff_subset ?_
    exact B.continuousOn_of_cut i (a := a) (b := a) hη0 inter_subset_left (fun p hp => hp.2.2)
      (fun p hp => hp.2.2) (fun p h _ => continuousAt_pointPhase _ _ h)
      (G₀ := fun p => Complex.exp (((-((B.o i : ℝ) * (p.1 / B.ε i) * (p.2 - a)) : ℝ) : ℂ) *
        Complex.I)) (by fun_prop)
      fun p hp => pointPhase_edge (B.o i) a p.2 (B.ε_pos i) hp
  have hG0 : ∀ q ∈ X, B.descend i G q ≠ 0 := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hq.1
    erw [hGd p hp]
    exact Complex.exp_ne_zero _
  set ν : M → ℂ := fun q => normal (s q) (B.bandVector i q) with hν
  have hνc : ContinuousOn ν X := continuous_normal.comp_continuousOn
    (f := fun q => (s q, B.bandVector i q))
    (hs.prodMk (B.continuousOn_bandVector i hLc hcl sdiff_subset))
  have hν0 : ∀ q ∈ X, ν q ≠ 0 := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hq.1
    obtain ⟨hsp1, hsp2⟩ := hsp _ hq
    have hb : B.bandVector i (B.param i p) =
        F.levelVector i L (sideLoop (B.R i) p.1 p.2) (sideVel (B.R i) p.2) :=
      B.descend_param i (B.periodic_levelVector_side i) hp
    have hm := B.sideLoop_mem i hp
    have hne := fun r => F.levelVector_ne_smul F i L rfl rfl hLi hm.1 hm.2
      (U := sideVel (B.R i) p.2)
      (ne_smul_saddleField (cross_sideVel (B.isRadius i).1 p.1 p.2).ne') zero_le_one le_rfl
      (add_zero (1 : ℝ)) (r := r)
    simp only [one_smul, zero_smul, add_zero] at hne
    refine normal_ne_zero (fun e => ?_) hsp1 hsp2 fun r => hb ▸ (fun e' => hne r ?_)
    swap
    · rw [e', F.exitMap_sideLoop]
    exact F.ne_zero_of_level (hl hq.1) (hLi _ (e.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, hedge, -, hlog⟩ := F.exists_band_disc i (B.isRadius i) (B.ε_pos i)
    (B.ε_le i) (B.crossing i) (B.inj i) (θ₀ := a) hη0 hη
  suffices hw : ∀ δ, |δ| = B.ε i → Winds (fun θ => ν (F.annulus i (B.R i) (δ, θ)) *
      (B.descend i G (F.annulus i (B.R i) (δ, θ)))⁻¹) 0 by
    obtain ⟨l, hlc, hle⟩ := hlog (fun q => ν q * (B.descend i G q)⁻¹)
      (hνc.mul (hGc.inv₀ hG0)) (fun q hq => mul_ne_zero (hν0 q hq) (inv_ne_zero (hG0 q hq))) hw
    refine ⟨l, hlc, fun q hq => ⟨hν0 q hq, ?_⟩⟩
    rw [hle q hq]
    field_simp [hG0 q hq]
    rfl
  intro δ hδ
  have hδs : ∀ θ, (δ, θ) ∈ B.strip i := fun θ => ⟨abs_le.1 hδ.le, mem_univ _⟩
  obtain ⟨σ, hσ, hσe⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ δ = σ * B.ε i := by
    rcases abs_choice δ with e | e <;> rw [hδ] at e
    · exact ⟨1, Or.inl rfl, by simp [e]⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith⟩
  have hw2 : Winds (fun θ => (G (δ, θ))⁻¹) (σ * B.o i) := by
    refine ⟨fun θ => (((B.o i : ℝ) * σ * (θ - a) : ℝ) : ℂ) * Complex.I, by fun_prop,
      fun θ => ?_, ?_⟩
    · simp only [hG, pointPhase_edge (B.o i) a θ (B.ε_pos i) hδ]
      rw [← Complex.exp_neg, hσe, mul_div_cancel_right₀ _ (B.ε_pos i).ne']
      congr 1
      push_cast
      ring
    · push_cast
      ring
  have h := (hturn σ hσ).mul hw2
  rw [neg_add_cancel, ← hσe] at h
  convert h using 2 with θ
  rw [hν]
  simp only
  rw [show F.annulus i (B.R i) (δ, θ) = B.param i (δ, θ) from rfl, hGd _ (hδs θ),
    show B.bandVector i (B.param i (δ, θ)) = _ from
      B.descend_param i (B.periodic_levelVector_side i) (hδs θ)]

omit [CompactSpace M] in
/-- **The transition on a band.** -/
theorem exists_log_twist (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) (hη0 : 0 < η) (hη : η < π) (θp θq : Fin g → ℝ)
    {s t : M → ℂ × ℂ} (hs : ContinuousOn s (B.band i \ B.openRect i (θp i) η))
    (hsp : ∀ q ∈ B.band i \ B.openRect i (θp i) η, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0)
    (hse : B.HasEdgeTurns i s)
    (ht : ContinuousOn t (B.band i \ B.openRect i (θq i) η))
    (htp : ∀ q ∈ B.band i \ B.openRect i (θq i) η, IsSpinor (L q (w q)) (t q) ∧ t q ≠ 0)
    (hte : B.HasEdgeTurns i t) :
    ∃ l : M → ℂ, ContinuousOn l (B.band i \ (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)) ∧
      ∀ q ∈ B.band i \ (B.openRect i (θp i) η ∪ B.openRect i (θq i) η),
        spinorFactor (s q) (t q) =
          Complex.exp (l q) * Complex.exp (2 * π * Complex.I * B.turn θp θq q) := by
  obtain ⟨lp, hlp, hlpe⟩ := B.exists_log_normal i hLc hLi hη0 hη (θp i) hs hsp hse
  obtain ⟨lq, hlq, hlqe⟩ := B.exists_log_normal i hLc hLi hη0 hη (θq i) ht htp hte
  obtain ⟨hcb, hl, -, hclp⟩ := B.band_spec i (θ := θp i) hη0 hη
  obtain ⟨-, -, -, hclq⟩ := B.band_spec i (θ := θq i) hη0 hη
  set X := B.band i \ (B.openRect i (θp i) η ∪ B.openRect i (θq i) η) with hX
  have hXp : X ⊆ B.band i \ B.openRect i (θp i) η := fun q hq => ⟨hq.1, fun h => hq.2 (Or.inl h)⟩
  have hXq : X ⊆ B.band i \ B.openRect i (θq i) η := fun q hq => ⟨hq.1, fun h => hq.2 (Or.inr h)⟩
  have hcl : IsClosed X := by
    rw [hX, ← sdiff_inter_sdiff]
    exact hclp.inter hclq
  set E : M → ℂ := fun q => Complex.exp (2 * π * Complex.I * B.turn θp θq q)
  set Eb : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (2 * π * Complex.I * bandTurn (B.o i) (B.ε i) (θp i) (θq i) p) with hEb
  have hEE : EqOn E (B.descend i Eb) X := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hq.1
    show Complex.exp (2 * π * Complex.I * B.turn θp θq (B.param i p)) =
      B.descend i Eb (B.param i p)
    rw [B.turn_param i θp θq hp, B.descend_param i (fun δ θ => by
      simp only [hEb, periodic_bandTurn (B.o i) (B.ε i) (θp i) (θq i) δ θ]) hp]
  have hEc : ContinuousOn E X := by
    refine ContinuousOn.congr (B.continuousOn_descend i (fun δ θ => by
      simp only [hEb, periodic_bandTurn (B.o i) (B.ε i) (θp i) (θq i) δ θ]) hcl sdiff_subset ?_) hEE
    exact B.continuousOn_of_cut i (a := θp i) (b := θq i) hη0 inter_subset_left
      (fun p hp h => hp.2.2 (Or.inl h)) (fun p hp h => hp.2.2 (Or.inr h))
      (fun p ha hb => continuousAt_exp_bandTurn _ _ ha hb) (G₀ := fun _ => 1) continuous_const
      fun p hp => by simp [hEb, bandTurn_edge (B.o i) (θp i) (θq i) p.2 (B.ε_pos i) hp]
  set c : ℝ × ℝ → ℂ := fun p =>
    (((B.o i : ℝ) * (p.1 / B.ε i) * (θq i - θp i) : ℝ) : ℂ) * Complex.I with hc
  have hcc : ContinuousOn (B.descend i c) X :=
    B.continuousOn_descend i (fun δ θ => rfl) hcl sdiff_subset (by
      exact (show Continuous c by fun_prop).continuousOn)
  have hμ : ContinuousOn (fun q => spinorFactor (s q) (t q)) X := continuousOn_spinorFactor
    (hs.mono hXp) (ht.mono hXq)
    fun q hq => (hsp q (hXp hq)).2
  obtain ⟨l, hlc, hle⟩ := exists_log_of_sq_eq (f := fun q => spinorFactor (s q) (t q) / E q)
    (hμ.div hEc fun q _ => Complex.exp_ne_zero _)
    (l := fun q => lq q - lp q + B.descend i c q)
    (((hlq.mono hXq).sub (hlp.mono hXp)).add hcc) fun q hq => by
      obtain ⟨hs0, hs2⟩ := hsp q (hXp hq)
      obtain ⟨ht0, ht2⟩ := htp q (hXq hq)
      have hv : L q (w q) ≠ 0 := fun e =>
        F.ne_zero_of_level (hl hq.1) (hLi q (e.trans (map_zero _).symm))
      obtain ⟨hn0, hep⟩ := hlpe q (hXp hq)
      obtain ⟨-, heq⟩ := hlqe q (hXq hq)
      have hsq : normal (t q) (B.bandVector i q) =
          spinorFactor (s q) (t q) ^ 2 * normal (s q) (B.bandVector i q) := by
        rw [← normal_mul, ← eq_spinorFactor hv hs0 hs2 ht0]
      obtain ⟨p, hp, rfl⟩ := hq.1
      have hph := exists_int_pointPhase (B.o i) (a := θp i) (b := θq i) (B.ε_pos i)
        (B.edge_or_not_isAngle i hη0 hp (fun h => hq.2 (Or.inl h)) fun h => hq.2 (Or.inr h))
      have hGp : pointPhase (B.o i) (B.ε i) (θp i) p ≠ 0 := Complex.exp_ne_zero _
      erw [B.descend_param i (periodic_pointPhase _ _ _) hp] at hep heq
      rw [hph] at heq
      rw [← heq, ← hep] at hsq
      have hE : E (B.param i p) ≠ 0 := Complex.exp_ne_zero _
      have hEp : E (B.param i p) = Eb p :=
        congrArg (fun x : ℝ => Complex.exp (2 * π * Complex.I * x)) (B.turn_param i θp θq hp)
      show (spinorFactor (s (B.param i p)) (t (B.param i p)) / E (B.param i p)) ^ 2 =
        Complex.exp (lq (B.param i p) - lp (B.param i p) + B.descend i c (B.param i p))
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hE), hEp]
      rw [B.descend_param i (fun δ θ => rfl) hp, Complex.exp_add, Complex.exp_sub, hc, hEb]
      field_simp
      simp only [Bands.param] at hsq ⊢
      refine mul_right_cancel₀ hGp ?_
      linear_combination (norm := ring_nf) -hsq
  refine ⟨l, hlc, fun q hq => ?_⟩
  rw [hle q hq, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
