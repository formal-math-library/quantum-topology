/-
A small ring beside a strand, and the bump of the strand pulled straight.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.StripTangle
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.Curl.OrientedSmoothing

/-!
# A small ring beside a strand

The smoothed curl is a strand with a bump and a small ring below it.  The ring is moved away, the
bump pulled straight and the ring brought back.

## Main results

* `Homfly.SmallCircle.stripIsotopic_ring`: the bump with the ring is isotopic to the straight
  strand with a ring.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Skein Skein.StripSurgery Skein.Curl FurtherTheory.CrossingCurl
open scoped ContDiff Topology

/-- The straight strip. -/
def flatStrip (q : ℝ × ℝ) : E3 :=
  !₂[q.1, q.2 / 4, 0]

/-- The ring of radius `ρ` about the point `(-1/4, b, 0)`, run clockwise and turned about its core
by the angle `θ`. -/
def ring (b ρ θ : ℝ) (q : ℝ × ℝ) : E3 :=
  !₂[-(1 / 4) + (ρ + q.2 / 32 * Real.cos θ) * Real.cos (2 * Real.pi * q.1),
    b - (ρ + q.2 / 32 * Real.cos θ) * Real.sin (2 * Real.pi * q.1), q.2 / 32 * Real.sin θ]

/-- It is a strip of the standard cube. -/
theorem isStripOn_flatStrip : IsStripOn 0 flatStrip (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) :=
  (isStripOn_flat Fin.elim0).mono zero_le_one

/-- The core of the ring. -/
theorem ring_core (b ρ θ τ : ℝ) : ring b ρ θ (τ, 0) =
    !₂[-(1 / 4) + ρ * Real.cos (2 * Real.pi * τ), b - ρ * Real.sin (2 * Real.pi * τ), 0] := by
  simp [ring]

/-- The ring of the smoothed curl. -/
theorem squareLoop_eq_ring : squareLoop 0 0 1 = ring (-(1 / 4)) (3 / 32) 0 := by
  funext ⟨τ, s⟩
  rw [squareLoop_last]
  ext k
  fin_cases k <;> simp [circleChart, flatRing, ring] <;> ring

/-- Families of rings are smooth. -/
theorem contDiff_ring {b ρ θ : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hρ : ContDiff ℝ ∞ ρ)
    (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ring (b p.1) (ρ p.1) (θ p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have hb' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => b p.1 := hb.comp contDiff_fst
  have hρ' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ρ p.1 := hρ.comp contDiff_fst
  have hθ' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => θ p.1 := hθ.comp contDiff_fst
  have hr := hρ'.add ((h2.div_const 32).mul hθ'.cos)
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * Real.pi * p.2.1 := contDiff_const.mul h1
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact contDiff_const.add (hr.mul ha.cos)
  · exact hb'.sub (hr.mul ha.sin)
  · exact (h2.div_const 32).mul hθ'.sin

/-- A single ring is smooth. -/
theorem contDiff_ring_const (b ρ θ : ℝ) : ContDiff ℝ ∞ (ring b ρ θ) := by
  have h := (contDiff_ring (b := fun _ => b) (ρ := fun _ => ρ) (θ := fun _ => θ) contDiff_const
    contDiff_const contDiff_const).comp ((contDiff_const (c := (0 : ℝ))).prodMk
      (contDiff_id (E := ℝ × ℝ)))
  exact h

/-- The velocity of the core of the ring and the direction across it. -/
theorem ring_vel (b ρ θ τ : ℝ) : coreVel (ring b ρ θ) τ =
      !₂[-(2 * Real.pi * ρ * Real.sin (2 * Real.pi * τ)),
        -(2 * Real.pi * ρ * Real.cos (2 * Real.pi * τ)), 0] ∧
    acrossVel (ring b ρ θ) τ = !₂[Real.cos θ / 32 * Real.cos (2 * Real.pi * τ),
      -(Real.cos θ / 32 * Real.sin (2 * Real.pi * τ)), Real.sin θ / 32] := by
  have hd := (contDiff_ring_const b ρ θ).differentiable (by simp) (τ, (0 : ℝ))
  have h0 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
  have hr : HasDerivAt (fun s : ℝ => ρ + s / 32 * Real.cos θ) (Real.cos θ / 32) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).div_const 32).mul_const (Real.cos θ)).const_add ρ).congr_deriv
      (by ring)
  constructor
  · ext k
    refine (Skein.StripSlide.hasDerivAt_fst_coord hd k).unique ?_
    simp only [ring_core]
    fin_cases k
    · exact ((h0.cos.const_mul ρ).const_add _).congr_deriv (by simp; ring)
    · exact ((h0.sin.const_mul ρ).const_sub _).congr_deriv (by simp; ring)
    · exact hasDerivAt_const τ 0
  · ext k
    refine (Skein.StripSlide.hasDerivAt_snd_coord hd k).unique ?_
    fin_cases k
    · exact (hr.mul_const (Real.cos (2 * Real.pi * τ))).const_add (-(1 / 4) : ℝ)
    · exact (hr.mul_const (Real.sin (2 * Real.pi * τ))).const_sub b
    · exact (((hasDerivAt_id (0 : ℝ)).div_const 32).mul_const (Real.sin θ)).congr_deriv
        (by simp; ring)

/-- A strip and a ring that misses its core form germs of bands. -/
theorem isStripOn_ring {S : ℝ × ℝ → E3} (hS : IsStripOn 0 S (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
    {b ρ : ℝ} (hb : b ∈ Icc (-2 : ℝ) 0) (hρ : ρ ∈ Icc (1 / 16 : ℝ) (3 / 32)) (θ : ℝ)
    (hne : ∀ τ, ∀ t ∈ Icc (-3 : ℝ) 3, ring b ρ θ (τ, 0) ≠ S (t, 0)) :
    IsStripOn 0 S fun _ : Fin 1 => ring b ρ θ := by
  have h0 : ∀ s : ℝ, |s| ≤ 0 → s = 0 := fun s hs => abs_nonpos_iff.1 hs
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  refine hS.loop (contDiff_ring_const b ρ θ) (fun τ s => ?_) (fun τ s hs => ?_)
    (fun τ s τ' s' hs hs' h => ?_) (fun τ s hs => ?_) fun τ s t ht s' hs hs' => ?_
  · simp only [ring, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · obtain rfl := h0 s hs
    rw [ring_core]
    have hc := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * τ))
    have hs := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * τ))
    intro k
    fin_cases k
    · exact abs_le.2 ⟨by simp; nlinarith [hρ.2], by simp; nlinarith [hρ.2]⟩
    · exact abs_le.2 ⟨by simp; nlinarith [hρ.2, hb.1], by simp; nlinarith [hρ.2, hb.2]⟩
    · simp
  · obtain rfl := h0 s hs
    obtain rfl := h0 s' hs'
    rw [ring_core, ring_core] at h
    have e0 := congrArg (fun p : E3 => p 0) h
    have e1 := congrArg (fun p : E3 => p 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj, sub_right_inj,
      mul_eq_mul_left_iff, hρ0.ne', or_false] at e0 e1
    obtain ⟨m, hm⟩ := Knot.unknotCurve_injective (s := 2 * Real.pi * τ') (t := 2 * Real.pi * τ)
      (by simp [Knot.unknotCurve, e0, e1])
    refine ⟨rfl, m, ?_⟩
    have h2 : (τ' - τ - m) * (2 * Real.pi) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_right Real.two_pi_pos.ne']
  · obtain rfl := h0 s hs
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : fderiv ℝ (ring b ρ θ) (τ, 0) v =
        v.1 • coreVel (ring b ρ θ) τ + v.2 • acrossVel (ring b ρ θ) τ := by
      rw [coreVel, acrossVel, ← map_smul, ← map_smul, ← map_add]
      simp
    rw [e, (ring_vel b ρ θ τ).1, (ring_vel b ρ θ τ).2] at hv
    have e0 := congrArg (fun p : E3 => p 0) hv
    have e1 := congrArg (fun p : E3 => p 1) hv
    have e2 := congrArg (fun p : E3 => p 2) hv
    simp at e0 e1 e2
    set c := Real.cos (2 * Real.pi * τ)
    set s := Real.sin (2 * Real.pi * τ)
    have h1 : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have h2 : v.1 * (2 * Real.pi * ρ) = 0 := by
      linear_combination -s * e0 - c * e1 - v.1 * (2 * Real.pi * ρ) * h1
    have h3 : v.2 * Real.cos θ = 0 := by
      linear_combination 32 * c * e0 - 32 * s * e1 - v.2 * Real.cos θ * h1
    have h4 : v.2 * Real.sin θ = 0 := by
      rcases e2 with e2 | e2 <;> simp [e2]
    refine Prod.ext ((mul_eq_zero.1 h2).resolve_right (by positivity)) ?_
    show v.2 = 0
    linear_combination Real.cos θ * h3 + Real.sin θ * h4 - v.2 * Real.sin_sq_add_cos_sq θ
  · obtain rfl := h0 s hs
    obtain rfl := h0 s' hs'
    exact hne τ t ht

/-! ### Squeezed strips -/

/-- The strip `S`, squeezed by the factor `l` in the second coordinate. -/
def squeeze (l : ℝ) (S : ℝ × ℝ → E3) (q : ℝ × ℝ) : E3 :=
  !₂[S (q.1, q.2 / l) 0, l * S (q.1, q.2 / l) 1, S (q.1, q.2 / l) 2]

/-- Families of squeezed strips are smooth. -/
theorem contDiff_squeeze {l : ℝ → ℝ} {S : ℝ → ℝ × ℝ → E3} (hl : ContDiff ℝ ∞ l) (h0 : ∀ u, l u ≠ 0)
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => squeeze (l p.1) (S p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have hl' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => l p.1 := hl.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1, p.2.2 / l p.1) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (h1.prodMk (h2.div hl' fun p => h0 _))
  have h4 := contDiff_euclidean.1 (ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => S p.1 p.2) hS h3)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [h4 0, hl'.mul (h4 1), h4 2]

/-- A strip squeezed by the factor `1` is the strip. -/
theorem squeeze_one (S : ℝ × ℝ → E3) : squeeze 1 S = S := by
  funext q
  ext k
  fin_cases k <;> simp [squeeze]

/-- A squeezed strip is flat where the strip is. -/
theorem squeeze_flat {l : ℝ} (hl : l ≠ 0) {S : ℝ × ℝ → E3}
    (hS : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) (t s : ℝ) (ht : 2 ≤ |t|) :
    squeeze l S (t, s) = !₂[t, s / 4, 0] := by
  rw [squeeze, hS t _ ht]
  ext k
  fin_cases k <;> simp
  field_simp

/-- A squeezed strip is a strip. -/
theorem isStripOn_squeeze {l : ℝ} {S : ℝ × ℝ → E3} (hl : l ∈ Ioc (0 : ℝ) 1)
    (hS : IsStripOn 0 S (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)) :
    IsStripOn 0 (squeeze l S) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) := by
  have h0 : ∀ s : ℝ, |s| ≤ 0 → s = 0 := fun s hs => abs_nonpos_iff.1 hs
  have hS' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.2 := hS.contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ (squeeze l S) :=
    (contDiff_squeeze (l := fun _ => l) (S := fun _ => S) contDiff_const (fun _ => hl.1.ne')
      hS').comp ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_id (E := ℝ × ℝ)))
  refine ⟨hc, squeeze_flat hl.1.ne' hS.flat, fun j => j.elim0, fun j => j.elim0,
    fun t ht s hs => ?_, fun t ht t' ht' s s' hs hs' h => ?_, fun t ht s hs => ?_,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  · obtain rfl := h0 s hs
    have hm := hS.mem t ht 0 (by simp)
    intro k
    fin_cases k
    · simpa [squeeze] using hm 0
    · have h1 : |l * S (t, 0) 1| ≤ 1 * 3 := by
        rw [abs_mul, abs_of_pos hl.1]
        exact mul_le_mul hl.2 (hm 1) (abs_nonneg _) zero_le_one
      simpa [squeeze] using h1
    · simpa [squeeze] using hm 2
  · obtain rfl := h0 s hs
    obtain rfl := h0 s' hs'
    refine ⟨(hS.inj t ht t' ht' 0 0 (by simp) (by simp) ?_).1, rfl⟩
    ext k
    have hk := congrArg (fun p : E3 => p k) h
    fin_cases k <;> simpa [squeeze, hl.1.ne'] using hk
  · obtain rfl := h0 s hs
    let G : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (l⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let T : E3 → E3 := fun p => !₂[p 0, p 1 / l, p 2]
    have hT : Differentiable ℝ T := by
      rw [differentiable_euclidean]
      intro k
      fin_cases k <;> simp only [T] <;> simp <;> fun_prop
    have e : T ∘ squeeze l S = S ∘ G := by
      funext q
      ext k
      fin_cases k <;> simp [T, G, squeeze, div_eq_inv_mul, hl.1.ne']
    refine injective_fderiv_of_comp (P := T) (hT _) (hc.differentiable (by simp) _) ?_
    have hG : G (t, 0) = (t, 0) := by simp [G]
    have hd := (hS.contDiff.differentiable (by simp) (G (t, 0))).hasFDerivAt.comp (t, (0 : ℝ))
      G.hasFDerivAt
    rw [e, hd.fderiv, ContinuousLinearMap.coe_comp, hG]
    refine (hS.injective_fderiv t ht 0 (by simp)).comp fun v w h => ?_
    simpa [G, Prod.ext_iff, hl.1.ne'] using h

/-! ### The isotopy -/

/-- A family of rings moves beside a family of strips that it misses. -/
theorem stripIsotopic_of_ring {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2)
    (hf : ∀ u t s, 2 ≤ |t| → S u (t, s) = !₂[t, s / 4, 0])
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsStripOn 0 (S u) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3))
    {b ρ θ : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ)
    (hbu : ∀ u ∈ Icc (0 : ℝ) 1, b u ∈ Icc (-2 : ℝ) 0)
    (hρu : ∀ u ∈ Icc (0 : ℝ) 1, ρ u ∈ Icc (1 / 16 : ℝ) (3 / 32))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, ∀ t ∈ Icc (-3 : ℝ) 3,
      ring (b u) (ρ u) (θ u) (τ, 0) ≠ S u (t, 0)) :
    StripIsotopic (S 0) (fun _ : Fin 1 => ring (b 0) (ρ 0) (θ 0)) (S 1)
      fun _ : Fin 1 => ring (b 1) (ρ 1) (θ 1) :=
  ⟨S, fun u _ => ring (b u) (ρ u) (θ u), hS, hf, fun _ => contDiff_ring hb hρ hθ,
    fun u h => isStripOn_ring (hu u h) (hbu u h) (hρu u h) _ (hne u h), rfl, rfl, rfl, rfl⟩

/-- The bump lies above the height `-1/4`. -/
theorem le_bump (t : ℝ) : -(1 / 4) ≤ bump (t, 0) 1 := by
  have h0 : (0 : ℝ) ≤ ((cellZ (round (param 1 t))).gy : ℝ) := by
    have : 0 ≤ (cellZ (round (param 1 t))).gy := by
      unfold cellZ
      split_ifs <;> simp
    exact_mod_cast this
  have h1 := (chain_mem_closedSquare isWalk_cellZ (round (param 1 t)) (s := 0)
    (abs_sub_round (param 1 t)) (by simp)).2
  have h2 := (abs_le.1 h1).1
  rw [bump, strip_core]
  show -(1 / 4) ≤ (chain cellZ (param 1 t, 0)).2 / 2
  linarith

/-- The points of the ring lie below its centre up to the radius. -/
theorem ring_le {b ρ : ℝ} (hρ : 0 ≤ ρ) (θ τ : ℝ) : ring b ρ θ (τ, 0) 1 ≤ b + ρ := by
  have := (abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * τ))).1
  rw [ring_core]
  show b - ρ * Real.sin (2 * Real.pi * τ) ≤ b + ρ
  nlinarith

/-- **The bump pulled straight**: beside a ring the bump is isotopic to the straight strand. -/
theorem stripIsotopic_ring : StripIsotopic bump (fun _ : Fin 1 => squareLoop 0 0 1) flatStrip
    fun _ : Fin 1 => ring (-(1 / 4)) (1 / 16) Real.pi := by
  have hB := (isStripOn_bump Fin.elim0).mono (zero_le_one (α := ℝ))
  have hBs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bump p.2 := hB.contDiff.comp contDiff_snd
  -- the ring moves down
  have ha : StripIsotopic bump (fun _ : Fin 1 => squareLoop 0 0 1) bump
      fun _ : Fin 1 => ring (-2) (3 / 32) 0 := by
    have h := stripIsotopic_of_ring (S := fun _ => bump) hBs (fun _ => hB.flat) (fun _ _ => hB)
      (b := fun u => -(1 / 4) - 7 / 4 * u) (ρ := fun _ => 3 / 32) (θ := fun _ => 0)
      (by fun_prop) contDiff_const contDiff_const
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) (fun u hu => by norm_num)
      fun u hu τ t ht h => ?_
    · convert h using 2
      · rw [squareLoop_eq_ring]; norm_num
      · norm_num
    · have h1 := bump_diamond t (s := 0) (by simp)
      have h2 := le_bump t
      rw [← h] at h1 h2
      have h3 := ring_le (b := -(1 / 4) - 7 / 4 * u) (by norm_num : (0 : ℝ) ≤ 3 / 32) 0 τ
      have h4 : |ring (-(1 / 4) - 7 / 4 * u) (3 / 32) 0 (τ, 0) 0 + 1 / 4| ≤ 3 / 32 := by
        rw [ring_core]
        have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * τ))
        exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      rw [abs_of_nonneg (by linarith : 0 ≤
        ring (-(1 / 4) - 7 / 4 * u) (3 / 32) 0 (τ, 0) 1 + 1 / 4)] at h1
      linarith [hu.1]
  -- the bump is squeezed
  have hexp : ∀ u ∈ Icc (0 : ℝ) 1, Real.exp (-u) ∈ Ioc (0 : ℝ) 1 := fun u hu =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith [hu.1])⟩
  have hlow : ∀ τ, ring (-2) (3 / 32) 0 (τ, 0) 1 ≤ -2 + 3 / 32 := ring_le (by norm_num) 0
  have hb : StripIsotopic bump (fun _ : Fin 1 => ring (-2) (3 / 32) 0)
      (squeeze (Real.exp (-1)) bump) fun _ : Fin 1 => ring (-2) (3 / 32) 0 := by
    have h := stripIsotopic_of_ring (S := fun u => squeeze (Real.exp (-u)) bump)
      (contDiff_squeeze (l := fun u => Real.exp (-u)) (S := fun _ => bump) (by fun_prop)
        (fun u => (Real.exp_pos _).ne') hBs) (fun u t s ht => ?_)
      (fun u hu => isStripOn_squeeze (hexp u hu) hB)
      (b := fun _ => -2) (ρ := fun _ => 3 / 32) (θ := fun _ => 0)
      contDiff_const contDiff_const contDiff_const (fun u hu => by norm_num)
      (fun u hu => by norm_num) fun u hu τ t ht h => ?_
    · convert h using 1
      simp [squeeze_one]
    · exact squeeze_flat (Real.exp_pos _).ne' hB.flat t s ht
    · have h1 : ring (-2) (3 / 32) 0 (τ, 0) 1 = Real.exp (-u) * bump (t, 0) 1 := by
        rw [h]
        simp [squeeze]
      have h2 := hlow τ
      have h3 := le_bump t
      have := hexp u hu
      nlinarith [this.1, this.2]
  -- the squeezed bump is pulled straight
  have hc : StripIsotopic (squeeze (Real.exp (-1)) bump) (fun _ : Fin 1 => ring (-2) (3 / 32) 0)
      flatStrip fun _ : Fin 1 => ring (-2) (3 / 32) 0 := by
    obtain ⟨S, ℓ, hS, hf, -, hu, h0, -, h1, -⟩ := stripIsotopic_bump Fin.elim0
    have hl := hexp 1 (by norm_num)
    have h := stripIsotopic_of_ring (S := fun u => squeeze (Real.exp (-1)) (S u))
      (contDiff_squeeze (l := fun _ => Real.exp (-1)) contDiff_const (fun u => hl.1.ne') hS)
      (fun u t s ht => squeeze_flat hl.1.ne' (hf u) t s ht)
      (fun u hu' => isStripOn_squeeze hl (Subsingleton.elim (ℓ u) Fin.elim0 ▸ hu u hu'))
      (b := fun _ => -2) (ρ := fun _ => 3 / 32) (θ := fun _ => 0)
      contDiff_const contDiff_const contDiff_const (fun u hu => by norm_num)
      (fun u hu => by norm_num) fun u hu' τ t ht h => ?_
    · convert h using 1
      · rw [h0]
      · rw [h1]
        funext q
        have := hl.1.ne'
        ext k
        fin_cases k <;> simp [squeeze, flatStrip]
        field_simp
    · have h2 : ring (-2) (3 / 32) 0 (τ, 0) 1 = Real.exp (-1) * S u (t, 0) 1 := by
        rw [h]
        simp [squeeze]
      have h3 := hlow τ
      have h4 := (abs_le.1 ((hu u hu').mem t ht 0 (by simp) 1)).1
      have h5 := Real.exp_neg_one_lt_d9
      nlinarith [hl.1]
  -- the ring returns, shrinks and turns about its core
  have hF := isStripOn_flatStrip
  have hd : StripIsotopic flatStrip (fun _ : Fin 1 => ring (-2) (3 / 32) 0) flatStrip
      fun _ : Fin 1 => ring (-(1 / 4)) (1 / 16) Real.pi := by
    have h := stripIsotopic_of_ring (S := fun _ => flatStrip)
      (hF.contDiff.comp contDiff_snd) (fun _ => hF.flat) (fun _ _ => hF)
      (b := fun u => -2 + 7 / 4 * u) (ρ := fun u => 3 / 32 - u / 32) (θ := fun u => Real.pi * u)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) fun u hu τ t ht h => ?_
    · convert h using 2 <;> norm_num
    · have h1 := ring_le (b := -2 + 7 / 4 * u) (by linarith [hu.2] : 0 ≤ 3 / 32 - u / 32)
        (Real.pi * u) τ
      rw [h] at h1
      simp [flatStrip] at h1
      linarith [hu.1, hu.2]
  exact ((ha.trans hb).trans hc).trans hd

end Homfly.SmallCircle
