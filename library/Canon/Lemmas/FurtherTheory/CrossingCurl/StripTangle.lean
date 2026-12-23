/-
Strips and loops beside them as framed curves, for the circle beside a strand.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Skein.Curl.OrientedSmoothing

/-!
# Strips and loops as framed curves

A strip of the standard cube with loops beside it gives framed curves: the cores, with the normals
of the strip and of the loops as fields.
-/

noncomputable section

namespace FurtherTheory.CrossingCurl

open Set Homfly Skein.StripSurgery
open scoped ContDiff

/-- Three-space. -/
abbrev E3 : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The framed points over one point `P` of a curve with velocity `V` and field `W`. -/
def fibre (P V W : E3) : Set (E3 × E3 × E3) :=
  {q | ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧ q = (P, a • V, e • W + b • V)}

/-- Framed points along a curve are those of the fibres over its parameters. -/
theorem mem_framedPointsOn {γ f : ℝ → E3} {s : Set ℝ} {q : E3 × E3 × E3} :
    q ∈ framedPointsOn γ f s ↔ ∃ t ∈ s, q ∈ fibre (γ t) (deriv γ t) (f t) :=
  Iff.rfl

/-- The base point of a framed point in a fibre. -/
theorem fst_of_mem_fibre {P V W : E3} {q : E3 × E3 × E3} (h : q ∈ fibre P V W) : q.1 = P := by
  obtain ⟨a, e, b, -, -, rfl⟩ := h
  rfl

/-- A positive multiple of the velocity, or of the field plus a multiple of the velocity, gives
the same framed points. -/
theorem fibre_congr (P V W : E3) {k e : ℝ} (b : ℝ) (hk : 0 < k) (he : 0 < e) :
    fibre P (k • V) (e • W + b • V) = fibre P V W := by
  ext q
  constructor
  · rintro ⟨a, e', b', ha, he', rfl⟩
    refine ⟨a * k, e' * e, e' * b + b' * k, mul_pos ha hk, mul_pos he' he, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul]
    abel_nf
  · rintro ⟨a, e', b', ha, he', rfl⟩
    refine ⟨a / k, e' / e, (b' - e' / e * b) / k, div_pos ha hk, div_pos he' he, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ a hk.ne',
      div_mul_cancel₀ e' he.ne', div_mul_cancel₀ (b' - e' / e * b) hk.ne', sub_smul]
    abel_nf

/-- An affine map carries the framed points over a point to those over its image. -/
theorem image_fibre {φ : E3 → E3} {L : E3 → E3} (hadd : ∀ p q, L (p + q) = L p + L q)
    (hsmul : ∀ (r : ℝ) p, L (r • p) = r • L p) (P V W : E3) :
    (fun q : E3 × E3 × E3 => (φ q.1, L q.2.1, L q.2.2)) '' fibre P V W =
      fibre (φ P) (L V) (L W) := by
  ext q
  constructor
  · rintro ⟨_, ⟨a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨a, e, b, ha, he, by simp [hadd, hsmul]⟩
  · rintro ⟨a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨a, e, b, ha, he, rfl⟩, by simp [hadd, hsmul]⟩

/-- The vector product of two vectors. -/
def normal (a b : E3) : E3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The normal of two independent vectors is no multiple of the first. -/
theorem normal_ne_smul {a b : E3} (h : ∀ τ σ : ℝ, τ • a + σ • b = 0 → τ = 0 ∧ σ = 0) (r : ℝ) :
    normal a b ≠ r • a := fun e => by
  have e0 : a 1 * b 2 - a 2 * b 1 = r * a 0 := by
    simpa [normal] using congrArg (fun p : E3 => p 0) e
  have e1 : a 2 * b 0 - a 0 * b 2 = r * a 1 := by
    simpa [normal] using congrArg (fun p : E3 => p 1) e
  have e2 : a 0 * b 1 - a 1 * b 0 = r * a 2 := by
    simpa [normal] using congrArg (fun p : E3 => p 2) e
  set n := a 0 * a 0 + a 1 * a 1 + a 2 * a 2 with hn
  have hn0 : n ≠ 0 := fun h0 => by
    have ha : a = 0 := by
      ext k
      fin_cases k <;> simp <;>
        nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
    exact one_ne_zero (h 1 0 (by simp [ha])).1
  have hr : r = 0 := by
    have : r * n = 0 := by linear_combination -(a 0) * e0 - a 1 * e1 - a 2 * e2
    exact (mul_eq_zero.1 this).resolve_right hn0
  subst hr
  refine hn0 (h (-(a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) n ?_).2
  ext k
  fin_cases k <;> simp [hn]
  · linear_combination a 2 * e1 - a 1 * e2
  · linear_combination -(a 2) * e0 + a 0 * e2
  · linear_combination a 1 * e0 - a 0 * e1

/-- The velocity of the core of a strip. -/
def coreVel (S : ℝ × ℝ → E3) (t : ℝ) : E3 :=
  fderiv ℝ S (t, 0) (1, 0)

/-- The direction across a strip at its core. -/
def acrossVel (S : ℝ × ℝ → E3) (t : ℝ) : E3 :=
  fderiv ℝ S (t, 0) (0, 1)

/-- The normal of a strip at its core, `vertical` on the flat strip. -/
def coreField (S : ℝ × ℝ → E3) (t : ℝ) : E3 :=
  (4 : ℝ) • normal (coreVel S t) (acrossVel S t)

/-- The framed points over the point of parameter `t` of the core of a strip. -/
def coreFibre (S : ℝ × ℝ → E3) (t : ℝ) : Set (E3 × E3 × E3) :=
  fibre (S (t, 0)) (coreVel S t) (coreField S t)

/-- The core of a smooth strip has the core velocity as derivative. -/
theorem hasDerivAt_core {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (t : ℝ) :
    HasDerivAt (fun x => S (x, 0)) (coreVel S t) t :=
  ((hS.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))

/-- The derivative of the core run over the unit interval. -/
theorem hasDerivAt_scaled {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (τ : ℝ) :
    HasDerivAt (fun x => S (12 * x - 6, 0)) ((12 : ℝ) • coreVel S (12 * τ - 6)) τ :=
  HasDerivAt.scomp (g₁ := fun x => S (x, 0)) (h := fun x : ℝ => 12 * x - 6) τ
    (hasDerivAt_core hS _) (by simpa using ((hasDerivAt_id τ).const_mul (12 : ℝ)).sub_const 6)

/-- At an immersed point of the core the field is nowhere tangent. -/
theorem coreField_ne_smul {S : ℝ × ℝ → E3} {t : ℝ}
    (h : Function.Injective (fderiv ℝ S (t, 0))) (r : ℝ) :
    coreVel S t ≠ 0 ∧ coreField S t ≠ r • coreVel S t := by
  have hind : ∀ τ σ : ℝ, τ • coreVel S t + σ • acrossVel S t = 0 → τ = 0 ∧ σ = 0 := by
    intro τ σ hτ
    have : fderiv ℝ S (t, 0) (τ, σ) = 0 := by
      rw [show ((τ, σ) : ℝ × ℝ) = τ • ((1 : ℝ), (0 : ℝ)) + σ • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, map_smul]
      exact hτ
    simpa using h (this.trans (map_zero _).symm)
  refine ⟨fun h0 => one_ne_zero (hind 1 0 (by simp [h0])).1, fun e => ?_⟩
  exact normal_ne_smul hind (r / 4) (by
    have := congrArg (fun p : E3 => (4 : ℝ)⁻¹ • p) e
    simpa [coreField, smul_smul, div_eq_inv_mul] using this)

/-- The two velocities of a periodic strip are periodic. -/
theorem coreVel_add_one {S : ℝ × ℝ → E3} (h : ∀ τ s, S (τ + 1, s) = S (τ, s)) (t : ℝ) :
    coreVel S (t + 1) = coreVel S t ∧ acrossVel S (t + 1) = acrossVel S t := by
  have e : (fun q : ℝ × ℝ => S (q + (1, 0))) = S := funext fun q => by
    rw [show q + (1, 0) = (q.1 + 1, q.2) by ext <;> simp, h]
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := S) (x := (t, (0 : ℝ))) (1, 0)
  rw [e] at this
  simp only [coreVel, acrossVel, this, show ((t, (0 : ℝ)) + (1, 0) : ℝ × ℝ) = (t + 1, 0) by simp]
  exact ⟨trivial, trivial⟩

/-- The framed points over the core of a periodic strip are periodic. -/
theorem coreFibre_periodic {S : ℝ × ℝ → E3} (h : ∀ τ s, S (τ + 1, s) = S (τ, s)) :
    Function.Periodic (coreFibre S) 1 := fun t => by
  obtain ⟨h₁, h₂⟩ := coreVel_add_one h t
  simp only [coreFibre, coreField, h, h₁, h₂]

/-- The field of a smooth family of strips is smooth. -/
theorem contDiff_coreField_uncurry {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => coreField (S p.1) p.2 := by
  set G := fun p : ℝ × ℝ × ℝ => S p.1 p.2
  have hpart : ∀ u t, fderiv ℝ (S u) (t, 0) =
      (fderiv ℝ G (u, t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := fun u t => by
    have h2 := ((hS.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := (u, t, (0 : ℝ)))).comp (t, (0 : ℝ)) (hasFDerivAt_prodMk_right u (t, (0 : ℝ)))
    exact h2.fderiv
  have hd : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (S p.1) (p.2, 0) v := fun v => by
    simp only [hpart]
    exact ((hS.fderiv_right (m := ∞) le_rfl).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).clm_apply contDiff_const
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => coreVel (S p.1) p.2 := hd _
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => acrossVel (S p.1) p.2 := hd _
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => normal (coreVel (S p.1) p.2) (acrossVel (S p.1) p.2) := by
    refine contDiff_euclidean.2 fun k => ?_
    have a0 := contDiff_euclidean.1 h1
    have b0 := contDiff_euclidean.1 h2
    fin_cases k
    · exact ((a0 1).mul (b0 2)).sub ((a0 2).mul (b0 1))
    · exact ((a0 2).mul (b0 0)).sub ((a0 0).mul (b0 2))
    · exact ((a0 0).mul (b0 1)).sub ((a0 1).mul (b0 0))
  exact hn.const_smul (4 : ℝ)

/-- The parallel of a smooth strip is smooth. -/
theorem contDiff_coreField {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (coreField S) := by
  have hS' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.2 := hS.comp contDiff_snd
  have h := contDiff_coreField_uncurry (S := fun _ => S) hS'
  have hg : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
  have h2 := ContDiff.comp (g := fun p : ℝ × ℝ => coreField S p.2) h hg
  exact h2

/-- The curves of a strip and of loops beside it, the strip run from `-6` to `6`. -/
def ofStrips {m : ℕ} (S : ℝ × ℝ → E3) (ℓ : Fin m → ℝ × ℝ → E3) : FramedCurves :=
  ⟨1, m, fun _ => (fun τ => S (12 * τ - 6, 0), fun τ => coreField S (12 * τ - 6)),
    fun j => (fun τ => ℓ j (τ, 0), fun τ => coreField (ℓ j) τ)⟩

/-- The framed points of a strip with loops. -/
theorem mem_points_ofStrips {m : ℕ} {S : ℝ × ℝ → E3} {ℓ : Fin m → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ S) (hℓ : ∀ j, ContDiff ℝ ∞ (ℓ j)) {q : E3 × E3 × E3} :
    q ∈ (ofStrips S ℓ).points ↔
      (∃ t ∈ Icc (-6 : ℝ) 6, q ∈ coreFibre S t) ∨ ∃ j τ, q ∈ coreFibre (ℓ j) τ := by
  have key : ∀ τ : ℝ, fibre (S (12 * τ - 6, 0)) (deriv (fun x => S (12 * x - 6, 0)) τ)
      (coreField S (12 * τ - 6)) = coreFibre S (12 * τ - 6) := fun τ => by
    rw [(hasDerivAt_scaled hS τ).deriv]
    have := fibre_congr (S (12 * τ - 6, 0)) (coreVel S (12 * τ - 6)) (coreField S (12 * τ - 6)) 0
      (show (0 : ℝ) < 12 by norm_num) one_pos
    simpa [coreFibre] using this
  simp only [FramedCurves.points, ofStrips, mem_union, mem_iUnion, mem_framedPointsOn, mem_univ,
    true_and]
  refine or_congr ⟨?_, ?_⟩ (exists_congr fun j => exists_congr fun τ => ?_)
  · rintro ⟨-, τ, hτ, hq⟩
    exact ⟨12 * τ - 6, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, (key τ).subset hq⟩
  · rintro ⟨t, ht, hq⟩
    refine ⟨0, (t + 6) / 12, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [key, show 12 * ((t + 6) / 12) - 6 = t by ring]
    exact hq
  · rw [(hasDerivAt_core (hℓ j) τ).deriv]
    rfl

/-- Where a strip is flat its field is vertical. -/
theorem core_flat {S : ℝ × ℝ → E3} (h : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t : ℝ}
    (ht : 2 < |t|) : coreVel S t = !₂[1, 0, 0] ∧ coreField S t = vertical := by
  have hev : S =ᶠ[nhds (t, 0)] fun q : ℝ × ℝ => !₂[q.1, q.2 / 4, 0] := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds
      (x := (t, (0 : ℝ))) ht] with q hq using h q.1 q.2 (le_of_lt hq)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : E3)) (t, 0) := by
    rw [differentiableAt_euclidean]
    intro k
    fin_cases k <;> simp
    all_goals fun_prop
  have h1 : coreVel S t = !₂[1, 0, 0] := by
    ext k
    rw [coreVel, hev.fderiv_eq, Skein.Curl.fderiv_apply_coord hd]
    fin_cases k
    · simp [fderiv_fst]
    · simp [div_eq_mul_inv, fderiv_mul_const, fderiv_snd]
    · simp
  have h2 : acrossVel S t = !₂[0, 1 / 4, 0] := by
    ext k
    rw [acrossVel, hev.fderiv_eq, Skein.Curl.fderiv_apply_coord hd]
    fin_cases k
    · simp [fderiv_fst]
    · simp [div_eq_mul_inv, fderiv_mul_const, fderiv_snd]
    · simp
  refine ⟨h1, ?_⟩
  rw [coreField, h1, h2]
  ext k
  fin_cases k <;> simp [normal, vertical]

end FurtherTheory.CrossingCurl
