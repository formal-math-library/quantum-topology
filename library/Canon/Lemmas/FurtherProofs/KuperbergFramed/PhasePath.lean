/-
Quaternion maps led to the constant one by letting the angles of their phases shrink.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Rotor
import Mathlib.Analysis.Complex.Tietze

/-!
# Paths of quaternions with given phases

A quaternion `q` is the sum of two parts `seen q m` and `seen q (-m)`; the phase at the unit vector
`m` sees the first of them alone, the phase at `-m` the second one. So the two phases can be turned
by themselves. If both have angles that are continuous along a closed set `S`, the quaternion map is
joined to the constant one by letting the angles go to zero. The path is extended from `S` to the
whole space by the theorem of Tietze.

## Main definitions

* `FurtherProofs.KuperbergFramed.seen`: the part of a quaternion seen by the phase.
* `FurtherProofs.KuperbergFramed.turnSeen`: the path of one part.

## Main results

* `FurtherProofs.KuperbergFramed.exists_phase_path`: a map from a closed set to the unit
  quaternions whose phases have angles is joined to the constant one.
-/

open Set Manifold3.KKT
open scoped Quaternion Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The part of a quaternion that is seen by the phase at the direction `m`. -/
def seen (q : ℍ[ℝ]) (m : VecThree) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (q - imag m * q * (Complex.I : ℂ))

variable {q : ℍ[ℝ]} {m : VecThree}

theorem seen_add_seen_neg (q : ℍ[ℝ]) (m : VecThree) : seen q m + seen q (-m) = q := by
  ext <;> simp [seen] <;> ring

theorem phase_seen (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (q : ℍ[ℝ]) :
    phase (seen q m) m = phase q m := by
  apply Complex.ext
  · simp [seen, phase]
    linear_combination (q.re / 2) * hm
  · simp [seen, phase]
    linear_combination (q.imI / 2) * hm

theorem phase_seen_neg (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (q : ℍ[ℝ]) :
    phase (seen q m) (-m) = 0 := by
  apply Complex.ext
  · simp [seen, phase]
    linear_combination (-q.re / 2) * hm
  · simp [seen, phase]
    linear_combination (-q.imI / 2) * hm

theorem phase_mul_coe (q : ℍ[ℝ]) (z : ℂ) (m : VecThree) :
    phase (q * z) m = phase q m * z := by
  apply Complex.ext <;> simp [phase] <;> ring

theorem phase_add (p q : ℍ[ℝ]) (m : VecThree) : phase (p + q) m = phase p m + phase q m := by
  apply Complex.ext <;> simp [phase] <;> ring

theorem phase_smul (c : ℝ) (q : ℍ[ℝ]) (m : VecThree) : phase (c • q) m = c * phase q m := by
  apply Complex.ext <;> simp [phase] <;> ring

theorem phase_one (m : VecThree) : phase 1 m = (1 + m 0 : ℝ) := by
  apply Complex.ext <;> simp [phase]

/-- A path of quaternions whose phase at `m` turns from `0` to `θ`. -/
def turnSeen (q : ℍ[ℝ]) (m : VecThree) (θ t : ℝ) : ℍ[ℝ] :=
  (1 - t) • (seen 1 m * (Complex.exp (t * θ * Complex.I) : ℂ)) +
    t • (seen q m * (Complex.exp ((t - 1) * θ * Complex.I) : ℂ))

theorem turnSeen_zero (q : ℍ[ℝ]) (m : VecThree) (θ : ℝ) : turnSeen q m θ 0 = seen 1 m := by
  simp [turnSeen]

theorem turnSeen_one (q : ℍ[ℝ]) (m : VecThree) (θ : ℝ) : turnSeen q m θ 1 = seen q m := by
  simp [turnSeen]

theorem phase_turnSeen (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) {θ : ℝ}
    (h : phase q m = ‖phase q m‖ * Complex.exp (θ * Complex.I)) (t : ℝ) :
    phase (turnSeen q m θ t) m =
      ((1 - t) * (1 + m 0) + t * ‖phase q m‖ : ℝ) * Complex.exp (t * θ * Complex.I) := by
  have e : Complex.exp (t * θ * Complex.I) =
      Complex.exp (θ * Complex.I) * Complex.exp ((t - 1) * θ * Complex.I) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [turnSeen, phase_add, phase_smul, phase_smul, phase_mul_coe, phase_mul_coe, phase_seen hm,
    phase_seen hm, phase_one]
  nth_rw 1 [h]
  push_cast
  rw [e]
  ring

theorem phase_turnSeen_neg (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (q : ℍ[ℝ]) (θ t : ℝ) :
    phase (turnSeen q m θ t) (-m) = 0 := by
  simp [turnSeen, phase_add, phase_smul, phase_mul_coe, phase_seen_neg hm]

theorem norm_coe_exp (x : ℝ) : ‖((Complex.exp (x * Complex.I) : ℂ) : ℍ[ℝ])‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self ((Complex.exp (x * Complex.I) : ℂ) : ℍ[ℝ])
  rw [Quaternion.normSq_def'] at h
  have e := Complex.normSq_apply (Complex.exp (x * Complex.I))
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I] at e
  simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
    Quaternion.imK_coeComplex] at h
  nlinarith [norm_nonneg ((Complex.exp (x * Complex.I) : ℂ) : ℍ[ℝ])]

theorem norm_turnSeen_le (q : ℍ[ℝ]) (m : VecThree) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖turnSeen q m θ t‖ ≤ ‖seen 1 m‖ + ‖seen q m‖ := by
  have h₁ := norm_coe_exp (t * θ)
  have h₂ := norm_coe_exp ((t - 1) * θ)
  push_cast at h₁ h₂
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul, h₁, mul_one, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  · rw [norm_smul, norm_mul, h₂, mul_one, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem continuous_coeComplex : Continuous ((↑) : ℂ → ℍ[ℝ]) :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

theorem continuous_imag : Continuous imag :=
  Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    (g := fun v : EuclideanSpace ℝ (Fin 4) => Quaternion.linearIsometryEquivTuple.symm v)
    (f := fun v : VecThree => !₂[0, v 0, v 1, v 2]) <|
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)

theorem continuous_seen : Continuous fun z : ℍ[ℝ] × VecThree => seen z.1 z.2 := by
  have h := continuous_imag
  unfold seen
  fun_prop

theorem continuous_turnSeen :
    Continuous fun z : (ℍ[ℝ] × VecThree) × ℝ × ℝ => turnSeen z.1.1 z.1.2 z.2.1 z.2.2 := by
  have h₁ : Continuous fun z : (ℍ[ℝ] × VecThree) × ℝ × ℝ => seen z.1.1 z.1.2 :=
    continuous_seen.comp continuous_fst
  have h₂ : Continuous fun z : (ℍ[ℝ] × VecThree) × ℝ × ℝ => seen 1 z.1.2 :=
    continuous_seen.comp (continuous_const.prodMk (by fun_prop))
  have h₃ : Continuous fun z : (ℍ[ℝ] × VecThree) × ℝ × ℝ =>
      ((Complex.exp (z.2.2 * z.2.1 * Complex.I) : ℂ) : ℍ[ℝ]) :=
    continuous_coeComplex.comp (by fun_prop)
  have h₄ : Continuous fun z : (ℍ[ℝ] × VecThree) × ℝ × ℝ =>
      ((Complex.exp ((z.2.2 - 1) * z.2.1 * Complex.I) : ℂ) : ℍ[ℝ]) :=
    continuous_coeComplex.comp (by fun_prop)
  unfold turnSeen
  fun_prop

/-- The paths are continuous, also where the angle is not. -/
theorem continuousOn_turnSeen {M : Type*} [TopologicalSpace M] {S : Set M} {N : M → VecThree}
    (hN : ContinuousOn N S) {f : M → ℍ[ℝ]} (hf : ContinuousOn f S) {θ : M → ℝ}
    (hz : ∀ p ∈ S, N p 0 = -1 → seen 1 (N p) = 0 ∧ seen (f p) (N p) = 0)
    (hθ : ContinuousOn θ {p ∈ S | N p 0 ≠ -1}) :
    ContinuousOn (fun z : unitInterval × M => turnSeen (f z.2) (N z.2) (θ z.2) z.1)
      (univ ×ˢ S) := by
  rintro ⟨t, p⟩ ⟨-, hp⟩
  have hs : Filter.Tendsto (Prod.snd : unitInterval × M → M) (𝓝[univ ×ˢ S] (t, p)) (𝓝[S] p) :=
    (continuous_snd.tendsto' (t, p) p rfl).inf
      (Filter.tendsto_principal_principal.2 fun z hz => hz.2)
  have hN' := (hN p hp).tendsto.comp hs
  have hf' := (hf p hp).tendsto.comp hs
  by_cases h : N p 0 = -1
  · obtain ⟨h₁, h₂⟩ := hz p hp h
    have h₀ : turnSeen (f p) (N p) (θ p) t = 0 := by simp [turnSeen, h₁, h₂]
    rw [ContinuousWithinAt, h₀]
    refine squeeze_zero_norm (fun z => norm_turnSeen_le _ _ _ z.1.2) ?_
    have e₁ := (continuous_seen.tendsto (1, N p)).comp (tendsto_const_nhds.prodMk_nhds hN')
    have e₂ := (continuous_seen.tendsto (f p, N p)).comp (hf'.prodMk_nhds hN')
    have := e₁.norm.add e₂.norm
    rw [h₁, h₂, norm_zero, add_zero] at this
    exact this
  · have hU : {x ∈ S | N x 0 ≠ -1} ∈ 𝓝[S] p := by
      have h₀ : ContinuousWithinAt (fun x => N x 0) S p := by
        have := hN p hp
        fun_prop
      filter_upwards [self_mem_nhdsWithin, h₀.eventually_ne h] with x hx h' using ⟨hx, h'⟩
    have hθ' := ((hθ p ⟨hp, h⟩).tendsto.mono_left (nhdsWithin_le_iff.2 hU)).comp hs
    have ht : Filter.Tendsto (fun z : unitInterval × M => (z.1 : ℝ)) (𝓝[univ ×ˢ S] (t, p))
        (𝓝 t) :=
      ((by fun_prop : Continuous fun z : unitInterval × M => (z.1 : ℝ)).tendsto _).mono_left
        nhdsWithin_le_nhds
    have := (hf'.prodMk_nhds hN').prodMk_nhds (hθ'.prodMk_nhds ht)
    have h5 := (continuous_turnSeen.tendsto ((f p, N p), θ p, (t : ℝ))).comp this
    simp only [Function.comp_def] at h5
    exact h5

/-- A quaternion with the last two coordinates zero is not seen at the opposite of the first
coordinate vector. -/
theorem seen_eq_zero (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (h : m 0 = -1) (hJ : q.imJ = 0)
    (hK : q.imK = 0) : seen q m = 0 := by
  have h₁ : m 1 = 0 := by nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
  have h₂ : m 2 = 0 := by nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
  ext <;> simp [seen, h, h₁, h₂, hJ, hK]

/-- A path without zeros over a closed set, constant over a second one, is extended to the whole
space. -/
theorem exists_extension {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {S K : Set M} (hS : IsClosed S) (hK : IsClosed K) {q : unitInterval × M → ℍ[ℝ]}
    (hq : ContinuousOn q (univ ×ˢ S)) (hq0 : ∀ p ∈ S, q (0, p) = 1)
    (hq' : ∀ t, ∀ p ∈ S, q (t, p) ≠ 0) (hqK : ∀ t, ∀ p ∈ S ∩ K, q (t, p) = 1) :
    ∃ Q : unitInterval × M → ℍ[ℝ], Continuous Q ∧ (∀ z, Q z ≠ 0) ∧ (∀ p, Q (0, p) = 1) ∧
      (∀ t, ∀ p ∈ S, Q (t, p) = q (t, p)) ∧ ∀ t, ∀ p ∈ K, Q (t, p) = 1 := by
  classical
  have hS' : IsClosed ((univ : Set unitInterval) ×ˢ S) := isClosed_univ.prod hS
  have hK' : IsClosed ((univ : Set unitInterval) ×ˢ K ∪ {0} ×ˢ univ) :=
    (isClosed_univ.prod hK).union (isClosed_singleton.prod isClosed_univ)
  let g : unitInterval × M → ℍ[ℝ] := fun z => if z.2 ∈ S then q z else 1
  have hg : ContinuousOn g (univ ×ˢ S ∪ (univ ×ˢ K ∪ {0} ×ˢ univ)) := by
    refine .union_of_isClosed (hq.congr fun z hz => if_pos hz.2)
      (continuousOn_const (c := 1).congr ?_) hS' hK'
    rintro ⟨t, p⟩ hz
    by_cases hp : p ∈ S
    · rcases hz with hz | hz
      · exact (if_pos hp).trans (hqK t p ⟨hp, hz.2⟩)
      · obtain rfl : t = 0 := hz.1
        exact (if_pos hp).trans (hq0 p hp)
    · exact if_neg hp
  obtain ⟨Q, hQ⟩ := ContinuousMap.exists_restrict_eq (hS'.union hK') ⟨_, hg.domRestrict⟩
  replace hQ (z) (hz : z ∈ univ ×ˢ S ∪ (univ ×ˢ K ∪ {0} ×ˢ univ)) : Q z = g z :=
    congrArg (fun φ => φ ⟨z, hz⟩) hQ
  have hQS (t) (p) (hp : p ∈ S) : Q (t, p) = q (t, p) :=
    (hQ _ (.inl ⟨mem_univ _, hp⟩)).trans (if_pos hp)
  have hQK (t) (p) (hp : p ∈ K) : Q (t, p) = 1 := by
    by_cases h : p ∈ S
    · exact (hQS t p h).trans (hqK t p ⟨h, hp⟩)
    · exact (hQ _ (.inr (.inl ⟨mem_univ _, hp⟩))).trans (if_neg h)
  have hQ0 (p) : Q (0, p) = 1 := by
    by_cases h : p ∈ S
    · exact (hQS 0 p h).trans (hq0 p h)
    · exact (hQ _ (.inr (.inr ⟨mem_singleton _, mem_univ _⟩))).trans (if_neg h)
  have hU : IsClosed (Prod.snd '' (Q ⁻¹' {0})) :=
    isClosedMap_snd_of_compactSpace _ (isClosed_singleton.preimage Q.continuous)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_continuous_zero_one_of_isClosed hU (hS.union hK) <| by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨t, p⟩, h, rfl⟩ (hp | hp)
    · exact hq' t p hp ((hQS t p hp).symm.trans h)
    · exact one_ne_zero ((hQK t p hp).symm.trans h)
  let r : M → unitInterval := fun p => ⟨ρ p, hρ p⟩
  have hr : Continuous r := ρ.continuous.subtype_mk _
  have hr1 (p) (hp : p ∈ S ∪ K) : r p = 1 := Subtype.ext (hρ1 hp)
  refine ⟨fun z => Q (z.1 * r z.2, z.2), by fun_prop, fun ⟨t, p⟩ h => ?_, fun p => ?_,
    fun t p hp => ?_, fun t p hp => ?_⟩
  · have h0 : r p = 0 := Subtype.ext (hρ0 ⟨_, h, rfl⟩)
    simp only [h0, mul_zero, hQ0, one_ne_zero] at h
  · simp only [zero_mul, hQ0]
  · simp only [hr1 p (.inl hp), mul_one, hQS t p hp]
  · exact hQK _ p hp

theorem turnSeen_pos (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (h : m 0 ≠ -1)
    (hq : phase q m ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < (1 - t) * (1 + m 0) + t * ‖phase q m‖ := by
  have h₁ : 0 < 1 + m 0 :=
    (by nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)] : 0 ≤ 1 + m 0).lt_of_ne'
      fun h' => h (by linarith)
  rcases ht.1.eq_or_lt with rfl | h₀
  · simpa using h₁
  · have := mul_pos h₀ (norm_pos_iff.2 hq)
    have := mul_nonneg (sub_nonneg.2 ht.2) h₁.le
    positivity

/-- Where the direction is the first coordinate vector or its opposite, the last two coordinates
stay zero. -/
theorem turnSeen_im (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (h : m 0 = 1 ∨ m 0 = -1)
    (hJ : q.imJ = 0) (hK : q.imK = 0) (θ t : ℝ) :
    (turnSeen q m θ t).imJ = 0 ∧ (turnSeen q m θ t).imK = 0 := by
  have h₀ : m 0 ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
  have h₁ : m 1 = 0 := by nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
  have h₂ : m 2 = 0 := by nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
  constructor <;> simp [turnSeen, seen, h₁, h₂, hJ, hK]

theorem turnSeen_one_left {θ : ℝ} (h : θ = 0 ∨ seen 1 m = 0) (t : ℝ) :
    turnSeen 1 m θ t = seen 1 m := by
  rcases h with rfl | h
  · simp [turnSeen, ← add_smul]
  · simp [turnSeen, h]

/-- The two phases of a quaternion at opposite directions, along a closed set, are led to zero. -/
theorem exists_phase_path {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {S K : Set M} (hS : IsClosed S) (hK : IsClosed K) {N : M → VecThree} (hN : ContinuousOn N S)
    (hN1 : ∀ p ∈ S, N p 0 ^ 2 + N p 1 ^ 2 + N p 2 ^ 2 = 1) {f : M → ℍ[ℝ]} (hf : ContinuousOn f S)
    (hf1 : ∀ p ∈ S, Quaternion.normSq (f p) = 1)
    (hz : ∀ p ∈ S, N p 0 = 1 ∨ N p 0 = -1 → (f p).imJ = 0 ∧ (f p).imK = 0)
    (h₁ : ∀ p ∈ S, N p 0 ≠ -1 → phase (f p) (N p) ≠ 0)
    (h₂ : ∀ p ∈ S, N p 0 ≠ 1 → phase (f p) (-N p) ≠ 0) {θ₁ θ₂ : M → ℝ}
    (hθ₁ : ContinuousOn θ₁ {p ∈ S | N p 0 ≠ -1}) (hθ₂ : ContinuousOn θ₂ {p ∈ S | N p 0 ≠ 1})
    (e₁ : ∀ p ∈ S, N p 0 ≠ -1 →
      phase (f p) (N p) = ‖phase (f p) (N p)‖ * Complex.exp (θ₁ p * Complex.I))
    (e₂ : ∀ p ∈ S, N p 0 ≠ 1 →
      phase (f p) (-N p) = ‖phase (f p) (-N p)‖ * Complex.exp (θ₂ p * Complex.I))
    (hfK : ∀ p ∈ S ∩ K, f p = 1 ∧ (N p 0 ≠ -1 → θ₁ p = 0) ∧ (N p 0 ≠ 1 → θ₂ p = 0)) :
    ∃ H : unitInterval × M → ℍ[ℝ], Continuous H ∧ (∀ z, Quaternion.normSq (H z) = 1) ∧
      (∀ p, H (0, p) = 1) ∧ (∀ p ∈ S, H (1, p) = f p) ∧ (∀ t, ∀ p ∈ K, H (t, p) = 1) ∧
      (∀ t, ∀ p ∈ S, N p 0 = 1 ∨ N p 0 = -1 → (H (t, p)).imJ = 0 ∧ (H (t, p)).imK = 0) ∧
      ∀ t, ∀ p ∈ S,
        (N p 0 ≠ -1 → ∃ c : ℝ, 0 < c ∧
          phase (H (t, p)) (N p) = c * Complex.exp (t * θ₁ p * Complex.I)) ∧
        (N p 0 ≠ 1 → ∃ c : ℝ, 0 < c ∧
          phase (H (t, p)) (-N p) = c * Complex.exp (t * θ₂ p * Complex.I)) := by
  have hN2 (p) (hp : p ∈ S) : (-N p) 0 ^ 2 + (-N p) 1 ^ 2 + (-N p) 2 ^ 2 = 1 := by
    simpa using hN1 p hp
  have hn' {p} (h : N p 0 ≠ 1) : (-N p) 0 ≠ -1 := fun h' => h (neg_injective h')
  let q : unitInterval × M → ℍ[ℝ] := fun z =>
    turnSeen (f z.2) (N z.2) (θ₁ z.2) z.1 + turnSeen (f z.2) (-N z.2) (θ₂ z.2) z.1
  have hq : ContinuousOn q (univ ×ˢ S) := by
    refine (continuousOn_turnSeen hN hf (fun p hp h => ?_) hθ₁).add
      (continuousOn_turnSeen (N := fun p => -N p) hN.neg hf (fun p hp h => ?_) ?_)
    · obtain ⟨hJ, hK⟩ := hz p hp (.inr h)
      exact ⟨seen_eq_zero (hN1 p hp) h rfl rfl, seen_eq_zero (hN1 p hp) h hJ hK⟩
    · obtain ⟨hJ, hK⟩ := hz p hp (.inl (neg_injective h))
      exact ⟨seen_eq_zero (hN2 p hp) h rfl rfl, seen_eq_zero (hN2 p hp) h hJ hK⟩
    · exact hθ₂.mono fun p hp => ⟨hp.1, fun h => hp.2 (congrArg (-·) h)⟩
  have p₁ (t : unitInterval) (p) (hp : p ∈ S) (h : N p 0 ≠ -1) : phase (q (t, p)) (N p) =
      ((1 - t) * (1 + N p 0) + t * ‖phase (f p) (N p)‖ : ℝ) *
        Complex.exp (t * θ₁ p * Complex.I) := by
    have := phase_turnSeen_neg (hN2 p hp) (f p) (θ₂ p) t
    rw [neg_neg] at this
    rw [phase_add, phase_turnSeen (hN1 p hp) (e₁ p hp h), this, add_zero]
  have p₂ (t : unitInterval) (p) (hp : p ∈ S) (h : N p 0 ≠ 1) : phase (q (t, p)) (-N p) =
      ((1 - t) * (1 + (-N p) 0) + t * ‖phase (f p) (-N p)‖ : ℝ) *
        Complex.exp (t * θ₂ p * Complex.I) := by
    rw [phase_add, phase_turnSeen (hN2 p hp) (e₂ p hp h),
      phase_turnSeen_neg (hN1 p hp) (f p) (θ₁ p) t, zero_add]
  have hc₁ (t : unitInterval) (p) (hp : p ∈ S) (h : N p 0 ≠ -1) :=
    turnSeen_pos (hN1 p hp) h (h₁ p hp h) t.2
  have hc₂ (t : unitInterval) (p) (hp : p ∈ S) (h : N p 0 ≠ 1) :=
    turnSeen_pos (hN2 p hp) (hn' h) (h₂ p hp h) t.2
  have hq0 (p) : q (0, p) = 1 := by
    simp [q, turnSeen_zero, seen_add_seen_neg]
  have hq1 (p) : q (1, p) = f p := by
    simp [q, turnSeen_one, seen_add_seen_neg]
  have hq' (t) (p) (hp : p ∈ S) (h : q (t, p) = 0) : False := by
    have h₀ (m) : phase 0 m = 0 := by simpa using phase_smul 0 0 m
    by_cases h' : N p 0 = -1
    · have h'' : N p 0 ≠ 1 := by rw [h']; norm_num
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 (hc₂ t p hp h'').ne') (Complex.exp_ne_zero _)
        ((p₂ t p hp h'').symm.trans ?_)
      rw [h, h₀]
    · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (hc₁ t p hp h').ne') (Complex.exp_ne_zero _)
        ((p₁ t p hp h').symm.trans ?_)
      rw [h, h₀]
  have hqK (t) (p) (hp : p ∈ S ∩ K) : q (t, p) = 1 := by
    obtain ⟨h, h₁, h₂⟩ := hfK p hp
    simp only [q, h]
    rw [turnSeen_one_left, turnSeen_one_left, seen_add_seen_neg]
    · exact or_iff_not_imp_right.2 fun h' => h₂ fun h => h' <|
        seen_eq_zero (hN2 p hp.1) (congrArg (-·) h) rfl rfl
    · exact or_iff_not_imp_right.2 fun h' => h₁ fun h => h' <|
        seen_eq_zero (hN1 p hp.1) h rfl rfl
  obtain ⟨Q, hQ, hQ', hQ0, hQS, hQK⟩ := exists_extension hS hK hq (fun p _ => hq0 p) hq' hqK
  refine ⟨fun z => ‖Q z‖⁻¹ • Q z, by fun_prop (disch := simp [hQ']), fun z => ?_, fun p => ?_,
    fun p hp => ?_, fun t p hp => ?_, fun t p hp h => ?_,
    fun t p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := norm_ne_zero_iff.2 (hQ' z)
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
    field_simp
  · simp [hQ0]
  · have h := hf1 p hp
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    have : ‖f p‖ = 1 := by nlinarith [norm_nonneg (f p)]
    simp only [hQS 1 p hp, hq1, this, inv_one, one_smul]
  · simp [hQK t p hp]
  · obtain ⟨hJ, hK⟩ := hz p hp h
    obtain ⟨hJ₁, hK₁⟩ := turnSeen_im (hN1 p hp) h hJ hK (θ₁ p) t
    obtain ⟨hJ₂, hK₂⟩ := turnSeen_im (hN2 p hp)
      (h.symm.imp (fun h => by simp [h]) fun h => by simp [h]) hJ hK (θ₂ p) t
    simp [hQS t p hp, q, hJ₁, hK₁, hJ₂, hK₂]
  · refine ⟨_, mul_pos (inv_pos.2 (norm_pos_iff.2 (hQ' (t, p)))) (hc₁ t p hp h), ?_⟩
    rw [phase_smul, hQS t p hp, p₁ t p hp h]
    push_cast
    ring
  · refine ⟨_, mul_pos (inv_pos.2 (norm_pos_iff.2 (hQ' (t, p)))) (hc₂ t p hp h), ?_⟩
    rw [phase_smul, hQS t p hp, p₂ t p hp h]
    push_cast
    ring

end FurtherProofs.KuperbergFramed

end
