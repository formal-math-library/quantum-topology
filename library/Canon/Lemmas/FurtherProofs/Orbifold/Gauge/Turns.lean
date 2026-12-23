/-
Points of an orbifold around which the sections of a bundle turn.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift

/-!
# Sections along small circles around a point

Along small circles near a point of an orbifold let the smooth sections of a bundle of quaternion
algebras nearly be conjugated by unit quaternions, which start at `1`.  If their real parts after
one turn are near zero, then the isotropy acts on the fibre over the point.  If they are negative,
then the lift of the bundle to the unit quaternions does not extend over the point.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasTurns F x A l`: the unit quaternions after one turn
  tend to `l`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.HasTurns.isTwistedAt`: twisted fibres.
* `FurtherProofs.Orbifold.QuaternionBundle.HasTurns.isOddAt`: lifts which do not extend.
-/

open scoped Quaternion Real Topology
open Filter Set SingularInstanton

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Turns around the point `x`.**  Along small closed curves `γ` in `A` near `x` smooth sections
are nearly conjugated by unit quaternions `u`, which start at `1` and tend to `l` after one turn. -/
def HasTurns (F : QuaternionBundle T) (x : X) (A : Set X) (l : Filter ℍ[ℝ]) : Prop :=
  ∀ s : Fin 3 → X → ℍ[ℝ], (∀ i, F.IsSmoothAt (s i) x) → ∀ U ∈ 𝓝 x, ∀ K ∈ l, ∀ ε > 0,
    ∃ (γ : ℝ → X) (u : ℝ → ℍ[ℝ]), Continuous γ ∧ Continuous u ∧ u 0 = 1 ∧ γ (2 * π) = γ 0 ∧
      u (2 * π) ∈ K ∧ ∀ τ, γ τ ∈ U ∩ A ∧ ‖u τ‖ = 1 ∧
        (τ ∈ Icc 0 (2 * π) → ∀ i, ‖s i (γ τ) - u τ * s i (γ 0) * star (u τ)‖ < ε)

/-- Nearly half a turn about an axis moves one of the basis vectors by at least one. -/
private theorem exists_one_le_norm {k : ℍ[ℝ]} (hk : ‖k‖ = 1) (h0 : |k.re| ≤ 1 / 2) :
    ∃ a, 1 ≤ ‖k * imUnit a * star k - imUnit a‖ := by
  have h1 (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 (q : ℍ[ℝ]) (hq : ‖q‖ < 1) : -1 < q.imI ∧ -1 < q.imJ ∧ -1 < q.imK := by
    have h3 := h1 q
    have h4 := norm_nonneg q
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  by_contra! h
  have h3 := (h2 _ (h 0)).1
  have h4 := (h2 _ (h 1)).2.1
  have h5 := (h2 _ (h 2)).2.2
  have h6 := h1 k
  rw [hk] at h6
  simp only [Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul] at h3 h4 h5
  simp [imUnit] at h3 h4 h5
  rw [abs_le] at h0
  nlinarith

variable {F : QuaternionBundle T} {x : X} {A : Set X} {l : Filter ℍ[ℝ]}

/-- **Twisted fibres.** -/
theorem HasTurns.isTwistedAt (hF : F.HasTurns x A l) (hl : ∀ᶠ v in l, |v.re| ≤ 1 / 2) :
    F.IsTwistedAt x := by
  by_contra hx
  simp only [MetricBundle.IsTwistedAt, not_exists, not_forall, not_not] at hx
  choose s hs hsx using fun a => hx (imUnit a)
  -- near `x` the sections are nearly orthonormal
  set k := T.cover.index (lift x)
  set L := F.cover.turn k (lift x)
  have h1 : ∀ᶠ z in 𝓝 (lift x : Cover I X), ∀ a,
      ‖F.cover.turn k z (s a (proj z)) - L (imUnit a)‖ < 1 / 4 := by
    refine eventually_all.2 fun a => ?_
    have h2 : ContinuousAt (fun z => F.cover.turn k z (s a (proj z))) (lift x) :=
      ContMDiffAt.continuousAt (hs a)
    refine (h2.sub (continuousAt_const (y := L (imUnit a)))).norm.eventually_lt_const ?_
    show ‖L (s a (proj (lift x : Cover I X))) - L (imUnit a)‖ < 1 / 4
    rw [proj_lift, hsx, sub_self, norm_zero]
    norm_num
  have h2 := isOpenMap_proj.image_mem_nhds h1
  rw [proj_lift] at h2
  obtain ⟨γ, u, -, -, -, h3, h4, h5⟩ := hF s hs _ h2 _ hl (1 / 4) (by norm_num)
  obtain ⟨z, hz, hzγ⟩ := (h5 0).1.1
  have h6 := (h5 (2 * π)).2.2 ⟨by positivity, le_rfl⟩
  -- the unit quaternion in the frame at `x`
  set P := F.cover.turn k z
  set w := P (u (2 * π))
  have hw : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, (h5 _).2.1]
  obtain ⟨v, hv⟩ : ∃ v, L v = w := L.surjective w
  have hv1 : v.re = (u (2 * π)).re := by
    rw [← F.onCover.re_turn k (lift x) v]
    exact (congrArg (·.re) hv).trans (F.onCover.re_turn k z _)
  obtain ⟨a, ha⟩ := exists_one_le_norm (k := v) (by rw [← L.norm_map, hv, hw]) (by rwa [hv1])
  have h7 : L (v * imUnit a * star v - imUnit a) = w * L (imUnit a) * star w - L (imUnit a) := by
    have h8 : L (star v) = star w := (F.onCover.turn_star k (lift x) v).trans (congrArg star hv)
    rw [map_sub, F.turn_mul, F.turn_mul, h8, hv]
  have h8 : ‖P (s a (γ 0)) - w * P (s a (γ 0)) * star w‖ < 1 / 4 := by
    have h9 : P (star (u (2 * π))) = star w := F.onCover.turn_star k z _
    rw [← h9, ← F.turn_mul, ← F.turn_mul, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [h3] using h6 a
  have h9 : ‖P (s a (γ 0)) - L (imUnit a)‖ < 1 / 4 := hzγ ▸ hz a
  have h10 : w * L (imUnit a) * star w - L (imUnit a) =
      P (s a (γ 0)) - L (imUnit a) - w * (P (s a (γ 0)) - L (imUnit a)) * star w -
        (P (s a (γ 0)) - w * P (s a (γ 0)) * star w) := by
    noncomm_ring
  have h11 := norm_sub_le
    (P (s a (γ 0)) - L (imUnit a) - w * (P (s a (γ 0)) - L (imUnit a)) * star w)
    (P (s a (γ 0)) - w * P (s a (γ 0)) * star w)
  have h12 := norm_sub_le (P (s a (γ 0)) - L (imUnit a))
    (w * (P (s a (γ 0)) - L (imUnit a)) * star w)
  rw [norm_mul, norm_mul, norm_star, hw, one_mul, mul_one] at h12
  rw [← L.norm_map, h7, h10] at ha
  linarith

/-- **Lifts which do not extend.** -/
theorem HasTurns.isOddAt (hF : F.HasTurns x A l) (hl : ∀ᶠ v in l, v.re < 0) :
    F.IsOddAt (fun _ : Unit => A) (fun _ _ => 1) x := by
  intro O hO hx g hg
  by_contra! hc
  obtain ⟨γ, u, hγ, hu, hu0, hγ1, hu2, h⟩ := hF (fun a y => g y * imUnit a * (g y)⁻¹)
    (fun a => hg.2 x hx _) O (hO.mem_nhds hx) _ hl 1 one_pos
  let G (τ : ℝ) : ℍ[ℝ] := g (γ τ)
  have hG : Continuous G := by
    simpa [G, Function.comp_def] using (hc ()).comp_continuous hγ fun τ => ⟨(h τ).1.2, (h τ).1.1⟩
  have hG1 (τ) : ‖G τ‖ = 1 := hg.1 _
  have hu1 (τ) : ‖u τ‖ = 1 := (h τ).2.1
  let k (τ : ℝ) : ℍ[ℝ] := star (u τ * G 0) * G τ
  have hk : Continuous k := (hu.mul continuous_const).star.mul hG
  obtain ⟨τ, hτI, hτ⟩ : 0 ∈ (fun τ => (k τ).re) '' Icc 0 (2 * π) := by
    refine intermediate_value_Icc' Real.two_pi_pos.le
      (Quaternion.continuous_re.comp hk).continuousOn ⟨?_, ?_⟩
    · have h3 : (k (2 * π)).re = (u (2 * π)).re := by
        have h4 (v w : ℍ[ℝ]) : (v * w).re = (w * v).re := by
          simp only [Quaternion.re_mul]
          ring
        simp only [k, G, hγ1]
        rw [h4, star_mul, ← mul_assoc, mul_star_of_norm_eq_one (hg.1 _), one_mul,
          Quaternion.re_star]
      exact h3.trans_le (le_of_lt hu2)
    · simp [k, hu0, star_mul_of_norm_eq_one (hG1 0)]
  obtain ⟨a, ha⟩ := exists_one_le_norm (k := k τ) (by simp [k, hG1, hu1])
    (by simp [show (k τ).re = 0 from hτ])
  refine ha.not_gt (lt_of_eq_of_lt ?_ ((h τ).2.2 hτI a))
  have h3 {v : ℍ[ℝ]} (hv : ‖v‖ = 1) : v⁻¹ = star v :=
    (eq_inv_of_mul_eq_one_left (star_mul_of_norm_eq_one hv)).symm
  have hw : ‖u τ * G 0‖ = 1 := by rw [norm_mul, hu1, hG1, one_mul]
  have h4 : k τ * imUnit a * star (k τ) - imUnit a = star (u τ * G 0) *
      (G τ * imUnit a * (G τ)⁻¹ - u τ * (G 0 * imUnit a * (G 0)⁻¹) * star (u τ)) * (u τ * G 0) := by
    have h5 : star (u τ * G 0) * (u τ * (G 0 * imUnit a * star (G 0)) * star (u τ)) * (u τ * G 0) =
        star (u τ * G 0) * (u τ * G 0) * imUnit a * (star (u τ * G 0) * (u τ * G 0)) := by
      rw [star_mul]
      noncomm_ring
    rw [h3 (hG1 τ), h3 (hG1 0), mul_sub, sub_mul, h5, star_mul_of_norm_eq_one hw, one_mul, mul_one]
    simp only [k, star_mul, star_star]
    noncomm_ring
  rw [h4, norm_mul, norm_mul, norm_star, hw, one_mul, mul_one]

end FurtherProofs.Orbifold.QuaternionBundle
