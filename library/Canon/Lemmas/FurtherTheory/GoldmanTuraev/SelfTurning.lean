/-
The crossings within the gaps of a closed curve, counted from the turning of its velocity.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.SelfCrossings
import Canon.Lemmas.GoldmanTuraev.RotationNumber

/-!
# Self-crossings and turning

The number of crossings within the gaps of a closed curve is read from the ends of the gaps, the
exponent sum and the number of turns of the velocity over a period, whatever this number is.

## Main results

* `FurtherTheory.GoldmanTuraev.exists_global_angle`: an angle on the whole line.
* `FurtherTheory.GoldmanTuraev.sum_self_crossings_turning`: the self-crossings by gaps.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev
open _root_.GoldmanTuraev.Gap

/-- A periodic plane field without zeros has an angle on the line, which grows by a whole number
of turns over each period. -/
theorem exists_global_angle {v : ℝ → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v)
    (h0 : ∀ t, v t ≠ 0) (hper : Function.Periodic v (2 * π)) :
    ∃ (φ : ℝ → ℝ) (r : ℤ), IsAngleOn φ v univ ∧ (∀ t, φ (t + 2 * π) = φ t + r * (2 * π)) ∧
      rotationNumber v 0 (2 * π) = r := by
  let d : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨planeComplex (v t),
    (LinearIsometryEquiv.map_eq_zero_iff _).not.2 (h0 t)⟩,
    (planeComplex.continuous.comp hv).subtype_mk _⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, Complex.exp e₀ = d 0 := ⟨Complex.log (d 0), Complex.exp_log (d 0).2⟩
  obtain ⟨W, ⟨-, hW⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts d 0 e₀
    (Subtype.ext he₀)
  set φ : ℝ → ℝ := fun t => (W t).im
  have hφ : IsAngleOn φ v univ := isAngleOn_im_of_exp_eq W.continuous.continuousOn fun t _ => by
    have := congrArg Subtype.val (congrFun hW t)
    simpa [d] using this.symm
  have h1 : (Circle.exp (φ (2 * π)) : ℂ) = Circle.exp (φ 0) := by
    have e := (eq_norm_smul_iff _ _).1 (hφ.2 (2 * π) (mem_univ _))
    have e' := (eq_norm_smul_iff _ _).1 (hφ.2 0 (mem_univ _))
    rw [show v (2 * π) = v 0 by simpa using hper 0] at e
    refine mul_left_cancel₀ ?_ (e.symm.trans e')
    simpa [-Complex.orthonormalBasisOneI_repr_symm_apply] using h0 0
  obtain ⟨r, hr⟩ := Circle.exp_eq_exp.1 (Subtype.ext h1)
  refine ⟨φ, r, hφ, fun t => ?_, ?_⟩
  · have hshift : IsAngleOn (fun u => φ (u + 2 * π)) v univ := by
      have h := hφ.comp (g := fun u => u + 2 * π) (s' := univ)
        (continuous_id.add continuous_const).continuousOn (mapsTo_univ _ _)
      simpa only [hper _] using h
    rcases le_total 0 t with ht | ht
    · have e := IsAngleOn.sub_eq_sub ht (fun u _ => h0 u)
        ⟨hshift.1.mono (subset_univ _), fun u _ => hshift.2 u (mem_univ u)⟩
        ⟨hφ.1.mono (subset_univ _), fun u _ => hφ.2 u (mem_univ u)⟩
      simp only [zero_add] at e
      linarith
    · have e := IsAngleOn.sub_eq_sub ht (fun u _ => h0 u)
        ⟨hshift.1.mono (subset_univ _), fun u _ => hshift.2 u (mem_univ u)⟩
        ⟨hφ.1.mono (subset_univ _), fun u _ => hφ.2 u (mem_univ u)⟩
      simp only [zero_add] at e
      linarith
  · rw [rotationNumber_eq Real.two_pi_pos.le (fun u _ => h0 u)
      ⟨hφ.1.mono (subset_univ _), fun u _ => hφ.2 u (mem_univ u)⟩, hr]
    field_simp
    ring

variable {n : ℕ} {R : Rays n} {X : RayCurve R} {k : ℕ}
variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- **Self-crossings by gaps, for every number of turns.** -/
theorem sum_self_crossings_turning (c : X.Crossings k)
    (hsep : ∀ s t, X.pos s = X.pos t → X.pos s ∉ R.slit → Circle.exp s = Circle.exp t)
    (hdet : ∀ s t, X.pos s = X.pos t → Circle.exp s ≠ Circle.exp t →
      planeDet (X.vel s) (X.vel t) ≠ 0)
    (S : Finset (Circle × Circle))
    (hS : ∀ s t, (Circle.exp s, Circle.exp t) ∈ S ↔
      X.pos s = X.pos t ∧ Circle.exp s ≠ Circle.exp t)
    (f : Circle × Circle → M) (Ψ : Fin k → Fin k → M) (A B : M)
    (hf : ∀ (P Q : Fin k) (s t : ℝ),
      s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)) →
      t ∈ Ioo (c.time ((Q : ℕ) - 1)) (c.time (Q : ℕ)) → X.pos s = X.pos t → s ≠ t →
      f (Circle.exp s, Circle.exp t) =
        ((SignType.sign (planeDet (X.vel s) (X.vel t)) : ℤ) : K) •
          if P = Q then (if s < t then A else B) else Ψ P Q)
    {φ : ℝ → ℝ} {r : ℤ} (hφ : IsAngleOn φ X.vel univ)
    (hturn : ∀ t, φ (t + 2 * π) = φ t + r * (2 * π)) :
    ∃ N : ℤ, ∑ z ∈ S, f z = (∑ P : Fin k, ∑ Q : Fin k, if P = Q then 0 else
        ((endLinking (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)) (c.startEnd (Q : ℕ))
          (c.lastEnd (Q : ℕ)) : K) / 2) • Ψ P Q) + (N : K) • (A - B) ∧
      2 * N = (∑ P : Fin k, endSign (c.lastEnd (P : ℕ)) (c.startEnd (P : ℕ))) -
          (∑ P : Fin k, if (c.letter (P : ℕ)).2 then 1 else -1) - 2 * r := by
  classical
  let L : Circle × Circle → ℝ × ℝ := fun z =>
    (RayCurve.param (c.time (-1)) z.1, RayCurve.param (c.time (-1)) z.2)
  let σ : Circle × Circle → ℤ := fun z =>
    (SignType.sign (planeDet (X.vel (L z).1) (X.vel (L z).2)) : ℤ)
  let early : Circle × Circle → Prop := fun z =>
    c.gapOf z.1 = c.gapOf z.2 ∧ (L z).1 < (L z).2
  have hL : ∀ z ∈ S, X.pos (L z).1 = X.pos (L z).2 ∧ Circle.exp (L z).1 ≠ Circle.exp (L z).2 :=
    fun z hz => (hS _ _).1 (by simpa [L, RayCurve.exp_param] using hz)
  have hin : ∀ z ∈ S, X.pos (L z).1 ∈ R.slit := fun z hz => by
    by_contra h
    exact (hL z hz).2 (hsep _ _ (hL z hz).1 h)
  have hL₁ : ∀ z ∈ S,
      (L z).1 ∈ Ioo (c.time ((c.gapOf z.1 : ℕ) - 1)) (c.time (c.gapOf z.1 : ℕ)) :=
    fun z hz => c.param_mem_gapOf (hin z hz)
  have hL₂ : ∀ z ∈ S,
      (L z).2 ∈ Ioo (c.time ((c.gapOf z.2 : ℕ) - 1)) (c.time (c.gapOf z.2 : ℕ)) :=
    fun z hz => c.param_mem_gapOf ((hL z hz).1 ▸ hin z hz)
  have hback : ∀ (P Q : Fin k) (s t : ℝ), s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)) →
      t ∈ Ioo (c.time ((Q : ℕ) - 1)) (c.time (Q : ℕ)) → X.pos s = X.pos t → s ≠ t →
      (Circle.exp s, Circle.exp t) ∈ S ∧ c.gapOf (Circle.exp s) = P ∧
        c.gapOf (Circle.exp t) = Q ∧ L (Circle.exp s, Circle.exp t) = (s, t) := by
    intro P Q s t hs ht he hne
    have e1 := RayCurve.param_exp (c.gap_subset_period hs)
    have e2 := RayCurve.param_exp (c.gap_subset_period ht)
    have hmem := (hS s t).2 ⟨he, fun h => hne (by rw [← e1, h, e2])⟩
    have e : L (Circle.exp s, Circle.exp t) = (s, t) := by simp [L, e1, e2]
    have g1 := hL₁ _ hmem
    have g2 := hL₂ _ hmem
    rw [e] at g1 g2
    exact ⟨hmem, c.gap_unique g1 hs, c.gap_unique g2 ht, e⟩
  obtain ⟨N, hN, -⟩ := RayCurve.sum_self_crossings (K := K) (M := M × K) c hsep hdet S hS
    (fun z => (f z, if early z then (σ z : K) else 0)) (fun P Q => (Ψ P Q, 0)) (A, 1) (B, 0)
    fun P Q s t hs ht he hne => by
      obtain ⟨-, g1, g2, e⟩ := hback P Q s t hs ht he hne
      refine Prod.ext ?_ ?_
      · rw [hf P Q s t hs ht he hne]
        split_ifs <;> simp
      · simp only [early, σ, g1, g2, e]
        by_cases hPQ : P = Q
        · by_cases hst : s < t <;> simp [hPQ, hst]
        · simp [hPQ]
  refine ⟨N, ?_, ?_⟩
  · have h := congrArg Prod.fst hN
    simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, Prod.fst_sub] at h
    rw [h]
    congr 1
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp
  · let T : Fin k → Finset (Circle × Circle) := fun P =>
      S.filter fun z => early z ∧ c.gapOf z.1 = P
    have hcount : N = ∑ P, ∑ z ∈ T P, σ z := by
      have h := congrArg Prod.snd hN
      simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, apply_ite Prod.snd,
        Prod.snd_zero, ite_self, Finset.sum_const_zero, zero_add, sub_zero,
        smul_eq_mul, mul_one, mul_zero] at h
      rw [← Finset.sum_filter] at h
      refine Int.cast_injective (α := K) ?_
      rw [← h, ← Finset.sum_fiberwise (S.filter early) (fun z => c.gapOf z.1), Int.cast_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Int.cast_sum, Finset.filter_filter]
    have key : ∀ P : Fin k, 2 * π * -((∑ z ∈ T P, σ z : ℤ) : ℝ) =
        (φ (c.time (P : ℕ)) - φ (c.time ((P : ℕ) - 1))) -
          (sideAngle true (X.vel (c.time (P : ℕ))) -
            sideAngle true (X.vel (c.time ((P : ℕ) - 1)))) +
          π * (((if (c.letter (P : ℕ)).2 then 1 else -1) +
            endSign (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)) : ℤ) : ℝ) := by
      intro P
      have hinj : InjOn L (T P) := fun a _ b _ h => Prod.ext
        (RayCurve.param_injective _ (congrArg Prod.fst h))
        (RayCurve.param_injective _ (congrArg Prod.snd h))
      rw [← Finset.sum_image (f := fun v : ℝ × ℝ =>
        (SignType.sign (planeDet (X.vel v.1) (X.vel v.2)) : ℤ)) hinj]
      refine X.two_pi_mul_neg_sum_self (c.time_sub_one_lt _) ?_ (c.crossesAt _) (c.crossesAt _)
        (c.vel_sign _) (c.vel_sign _) (fun _ h => c.mem_slit_of_mem_gap h) (fun hlt he => ?_) _
        (fun v => ?_) (fun v hv => ?_) ⟨hφ.1.mono (subset_univ _), fun t _ => hφ.2 t (mem_univ t)⟩
      · rw [← c.time_add]
        exact c.strictMono.monotone (by have := c.pos_length; omega)
      · obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hsep _ _ he (c.notMem_slit _)).symm
        rw [← c.time_add_mul] at hj
        have h := c.strictMono.injective hj
        have h' : c.time ((P : ℕ) : ℤ) < c.time (((P : ℕ) : ℤ) - 1 + k) := by rwa [c.time_add]
        have := c.strictMono.lt_iff_lt.1 h'
        have := c.pos_length
        rcases le_or_gt j 0 with hj0 | hj0
        · have : j * (k : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hj0 (by omega)
          omega
        · have : (k : ℤ) ≤ j * k := le_mul_of_one_le_left (by omega) (by omega)
          omega
      · constructor
        · intro hv
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨hzS, ⟨hgap, hlt⟩, e1⟩ := Finset.mem_filter.1 hz
          exact ⟨⟨e1 ▸ hL₁ z hzS, (hgap.symm.trans e1) ▸ hL₂ z hzS, hlt⟩, (hL z hzS).1⟩
        · rintro ⟨⟨g1, g2, g3⟩, he⟩
          obtain ⟨hz, ez1, ez2, ez⟩ := hback P P v.1 v.2 g1 g2 he g3.ne
          exact Finset.mem_image.2 ⟨_, Finset.mem_filter.2
            ⟨hz, ⟨ez1.trans ez2.symm, by rw [ez]; exact g3⟩, ez1⟩, ez⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
        exact hdet _ _ (hL z (Finset.mem_filter.1 hz).1).1 (hL z (Finset.mem_filter.1 hz).1).2
    have hφk : Function.Periodic (fun i : ℤ => φ (c.time i) - (r : ℝ) * c.time i) (k : ℤ) :=
      fun i => by simp only [c.time_add, hturn]; ring
    have htime : ∑ P : Fin k, (c.time (P : ℕ) - c.time ((P : ℕ) - 1)) = 2 * π := by
      rw [Fin.sum_univ_eq_sum_range (fun P : ℕ => c.time P - c.time ((P : ℤ) - 1))]
      have h := Finset.sum_range_sub (fun P : ℕ => c.time ((P : ℤ) - 1)) k
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero] at h
      rw [h, show ((k : ℤ) - 1) = (0 : ℤ) - 1 + k by ring, c.time_add, add_sub_cancel_left]
    have hθk : Function.Periodic (fun i => sideAngle true (X.vel (c.time i))) (k : ℤ) := fun i => by
      simp only [c.time_add, X.periodic_vel _]
    have hsum : ∑ P : Fin k, (φ (c.time (P : ℕ)) - φ (c.time ((P : ℕ) - 1))) =
        (r : ℝ) * (2 * π) := by
      have h := RayCurve.sum_sub_eq_zero_of_periodic hφk
      rw [← htime, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
      exact Finset.sum_congr rfl fun P _ => by ring
    have h := Finset.sum_congr rfl fun P (_ : P ∈ Finset.univ) => key P
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum,
      RayCurve.sum_sub_eq_zero_of_periodic hθk] at h
    simp only [← Finset.mul_sum, Finset.sum_neg_distrib, ← Int.cast_sum, Finset.sum_add_distrib,
      sub_zero] at h
    rw [← hcount] at h
    rw [Finset.sum_congr rfl fun (P : Fin k) _ =>
        endSign_swap (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)),
      Finset.sum_neg_distrib]
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.pi_ne_zero ?_)
    push_cast at h ⊢
    linear_combination -h

end FurtherTheory.GoldmanTuraev

end
