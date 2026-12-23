/-
The levels of the flat connections on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TwistedDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CirclePart
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FlatGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel

/-!
# Levels of flat connections

On the product of a circle and a surface of genus two the harmonic forms of a flat connection
commute, and of three flat connections there are two whose levels differ by a multiple of the order
of the group.  So all levels are multiples of half this order.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.hasCommutingHarmonicForms`
* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_chernSimons_eq`: three flat connections.
* `FurtherProofs.PropertyP.IsGenusTwoNeck.hasFlatLevels`: all flat connections.
-/

open scoped Manifold ContDiff Quaternion
open Manifold FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame l2Inner starCovCurl starCurvature chernSimons
  chernSimons_gaugeTransform starCurvature_gaugeTransform)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- Flat connections which differ by a form whose components commute have the same level. -/
theorem chernSimons_add_eq_of_lie_eq_zero {B c : Form M}
    (hB : InstantonFloer.Closed.IsConnection B) (hc : InstantonFloer.Closed.IsConnection c)
    (hB0 : starCurvature e B = 0) (hBc : starCurvature e (B + c) = 0)
    (hcc : ∀ i j x, ⁅c i x, c j x⁆ = 0) : chernSimons e (B + c) = chernSimons e B := by
  have h1 : ∀ i x, starCovCurl e B c i x = 0 := fun i x => by
    have h2 := starCurvature_add_of_flat hB hB0 hc i x
    rw [hBc, hcc, add_zero] at h2
    exact h2.symm
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (abs_chernSimons_add_sub_le hB hc fun s _ => ?_))
  have h2 : starCurvature e (B + s • c) = 0 := funext fun i => funext fun x => by
    rw [starCurvature_add_of_flat hB hB0 (hc.smul s), starCovCurl_smul_right B hc, Pi.smul_apply,
      Pi.smul_apply, h1, smul_zero, zero_add]
    have h3 := hcc (i + 1) (i + 2) x
    rw [Ring.lie_def] at h3
    simp only [Ring.lie_def, Pi.smul_apply, smul_mul_smul_comm, ← smul_sub, h3, smul_zero,
      Pi.zero_apply]
  rw [h2]
  simp [l2Inner]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {d d' : Fin 3 → G}
  {up low : ℝ × ℂ → M}

/-- **The harmonic forms commute.** -/
theorem IsGenusTwoNeck.hasCommutingHarmonicForms (hN : IsGenusTwoNeck (𝓡 3) d d' up low)
    (ht : IsTwist e.toFun q) (hq : IsNeckTwist q d d') : HasCommutingHarmonicForms e q := by
  intro γ b hγ hγ0 hb hbo hbd
  have h1 := congrFun₂ hγ0
  have h2 := congrFun₂ hbd
  have h3 := congrFun hbo
  refine hN.lie_eq_zero (he := e.isFrame) ht hq hγ (fun i j x => curvature_eq_zero_of_cyclic
    (fun i => h1 i x) i j) hb (fun i j x => eq_zero_of_cyclic
    (F := fun i j => covExtDeriv e.isFrame γ b i j x) (fun i j => ?_) (fun i => h2 i x) i j)
    fun x => ?_
  · simp only [covExtDeriv, extDeriv, structureFunction_neg e.isFrame i j, neg_smul,
      Finset.sum_neg_distrib]
    abel
  · exact neg_eq_zero.1 (h3 x)

/-- **The levels of three flat connections**: two of them differ by a multiple of the order of the
group. -/
theorem IsGenusTwoNeck.exists_chernSimons_eq [Finite G] (hN : IsGenusTwoNeck (𝓡 3) d d' up low)
    (ht : IsTwist e.toFun q) (hq : IsNeckTwist q d d') {A : Fin 3 → Form M}
    (hA : ∀ m, IsConnection (𝓡 3) q (A m)) (hflat : ∀ m, starCurvature e (A m) = 0) :
    ∃ m n, m ≠ n ∧ ∃ k : ℤ, chernSimons e (A n) = chernSimons e (A m) + Nat.card G * k := by
  obtain ⟨m, n, hmn, u, hu, h⟩ := hN.exists_gaugeTransform_eq (he := e.isFrame) ht hq hA
    fun m i j x => curvature_eq_zero_of_cyclic (fun i => congrFun₂ (hflat m) i x) i j
  obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht hu
  refine ⟨m, n, hmn, k, ?_⟩
  have h1 := (hA m).gaugeTransform ht e.isFrame hu
  have h2 := chernSimons_add_eq_of_lie_eq_zero (e := e) (hA n).closed (h1.sub (hA n)).closed
    (hflat n) (by
      rw [add_sub_cancel]
      funext i x
      refine (starCurvature_gaugeTransform e (mem_closed_gaugeGroup hu) (hA m).closed i x).trans ?_
      rw [hflat]
      simp) fun i j x => by
        obtain ⟨v, hv⟩ := h x
        obtain ⟨r, hr⟩ := hv i
        obtain ⟨s, hs⟩ := hv j
        simp only [Pi.sub_apply, hr, hs, add_sub_cancel_left, Ring.lie_def, smul_mul_smul_comm]
        rw [mul_comm, sub_self]
  rw [← h2, add_sub_cancel]
  refine (chernSimons_gaugeTransform e (hA m).closed (mem_closed_gaugeGroup hu)).trans ?_
  rw [hk]

/-- **The levels of the flat connections** are multiples of half the order of the group. -/
theorem IsGenusTwoNeck.hasFlatLevels {G : Type*} [CommGroup G] [Finite G] [MulAction G M]
    {q : G → ℍ[ℝ]} {d d' : Fin 3 → G} (hN : IsGenusTwoNeck (𝓡 3) d d' up low)
    (ht : IsTwist e.toFun q) (hq : IsNeckTwist q d d') : HasFlatLevels e q (Nat.card G / 2) := by
  intro C hC hC0
  have hflat : ∀ {A : Form M} {s g g'}, IsConnection (𝓡 3) q A →
      IsNeckFrame e.isFrame q d d' up low A s g g' → starCurvature e A = 0 := fun hA h => by
    obtain ⟨T, hT, -, -⟩ := h.exists_isTrivialisation hN ht hA
    exact funext fun a => funext fun x => hT.curvature_eq_zero e.isFrame (fun i => (hA i).1)
      (fun i => (hA i).2.1) (a + 1) (a + 2) x
  obtain ⟨A, hA, hAf⟩ := hN.exists_isNeckFrame_sign (he := e.isFrame) ht hq 1
  obtain ⟨B, hB, hBf⟩ := hN.exists_isNeckFrame_sign (he := e.isFrame) ht hq ![1, 1, -1]
  obtain ⟨k, hk, hk'⟩ := hAf.exists_chernSimons_eq hN ht hq hA
  obtain ⟨l, hl, hl'⟩ := hBf.exists_chernSimons_eq hN ht hq hB
  have hk2 : ¬Odd k := fun h => by simpa using hk'.1 h
  have hl2 : Odd l := hl'.2 rfl
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have h1 : ∀ r : ℤ, chernSimons e B ≠ chernSimons e A + Nat.card G * r := fun r h => hk2 <| by
    have h2 : (l : ℝ) = k + 2 * r :=
      mul_left_cancel₀ hG.ne' (by linear_combination 2 * h + hk - hl)
    have h3 : l = k + 2 * r := by exact_mod_cast h2
    rw [h3] at hl2
    exact (Int.odd_add.1 hl2).2 (even_two_mul r)
  have h2 : ∀ {X : Form M} {n r : ℤ}, 2 * chernSimons e X = Nat.card G * n →
      chernSimons e C = chernSimons e X + Nat.card G * r →
        ∃ n : ℤ, chernSimons e C = n * (Nat.card G / 2) := fun {X n r} h h' =>
    ⟨n + 2 * r, by push_cast; linear_combination h' + h / 2⟩
  have h3 : ∀ {X Y : Form M} {r : ℤ}, chernSimons e Y = chernSimons e X + Nat.card G * r →
      chernSimons e X = chernSimons e Y + Nat.card G * (-r : ℤ) := fun h => by
    push_cast
    linear_combination -h
  obtain ⟨m, n, hmn, r, hr⟩ := hN.exists_chernSimons_eq ht hq (A := ![A, B, C])
    (fun m => by fin_cases m; exacts [hA, hB, hC])
    fun m => by fin_cases m; exacts [hflat hA hAf, hflat hB hBf, hC0]
  fin_cases m <;> fin_cases n
  exacts [(hmn rfl).elim, (h1 r hr).elim, h2 hk hr, (h1 (-r) (h3 hr)).elim, (hmn rfl).elim,
    h2 hl hr, h2 hk (h3 hr), h2 hl (h3 hr), (hmn rfl).elim]

end FurtherProofs.PropertyP
