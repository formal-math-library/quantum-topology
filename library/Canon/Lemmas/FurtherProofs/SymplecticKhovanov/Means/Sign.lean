/-
The sign of linear conditions on the fields along a holomorphic disc.
-/
import Canon.Lemmas.FloerApplications.Signs.KernelDeterminant
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Condition

/-!
# The sign of conditions on a disc

The linear conditions that the border of a linearised equation may contain are values at points.
Real conditions of another kind on the fields along a disc are compared with such on the kernel of
the equation, and so a coherent system of orientations gives them a sign.

## Main definitions

* `SeidelSmith.HasFieldSign`: the sign of conditions on the fields along a disc.
* `SeidelSmith.fieldSign`: the same as a number, zero if there is none.

## Main results

* `SeidelSmith.HasFieldSign.unique`, `SeidelSmith.HasFieldSign.fieldSign_eq`
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)} {n : ℕ}

/-- The `n` real conditions `Λ` on the fields along the disc `u`, which are given in the coordinates
of the preferred charts, have the sign `ε`: on the kernel of the linearised equation they are
combinations of values at points which frame the equation, and `ε` is the sign of this framing times
that of the determinant. -/
def HasFieldSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ) (ε : ℤ) : Prop :=
  J ∈ 𝒥 ∧ ∃ (r : StripRep d X) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ), r.IsSmoothlyOver φ ∧
    (∀ q ∈ HeegaardFloer.strip, r.map q = stripForm u q) ∧ r.IsLinearization J ∧
    Border.IsFraming (⟨0, n, Fin.elim0, Q, 0⟩ : StripBorder d) (r.operator J)
      (stripSections d) (stripTargets d) (stripForms d) ∧
    (∀ v ∈ stripSections d, r.operator J v = 0 →
      Λ (fun q => r.frame q (v q)) = A.mulVec (Q v)) ∧
    o.sign φ J r ⟨0, n, Fin.elim0, Q, 0⟩ * (SignType.sign A.det : ℤ) = ε

open Classical in
/-- The sign of `n` real conditions on the fields along the disc `u`; zero if they have none. -/
def fieldSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ) : ℤ :=
  if HasFieldSign o J φ u Λ 1 then 1 else if HasFieldSign o J φ u Λ (-1) then -1 else 0

/-- A change of frame keeps the field that a section gives. -/
theorem frame_reframe {φ : WhitneyClass Tα Tβ (x : X) y} {r : StripRep d X} (hr : r.IsOver φ)
    (r' : StripRep d X) {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) :
    (fun q => r.frame q (r'.reframe r (-0) v q)) = fun q => r'.frame q (v q) := by
  funext q
  by_cases hq : q ∈ HeegaardFloer.strip
  · have := DFunLike.congr_fun (hr.2.1 q hq).1 (r'.frame q (v q))
    simpa [StripRep.reframe] using this
  · simp [StripRep.reframe, hv.1.1 q hq]

variable {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
  {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε ε' : ℤ}

/-- Conditions on the fields along a disc have at most one sign. -/
theorem HasFieldSign.unique (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : HasFieldSign o J φ u Λ ε) (h' : HasFieldSign o J φ u Λ ε') : ε = ε' := by
  obtain ⟨hm, r, Q, A, hr, hmap, hlin, hb, hΛ, rfl⟩ := h
  obtain ⟨-, r', Q', A', hr', hmap', hlin', hb', hΛ', rfl⟩ := h'
  have hmm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - 0) := fun p hp => by
    rw [hmap' p hp, sub_zero, hmap p hp]
  have hmm' : ∀ p ∈ HeegaardFloer.strip, r.map p = r'.map (p.1, p.2 - -0) := fun p hp => by
    rw [hmap p hp, neg_zero, sub_zero, hmap' p hp]
  have key := o.sign_reframe φ J r (r', 0) _ hm hr.1 hr'.1 hmm
    (fun ξ hξ => Orientation.operator_reframe hr hr' hmm hJ hlin hlin' hξ) hb
  have hF := Orientation.isFraming_transport hr hr' hmm hJ hlin hlin' hb
  -- vectors of the kernel dual to the second border
  obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff _ _ _).1 hb'
  have hk : ∀ i : Fin n, ∃ k ∈ stripSections d, r'.operator J k = 0 ∧ Q' k = Pi.single i 1 :=
    fun i => by
    obtain ⟨⟨k, z⟩, hk, he⟩ :=
      (hsol 0 (Orientation.targetSubmodule d).zero_mem (Pi.single i 1)).exists
    exact ⟨k, hk, by simpa [Border.extend] using congrArg Prod.fst he,
      by simpa [Border.extend] using congrArg Prod.snd he⟩
  choose k hks hDk hQk using hk
  have h₁ := FarFloer.Signs.sign_mul_sign_det o hm hr'.1 hF hb' hks hDk
  set B := FarFloer.Signs.valueMatrix (fun v => Q (r'.reframe r (-0) v)) k with hB
  have hV : FarFloer.Signs.valueMatrix Q' k = 1 := by
    ext i j
    simp [FarFloer.Signs.valueMatrix, hQk, Matrix.one_apply, Pi.single_apply]
  have hAB : A * B = A' := by
    rw [← mul_one A', ← hV]
    ext i j
    have hv : r'.reframe r (-0) (k j) ∈ stripSections d :=
      Orientation.reframe_mem_stripSections hr' hr hmm' (hks j)
    have hDv : r.operator J (r'.reframe r (-0) (k j)) = 0 := by
      funext q
      by_cases hq : q ∈ HeegaardFloer.strip
      · rw [Orientation.operator_reframe hr' hr hmm' hJ hlin' hlin (hks j) q hq]
        simp [StripRep.reframe, hDk j]
      · simp [StripRep.operator, hq]
    have h₂ := hΛ _ hv hDv
    rw [frame_reframe hr.1 r' (hks j), hΛ' _ (hks j) (hDk j)] at h₂
    exact (congrFun h₂ i).symm
  have h₂ : o.sign φ J r' ⟨0, n, Fin.elim0, Q', 0⟩ =
      o.sign φ J r ⟨0, n, Fin.elim0, Q, 0⟩ * (SignType.sign B.det : ℤ) := by
    rw [hV, Matrix.det_one, sign_one, SignType.coe_one, mul_one] at h₁
    exact h₁.trans (congrArg (· * _) key)
  have h₃ : (SignType.sign B.det : ℤ) * SignType.sign B.det = 1 := by
    have h₄ : B.det ≠ 0 := fun h₀ => by
      rw [h₀, sign_zero, SignType.coe_zero, mul_zero] at h₂
      rcases o.sign_eq_one_or φ J r' _ hm hr'.1 hb' with e | e <;> rw [h₂] at e <;> simp at e
    rcases lt_or_gt_of_ne h₄ with h₅ | h₅
    · simp [sign_neg h₅]
    · simp [sign_pos h₅]
  rw [h₂, ← hAB, Matrix.det_mul, sign_mul, SignType.coe_mul]
  linear_combination -(o.sign φ J r ⟨0, n, Fin.elim0, Q, 0⟩ * (SignType.sign A.det : ℤ)) * h₃

/-- Conditions have a sign `1`, `-1` or `0`. -/
theorem HasFieldSign.eq_one_or (h : HasFieldSign o J φ u Λ ε) : ε = 1 ∨ ε = -1 ∨ ε = 0 := by
  obtain ⟨hm, r, Q, A, hr, -, -, hb, -, rfl⟩ := h
  rcases o.sign_eq_one_or φ J r _ hm hr.1 hb with e | e <;> rw [e] <;>
    rcases lt_trichotomy A.det 0 with h₁ | h₁ | h₁ <;> simp [sign_neg, sign_pos, h₁]

/-- Conditions with the sign `ε` are counted as `ε`. -/
theorem HasFieldSign.fieldSign_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : HasFieldSign o J φ u Λ ε) : fieldSign o J φ u Λ = ε := by
  have key : ∀ ε', ε ≠ ε' → ¬ HasFieldSign o J φ u Λ ε' := fun ε' he h' => he (h.unique hJ h')
  rcases h.eq_one_or with rfl | rfl | rfl
  · simp [fieldSign, h]
  · simp [fieldSign, h, key 1 (by decide)]
  · simp [fieldSign, key 1 (by decide), key (-1) (by decide)]

end SeidelSmith
