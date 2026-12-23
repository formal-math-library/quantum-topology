/-
The root at the ramification points of the spectral curve of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.SpectralCurve
import Canon.Lemmas.FurtherTheory.GenusOne.Root
import Canon.Lemmas.FurtherNotions.FigureEightInversion

/-!
# The root on the curve of the figure-eight knot

The ramification points are the points `(x, 0)` over the roots `x` of `(x² + x + 1) (x² - 3 x + 1)`.
At the points near each of them there is a root.

## Main results

* `FurtherTheory.FigureEightCurve.isInversion`: the involution.
* `FurtherTheory.FigureEightCurve.mem_ramification`: the ramification points.
* `FurtherTheory.FigureEightCurve.exists_isRamifiedRoot`: the root.
-/

noncomputable section

open Set Topology Filter TopologicalRecursion EynardOrantin
open FurtherNotions.FigureEightInversion
open scoped Manifold OnePoint

namespace FurtherTheory.FigureEightCurve

/-- The involution `(x, w) ↦ (1/x, w/x²)` inverts the eigenvalues. -/
theorem isInversion : IsInversion meridianSq longitude inversion where
  contMDiff := contMDiff_inversion
  involutive := inversion_inversion
  map_x r := (meridianSq_sheetSwap _).trans (meridianSq_flip r)
  map_ℓ r := by rw [inversion, longitude_sheetSwap, longitude_flip]

/-- The ramification points are the points `(x, 0)` over the roots `x` of the polynomial. -/
theorem mem_ramification {g : ℕ} {A B : Fin g → ℝ → Surface}
    (S : SpectralCurve meridianSq longitude A B) {c : ℂ × ℂ} (hc : c.2 ^ 2 = poly c.1) :
    point c hc ∈ S.ramification ↔ c.2 = 0 := by
  have h : point c hc ∈ piece false := OnePoint.coe_ne_infty _
  rw [S.mem_ramification]
  refine (meromorphicOrderAt_du_pos_iff h).trans ?_
  rw [show coords false (point c hc) = c from affine_point c hc]

/-- The involution moves each ramification point. -/
theorem inversion_ne {g : ℕ} {A B : Fin g → ℝ → Surface}
    (S : SpectralCurve meridianSq longitude A B) {r : Surface} (hr : r ∈ S.ramification) :
    inversion r ≠ r := fun h => by
  obtain ⟨k, hk⟩ := exists_mem_piece r
  have h1 := (meromorphicOrderAt_du_pos_iff hk).1 ((S.mem_ramification r).1 hr)
  have h2 := coords_sq hk
  rw [h1, zero_pow two_ne_zero] at h2
  have h3 : (coords k r).1 = (coords k r).1⁻¹ := by
    have h4 := isInversion.map_x r
    rw [h] at h4
    cases k
    · rwa [meridianSq_of_mem_false hk] at h4
    · rw [(meridianSq_of_mem_true hk).1, inv_inv] at h4
      exact h4.symm
  generalize (coords k r).1 = s at h2 h3
  rcases self_eq_inv₀.1 h3 with rfl | rfl | rfl <;> norm_num [poly] at h2

/-- Off finitely many points the eigenvalue of the longitude is continuous and not zero. -/
theorem finite_longitude : {r | ¬(ContinuousAt longitude r ∧ longitude r ≠ 0)}.Finite := by
  have h0 : ∀ w : ℂ, w ^ 2 = 1 → ((0, w) : ℂ × ℂ).2 ^ 2 = poly ((0, w) : ℂ × ℂ).1 := fun w hw => by
    simp [poly, hw]
  refine (Set.toFinite (range fun x : Bool × Bool => pieceMap x.1 (point (0, bif x.2 then 1 else -1)
    (h0 _ (by cases x.2 <;> norm_num))))).subset fun r hr => ?_
  obtain ⟨k, hk⟩ := exists_mem_piece r
  have h1 := coords_sq hk
  by_cases hs : (coords k r).1 = 0
  · obtain ⟨⟨s, w⟩, hc, e⟩ := exists_point (r := pieceMap k r) hk
    rw [coords, ← e, affine_point] at hs h1
    obtain rfl : s = 0 := hs
    have hw : w = 1 ∨ w = -1 := sq_eq_one_iff.1 (h1.trans (by simp [poly]))
    have hr : r = pieceMap k (point (0, w) hc) := by
      rw [e]
      cases k
      · rfl
      · exact (flip_flip r).symm
    rcases hw with rfl | rfl
    · exact ⟨(k, true), hr.symm⟩
    · exact ⟨(k, false), hr.symm⟩
  · refine absurd ⟨?_, ?_⟩ hr
    · have hc : ContinuousAt (coords k) r := by
        have h2 := continuousOn_affine.continuousAt (isOpen_finite.mem_nhds hk)
        cases k
        · exact h2
        · exact h2.comp flip.continuous.continuousAt
      have h3 : ContinuousAt longitudeValue (coords k r) := by
        unfold longitudeValue longitudePoly
        fun_prop (disch := simpa using hs)
      exact (h3.comp hc).congr (((isOpen_piece k).eventually_mem hk).mono fun q hq =>
        (longitude_eq hq).symm)
    · rw [longitude_eq hk]
      exact left_ne_zero_of_mul_eq_one (longitudeValue_mul_neg hs h1)

/-- There are cycles on the curve that avoid countably many points and along which the eigenvalue of
the longitude has branches of its logarithm. -/
theorem exists_isMarking_isLogBranch {F : Set Surface} (hF : F.Countable) :
    ∃ A B : Fin 1 → ℝ → Surface, IsMarking A B ∧ (∀ i t, A i t ∉ F ∧ B i t ∉ F) ∧
      ∃ vA vB : Fin 1 → ℝ → ℂ, ∀ i, IsLogBranch longitude (A i) (vA i) ∧
        IsLogBranch longitude (B i) (vB i) := by
  obtain ⟨A, B, hAB, h⟩ := Marking.exists_isMarking_notMem genus_eq_one
    (finite_longitude.countable.union hF)
  have key : ∀ {γ : ℝ → Surface}, Continuous γ →
      (∀ t, γ t ∉ {r | ¬(ContinuousAt longitude r ∧ longitude r ≠ 0)}) →
        ∃ v, IsLogBranch longitude γ v := fun {γ} hγ h => exists_isLogBranch
    (continuous_iff_continuousAt.2 fun t => (not_not.1 (h t)).1.comp hγ.continuousAt)
      fun t => (not_not.1 (h t)).2
  choose vA hA using fun i => key (hAB.contMDiff i).1.continuous fun t h' => (h i t).1 (Or.inl h')
  choose vB hB using fun i => key (hAB.contMDiff i).2.continuous fun t h' => (h i t).2 (Or.inl h')
  exact ⟨A, B, hAB, fun i t => ⟨fun h' => (h i t).1 (Or.inr h'), fun h' => (h i t).2 (Or.inr h')⟩,
    vA, vB, fun i => ⟨hA i, hB i⟩⟩

/-- At each point near a ramification point there is a root. -/
theorem exists_isRamifiedRoot : ∃ (A B : Fin 1 → ℝ → Surface)
    (S : SpectralCurve meridianSq longitude A B) (η : Fin 1 → Surface → ℂ)
    (τ : Matrix (Fin 1) (Fin 1) ℂ) (hη : IsPeriodData A B η τ) (vA vB : Fin 1 → ℝ → ℂ),
    ∀ a ∈ S.ramification, ∀ᶠ q in 𝓝[≠] a, ∃ (γ : ℝ → Surface) (v z : ℝ → ℂ), γ 0 = a ∧ γ 1 = q ∧
      ∀ (μ : Fin 1 → ℂ) (ħ : ℂ), ∃ ν r T,
        IsRamifiedRoot S hη isInversion vA vB μ ν γ v z ħ r T := by
  obtain ⟨A, B, hAB, -, vA, vB, hv⟩ := exists_isMarking_isLogBranch countable_empty
  obtain ⟨S⟩ := nonempty_spectralCurve hAB
  obtain ⟨η, τ, hη⟩ := Marking.exists_isPeriodData hAB
  exact ⟨A, B, S, η, τ, hη, vA, vB, fun a ha =>
    GenusOne.eventually_exists_isRamifiedRoot genus_eq_one hη isInversion hv ha (inversion_ne S ha)⟩

end FurtherTheory.FigureEightCurve

end
