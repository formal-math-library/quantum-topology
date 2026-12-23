/-
Obstructions in a window of an end of a four-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndAdjoint
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.ObstructionPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Detection

/-!
# Obstructions in a window of an end

On an end of a four-orbifold the equation of anti-self-duality has the perturbation of the slice as
its term at late times, and another one in a window before.  An obstruction which no cylinder
function in the window sees is a path of hidden forms there.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isHidden`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (headForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The weight of a window is symmetric. -/
theorem IsWindow.apply_sign {L : ℝ} {b : ℝ → ℝ} (hb : IsWindow L b) {ε : ℝ}
    (hε : ε * ε = 1) (t : ℝ) : b (L / 2 + ε * (t - L / 2)) = b t := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · rw [one_mul, add_sub_cancel]
  · rw [show L / 2 + -1 * (t - L / 2) = L - t by ring]
    by_cases ht : t ∈ Ioo 0 L
    · exact (hb.eq_iff _ _ ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩ ht).2 (.inr (sub_add_cancel _ _))
    · rw [hb.eq_zero t ht, hb.eq_zero _ fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩]

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Finite κ] [DecidableEq κ] {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε}
  {P Q : Perturbation F} {φ b : ℝ → ℝ} {S : ∀ k, SliceTerm (N k).bundle} {L r t₀ : ℝ}
  {A ψ : M → FormSpace}

/-- **Obstructions which no cylinder function sees** in the window between the times `t₀` and
`t₀ + L` of an end are hidden forms on its slices. -/
theorem exists_isHidden (hφ0 : ∀ t ≤ t₀ + L + r, φ t = 0)
    (hP : W.HasTerms φ (fun k => (N k).term) P) (hb : IsWindow L b)
    (hQ : W.HasTerms (fun t => b (t - t₀)) S Q) (hr : 0 < r) (ht₀ : r + 1 / 4 < t₀)
    (hA : F.IsSolution (P + Q).toFun A) (hψ : (P + Q).IsObstruction A ψ) (hψ0 : ∀ y, ψ y 0 = 0)
    {k : κ} {U : Opens (RegularPart (𝓡 3) (N k).Slice)} {o : Manifold.Orientation (𝓡 3) U}
    {e : OrientedFrame o} (V : (N k).bundle.Trivialization e) {R : Set (N k).Slice}
    {χ : (ℝ → U) → ℝ} (hχ : IsSign {y : U | y.1.1 ∈ R} χ)
    (h0 : ∀ (D : TwinData {y : U | y.1.1 ∈ R}) (S' : SliceTerm (N k).bundle) (Q' : Perturbation F),
      (∀ a, (N k).bundle.IsConnection a → S'.function a = D.eval e χ (V.connection a)) →
        W.HasTerms (fun t => b (t - t₀)) (Pi.single k S') Q' →
          ∫ y, ⟪ψ y, Q'.toFun A y⟫ ∂T.volume = 0) :
    ∃ a w, TwinBundle.IsHidden (Y := ⟨(N k).bundle, V, χ, hχ⟩) (S k) b r L a w ∧
      ∀ t ∈ Ioo (-r) (L + r), (∃ g ∈ (N k).bundle.gaugeGroup, a t = (N k).bundle.gaugeTransform g
        ((W.toEnd k).slice A (ε k * (t₀ + L / 2) + t - L / 2))) ∧
          (w t = 0 → ∀ y, ψ ((W.endAt k).map (ε k * (t₀ + L / 2) + t - L / 2, y)) = 0) := by
  have := Fintype.ofFinite κ
  obtain ⟨g, hg, hg0⟩ := W.exists_gaugeTransform_zero hA.isConnection
  have hA' := Perturbation.isSolution_gaugeTransform hA hg
  have hψ' := hψ.conjForm hA.isConnection hg
  choose a ha using fun k => exists_isPathAt_of_isConnection hA'.isConnection (hg0 k)
  choose w hw using fun k => exists_isPathAt_of_values (W := W) (k := k) hψ'.isSmooth
    hψ'.re_eq_zero fun t y _ => by
      show _ * ψ _ 0 * _ = 0
      rw [hψ0, mul_zero, zero_mul]
  have hε : ε k * ε k = 1 := W.sign_mul_self k
  -- the time on the end
  set σ : ℝ → ℝ := fun t => ε k * (t₀ + L / 2) + t - L / 2
  have hσd (t : ℝ) : HasDerivAt σ 1 t := ((hasDerivAt_id t).const_add _).sub_const _
  have hσc : ContDiff ℝ ∞ σ := (contDiff_const.add contDiff_id).sub contDiff_const
  have hσε (t : ℝ) : ε k * σ t = t₀ + L / 2 + ε k * (t - L / 2) := by
    linear_combination (t₀ + L / 2) * hε
  have hbσ (t : ℝ) : b (ε k * σ t - t₀) = b t := by
    rw [hσε, add_assoc, add_sub_cancel_left, hb.apply_sign hε]
  have hσO {t : ℝ} (ht : t ∈ Ioo (-r) (L + r)) : ε k * σ t ∈ Ioo (t₀ - r) (t₀ + L + r) := by
    rw [hσε]
    rcases mul_self_eq_one_iff.1 hε with h | h <;> rw [h] <;> constructor <;>
      linarith [ht.1, ht.2]
  have hσ4 {t : ℝ} (ht : t ∈ Ioo (-r) (L + r)) : 1 / 4 < ε k * σ t := by linarith [(hσO ht).1]
  -- the equations in the window
  have hk : (W.toEnd k).IsWeightedTerm (S k) (fun t => b (ε k * t - t₀))
      {t | ε k * t ∈ Ioo (t₀ - r) (t₀ + L + r)} (P + Q).toFun := fun B hB t ht y => by
    have h1 : 0 < ε k * t := by linarith [ht.1]
    exact (congrArg₂ (· + ·) ((hP.isWeightedTerm k B hB t h1 y).trans
      ((congrArg (· • _) (hφ0 _ ht.2.le)).trans (zero_smul ℝ _)))
        (hQ.isWeightedTerm k B hB t h1 y)).trans (zero_add _)
  have hbc : ContDiff ℝ ∞ fun t => b (t - t₀) := hb.contDiff.comp (contDiff_id.sub contDiff_const)
  have hb0 (t : ℝ) (ht : t ≤ 1 / 4) : b (t - t₀) = 0 := hb.eq_zero _ fun h => by linarith [h.1]
  have hb1 (t : ℝ) (ht : t₀ + L ≤ t) : b (t - t₀) = 0 := hb.eq_zero _ fun h => by linarith [h.2]
  have hd {t : ℝ} (ht : t ∈ Ioo (-r) (L + r)) := (ha k).hasDerivAt (hw k) hA'.isConnection
    ((hP.isSymmetricAfter (δ := 1 / 4) fun s hs => hφ0 s (by linarith [ht.1, ht.2])).add
      (hQ.isSymmetricAfter fun s hs => hb0 s hs.le)) (by norm_num) hk
        (fun s hs => by linarith [hs.1]) hψ' (isOpen_Ioo.preimage (continuous_const_mul _))
          (hbc.comp (contDiff_const.mul contDiff_id)) (hσO ht)
  refine ⟨fun t => a k (σ t), fun t => w k (σ t), ⟨(ha k).isConnectionPath.comp hσc,
    (hw k).isConnectionPath.comp hσc, fun t x ht => ?_, fun t x ht => ?_, fun t ht => (hd ht).1,
      fun D => ?_⟩, fun t ht => ⟨⟨_, (W.toEnd k).slice_mem_gaugeGroup hg
        (lt_trans (by norm_num) (hσ4 ht)), ?_⟩, fun h y => PiLp.ext fun i => ?_⟩⟩
  · rw [(ha k).isConnectionPath.velocity_comp hσc, (hσd t).deriv, one_smul,
      (ha k).velocity_eq hA' hk (hσO ht) (hσ4 ht), hbσ]
  · refine (((hd ht).2 x).scomp t (hσd t)).congr_deriv ?_
    simp only [one_smul, hbσ]
  · obtain ⟨S', hS'⟩ := TwinBundle.exists_isTerm ⟨(N k).bundle, V, χ, hχ⟩ [(1, D)]
    have hSD (a) (ha : (N k).bundle.IsConnection a) :
        S'.function a = D.eval e χ (V.connection a) := by
      simpa [TwinBundle.eval] using hS'.function_eq ha
    obtain ⟨Q', hQ', -⟩ := W.exists_hasTerms hbc (δ := 1 / 4) (by norm_num)
      (fun t ht => hb0 t ht.le) (fun t ht => hb1 t (le_of_lt ht)) (Pi.single k S')
    have h1 := hQ'.integral_inner hA'.isConnection hψ'.isSmooth ha hw hb0 fun l =>
      ⟨t₀ + L, fun t ht => by rw [hb1 _ ht, zero_smul]⟩
    rw [integral_congr_ae (.of_forall fun y =>
      Perturbation.inner_conjForm_toFun hA.isConnection hg y), h0 D S' Q' hSD hQ',
        Fintype.sum_eq_single k fun l hl => integral_eq_zero_of_ae (.of_forall fun t =>
          integral_eq_zero_of_ae (.of_forall fun y => by
            rw [Pi.single_eq_of_ne hl]
            exact inner_zero_left _)), Pi.single_eq_same] at h1
    have h2 (t : ℝ) : deriv (fun s : ℝ => D.eval e χ
        (V.connection (a k (σ t) + s • (b t • w k (σ t))))) 0 =
          ∫ y, ⟪S'.toFun (a k (σ t)) y, b t • w k (σ t) y⟫ ∂(N k).frame.volume := by
      have h3 := (ha k).isConnectionPath.isConnection (σ t)
      have h4 := ((hw k).isConnectionPath.isConnection (σ t)).const_smul (b t)
      refine Eq.trans ?_ (S'.deriv_function_line h3 h4)
      exact congrArg (deriv · 0) (funext fun s => (hSD _ ((h3.line h4).isConnection s)).symm)
    simp only [h2]
    rw [intervalIntegral.integral_eq_integral_of_support_subset fun t ht =>
      Ioo_subset_Ioc_self (by_contra fun h => ht ?_)]
    · refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) ((integral_add_right_eq_self _
        (ε k * (t₀ + L / 2) - L / 2)).trans h1.symm)
      have h3 : t + (ε k * (t₀ + L / 2) - L / 2) = σ t := by ring
      simp only [h3, hbσ]
    · simp only [hb.eq_zero t h, zero_smul, inner_zero_right, integral_zero]
  · exact ((ha k).slice_eq (hσ4 ht).le).symm.trans
      ((W.toEnd k).slice_gaugeTransform hg.1 A (lt_trans (by norm_num) (hσ4 ht)))
  · have h1 := ((hw k).apply_map (σ t) y (hσ4 ht).le).trans
      ((congrArg (headForm 3 ℍ[ℝ]) (congrFun h y)).trans (map_zero _))
    have h2 : (g ((W.endAt k).map (σ t, y)))⁻¹ * ψ ((W.endAt k).map (σ t, y)) i *
      g ((W.endAt k).map (σ t, y)) = 0 := congrArg (fun a : FormSpace => a i) h1
    simpa [ne_zero_of_mem_gaugeGroup hg] using h2

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
