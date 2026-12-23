/-
Products of the line with a slice, whose ends begin at any times, are cylinders.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds

/-!
# Products as cylinders

A four-orbifold with two ends which is the product of the line with a slice is a cylinder, wherever
its ends begin.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsCylinder.exists_isIsomorphism_toBordism`: **products**.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open OrbifoldSpace QuaternionBundle.Ends

/-- The smooth step from zero to one is monotone. -/
private theorem monotone_smoothStep : Monotone Real.smoothTransition := by
  have hE : Monotone expNegInvGlue := by
    intro x y hxy
    rcases le_or_gt x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx]
      exact expNegInvGlue.nonneg y
    · have hy : 0 < y := lt_of_lt_of_le hx hxy
      simp only [expNegInvGlue, if_neg (not_le.2 hx), if_neg (not_le.2 hy)]
      exact Real.exp_le_exp.2 (neg_le_neg (inv_anti₀ hx hxy))
  intro x y hxy
  have h := mul_le_mul (hE hxy) (hE (show 1 - y ≤ 1 - x by linarith))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  exact (div_le_div_iff₀ (Real.smoothTransition.pos_denom x)
    (Real.smoothTransition.pos_denom y)).2 (by nlinarith [h])

/-- A diffeomorphism of the line which moves its two ends apart. -/
private theorem exists_timeSpread {c : ℝ} (hc : 0 ≤ c) :
    ∃ τ : OpenPartialHomeomorph ℝ ℝ, τ.source = univ ∧ τ.target = univ ∧ ContDiff ℝ ∞ τ ∧
      ContDiff ℝ ∞ τ.symm ∧ (∀ t, 0 < deriv τ t) ∧ (∀ t, t ≤ -1 → τ t = t - c) ∧
      ∀ t, 1 ≤ t → τ t = t + c := by
  obtain ⟨f, hf, hm, h1, h2⟩ : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ t u, t ≤ u → u - t ≤ f u - f t) ∧ (∀ t, t ≤ -1 → f t = t - c) ∧
      ∀ t, 1 ≤ t → f t = t + c := by
    refine ⟨fun t => t + c * (2 * Real.smoothTransition (t + 1) - 1), ?_, fun t u h => ?_,
      fun t h => ?_, fun t h => ?_⟩
    · have key : ∀ S : ℝ → ℝ, ContDiff ℝ ∞ S →
          ContDiff ℝ ∞ fun t : ℝ => t + c * (2 * S (t + 1) - 1) := fun S hS => by fun_prop
      exact key _ Real.smoothTransition.contDiff
    · have h3 := mul_le_mul_of_nonneg_left
        (monotone_smoothStep (show t + 1 ≤ u + 1 by linarith)) hc
      change u - t ≤ u + c * (2 * Real.smoothTransition (u + 1) - 1) -
        (t + c * (2 * Real.smoothTransition (t + 1) - 1))
      nlinarith [h3]
    · change t + c * (2 * Real.smoothTransition (t + 1) - 1) = t - c
      rw [Real.smoothTransition.zero_of_nonpos (show t + 1 ≤ 0 by linarith)]
      ring
    · change t + c * (2 * Real.smoothTransition (t + 1) - 1) = t + c
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t + 1 by linarith)]
      ring
  have hf' (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have hd (t : ℝ) : 0 < deriv f t := by
    refine lt_of_lt_of_le zero_lt_one
      (ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hf' t)) ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ t := hu
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hu' with h | h
    · rw [le_div_iff_of_neg (sub_neg.2 h)]
      linarith [hm u t h.le]
    · rw [le_div_iff₀ (sub_pos.2 h)]
      linarith [hm t u h.le]
  have hmono : StrictMono f := fun t u h => by linarith [hm t u h.le]
  have hs : Function.Surjective f := fun y =>
    mem_range_of_exists_le_of_exists_ge hf.continuous
      ⟨min (-1) y, by
        rw [h1 _ (min_le_left _ _)]
        linarith [min_le_right (-1 : ℝ) y]⟩
      ⟨max 1 y, by
        rw [h2 _ (le_max_left _ _)]
        linarith [le_max_right (1 : ℝ) y]⟩
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective f hmono hs).toHomeomorph
  have he : ContDiff ℝ ∞ e.symm :=
    Homeomorph.contDiff_symm_deriv (f := e) (fun t => (hd t).ne') hf' hf
  exact ⟨e.toOpenPartialHomeomorph, rfl, rfl, hf, he, hd, h1, h2⟩

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {N : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit)}
  {j : OpenPartialHomeomorph (ℝ × N.datum.Slice) M} {b : ℝ}

/-- **The product of the line with a slice** is isomorphic to each cylinder, if its outgoing end
begins after the incoming one. -/
theorem IsCylinder.exists_isIsomorphism_toBordism
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (hX : X.IsCylinder)
    (hM : HasIndexStep 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (h : ∀ U : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hjs : j.source = univ) (hjt : j.target = univ)
    (hj : N.datum.bundle.cylinder.AgreesAlong F.toMetricBundle j) (hb : 0 ≤ b)
    (hi : ∀ p, p.1 < 0 → (W.endAt (.inl ())).map p = j p)
    (ho : ∀ p, 0 < p.1 → (W.endAt (.inr ())).map p = j (b + p.1, p.2)) :
    ∃ a, X.IsIsomorphism (W.toBordism hM h) a fun _ => .refl ℝ ℍ[ℝ] := by
  obtain ⟨i, his, hit, hi', hin, hout⟩ := hX
  obtain ⟨τ, hτs, hτt, hτ, hτ', hτd, h1, h2⟩ := exists_timeSpread
    (div_nonneg hb zero_le_two)
  let φ : OpenPartialHomeomorph ℝ ℝ := τ.transHomeomorph (Homeomorph.addRight (b / 2))
  have hφ (t : ℝ) : φ t = τ t + b / 2 := rfl
  have h3 : N.datum.bundle.cylinder.AgreesAlong N.datum.bundle.cylinder.toMetricBundle
      (φ.prod (.refl N.datum.Slice)) :=
    (MetricBundle.AgreesAlong.refl N.datum.bundle.toMetricBundle).prod
      (hτ.add contDiff_const).contDiffOn
      (hτ'.comp (contDiff_id.add contDiff_const)).contDiffOn fun t _ => by
        rw [show (φ : ℝ → ℝ) = fun t => τ t + b / 2 from rfl, deriv_add_const]
        exact hτd t
  have h4 := hi'.symm.trans (h3.trans hj)
  have h5 (p : ℝ × N.datum.Slice) : (i.symm.trans ((φ.prod (.refl N.datum.Slice)).trans j)) (i p) =
      j (φ p.1, p.2) :=
    congrArg (fun p : ℝ × N.datum.Slice => j (φ p.1, p.2)) (i.left_inv (his ▸ trivial))
  have hφt : φ.target = univ := (congrArg (_ ⁻¹' ·) hτt).trans preimage_univ
  refine ⟨i.symm.trans ((φ.prod (.refl N.datum.Slice)).trans j),
    eq_univ_of_forall fun x => ⟨hit ▸ trivial, ⟨hτs ▸ trivial, trivial⟩, hjs ▸ trivial⟩,
    eq_univ_of_forall fun x => ⟨⟨hjt ▸ trivial, hφt ▸ trivial, trivial⟩, his.ge trivial⟩,
    h4.isPositive, fun _ _ _ => rfl, h4.isCovered, fun ⟨⟩ => ⟨1, fun p hp => ⟨?_, rfl⟩⟩,
      fun ⟨⟩ => ⟨1, fun p hp => ⟨?_, rfl⟩⟩⟩
  · have h6 : φ p.1 = p.1 := by rw [hφ, h1 p.1 (by linarith), sub_add_cancel]
    exact (congrArg _ (hin p (by linarith))).trans ((h5 p).trans
      ((congrArg (fun t => j (t, p.2)) h6).trans (hi p (by linarith)).symm))
  · have h6 : φ p.1 = b + p.1 := by
      rw [hφ, h2 p.1 (by linarith)]
      ring
    exact (congrArg _ (hout p (by linarith))).trans ((h5 p).trans
      ((congrArg (fun t => j (t, p.2)) h6).trans (ho p (by linarith)).symm))

end FurtherProofs.Orbifold.Bordism
