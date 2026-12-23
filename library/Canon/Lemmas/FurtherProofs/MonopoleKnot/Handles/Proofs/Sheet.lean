/-
The sheet along which the handles of a closure of a knot are cut off.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Angle
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.FirstContext

/-!
# The sheet next to the handles

The product of a circle of the torus with handles and the circle is a torus.  On it the coordinates
turn independently, and a fibre of the angle meets it in one closed curve.

## Main results

* `MonopoleKnot.IsCollapse.exists_rates`: the rates on the sheet are free.
* `MonopoleKnot.IsCollapse.exists_sheetCurve`: the curve on the sheet.
-/

noncomputable section

open Set Function Topology Filter
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {K : Canon.Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {L : _root_.Knot.Link (𝓡 3) SphereThree 1}
  {T : _root_.Knot.Tube L} {S W Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {N : Set (Circle × Circle)} {J : Circle × Circle → S}
  {Q : S × Circle → W} {Ψ : Closed T ⊕ W ≃ Z} {x : S → Circle} {C : Z → Closed T} {A : Z → ℂ}
  {ε ρ : ℝ} {h : Closed T → ℝ} {G : Closed T → ℂ} {R : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ Closed T}

/-- The values on the sheet. -/
theorem IsCollapse.apply_sheet (c : IsCollapse T φ N J Q Ψ x C A) (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (hR : ∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p)) (w b : Circle) :
    closedAngle T φ (R (C (Ψ (.inr (Q (J (w, Circle.exp (Real.pi / 2)), b)))))) = (w * b : Circle) ∧
      surfaceDual T (C (Ψ (.inr (Q (J (w, Circle.exp (Real.pi / 2)), b))))) = -b := by
  obtain ⟨q, h1, h2, h3, h4⟩ := c.apply_inr (J (w, Circle.exp (Real.pi / 2))) b
  have h5 : x (J (w, Circle.exp (Real.pi / 2))) = w := c.first_eq _ (by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp)
  rw [hR, h1, closedAngle_inr T hX hT, surfaceDual_inr_of_re_nonpos T h3, h2, h4, h5,
    Circle.coe_mul]
  exact ⟨by ring, rfl⟩

/-- On the sheet the rates of the maps to the circle are free. -/
theorem IsCollapse.exists_rates (c : IsCollapse T φ N J Q Ψ x C A) (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (H : IsSqueezedAngle T E φ ε ρ h G)
    (hR : ∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p))
    (hR' : ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 → R ((gluing T).inr q) ∉ range (gluing T).inl)
    (m : ℝ) {z : Z} (hz : A z = -1) (r s t : ℝ) : ∃ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) (fun y => (A y).im) z = r ∧
      ((narrowDual T m ∘ C) z = -1 →
        rateAlong (fun _ => v) (fun y => ((narrowDual T m ∘ C) y).im) z = s) ∧
      turnRate (fun _ => v) (G ∘ R ∘ C) z = t := by
  obtain ⟨-, h1⟩ | ⟨h1, -, h2⟩ := c.local_or z
  · have := hz.symm.trans h1.self_of_nhds
    norm_num at this
  obtain ⟨q, hq, hq'⟩ := h1.self_of_nhds
  obtain ⟨k, hk, hkv⟩ := c.exists_turnRate hX hT H hR (hq ▸ hR' q hq')
  obtain ⟨v, h3, h4, h5⟩ := h2 hz (t / k + s) (-s) (-r)
  refine ⟨v, ?_, fun h6 => ?_, ?_⟩
  · rw [rateAlong_im_eq (e := -1) (by norm_num) (by rw [hz]; norm_num), h5]
    ring
  · have h7 : narrowDual T m ∘ C =ᶠ[𝓝 z] fun y => -(surfaceDual T ∘ C) y :=
      c.contMDiff.continuous.continuousAt.eventually
        (narrowDual_eventuallyEq T m ((narrowDual_eq_neg_one_iff T m _).1 h6))
    rw [rateAlong_im_eq (e := -1) (by norm_num) (by rw [h6]; norm_num), turnRate_congr h7,
      turnRate_neg, h4]
    ring
  · rw [hkv, h3, h4]
    field_simp
    ring

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : ℕ} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) (Closed T)} {oW : Manifold.Orientation (𝓡 3) W}
  {oZ : Manifold.Orientation (𝓡 3) Z} {v₁ v₂ : FlatTorus 2 × ℝ → Z}

/-- The circle next to which the sheet lies is not taken out. -/
private theorem notMem_sheet (hJ : IsHandledTorus n N J) (w : Circle) :
    (w, Circle.exp (Real.pi / 2)) ∉ N := fun h => by
  have := (hJ.neg _ h).2.2
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two] at this
  exact this.not_gt one_pos

/-- A fibre of the angle meets the sheet in a closed curve on which the dual function has degree
one. -/
theorem IsCollapse.exists_sheetCurve (c : IsCollapse T φ N J Q Ψ x C A)
    (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (hR : ∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p))
    (hJ : IsHandledTorus n N J) (hQ : Injective Q) (hQ' : Continuous Q)
    (X : IsCrossGluing oY oW oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) (m : ℝ) (ζ : Circle) :
    ∃ β : ℝ → Z, IsClosedCurve {z | closedAngle T φ (R (C z)) = ζ ∧ A z = -1} β ∧
      InjOn β (Ico 0 1) ∧ range β = {z | closedAngle T φ (R (C z)) = ζ ∧ A z = -1} ∧
      HasDegree (narrowDual T m ∘ C) β 1 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Circle → Z, σ = fun b =>
    Ψ (.inr (Q (J (ζ * b⁻¹, Circle.exp (Real.pi / 2)), b))) := ⟨_, rfl⟩
  have hσc : Continuous σ := by
    refine hσ ▸ continuous_iff_continuousAt.2 fun b => ?_
    have h1 : Q (J (ζ * b⁻¹, Circle.exp (Real.pi / 2)), b) ∉
        range fun p => handleCollar J Q (p, 0) := by
      rintro ⟨p, hp⟩
      have h2 := hJ.injOn (hJ.notMem_torusBand _) (notMem_sheet hJ _) (Prod.ext_iff.1 (hQ hp)).1
      have h3 := lt_re_torusBand (p, 0)
      rw [h2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two] at h3
      norm_num at h3
    refine (X.isLocalDiffeomorphAt_inr _ h1).contMDiffAt.continuousAt.comp
      (f := fun b => Q (J (ζ * b⁻¹, Circle.exp (Real.pi / 2)), b)) (hQ'.continuousAt.comp
        (ContinuousAt.prodMk (ContinuousAt.comp (g := J)
          (hJ.isLocalDiffeomorphAt _ (notMem_sheet hJ _)).contMDiffAt.continuousAt
          (by fun_prop)) continuousAt_id))
  have hσi : Injective σ := fun b b' h => by
    rw [hσ] at h
    exact (Prod.ext_iff.1 (hQ (Sum.inr_injective (Ψ.injective h)))).2
  have hσr : range σ = {z | closedAngle T φ (R (C z)) = ζ ∧ A z = -1} := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨?_, (c.sheet_iff _).2 ⟨_, b, congrFun hσ b⟩⟩
      rw [hσ, (c.apply_sheet hX hT hR _ _).1, inv_mul_cancel_right]
    · rintro ⟨h1, h2⟩
      obtain ⟨w, b, rfl⟩ := (c.sheet_iff z).1 h2
      refine ⟨b, ?_⟩
      rw [(c.apply_sheet hX hT hR _ _).1] at h1
      simp only [hσ, ← Circle.ext h1, mul_inv_cancel_right]
  refine ⟨fun t => σ (Circle.exp (2 * Real.pi * t)), ⟨hσc.comp (by fun_prop), fun t => ?_,
    fun t => hσr ▸ mem_range_self _⟩, fun s hs t ht h => ?_, ?_,
    fun t => t + narrowAngle m (-Circle.exp (2 * Real.pi * t)) / (2 * Real.pi), ?_, fun t => ?_,
    fun t => ?_⟩
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hσi h)
    have h2 : s = t + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)
    have h3 : k < 1 := by exact_mod_cast (by linarith [hs.2, ht.1] : (k : ℝ) < 1)
    have h4 : -1 < k := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < k)
    obtain rfl : k = 0 := by omega
    simpa using h2
  · rw [← hσr]
    refine Surjective.range_comp (f := fun t : ℝ => Circle.exp (2 * Real.pi * t))
      (fun b => ⟨Complex.arg b / (2 * Real.pi), ?_⟩) σ
    simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  · exact continuous_id.add ((contDiff_narrowAngle.continuous.comp (by fun_prop)).div_const _)
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, Int.cast_one]
    ring
  · rw [comp_apply, narrowDual, narrow, hσ, (c.apply_sheet hX hT hR _ _).2, mul_neg, neg_neg,
      Circle.coe_exp, ← Complex.exp_add]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring

end FurtherProofs.MonopoleKnot
