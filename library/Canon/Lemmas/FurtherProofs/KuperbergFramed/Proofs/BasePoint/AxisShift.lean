/-
An isotopy which moves a strand of a circle over a point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.Shift
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Shifts in charts of a surface

In a chart of a surface there is an isotopy of the manifold which keeps the surface and moves any
point of the first axis to any other one.

## Main results

* `exists_lineShift`: the isotopy.
* `exists_axisShift`: it moves the second axis over a point of the first one.
-/

open Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A shift along the first axis** of a chart of a surface, which keeps the surface and moves the
point `b` of the axis to the point `b'`. -/
theorem exists_lineShift (hψ : IsSurfaceChart o h ψ) (b b' : ℝ) :
    ∃ (Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (X : ℝ × ℂ → ℝ) (R : ℝ), 0 < R ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x)) ∧ (∀ t, ∀ x ∉ ψ '' closedBall 0 R, Ψ t x = x) ∧
      (∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p)) ∧ ContDiff ℝ ∞ X ∧
      (∀ t z, Ψ t (ψ (planePoint z)) = ψ (planePoint ⟨X (t, z), z.im⟩)) ∧
      (∀ t z, R ≤ ‖z‖ → X (t, z) = z.re) ∧ Ψ 1 (ψ (planePoint b)) = ψ (planePoint b') := by
  wlog hb : b ≤ b' generalizing b b'
  · obtain ⟨Ψ, X, R, hR, hΨ, h0, hadd, hfix, hsign, hX, hΨX, hXR, hbb⟩ :=
      this b' b (le_of_not_ge hb)
    refine ⟨fun t => Ψ (-t), fun p => X (-p.1, p.2), R, hR,
      hΨ.comp (((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd), fun x => ?_, fun s t x => ?_, fun t => hfix _,
      fun t => hsign _, hX.comp (contDiff_fst.neg.prodMk contDiff_snd), fun t => hΨX _,
      fun t => hXR (-t), ?_⟩
    · exact (congrArg (fun t => Ψ t x) neg_zero).trans (h0 x)
    · exact (congrArg (fun t => Ψ t x) (neg_add s t)).trans (hadd _ _ x)
    · rw [← hbb]
      exact (hadd _ _ _).symm.trans ((congrArg (fun t => Ψ t _) (neg_add_cancel 1)).trans (h0 _))
  obtain ⟨R, X, Ψ, hX, hR, hXb, hΨ, h0, hadd, hΨψ, hfix⟩ :=
    exists_shift (hψ.2.2.1.isLocalDiffeomorph hψ.1) hψ.2.1 hb
  have hRR : closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ⊆ closedBall 0 (|R| + 1) :=
    closedBall_subset_closedBall (by linarith [le_abs_self R])
  refine ⟨Ψ, fun p => X (p.1, planePoint p.2), |R| + 1, by positivity, hΨ, h0, hadd,
    fun t x hx => hfix t x fun h => hx (image_mono hRR h), fun t p => ?_,
    hX.comp (contDiff_fst.prodMk (planePoint.contDiff.comp contDiff_snd)), fun t z => hΨψ t _,
    fun t z hz => hR t _ ?_, ?_⟩
  · by_cases hp : p ∈ ψ '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hp
      rw [hΨψ, hψ.2.2.2, hψ.2.2.2]
      rfl
    · rw [hfix t p hp]
  · rw [norm_planePoint]
    linarith [le_abs_self R]
  · refine (hΨψ 1 _).trans (congrArg ψ ?_)
    ext i
    fin_cases i
    · exact hXb
    · rfl
    · rfl

/-- **A shift in a chart of a surface** which keeps the surface and moves the point `b` of the first
axis to a point `b' > 0`. Its inverse moves the second axis over the point `b`. -/
theorem exists_axisShift (hψ : IsSurfaceChart o h ψ) {b b' : ℝ} (hb' : 0 < b') :
    ∃ (Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (X : ℝ → ℝ) (R : ℝ), 0 < R ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x)) ∧ (∀ t, ∀ x ∉ ψ '' closedBall 0 R, Ψ t x = x) ∧
      (∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p)) ∧
      (∀ t x : ℝ, ∃ x' : ℝ, Ψ t (ψ (planePoint x)) = ψ (planePoint x')) ∧
      Ψ 1 (ψ (planePoint b)) = ψ (planePoint b') ∧ ContDiff ℝ ∞ X ∧
      (∀ y : ℝ, Ψ (-1) (ψ (planePoint ⟨0, y⟩)) = ψ (planePoint ⟨X y, y⟩)) ∧
      (∀ y, R ≤ |y| → X y = 0) ∧ X 0 < b := by
  obtain ⟨Ψ, X, R, hR, hΨ, h0, hadd, hfix, hsign, hX, hΨX, hXR, hbb⟩ := exists_lineShift hψ b b'
  have hinj : ∀ {z w : ℂ}, ψ (planePoint z) = ψ (planePoint w) → z = w := fun {z w} e => by
    have h1 := hψ.2.1 e
    exact Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1)
  -- the shift of the first axis is increasing
  have hmono : StrictMono fun x : ℝ => X (-1, x) := by
    refine (Continuous.strictMono_of_inj (hX.continuous.comp
      (continuous_const.prodMk Complex.continuous_ofReal)) fun x y e => ?_).resolve_right
      fun hanti => ?_
    · refine Complex.ofReal_injective (hinj ((Ψ (-1)).injective (?_ : Ψ (-1) _ = Ψ (-1) _)))
      rw [hΨX, hΨX, Complex.ofReal_im, Complex.ofReal_im]
      exact congrArg (fun r : ℝ => ψ (planePoint ⟨r, 0⟩)) e
    · have h1 : X (-1, ((R + 1 : ℝ) : ℂ)) < X (-1, (R : ℂ)) := hanti (by linarith : R < R + 1)
      have h2 : ∀ x : ℝ, R ≤ x → X (-1, x) = x := fun x hx => by
        refine (hXR (-1) _ ?_).trans (Complex.ofReal_re x)
        rw [Complex.norm_real]
        exact hx.trans (le_abs_self x)
      rw [h2 _ le_rfl, h2 (R + 1) (by linarith)] at h1
      linarith
  have himag : ∀ y : ℝ, (⟨0, y⟩ : ℂ) = y * Complex.I := fun y => Complex.ext (by simp) (by simp)
  refine ⟨Ψ, fun y => X (-1, ⟨0, y⟩), R, hR, hΨ, h0, hadd, hfix, hsign, fun t x => ⟨_, hΨX t x⟩,
    hbb, ?_, fun y => hΨX _ _, fun y hy => ?_, ?_⟩
  · simp only [himag]
    exact hX.comp (contDiff_const.prodMk (Complex.ofRealCLM.contDiff.mul contDiff_const))
  · refine hXR (-1) _ ?_
    rwa [himag, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  · have h1 : X (-1, (b' : ℂ)) = b := by
      have h2 : Ψ (-1) (ψ (planePoint b')) = ψ (planePoint b) := by
        rw [← hbb, ← hadd, neg_add_cancel, h0]
      rw [hΨX] at h2
      exact congrArg Complex.re (hinj h2)
    have h2 : X (-1, ((0 : ℝ) : ℂ)) < X (-1, (b' : ℂ)) := hmono hb'
    rwa [h1] at h2

end FurtherProofs.KuperbergFramed
