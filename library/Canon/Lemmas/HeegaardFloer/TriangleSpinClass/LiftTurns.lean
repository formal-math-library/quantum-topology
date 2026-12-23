/-
Turns against the fields of a tuple, read from a lift.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.LiftField
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TurnChange

/-!
# Turns against the fields of a tuple

The fields of a moving tuple have the normal coordinate `1` against a lift to spinors.  So along a
closed curve, pushed off the tuple, another field turns against them as often as its normal
coordinate.

## Main results

* `FloerAnalysis.TriangleSpinClass.IsTupleField.isPushedTurn_of_winds`: one push suffices.
* `FloerAnalysis.TriangleSpinClass.IsTupleField.exists_isPushedTurn`: the turns.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer PoleDegree
open FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.SpinClass
open FloerAnalysis.SpinPairing

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {V : S → ℂ}
  {Φ : ℝ → S → S} {a : Fin g → Circle → S} {z : S} {q : ℝ → Fin g → S} {Y : ℝ → S → ℂ} {t r₀ : ℝ}
  {γ : Circle → S} {n : ℤ}

/-- The turns along a closed curve are the same for all small pushes. -/
theorem IsTupleField.isPushedTurn_of_winds (hY : IsTupleField V Φ a z q Y)
    (hV : IsContinuousField V) (hΦ : IsPush Φ V) (ht : t ∈ Icc (0 : ℝ) 1) (hγ : Continuous γ)
    (hr₀ : 0 < r₀) (hr : ∀ r ∈ Ioc 0 r₀, ∀ s,
      Φ r (γ s) ∉ insert z (range (q t)) ∧ V (Φ r (γ s)) ≠ 0)
    (h : Winds (fun θ => V (Φ r₀ (γ (Circle.exp θ))) / Y t (Φ r₀ (γ (Circle.exp θ)))) n) :
    IsPushedTurn V Φ (Y t) γ n := by
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr'
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) * r₀ + τ * r ∈ Ioc 0 r₀ := fun τ hτ =>
    convex_Ioc 0 r₀ (right_mem_Ioc.2 hr₀) hr' (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have hη : Continuous fun x : ℝ × ℝ => Φ ((1 - x.1) * r₀ + x.1 * r) (γ (Circle.exp x.2)) :=
    hΦ.continuous.comp ((by fun_prop : Continuous fun x : ℝ × ℝ => (1 - x.1) * r₀ + x.1 * r).prodMk
      (hγ.comp (Circle.exp.continuous.comp continuous_snd)))
  have key := winds_of_homotopy (G := fun τ θ =>
    V (Φ ((1 - τ) * r₀ + τ * r) (γ (Circle.exp θ))) /
      Y t (Φ ((1 - τ) * r₀ + τ * r) (γ (Circle.exp θ))))
    ((hY.continuousOn_div_field hV).comp (continuous_const.prodMk hη).continuousOn
      fun x hx => ⟨ht, (hr _ (hmem x.1 hx.1) _).1⟩)
    (fun τ hτ θ => div_ne_zero (hr _ (hmem τ hτ) _).2 (hY.ne_zero t ht _ (hr _ (hmem τ hτ) _).1))
    (fun τ hτ θ => by simp only [Circle.periodic_exp θ]) (by simpa using h)
  simpa using key

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **The turns against the fields of a tuple** along a pushed closed curve are those of the normal
coordinate. -/
theorem IsTupleField.exists_isPushedTurn (hY : IsTupleField V Φ a z q Y)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    (hV : IsContinuousField V) (hΦ : IsPush Φ V) (ht : t ∈ Icc (0 : ℝ) 1) (hγ : Continuous γ)
    (hr₀ : 0 < r₀) (hr : ∀ r ∈ Ioc 0 r₀, ∀ s,
      Φ r (γ s) ∉ insert z (range (q t)) ∧ V (Φ r (γ s)) ≠ 0) {s : M → ℂ × ℂ}
    (hs : Continuous fun x => s (ι (Φ r₀ (γ x))))
    (hsp : ∀ x, IsSpinor (L (ι (Φ r₀ (γ x))) (w (ι (Φ r₀ (γ x))))) (s (ι (Φ r₀ (γ x)))) ∧
      s (ι (Φ r₀ (γ x))) ≠ 0)
    (hY1 : ∀ x, normal (s (ι (Φ r₀ (γ x))))
      (surfaceVel ι L (Φ r₀ (γ x)) (Y t (Φ r₀ (γ x)))) = 1) :
    ∃ n : ℤ, Winds (fun θ => normal (s (ι (Φ r₀ (γ (Circle.exp θ)))))
      (surfaceVel ι L (Φ r₀ (γ (Circle.exp θ))) (V (Φ r₀ (γ (Circle.exp θ)))))) n ∧
      IsPushedTurn V Φ (Y t) γ n := by
  have hη : Continuous fun θ => Φ r₀ (γ (Circle.exp θ)) :=
    hΦ.continuous.comp (continuous_const.prodMk (hγ.comp Circle.exp.continuous))
  have hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < ((1 : ℤ) : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u := fun p₀ u hu => by
    simpa using hsign p₀ u hu
  have h0 : ∀ p, surfaceVel ι L p 0 = 0 := fun p => by
    simpa using surfaceVel_smul (ι := ι) (L := L) p 0 0
  obtain ⟨n, hn⟩ := exists_winds (g := fun θ => normal (s (ι (Φ r₀ (γ (Circle.exp θ)))))
      (surfaceVel ι L (Φ r₀ (γ (Circle.exp θ))) (V (Φ r₀ (γ (Circle.exp θ))))))
    (Continuous.comp (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun θ => (s (ι (Φ r₀ (γ (Circle.exp θ)))),
        surfaceVel ι L (Φ r₀ (γ (Circle.exp θ))) (V (Φ r₀ (γ (Circle.exp θ)))))) continuous_normal
      ((hs.comp Circle.exp.continuous).prodMk (continuousOn_univ.1 (continuousOn_surfaceVel hι hLc
        hη.continuousOn fun p₀ => (hV _ (IsManifold.chart_mem_maximalAtlas p₀)).comp
          hη.continuousOn fun θ hθ => hθ.2))))
    (fun θ e => (hr r₀ (right_mem_Ioc.2 hr₀) _).2
      (normal_surfaceVel_injective hι hsign' (hsp (Circle.exp θ)) (e.trans (by
        simp [h0, normal_eq]))))
    (fun θ => by simp only [Circle.periodic_exp θ])
  exact ⟨n, hn, hY.isPushedTurn_of_winds hV hΦ ht hγ hr₀ hr (winds_div_of_normal_field hι hdι hLc
    hLi hsign hV hη (fun θ => by simp only [Circle.periodic_exp θ])
    (hs.comp Circle.exp.continuous) (fun θ => hsp _) (fun θ => hY1 _) hn)⟩

end FloerAnalysis.TriangleSpinClass

end
