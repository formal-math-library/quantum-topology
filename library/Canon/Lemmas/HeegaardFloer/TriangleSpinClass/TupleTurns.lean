/-
Fields of a moving tuple from their turns at one time.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.PushedIndex
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleDiscs
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleField

/-!
# Fields of a moving tuple from their turns at one time

The turns of a field against fields without zeros off a moving tuple do not depend on the time, nor
on the size of the push.  So they need to be known only at one time and for one push to each side.

## Main results

* `FloerAnalysis.TriangleSpinClass.isTupleField_of_turns`: the criterion.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily PoleDegree
open FloerAnalysis.TransverseField FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- Circles pushed a little stay off a point off the circles and off the zeros of the field, and
they leave the circles. -/
theorem eventually_forall_push {a : Fin g → Circle → S} (ha : IsCurveFamily a) {V : S → ℂ}
    (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    {z : S} (hz : ∀ i, z ∉ range (a i)) :
    ∀ᶠ r₀ : ℝ in 𝓝[>] 0, ∀ r, |r| ≤ r₀ → ∀ i s,
      Φ r (a i s) ≠ z ∧ V (Φ r (a i s)) ≠ 0 ∧ (r ≠ 0 → ∀ j s', Φ r (a i s) ≠ a j s') := by
  obtain ⟨ε, hε, hsep⟩ := hΦ.exists_separation ha hPa
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ (univ : Set Circle),
      Φ r (a i s) ≠ z ∧ V (Φ r (a i s)) ≠ 0 :=
    eventually_all.2 fun i => isCompact_univ.eventually_forall_of_forall_eventually fun s _ => by
      have hc : Continuous fun x : ℝ × Circle => Φ x.1 (a i x.2) :=
        hΦ.continuous.comp (continuous_fst.prodMk ((ha.continuous i).comp continuous_snd))
      refine hc.continuousAt.eventually ((isOpen_ne.inter (isOpen_ne_zero hV)).mem_nhds ?_)
      simp only [hΦ.apply_zero]
      exact ⟨fun e => hz i ⟨s, e⟩, hPa.ne_zero i s⟩
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1 hnear
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hδ)] with r₀ hr₀ r hr i s
  have hrm := hr.trans_lt hr₀.2
  obtain ⟨h1, h2⟩ := hδr (y := r) (by simpa using hrm.trans_le (min_le_right _ _)) i s trivial
  refine ⟨h1, h2, fun h0 j s' e => ?_⟩
  exact hsep r 0 (hrm.trans_le (min_le_left _ _)) (by simpa using hε) (by simp) (fun h => h0 h.1)
    i j s s' (by rw [hΦ.apply_zero, e])

/-- **Fields of a tuple from their turns at one time.** -/
theorem isTupleField_of_turns {a : Fin g → Circle → S} (ha : IsCurveFamily a) {V : S → ℂ}
    (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    {z : S} {v : Fin g → ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : ∀ r, |r| ≤ r₀ → ∀ i s,
      Φ r (a i s) ≠ z ∧ V (Φ r (a i s)) ≠ 0 ∧ (r ≠ 0 → ∀ j s', Φ r (a i s) ≠ a j s'))
    {Y : S × unitInterval → ℂ}
    (hY : ContinuousVectorOn Prod.fst Y
      {x | x.1 ∉ insert z (range fun k => a k (Circle.exp (v k x.2)))})
    (hY0 : ∀ x : S × unitInterval, x.1 ∉ insert z (range fun k => a k (Circle.exp (v k x.2))) →
      Y x ≠ 0)
    (h : ∀ i, ∀ d : ℤ, d = 1 ∨ d = -1 → Winds (fun θ => V (Φ (d * r₀) (a i (Circle.exp θ))) /
      Y (Φ (d * r₀) (a i (Circle.exp θ)), 0)) (-d)) :
    IsTupleField V Φ a z (fun t k => a k (Circle.exp (v k t)))
      fun t p => Y (p, projIcc 0 1 zero_le_one t) := by
  have hoff : ∀ r, |r| ≤ r₀ → r ≠ 0 → ∀ i s (t : ℝ),
      Φ r (a i s) ∉ insert z (range fun k => a k (Circle.exp (v k t))) := by
    rintro r hr' h0 i s t (e | ⟨k, e⟩)
    · exact (hr r hr' i s).1 e
    · exact (hr r hr' i s).2.2 h0 k _ e.symm
  have hturn : ∀ i, ∀ d : ℤ, d = 1 ∨ d = -1 → ∀ r ∈ Ioc 0 r₀, ∀ t : unitInterval,
      Winds (fun θ => V (Φ (d * r) (a i (Circle.exp θ))) /
        Y (Φ (d * r) (a i (Circle.exp θ)), t)) (-d) := by
    intro i d hd r hrr t
    let Q : ℝ × ℝ → S × unitInterval := fun x =>
      (Φ (d * (r₀ + x.1 * (r - r₀))) (a i (Circle.exp x.2)), projIcc 0 1 zero_le_one (x.1 * t))
    have hQ : Continuous Q := (hΦ.continuous.comp ((by fun_prop : Continuous fun x : ℝ × ℝ =>
      (d : ℝ) * (r₀ + x.1 * (r - r₀))).prodMk (((ha.continuous i).comp Circle.exp.continuous).comp
        continuous_snd))).prodMk (continuous_projIcc.comp (by fun_prop))
    have hQr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r₀ + τ * (r - r₀) ∧ r₀ + τ * (r - r₀) ≤ r₀ := fun τ hτ => by
      have h1 := hrr.1
      have h2 := hrr.2
      constructor
      · nlinarith [hτ.1, hτ.2]
      · nlinarith [hτ.1, hτ.2]
    have hd0 : (d : ℝ) ≠ 0 ∧ |(d : ℝ)| = 1 := by rcases hd with rfl | rfl <;> norm_num
    have hb : ∀ τ ∈ Icc (0 : ℝ) 1, |d * (r₀ + τ * (r - r₀))| ≤ r₀ ∧ d * (r₀ + τ * (r - r₀)) ≠ 0 :=
      fun τ hτ => by
        rw [abs_mul, hd0.2, one_mul, abs_of_pos (hQr τ hτ).1]
        exact ⟨(hQr τ hτ).2, mul_ne_zero hd0.1 (hQr τ hτ).1.ne'⟩
    have hQo : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (Q x).1 ∉ insert z (range fun k => a k (Circle.exp (v k (Q x).2))) := fun x hx =>
      hoff _ (hb _ hx.1).1 (hb _ hx.1).2 i _ _
    have := winds_of_homotopy (G := fun τ θ => V (Q (τ, θ)).1 / Y (Q (τ, θ)))
      (ContinuousVectorOn.div (b := fun x => (Q x).1) (U := fun x => V (Q x).1)
        (V := fun x => Y (Q x)) (continuous_fst.comp hQ).continuousOn
        (fun φ hφ => (hV φ hφ).comp (continuous_fst.comp hQ).continuousOn fun x hx => hx.2)
        (hY.comp hQ.continuousOn hQo) fun x hx => hY0 _ (hQo x hx))
      (fun τ hτ θ => div_ne_zero (hr _ (hb τ hτ).1 i _).2.1 (hY0 _ (hQo (τ, θ) ⟨hτ, trivial⟩)))
      (fun τ hτ θ => by simp only [Q, Circle.periodic_exp θ]) (n := -d) (by
        simpa [Q] using h i d hd)
    simpa [Q] using this
  have hproj : ∀ t ∈ Icc (0 : ℝ) 1, ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t :=
    fun t ht => congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hYt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ insert z (range fun k => a k (Circle.exp (v k t))),
      p ∉ insert z (range fun k => a k (Circle.exp
        (v k (projIcc 0 1 zero_le_one t : unitInterval)))) := fun t ht p hp => by
    rwa [hproj t ht]
  refine ⟨fun φ hφ => (hY φ hφ).comp (f := fun x : ℝ × S => (x.2, projIcc 0 1 zero_le_one x.1))
      (continuous_snd.prodMk (continuous_projIcc.comp continuous_fst)).continuousOn
      fun x hx => ⟨hYt _ hx.1 _ hx.2.2, hx.2.1⟩,
    fun t ht p hp => hY0 _ (hYt t ht p hp), fun t ht k => ?_, fun t _ k => ?_⟩
  · set q := a k (Circle.exp (v k t))
    set O : Set S := {p | p ∉ insert z (range fun k => a k (Circle.exp (v k t)))}
    have hO : O ∪ {q} ∈ 𝓝 q := by
      have hf : (insert z (range fun k => a k (Circle.exp (v k t))) \ {q}).Finite :=
        ((finite_range _).insert z).sdiff
      filter_upwards [hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with p hp
      exact or_iff_not_imp_right.2 fun h1 h2 => hp ⟨h2, h1⟩
    refine eventually_winds_of_pushed hV hΦ (ha.contMDiff k) (θ₀ := v k t) (O := O)
      (by simpa using hPa k (Circle.exp (v k t))) hO
      (hY.comp (g := fun p : S => (p, projIcc 0 1 zero_le_one t)) (by fun_prop)
        fun p hp => hYt t ht p hp) (fun p hp => hY0 _ (hYt t ht p hp)) hr₀ (fun r θ hr' h0 => ?_)
      (m₁ := -1) (m₂ := 1) ?_ ?_
    · refine ⟨?_, (hr r hr' k _).2.1⟩
      by_cases hr0 : r = 0
      · subst hr0
        rw [hΦ.apply_zero]
        rintro (e | ⟨j, e⟩)
        · exact (hr 0 hr' k _).1 (by rw [hΦ.apply_zero, e])
        · by_cases hjk : j = k
          · subst hjk
            exact h0 rfl (ha.injective j e).symm
          · exact disjoint_left.1 (ha.disjoint hjk) ⟨_, rfl⟩ ⟨_, e.symm⟩
      · exact hoff r hr' hr0 k _ t
    · simpa using hturn k 1 (.inl rfl) r₀ ⟨hr₀, le_rfl⟩ (projIcc 0 1 zero_le_one t)
    · simpa using hturn k (-1) (.inr rfl) r₀ ⟨hr₀, le_rfl⟩ (projIcc 0 1 zero_le_one t)
  · filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr'
    simpa using hturn k 1 (.inl rfl) r hr' (projIcc 0 1 zero_le_one t)

end FloerAnalysis.TriangleSpinClass

end
