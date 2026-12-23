/-
Short rectangles of a band about an arc of its circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BandGraphs
import Canon.Lemmas.FloerAnalysis.SpinClass.TurnLog

/-!
# Rectangles about arcs

An arc of a circle shorter than the circle is covered by a rectangle of its band of less than a
whole turn, which is off a closed set missing the arc as soon as the band is thin.

## Main results

* `FloerTheory.NegativeDefinite.exists_preimage_interval`: arcs in the angles of the band.
* `FloerTheory.NegativeDefinite.exists_arc_rect`: the rectangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **Arcs in another angle.**  A continuous injective lift of a circle map of degree `± 1`
takes some interval shorter than a turn into a given one. -/
theorem exists_preimage_interval {T : ℝ → ℝ} (hT : Continuous T) (hi : Injective T) {ρ : ℤ}
    (hρ : ρ = 1 ∨ ρ = -1) (hper : ∀ θ, T (θ + 2 * π) = T θ + ρ * (2 * π)) {s t : ℝ}
    (hst : |s - t| < 2 * π) :
    ∃ u v, T u = s ∧ T v = t ∧ |u - v| < 2 * π ∧ MapsTo T (uIcc u v) (uIcc s t) := by
  have hk : ∀ k : ℤ, T (k * (2 * π)) = T 0 + ρ * k * (2 * π) := fun k => by
    have hp : Periodic (fun θ => T θ - ρ * θ) (2 * π) := fun θ => by
      simp only [hper θ]
      ring
    have h := hp.int_mul k 0
    simp only [zero_add, mul_zero, sub_zero] at h
    linear_combination h
  have hsurj : ∀ y, ∃ u, T u = y := fun y => by
    obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℤ, T 0 + n * (2 * π) ≤ y ∧ y ≤ T 0 + (n + 1) * (2 * π) := by
      refine ⟨⌊(y - T 0) / (2 * π)⌋, ?_, ?_⟩
      · have := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((y - T 0) / (2 * π)))
        linarith
      · have := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((y - T 0) / (2 * π)))
        linarith
    have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
    have h₁ : T ((ρ * n : ℤ) * (2 * π)) = T 0 + n * (2 * π) := by
      rw [hk]
      push_cast
      linear_combination (n * (2 * π)) * hρ2
    have h₂ : T ((ρ * (n + 1) : ℤ) * (2 * π)) = T 0 + (n + 1) * (2 * π) := by
      rw [hk]
      push_cast
      linear_combination ((n + 1) * (2 * π)) * hρ2
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hT.continuousOn
      (show y ∈ uIcc (T ((ρ * n : ℤ) * (2 * π))) (T ((ρ * (n + 1) : ℤ) * (2 * π))) by
        rw [h₁, h₂]
        exact Icc_subset_uIcc ⟨hn₁, hn₂⟩)
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hsurj s
  obtain ⟨v, hv⟩ := hsurj t
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · by_contra! h
    obtain ⟨hst₁, hst₂⟩ := abs_lt.1 hst
    rcases hT.strictMono_of_inj hi with hm | hm
    · have hρ1 : ρ = 1 := hρ.resolve_right fun e => by
        have h1 := hper 0
        have h2 := hm (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
        rw [e] at h1
        push_cast at h1
        linarith [Real.two_pi_pos]
      subst hρ1
      rcases le_abs.1 h with h' | h'
      · have := hm.monotone (show v + 2 * π ≤ u by linarith)
        rw [hper] at this
        push_cast at this
        linarith
      · have := hm.monotone (show u + 2 * π ≤ v by linarith)
        rw [hper] at this
        push_cast at this
        linarith
    · have hρ1 : ρ = -1 := hρ.resolve_left fun e => by
        have h1 := hper 0
        have h2 := hm (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
        rw [e] at h1
        push_cast at h1
        linarith [Real.two_pi_pos]
      subst hρ1
      rcases le_abs.1 h with h' | h'
      · have := hm.antitone (show v + 2 * π ≤ u by linarith)
        rw [hper] at this
        push_cast at this
        linarith
      · have := hm.antitone (show u + 2 * π ≤ v by linarith)
        rw [hper] at this
        push_cast at this
        linarith
  · rw [← hu, ← hv]
    rcases hT.strictMono_of_inj hi with hm | hm
    · exact fun θ hθ => hm.monotone.image_uIcc_subset (mem_image_of_mem T hθ)
    · exact fun θ hθ => hm.antitone.image_uIcc_subset (mem_image_of_mem T hθ)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The rectangle about an arc.**  The two ends of an arc are centres of the band's angles, and
one rectangle about both misses a closed set off the arc when the band is thin. -/
theorem exists_arc_rect (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hwc : Continuous fun p => L (ι p) (w (ι p))) (hC : ∀ j, IsCompact (F.circle j))
    (hne : ∀ j, (F.circle j).Nonempty) (B : F.Bands L) (i : Fin g) {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Circle → S} (hinj : Injective a)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a (Circle.exp φ))
    (hv : ∀ s, HeegaardFloer.velocity a s ≠ 0) (hcirc : range (fun s => ι (a s)) = F.circle i)
    {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) (haΓ : ∀ t, a (Circle.exp t) = Γ (t, 0)) {ξ : ℤ}
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1)))
    {Q : Set M} (hQ : IsClosed Q) {s t : ℝ} (hst : |s - t| < 2 * π)
    (hoff : ∀ θ ∈ uIcc s t, ι (a (Circle.exp θ)) ∉ Q) :
    ∃ θx θy θm r η ε₀ : ℝ, B.param i (0, θx) = ι (a (Circle.exp s)) ∧
      B.param i (0, θy) = ι (a (Circle.exp t)) ∧ 0 < η ∧ |θx - θm| + η ≤ r ∧
      |θy - θm| + η ≤ r ∧ r < π ∧ 0 < ε₀ ∧
      ∀ δ θ, |δ| ≤ ε₀ → |θ - θm| ≤ r → B.param i (δ, θ) ∉ Q := by
  obtain ⟨ρ, ε₁, T, D, hρ, hε₁0, hε₁, hTc, -, hg⟩ := B.exists_graph_coordinates hι hemb hdι hrange
    hLc hLi hwc i hτ hsign hinj hc hv hcirc hΓ (f := fun _ => 0) (differentiable_const 0)
    (fun _ => rfl) (fun _ => by norm_num) haΓ hξ
  have h0 : |(0 : ℝ)| ≤ ε₁ := by simpa using hε₁0.le
  -- on the circle the height vanishes
  have hp : ∀ θ, B.param i (0, θ) = ι (a (Circle.exp (T (0, θ)))) := fun θ => by
    obtain ⟨-, -, hpar, hD, -, -⟩ := hg 0 θ h0
    have hmem : B.param i (0, θ) ∈ F.circle i :=
      (B.mem_circle_iff_param hC hne).2
        ⟨θ, rfl⟩
    obtain ⟨u, hu⟩ := hcirc.ge hmem
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
    have hu' : ι (a (Circle.exp φ)) = B.param i (0, θ) := hu
    rw [← hpar, haΓ] at hu'
    obtain ⟨h2, -⟩ := hΓ.injective _ _ (by simp)
      (show |(0 : ℝ) + D (0, θ)| < 1 by rw [zero_add]; linarith) (hemb.injective hu')
    simp only [zero_add] at h2
    rw [← hpar, haΓ, ← h2, add_zero]
  have hTc' : Continuous fun θ => T (0, θ) := hTc.comp_continuous
    (continuous_const.prodMk continuous_id) fun θ => ⟨abs_le.1 h0, mem_univ _⟩
  have hTi : Injective fun θ => T (0, θ) := fun θ θ' e => by
    have e' : B.param i (0, θ) = B.param i (0, θ') := by
      rw [hp, hp]; exact congrArg (fun x => ι (a (Circle.exp x))) e
    obtain ⟨-, n, hn⟩ := cylPoint_eq_iff (B.isRadius i).1.ne'
      (B.inj i 0 θ 0 θ' (by simpa using (B.ε_pos i).le) (by simpa using (B.ε_pos i).le) e')
    have hper : Periodic (fun x => T (0, x) - ρ * x) (2 * π) := fun x => by
      simp only [(hg 0 x h0).1]
      ring
    have h1 := hper.int_mul n θ
    simp only [← hn] at h1
    have hρn : (ρ : ℝ) * (n * (2 * π)) = 0 := by
      rw [hn] at h1
      simp only at e
      rw [hn] at e
      linear_combination (e + h1) * (-1)
    rcases hρ with rfl | rfl <;> simpa [hn, Real.pi_ne_zero] using hρn
  obtain ⟨u, v, hu, hv', huv, hmaps⟩ := exists_preimage_interval hTc' hTi hρ
    (fun θ => (hg 0 θ h0).1) hst
  set m := (u + v) / 2
  set r₀ := |u - v| / 2
  have hm : ∀ θ, |θ - m| ≤ r₀ → θ ∈ uIcc u v := fun θ hθ => by
    rw [mem_uIcc]
    obtain ⟨h1, h2⟩ := abs_le.1 hθ
    rcases abs_cases (u - v) with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [m, r₀, e] at h1 h2 <;>
      [right; left] <;> constructor <;> linarith
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), ∀ x ∈ Icc (-1 : ℝ) 1,
      B.param i (q.2, m + x * (r₀ + q.1)) ∉ Q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => B.param i (z.1.2, m + z.2 * (r₀ + z.1.1)))
        ((0, 0), x) :=
      ((B.continuousOn_param i).continuousAt
        (prod_mem_nhds (Icc_mem_nhds (by linarith [B.ε_pos i]) (B.ε_pos i)) univ_mem)).comp
        (f := fun z : (ℝ × ℝ) × ℝ => (z.1.2, m + z.2 * (r₀ + z.1.1))) (by fun_prop)
    refine hc.eventually_mem (hQ.isOpen_compl.mem_nhds ?_)
    show B.param i (0, m + x * (r₀ + 0)) ∉ Q
    rw [hp]
    refine hoff _ (hmaps (hm _ ?_))
    rw [add_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r₀)]
    exact mul_le_of_le_one_left (by positivity) (abs_le.2 hx)
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hr₀ : r₀ < π := by simp only [r₀]; linarith
  set η := min (ρ' / 2) ((π - r₀) / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨u, v, m, r₀ + η, η, ρ' / 2, by rw [hp, hu], by rw [hp, hv'], hη, ?_, ?_,
    by linarith [min_le_right (ρ' / 2) ((π - r₀) / 2)], by linarith, fun δ θ hδ hθ => ?_⟩
  · refine add_le_add_left (le_of_eq ?_) _
    simp only [m, r₀]
    rw [show u - (u + v) / 2 = (u - v) / 2 by ring, abs_div, abs_two]
  · refine add_le_add_left (le_of_eq ?_) _
    simp only [m, r₀]
    rw [show v - (u + v) / 2 = -((u - v) / 2) by ring, abs_neg, abs_div, abs_two]
  · have hpos : 0 < r₀ + η := add_pos_of_nonneg_of_pos (by positivity) hη
    have hx : (θ - m) / (r₀ + η) ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (by rwa [abs_div, abs_of_pos hpos, div_le_one hpos])
    have h := hball (y := (η, δ)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hη]
      exact max_lt (by linarith [min_le_left (ρ' / 2) ((π - r₀) / 2)]) (by linarith)) _ hx
    simpa [div_mul_cancel₀ _ hpos.ne'] using h

end FloerTheory.NegativeDefinite

end
