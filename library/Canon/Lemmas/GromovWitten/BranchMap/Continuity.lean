/-
The power sums of the branch divisor are continuous over the model families.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Canon.Lemmas.GromovWitten.BranchMap.Laws
import Canon.Lemmas.GromovWitten.BranchMap.ModelPowerSum
import Canon.Lemmas.GromovWitten.Functions.Continuity
import Canon.Lemmas.GromovWitten.Functions.PolarParts

/-!
# Continuity of the branch divisor

When model curves, polar parts and functions with these polar parts converge, the power sums of
their branch divisors converge, also where nodes appear and where poles vanish in the limit.

## Main results

* `GromovWitten.tendsto_powerSum_branchDivisor`.
* `GromovWitten.tendsto_centredPowerSum_branchDivisor`: no condition on constants is needed when the
  power sums are centred.
-/

open Set Filter Topology Function Metric
open StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {α : Type*} {l : Filter α}
  {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8} {w₀ : Param F.crit C.nodes n}
  {hw₀ : ‖w₀‖ < 1 / 8} {hN : ∃ f P r, F.Normalises f P r}

/-- The regular parts at a mark, with the mark in the middle, converge. -/
theorem PolarPartsTendsto.tendstoLocallyUniformlyOn_regular {R : α → Fin n → ℂ → ℂ}
    {R₀ : Fin n → ℂ → ℂ} {ρ : ℝ} (h : PolarPartsTendsto l w w₀ R R₀ ρ)
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ} (hΦ : ∀ᶠ a in l, IsPolarFunction
      (F.curve (w a) hN (hw a)) (fun i P => R a i (markCoord F (w a) (hw a) i P)) (Φ a))
    {Φ₀ : F.Carrier w₀ hw₀ → ℂ} (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
      (fun i P => R₀ i (markCoord F w₀ hw₀ i P)) Φ₀) {y : F.core}
    (hy : ∀ i, markCore F w₀ hw₀ i ≠ y)
    (hlim : Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))))
    (i : Fin n) :
    (∀ᶠ a in l, DifferentiableOn ℂ (fun ζ => Φ a (discPoint F (w a) (hw a) i ((w a).2.2 i + ζ)) -
      R a i ((w a).2.2 i + ζ)) (ball 0 (ρ / 2))) ∧
    DifferentiableOn ℂ (fun ζ => Φ₀ (discPoint F w₀ hw₀ i (w₀.2.2 i + ζ)) -
      R₀ i (w₀.2.2 i + ζ)) (ball 0 (ρ / 2)) ∧
    TendstoLocallyUniformlyOn (fun a ζ => Φ a (discPoint F (w a) (hw a) i ((w a).2.2 i + ζ)) -
      R a i ((w a).2.2 i + ζ)) (fun ζ => Φ₀ (discPoint F w₀ hw₀ i (w₀.2.2 i + ζ)) -
      R₀ i (w₀.2.2 i + ζ)) l (ball 0 (ρ / 2)) := by
  have hd₀ : DifferentiableOn ℂ (fun ζ => Φ₀ (discPoint F w₀ hw₀ i ζ) - R₀ i ζ)
      (ball (w₀.2.2 i) ρ) :=
    differentiableOn_sub_polar hΦ₀ isOpen_ball (ball_mark_subset hw₀ h.le_one i)
      (h.differentiableOn_limit i)
  have hmaps : ∀ v : ℂ, dist v (w₀.2.2 i) ≤ ρ / 2 →
      MapsTo (v + ·) (ball (0 : ℂ) (ρ / 2)) (ball (w₀.2.2 i) ρ) := fun v hv ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    rw [dist_eq_norm] at hv
    linarith [norm_add_le (v - w₀.2.2 i) ζ]
  have hd₁ : DifferentiableOn ℂ (fun ζ => Φ₀ (discPoint F w₀ hw₀ i (w₀.2.2 i + ζ)) -
      R₀ i (w₀.2.2 i + ζ)) (ball 0 (ρ / 2)) :=
    hd₀.comp (by fun_prop) (hmaps _ (by simpa using (half_pos h.pos).le))
  refine ⟨?_, hd₁, tendstoLocallyUniformlyOn_of_tendsto hd₁.continuousOn fun ζ hζ => ?_⟩
  · filter_upwards [hΦ, h.differentiableOn i,
      (h.tendsto_mark i).eventually (closedBall_mem_nhds _ (half_pos h.pos))] with a ha hR hv
    exact (differentiableOn_sub_polar ha isOpen_ball (ball_mark_subset hw₀ h.le_one i) hR).comp
      (by fun_prop) (hmaps _ hv)
  · refine tendsto_apply_of_tendstoLocallyUniformlyOn
      (F := fun a ζ => Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hKs hK =>
        h.tendstoUniformlyOn_regular hΦ hΦ₀ hy hlim i hK hKs) isOpen_ball hd₀.continuousOn
      tendsto_fst (hmaps _ (by simpa using (half_pos h.pos).le) hζ)
      (((h.tendsto_mark i).comp tendsto_fst).add tendsto_snd)

/-- Continuity of the power sums for coordinates at the marks that converge near these.  In the disc
of the mark `i` the coordinate is `ζ * k i ζ`, where `ζ` is that of the disc with the mark in its
middle. -/
theorem PolarPartsTendsto.tendsto_powerSum_branchDivisor {Q : α → Fin n → Polynomial ℂ}
    {Q₀ : Fin n → Polynomial ℂ} {μ : Fin n → ℕ} (hμ : ∀ i, 0 < μ i)
    (hQ : ∀ᶠ a in l, ∀ i, (Q a i).Monic ∧ (Q a i).natDegree = μ i ∧ (Q a i).eval 0 = 0)
    (hQ₀ : ∀ i, (Q₀ i).Monic ∧ (Q₀ i).natDegree = μ i ∧ (Q₀ i).eval 0 = 0)
    (hcoeff : ∀ i j, Tendsto (fun a => (Q a i).coeff j) l (𝓝 ((Q₀ i).coeff j)))
    {u : α → Fin n → ℂ} {u₀ : Fin n → ℂ} (hu : ∀ i, Tendsto (fun a => u a i) l (𝓝 (u₀ i)))
    {t : α → Fin n → ℂ → ℂ} {t₀ : Fin n → ℂ → ℂ} {ρ : ℝ}
    (h : PolarPartsTendsto l w w₀ (fun a i => polarPart (Q a i) (u a i) (t a i))
      (fun i => polarPart (Q₀ i) (u₀ i) (t₀ i)) ρ)
    {k : α → Fin n → ℂ → ℂ} {k₀ : Fin n → ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ᶠ a in l, ∀ i ζ, t a i ((w a).2.2 i + ζ) = ζ * k a i ζ)
    (ht₀ : ∀ i ζ, t₀ i (w₀.2.2 i + ζ) = ζ * k₀ i ζ)
    (hk : ∀ᶠ a in l, ∀ i, DifferentiableOn ℂ (k a i) (ball 0 δ))
    (hk₀ : ∀ i, DifferentiableOn ℂ (k₀ i) (ball 0 δ) ∧ k₀ i 0 ≠ 0)
    (hklim : ∀ i, TendstoLocallyUniformlyOn (fun a => k a i) (k₀ i) l (ball 0 δ))
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ} (hΦ : ∀ᶠ a in l, IsPolarFunction
      (F.curve (w a) hN (hw a))
      (fun i P => polarPart (Q a i) (u a i) (t a i) (markCoord F (w a) (hw a) i P)) (Φ a))
    {Φ₀ : F.Carrier w₀ hw₀ → ℂ} (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
      (fun i P => polarPart (Q₀ i) (u₀ i) (t₀ i) (markCoord F w₀ hw₀ i P)) Φ₀) {y : F.core}
    (hy : ∀ i, markCore F w₀ hw₀ i ≠ y)
    (hlim : Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))))
    (m : ℕ) :
    Tendsto (fun a => powerSum m (branchDivisor (F.curve (w a) hN (hw a)) (Q a) (u a) (Φ a))) l
      (𝓝 (powerSum m (branchDivisor (F.curve w₀ hN hw₀) Q₀ u₀ Φ₀))) := by
  obtain ⟨f₀, P, r, hF⟩ := id hN
  have hk0 : ∀ᶠ a in l, ∀ i, k a i 0 ≠ 0 := eventually_all.2 fun i =>
    (tendsto_apply_of_tendstoLocallyUniformlyOn (hklim i) isOpen_ball (hk₀ i).1.continuousOn
      tendsto_id (mem_ball_self hδ) tendsto_const_nhds).eventually_ne (hk₀ i).2
  rw [hΦ₀.powerSum_branchDivisor_curve hF hw₀
    (fun i => ⟨(hQ₀ i).1, (hQ₀ i).2.1 ▸ hμ i, (hQ₀ i).2.2⟩)
    (fun i => ⟨(hk₀ i).1.analyticAt (ball_mem_nhds 0 hδ), (hk₀ i).2⟩) ht₀ m]
  refine Tendsto.congr' (f₁ := fun a =>
    ∑ s : Cut F.crit C.nodes, Φ a (F.specialPoint (w a) (hw a) s) ^ m -
      2 * ∑ p : P, Φ a (F.ofCore (w a) (hw a) ⟨p.1, hF.mem_core p.2⟩) ^ m +
    ∑ i, markPowerSum m fun s => (Q a i).eval (1 / (s * k a i (u a i * s))) +
      (Φ a (discPoint F (w a) (hw a) i ((w a).2.2 i + u a i * s)) -
        polarPart (Q a i) (u a i) (t a i) ((w a).2.2 i + u a i * s))) ?_ ?_
  · filter_upwards [hΦ, hQ, hk, hk0, ht] with a h₁ h₂ h₃ h₄ h₅
    exact (h₁.powerSum_branchDivisor_curve hF (hw a)
      (fun i => ⟨(h₂ i).1, (h₂ i).2.1 ▸ hμ i, (h₂ i).2.2⟩)
      (fun i => ⟨(h₃ i).analyticAt (ball_mem_nhds 0 hδ), h₄ i⟩) h₅ m).symm
  · refine ((h.tendsto_sum_specialPoint hΦ hΦ₀ hy hlim (continuous_pow m)).sub
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun p _ => ?_))).add
        (tendsto_finsetSum _ fun i _ => ?_)
    · refine ((h.tendstoUniformlyOn_core hΦ hΦ₀ hy hlim isCompact_singleton fun i hi =>
        ?_).tendsto_at (mem_singleton (⟨p.1, hF.mem_core p.2⟩ : F.core))).pow m
      exact hF.pole_notMem p.1 p.2 (.inr i) ⟨w₀.2.2 i, mem_closedBall_zero_iff.2
        ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)), congrArg Subtype.val hi⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h.tendstoLocallyUniformlyOn_regular hΦ hΦ₀ hy hlim i
      have hδ' : ball (0 : ℂ) (min δ (ρ / 2)) ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
      have hρ' : ball (0 : ℂ) (min δ (ρ / 2)) ⊆ ball 0 (ρ / 2) :=
        ball_subset_ball (min_le_right _ _)
      exact tendsto_markPowerSum_polar (hμ i) (lt_min hδ (half_pos h.pos))
        (hQ.mono fun a ha => (ha i).2.1) ⟨(hQ₀ i).1, (hQ₀ i).2.1⟩ (hcoeff i) (hu i)
        (hk.mono fun a ha => (ha i).mono hδ') ((hk₀ i).1.mono hδ') ((hklim i).mono hδ') (hk₀ i).2
        (h₁.mono fun a ha => ha.mono hρ') (h₂.mono hρ') (h₃.mono hρ') m

/-- **Continuity of the branch divisor**: its power sums converge when the curves, the polynomials,
the numbers `u i`, the Taylor coefficients of the coordinates at the marks up to the orders of the
poles and the values of the functions at one point do. -/
theorem tendsto_powerSum_branchDivisor (hwlim : Tendsto w l (𝓝 w₀))
    {Q : α → Fin n → Polynomial ℂ} {Q₀ : Fin n → Polynomial ℂ} {μ : Fin n → ℕ} (hμ : ∀ i, 0 < μ i)
    (hQ : ∀ a i, (Q a i).Monic ∧ (Q a i).natDegree = μ i ∧ (Q a i).eval 0 = 0)
    (hQ₀ : ∀ i, (Q₀ i).Monic ∧ (Q₀ i).natDegree = μ i ∧ (Q₀ i).eval 0 = 0)
    (hcoeff : ∀ i j, Tendsto (fun a => (Q a i).coeff j) l (𝓝 ((Q₀ i).coeff j)))
    {u : α → Fin n → ℂ} {u₀ : Fin n → ℂ} (hu : ∀ i, Tendsto (fun a => u a i) l (𝓝 (u₀ i)))
    {N : ℕ} (hμN : ∀ i, μ i ≤ N) {z : ∀ a, Fin n → F.Carrier (w a) (hw a) → ℂ}
    {z₀ : Fin n → F.Carrier w₀ hw₀ → ℂ}
    (hz : ∀ᶠ a in l, ∀ i, let _ := F.riemannSurface_carrier (w a) (hw a)
      (∀ᶠ P in 𝓝 (F.markPoint (w a) (hw a) i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z a i) P) ∧
        z a i (F.markPoint (w a) (hw a) i) = 0)
    (hz₀ : ∀ i, let _ := F.riemannSurface_carrier w₀ hw₀
      (∀ᶠ P in 𝓝 (F.markPoint w₀ hw₀ i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z₀ i) P) ∧
        z₀ i (F.markPoint w₀ hw₀ i) = 0 ∧
          deriv (fun ζ => z₀ i (discPoint F w₀ hw₀ i ζ)) (w₀.2.2 i) ≠ 0)
    (hjet : ∀ i, ∀ j ≤ N + 1, Tendsto (fun a => iteratedDeriv j
      (fun ζ => z a i (discPoint F (w a) (hw a) i ζ)) ((w a).2.2 i)) l
        (𝓝 (iteratedDeriv j (fun ζ => z₀ i (discPoint F w₀ hw₀ i ζ)) (w₀.2.2 i))))
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ} (hΦ : ∀ᶠ a in l, IsPolarFunction
      (F.curve (w a) hN (hw a)) (fun i => polarPart (Q a i) (u a i) (z a i)) (Φ a))
    {Φ₀ : F.Carrier w₀ hw₀ → ℂ} (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
      (fun i => polarPart (Q₀ i) (u₀ i) (z₀ i)) Φ₀) {y : F.core}
    (hy : ∀ i, markCore F w₀ hw₀ i ≠ y)
    (hlim : Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))))
    (m : ℕ) :
    Tendsto (fun a => powerSum m (branchDivisor (F.curve (w a) hN (hw a)) (Q a) (u a) (Φ a))) l
      (𝓝 (powerSum m (branchDivisor (F.curve w₀ hN hw₀) Q₀ u₀ Φ₀))) := by
  set c : α → Fin n → ℕ → ℂ := fun a i j => if j ≤ N + 1 then iteratedDeriv j
    (fun ζ => z a i (discPoint F (w a) (hw a) i ζ)) ((w a).2.2 i) / j.factorial else 0 with hc
  set c₀ : Fin n → ℕ → ℂ := fun i j => if j ≤ N + 1 then iteratedDeriv j
    (fun ζ => z₀ i (discPoint F w₀ hw₀ i ζ)) (w₀.2.2 i) / j.factorial else 0 with hc₀
  have hclim : ∀ i j, Tendsto (fun a => c a i j) l (𝓝 (c₀ i j)) := fun i j => by
    by_cases hj : j ≤ N + 1
    · simpa only [hc, hc₀, if_pos hj] using (hjet i j hj).div_const _
    · simpa only [hc, hc₀, if_neg hj] using tendsto_const_nhds
  have hc1 : ∀ i, c₀ i 1 ≠ 0 := fun i => by
    simpa [hc₀] using (hz₀ i).2.2
  have htaylor : ∀ (b : ℕ → ℂ) (x : ℂ),
      taylorCoord (N + 1) (fun j => if j ≤ N + 1 then b j else 0) x = taylorCoord (N + 1) b x :=
    fun b x => by
    funext ζ
    unfold taylorCoord
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    exact congrArg (· * _) (if_pos (by simpa using hj))
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto hwlim N.succ_pos
    (fun a i => (hQ a i).2.1.trans_le (hμN i)) (fun i => (hQ₀ i).2.1.trans_le (hμN i)) hcoeff hu
    hclim hc1
  have hd : ∀ᶠ a in l, ∀ i,
      deriv (fun ζ => z a i (discPoint F (w a) (hw a) i ζ)) ((w a).2.2 i) ≠ 0 :=
    eventually_all.2 fun i => by
      have := hjet i 1 (by omega)
      simp only [iteratedDeriv_one] at this
      exact this.eventually_ne (hz₀ i).2.2
  have hΦ' : ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a)) (fun i P =>
      polarPart (Q a i) (u a i) (taylorCoord (N + 1) (c a i) ((w a).2.2 i))
        (markCoord F (w a) (hw a) i P)) (Φ a) := by
    filter_upwards [hΦ, hz, hd] with a h₁ h₂ h₃
    have := h₁.taylorCoord (fun i => (h₂ i).1) (fun i => (h₂ i).2) h₃ (m := N)
      fun i => (hQ a i).2.1.trans_le (hμN i)
    simpa only [hc, htaylor] using this
  have hΦ₀' : IsPolarFunction (F.curve w₀ hN hw₀) (fun i P => polarPart (Q₀ i) (u₀ i)
      (taylorCoord (N + 1) (c₀ i) (w₀.2.2 i)) (markCoord F w₀ hw₀ i P)) Φ₀ := by
    have := hΦ₀.taylorCoord (fun i => (hz₀ i).1) (fun i => (hz₀ i).2.1) (fun i => (hz₀ i).2.2)
      (m := N) fun i => (hQ₀ i).2.1.trans_le (hμN i)
    simpa only [hc₀, htaylor] using this
  refine h.tendsto_powerSum_branchDivisor hμ (Eventually.of_forall hQ) hQ₀ hcoeff hu
    (k := fun a i ζ => ∑ j ∈ Finset.range (N + 1), c a i (j + 1) * ζ ^ j)
    (k₀ := fun i ζ => ∑ j ∈ Finset.range (N + 1), c₀ i (j + 1) * ζ ^ j) one_pos
    (Eventually.of_forall fun a i ζ => ?_) (fun i ζ => ?_) (Eventually.of_forall fun a i => ?_)
    (fun i => ⟨?_, ?_⟩) (fun i => ?_) hΦ' hΦ₀' hy hlim m
  · simp [taylorCoord]
  · simp [taylorCoord]
  · fun_prop
  · fun_prop
  · simpa [Finset.sum_range_succ'] using hc1 i
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K _ hK =>
      tendstoUniformlyOn_of_continuousAt
        (G := fun (q : ℕ → ℂ) ζ => ∑ j ∈ Finset.range (N + 1), q (j + 1) * ζ ^ j)
        (tendsto_pi_nhds.2 (hclim i)) hK fun ζ _ => by fun_prop

/-- A constant may be added to a polar function. -/
theorem IsPolarFunction.add_const {D : StableNodalCurve g n} {R : Fin n → D.carrier → ℂ}
    {f : D.carrier → ℂ} (h : IsPolarFunction D R f) (c : ℂ) :
    IsPolarFunction D R fun y => f y + c where
  mdifferentiableAt y hy := (h.mdifferentiableAt y hy).add mdifferentiableAt_const
  node_eq k := congrArg (· + c) (h.node_eq k)
  sub i := ((h.sub i).add mdifferentiableAt_const).congr_of_eventuallyEq
    (Eventually.of_forall fun y => add_sub_right_comm (f y) c (R i y))

/-- Centred power sums of the branch divisor do not see constants. -/
theorem centredPowerSum_branchDivisor_add_const (D : StableNodalCurve g n)
    (Q : Fin n → Polynomial ℂ) (u : Fin n → ℂ) (f : D.carrier → ℂ) (c : ℂ) (m : ℕ) :
    centredPowerSum m (branchDivisor D Q u fun y => f y + c) =
      centredPowerSum m (branchDivisor D Q u f) := by
  have h := branchDivisor_affine (C := D) (Q := Q) (u := u) (u' := u) (fun _ => Iff.rfl) one_ne_zero
    (s := 1) (fun i => ⟨one_ne_zero, one_pow _⟩) c f
  simp only [Pi.one_apply, Polynomial.scaleRoots_one, one_mul] at h
  have h' := centredPowerSum_map_affine m (branchDivisor D Q u f) 1 c
  simp only [one_mul, one_pow] at h'
  rw [h, h']

/-- Centred power sums converge where the power sums do. -/
theorem tendsto_centredPowerSum {B : α → Multiset ℂ} {B₀ : Multiset ℂ}
    (h : ∀ m, Tendsto (fun a => powerSum m (B a)) l (𝓝 (powerSum m B₀))) (m : ℕ) :
    Tendsto (fun a => centredPowerSum m (B a)) l (𝓝 (centredPowerSum m B₀)) := by
  have hcard : ∀ᶠ a in l, Multiset.card (B a) = Multiset.card B₀ := by
    have h0 := h 0
    simp only [powerSum_zero] at h0
    filter_upwards [h0 (ball_mem_nhds _ one_pos)] with a ha
    rw [mem_preimage, mem_ball, dist_eq_norm] at ha
    have h1 : ((Multiset.card (B a) : ℂ) - Multiset.card B₀) =
        (((Multiset.card (B a) : ℤ) - Multiset.card B₀ : ℤ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_intCast] at ha
    have h2 : |(Multiset.card (B a) : ℤ) - Multiset.card B₀| < 1 := by exact_mod_cast ha
    have := Int.abs_lt_one_iff.1 h2
    omega
  simp only [centredPowerSum_eq_sum]
  refine Tendsto.congr' (f₁ := fun a => ∑ j ∈ Finset.range (m + 1), powerSum j (B a) *
    (-(powerSum 1 (B a) / Multiset.card B₀)) ^ (m - j) * m.choose j)
    (hcard.mono fun a ha => by simp only [ha]) ?_
  exact tendsto_finsetSum _ fun j _ =>
    ((h j).mul (((h 1).div_const _).neg.pow _)).mul tendsto_const_nhds

/-- **Continuity of the branch divisor up to translations**: its centred power sums converge when
the curves, the polynomials, the numbers `u i` and the Taylor coefficients of the coordinates at the
marks up to the orders of the poles do. -/
theorem tendsto_centredPowerSum_branchDivisor (hwlim : Tendsto w l (𝓝 w₀))
    {Q : α → Fin n → Polynomial ℂ} {Q₀ : Fin n → Polynomial ℂ} {μ : Fin n → ℕ} (hμ : ∀ i, 0 < μ i)
    (hQ : ∀ a i, (Q a i).Monic ∧ (Q a i).natDegree = μ i ∧ (Q a i).eval 0 = 0)
    (hQ₀ : ∀ i, (Q₀ i).Monic ∧ (Q₀ i).natDegree = μ i ∧ (Q₀ i).eval 0 = 0)
    (hcoeff : ∀ i j, Tendsto (fun a => (Q a i).coeff j) l (𝓝 ((Q₀ i).coeff j)))
    {u : α → Fin n → ℂ} {u₀ : Fin n → ℂ} (hu : ∀ i, Tendsto (fun a => u a i) l (𝓝 (u₀ i)))
    {N : ℕ} (hμN : ∀ i, μ i ≤ N) {z : ∀ a, Fin n → F.Carrier (w a) (hw a) → ℂ}
    {z₀ : Fin n → F.Carrier w₀ hw₀ → ℂ}
    (hz : ∀ᶠ a in l, ∀ i, let _ := F.riemannSurface_carrier (w a) (hw a)
      (∀ᶠ P in 𝓝 (F.markPoint (w a) (hw a) i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z a i) P) ∧
        z a i (F.markPoint (w a) (hw a) i) = 0)
    (hz₀ : ∀ i, let _ := F.riemannSurface_carrier w₀ hw₀
      (∀ᶠ P in 𝓝 (F.markPoint w₀ hw₀ i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z₀ i) P) ∧
        z₀ i (F.markPoint w₀ hw₀ i) = 0 ∧
          deriv (fun ζ => z₀ i (discPoint F w₀ hw₀ i ζ)) (w₀.2.2 i) ≠ 0)
    (hjet : ∀ i, ∀ j ≤ N + 1, Tendsto (fun a => iteratedDeriv j
      (fun ζ => z a i (discPoint F (w a) (hw a) i ζ)) ((w a).2.2 i)) l
        (𝓝 (iteratedDeriv j (fun ζ => z₀ i (discPoint F w₀ hw₀ i ζ)) (w₀.2.2 i))))
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ} (hΦ : ∀ᶠ a in l, IsPolarFunction
      (F.curve (w a) hN (hw a)) (fun i => polarPart (Q a i) (u a i) (z a i)) (Φ a))
    {Φ₀ : F.Carrier w₀ hw₀ → ℂ} (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
      (fun i => polarPart (Q₀ i) (u₀ i) (z₀ i)) Φ₀) (m : ℕ) :
    Tendsto (fun a => centredPowerSum m
      (branchDivisor (F.curve (w a) hN (hw a)) (Q a) (u a) (Φ a))) l
        (𝓝 (centredPowerSum m (branchDivisor (F.curve w₀ hN hw₀) Q₀ u₀ Φ₀))) := by
  set y := F.collarPoint (.inl ⟨0, F.crit_pos⟩)
  have hy : ∀ i, markCore F w₀ hw₀ i ≠ y := fun i h =>
    symm_notMem_cut ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)) _
      ⟨3 / 2, by rw [mem_closedBall_zero_iff]; norm_num, (congrArg Subtype.val h).symm⟩
  have key := tendsto_centredPowerSum fun m => tendsto_powerSum_branchDivisor (hw := hw)
    (hw₀ := hw₀) (hN := hN) hwlim hμ hQ hQ₀ hcoeff hu hμN hz hz₀ hjet
    (Φ := fun a P => Φ a P + -Φ a (F.ofCore (w a) (hw a) y)) (hΦ.mono fun a ha => ha.add_const _)
    (Φ₀ := fun P => Φ₀ P + -Φ₀ (F.ofCore w₀ hw₀ y)) (hΦ₀.add_const _) hy
    (by simpa only [add_neg_cancel] using tendsto_const_nhds) m
  rw [← centredPowerSum_branchDivisor_add_const (F.curve w₀ hN hw₀) Q₀ u₀ Φ₀
    (-Φ₀ (F.ofCore w₀ hw₀ y)) m]
  exact (key m).congr fun a =>
    centredPowerSum_branchDivisor_add_const (F.curve (w a) hN (hw a)) (Q a) (u a) (Φ a) _ m

end GromovWitten
