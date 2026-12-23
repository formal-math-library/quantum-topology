/-
Taking sheets away from the fibre of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Ladder
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetComplexity

/-!
# Fewer sheets

Let a map `G` turn often in a collar of a fibre of `F`.  Its own fibre then has many sheets there,
parallel to that of `F`.  Some of them can be taken away: a slower turn gives a map `G'` whose fibre
is still connected, and the complexities differ by that of the sheets.

## Main results

* `FurtherProofs.PropertyP.IsCollar.isConnected_inter`
* `FurtherProofs.PropertyP.IsCollar.mfderiv_ne_zero_of_turn`
* `FurtherProofs.PropertyP.IsCollar.isConnected_of_turn`
* `FurtherProofs.PropertyP.IsCollar.exists_fewer_sheets`
-/

noncomputable section

open Set Filter Function Topology Complex AlgebraicTopology
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {F : N → ℂ} {c : S × ℝ → N} {ρ : ℝ} {g b : S → ℂ}

/-- A smooth step from zero to `j` full turns. -/
theorem exists_step (hρ : 0 < ρ) (j : ℕ) : ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧
    (∀ t ≤ -(ρ / 2), l t = 0) ∧ (∀ t ≥ ρ / 2, l t = 2 * Real.pi * j) ∧ l 0 = Real.pi * j ∧
      ∃ C, ∀ t, deriv l t ≤ C := by
  let l : ℝ → ℝ := fun t => 2 * Real.pi * j * Real.smoothTransition (t / ρ + 1 / 2)
  have hl : ContDiff ℝ ∞ l :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).add
      contDiff_const))
  have h0 : ∀ t ≤ -(ρ / 2), l t = 0 := fun t ht => by
    simp only [l]
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [← le_sub_iff_add_le, div_le_iff₀ hρ]
    linarith
  have h1 : ∀ t ≥ ρ / 2, l t = 2 * Real.pi * j := fun t ht => by
    simp only [l]
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    rw [← sub_le_iff_le_add, le_div_iff₀ hρ]
    linarith
  have h2 : l 0 = Real.pi * j := by
    have := (expNegInvGlue.pos_of_pos (one_half_pos (α := ℝ))).ne'
    simp only [l, Real.smoothTransition]
    rw [zero_div, zero_add, sub_half]
    field_simp
    ring
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(ρ / 2)) (b := ρ / 2)).exists_bound_of_continuousOn
    (hl.continuous_deriv (by simp)).continuousOn
  refine ⟨l, hl, h0, h1, h2, max C 0, fun t => ?_⟩
  rcases lt_or_ge t (-(ρ / 2)) with h | h
  · have : l =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr using h0 r hr.le
    rw [this.deriv_eq, deriv_const]
    exact le_max_right _ _
  rcases lt_or_ge (ρ / 2) t with h' | h'
  · have : l =ᶠ[𝓝 t] fun _ => 2 * Real.pi * j := by
      filter_upwards [Ioi_mem_nhds h'] with r hr using h1 r hr.le
    rw [this.deriv_eq, deriv_const]
    exact le_max_right _ _
  · exact (le_abs_self _).trans ((hC t ⟨h, h'⟩).trans (le_max_left _ _))

/-- A step of the angle is a map to the circle in the class of a power. -/
theorem IsCircleMap.exists_eq_pow_mul_exp (hF : IsCircleMap F) (hρ : ρ < Real.pi) {j : ℕ}
    {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (h0 : ∀ t ≤ -(ρ / 2), l t = 0)
    (h1 : ∀ t ≥ ρ / 2, l t = 2 * Real.pi * j) :
    ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, Complex.exp (l (arg (F x)) * I) = F x ^ j * Complex.exp (f x * I) := by
  let φ : ℂ → ℝ := fun z => l (arg z) - j * arg z
  have hφ : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ ∞ φ z := fun z hz => by
    by_cases hz' : z ∈ slitPlane
    · exact (hl.contDiffAt.comp z (Manifold.contDiffAt_arg hz')).sub
        (contDiffAt_const.mul (Manifold.contDiffAt_arg hz'))
    · have h2 : z = -1 := by
        by_contra h
        refine hz' ?_
        have := neg_mem_slitPlane (z := -z) (by rwa [norm_neg]) fun h' => h (neg_eq_iff_eq_neg.1 h')
        rwa [neg_neg] at this
      have h3 : φ =ᶠ[𝓝 z] fun z => Real.pi * j - j * arg (-z) := by
        have h4 : ∀ᶠ w in 𝓝 z, w.re < 0 := by
          refine continuous_re.continuousAt.eventually_lt continuousAt_const ?_
          simp [h2]
        filter_upwards [h4] with w hw
        have h5 : ρ / 2 ≤ |arg w| := by
          have := not_le.1 (abs_arg_le_pi_div_two_iff.not.2 (not_le.2 hw))
          linarith
        rcases lt_trichotomy w.im 0 with h6 | h6 | h6
        · have h7 := arg_neg_iff.2 h6
          rw [abs_of_neg h7] at h5
          simp only [φ]
          rw [h0 _ (by linarith), arg_neg_eq_arg_add_pi_of_im_neg h6]
          ring
        · have h7 : arg w = Real.pi := arg_eq_pi_iff.2 ⟨hw, h6⟩
          have h8 : arg (-w) = 0 := by
            rw [arg_eq_zero_iff]
            exact ⟨by simpa using hw.le, by simp [h6]⟩
          simp only [φ]
          rw [h7, h8, h1 _ (by linarith [Real.pi_pos])]
          ring
        · have h7 : 0 ≤ arg w := arg_nonneg_iff.2 h6.le
          rw [abs_of_nonneg h7] at h5
          simp only [φ]
          rw [h1 _ h5, arg_neg_eq_arg_sub_pi_of_im_pos h6]
          ring
      refine ContDiffAt.congr_of_eventuallyEq ?_ h3
      exact contDiffAt_const.sub (contDiffAt_const.mul
        ((Manifold.contDiffAt_arg (by rw [h2, neg_neg]; exact one_mem_slitPlane)).comp z
          contDiffAt_id.neg))
  refine ⟨fun x => φ (F x), fun x => (hφ _ (hF.norm_eq_one x)).contMDiffAt.comp x
    hF.contMDiff.contMDiffAt, fun x => ?_⟩
  have h2 := norm_mul_exp_arg_mul_I (F x)
  rw [hF.norm_eq_one, ofReal_one, one_mul] at h2
  nth_rw 2 [← h2]
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  simp only [φ]
  push_cast
  ring

/-- The fibre of a map that turns in a collar meets the collar in a connected set. -/
theorem IsCollar.isConnected_inter [IsManifold (𝓡 2) ∞ S] [CompactSpace S] (hc : IsCollar F c ρ)
    (hρ : ρ ≤ Real.pi) (hg : IsCrossing g b) {G : N → ℂ} {μ : ℝ ≃o ℝ}
    (hμ : μ (-ρ) + 2 * Real.pi < μ ρ)
    (hGc : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * exp (μ t * I)) :
    IsConnected {x | |arg (F x)| < ρ ∧ G x = 1} := by
  have h1 : {x | |arg (F x)| < ρ ∧ G x = 1} =
      (fun p : S × ℝ => c (p.1, μ.symm p.2)) '' ladder g (μ (-ρ)) (μ ρ) := by
    ext x
    constructor
    · rintro ⟨hx, hGx⟩
      obtain ⟨s, hs⟩ := hc.exists_eq x hx
      have ht := abs_lt.1 hx
      refine ⟨(s, μ (arg (F x))), ⟨⟨μ.strictMono ht.1, μ.strictMono ht.2⟩, ?_⟩, by simpa using hs⟩
      rw [← hGc s _ ht, hs, hGx]
    · rintro ⟨⟨s, r⟩, ⟨hr, hsr⟩, rfl⟩
      have ht : μ.symm r ∈ Ioo (-ρ) ρ := ⟨μ.lt_symm_apply.2 hr.1, μ.symm_apply_lt.2 hr.2⟩
      refine ⟨by rw [hc.arg_apply hρ s ht]; exact abs_lt.2 ht, ?_⟩
      rw [hGc s _ ht, μ.apply_symm_apply]
      exact hsr
  rw [h1]
  have := hc.contMDiff.continuous
  have := μ.symm.continuous
  exact (hg.isConnected_ladder hμ).image _ (by fun_prop)

/-- A set is connected if it agrees outside with a connected one and the part inside is
connected. -/
theorem isConnected_of_inter {X : Type*} [TopologicalSpace X] {A B O U : Set X}
    (hA : IsConnected A) (hO : IsOpen O) (hU : IsOpen U) (hOU : O ∪ U = univ)
    (hAB : ∀ x ∈ U, x ∈ A ↔ x ∈ B) (hB : IsConnected (B ∩ O)) (hne : (A ∩ O).Nonempty) :
    IsConnected B := by
  refine ⟨hB.nonempty.mono inter_subset_left, isPreconnected_iff_subset_of_disjoint.2 ?_⟩
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → B ⊆ u ∪ v → B ∩ (u ∩ v) = ∅ → B ∩ O ⊆ u →
      B ⊆ u := fun u v hu hv huv hd h x hx => by
    have hOU' : ∀ y, y ∉ O → y ∈ U := fun y hy => (hOU.symm.subset (mem_univ y)).resolve_left hy
    have hcover : A ⊆ u ∩ U ∪ O ∪ v ∩ U := fun y hy => by
      by_cases hyO : y ∈ O
      · exact Or.inl (Or.inr hyO)
      · have hyU := hOU' y hyO
        exact (huv ((hAB y hyU).1 hy)).imp (fun h2 => Or.inl ⟨h2, hyU⟩) fun h2 => ⟨h2, hyU⟩
    have hdisj : A ∩ ((u ∩ U ∪ O) ∩ (v ∩ U)) = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hy, h2, h3⟩ => ?_
      have h4 := (hAB y h3.2).1 hy
      exact hd.subset ⟨h4, h2.elim (fun h => h.1) fun hyO => h ⟨h4, hyO⟩, h3.1⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hA.isPreconnected _ _ ((hu.inter hU).union hO)
      (hv.inter hU) hcover hdisj with h1 | h1
    · by_cases hxO : x ∈ O
      · exact h ⟨hx, hxO⟩
      · exact ((h1 ((hAB x (hOU' x hxO)).2 hx)).resolve_right hxO).1
    · obtain ⟨y, hy, hyO⟩ := hne
      have h2 := (hAB y (h1 hy).2).1 hy
      exact (hd.subset ⟨h2, h ⟨h2, hyO⟩, (h1 hy).1⟩).elim
  intro u v hu hv huv hd
  rcases isPreconnected_iff_subset_of_disjoint.1 hB.isPreconnected u v hu hv
    (inter_subset_left.trans huv) (subset_empty_iff.1 ((inter_subset_inter_left _
      inter_subset_left).trans hd.subset)) with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h)

/-- A strictly monotone continuous function on an interval extends to an isomorphism of the line. -/
private theorem exists_orderIso {μ : ℝ → ℝ} (hμ : Continuous μ) (hm : StrictMono μ) (hρ : 0 < ρ) :
    ∃ e : ℝ ≃o ℝ, ∀ t ∈ Icc (-ρ) ρ, e t = μ t := by
  let p : ℝ → ℝ := fun t => max (-ρ) (min t ρ)
  let f : ℝ → ℝ := fun t => μ (p t) + (t - p t)
  have hp : ∀ {t u}, t < u → p t ≤ p u ∧ p u - p t ≤ u - t := fun {t u} h => by
    simp only [p, max_def, min_def]
    constructor <;> split_ifs <;> linarith
  have hf : StrictMono f := fun t u h => by
    rcases (hp h).1.eq_or_lt with h1 | h1
    · simp only [f, h1]
      linarith
    · have := hm h1
      simp only [f]
      linarith [(hp h).2]
  have hsurj : Surjective f := by
    refine Continuous.surjective (by fun_prop) (Tendsto.congr' ?_
      (tendsto_atTop_add_const_left _ (μ ρ - ρ) tendsto_id)) (Tendsto.congr' ?_
      (tendsto_atBot_add_const_left _ (μ (-ρ) + ρ) tendsto_id))
    · filter_upwards [eventually_ge_atTop ρ] with t ht
      simp only [f, p, min_eq_right ht, max_eq_right (show -ρ ≤ ρ by linarith), id]
      ring
    · filter_upwards [eventually_le_atBot (-ρ)] with t ht
      simp only [f, p, min_eq_left (show t ≤ ρ by linarith), max_eq_left ht, id]
      ring
  refine ⟨hf.orderIsoOfSurjective f hsurj, fun t ht => ?_⟩
  simp [f, p, min_eq_left ht.2, max_eq_right ht.1]

section Turn

variable {G G' : N → ℂ} {μ μ' : ℝ → ℝ}

/-- A map which turns in a collar has no critical points there. -/
theorem IsCollar.mfderiv_ne_zero_of_lt (hc : IsCollar F c ρ) (hg1 : ∀ s, ‖g s‖ = 1)
    (hG : IsCircleMap G) (hμ : ContDiff ℝ ∞ μ) (hpos : ∀ t, 0 < deriv μ t)
    (hGc : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * exp (μ t * I)) {x : N}
    (hx : |arg (F x)| < ρ) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G x ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := hc.exists_eq x hx
  have ht := abs_lt.1 hx
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) G (c (s, arg (F x))) 0 := by
    rw [hs, ← h0]
    exact (hG.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => c (s, t)) (arg (F x)) :=
    (hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have h3 : HasFDerivAt (G ∘ fun t : ℝ => c (s, t)) (0 : ℝ →L[ℝ] ℂ) (arg (F x)) := by
    have := HasMFDerivAt.comp (f := fun t : ℝ => c (s, t)) _ h1 h2.hasMFDerivAt
    exact this.hasFDerivAt.congr_fderiv (ContinuousLinearMap.zero_comp _)
  have h4 : HasDerivAt (fun t : ℝ => g s * exp (μ t * I))
      (g s * (exp (μ (arg (F x)) * I) * (deriv μ (arg (F x)) * I))) (arg (F x)) :=
    (((hμ.differentiable (by simp) _).hasDerivAt.ofReal_comp.mul_const I).cexp).const_mul _
  have h5 : HasDerivAt (fun t : ℝ => g s * exp (μ t * I)) 0 (arg (F x)) := by
    refine (h3.hasDerivAt.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht using (hGc s t ht).symm
  have h6 := h4.unique h5
  have h7 : g s ≠ 0 := norm_pos_iff.1 (hg1 s ▸ one_pos)
  simp only [mul_eq_zero, h7, exp_ne_zero, I_ne_zero, ofReal_eq_zero, (hpos _).ne', or_self] at h6

/-- **Regular fibres.** If a map turns in a collar and has a regular fibre outside, its fibre is
regular. -/
theorem IsCollar.mfderiv_ne_zero_of_turn (hF : IsCircleMap F) (hc : IsCollar F c ρ)
    (hg1 : ∀ s, ‖g s‖ = 1) (hG' : IsCircleMap G') (hμ' : ContDiff ℝ ∞ μ')
    (hpos' : ∀ t, 0 < deriv μ' t)
    (hGc' : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G' (c (s, t)) = g s * exp (μ' t * I))
    (hGG' : ∀ x, ρ / 2 ≤ |arg (F x)| → G' x = G x)
    (hr : ∀ x, G x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G x ≠ 0) {x : N} (hx : G' x = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G' x ≠ 0 := by
  rcases lt_or_ge |arg (F x)| ρ with h | h
  · exact hc.mfderiv_ne_zero_of_lt hg1 hG' hμ' hpos' hGc' h
  · have h1 : G' =ᶠ[𝓝 x] G := by
      filter_upwards [(isOpen_lt continuous_const hF.continuous_abs_arg).mem_nhds
        (show ρ / 2 < |arg (F x)| by linarith [hc.pos])] with y hy using hGG' y (le_of_lt hy)
    rw [h1.mfderiv_eq]
    exact hr x (h1.self_of_nhds.symm.trans hx)

/-- **Connected fibres.** Let two maps turn in a collar and agree outside.  If the fibre of one of
them is connected, so is that of the other. -/
theorem IsCollar.isConnected_of_turn [IsManifold (𝓡 2) ∞ S] [CompactSpace S] (hF : IsCircleMap F)
    (hc : IsCollar F c ρ) (hρ : ρ < Real.pi) (hg : IsCrossing g b) (hμ : ContDiff ℝ ∞ μ)
    (hμ' : ContDiff ℝ ∞ μ') (hpos : ∀ t, 0 < deriv μ t) (hpos' : ∀ t, 0 < deriv μ' t)
    (h2 : μ (-ρ) + 2 * Real.pi < μ ρ) (h2' : μ' (-ρ) + 2 * Real.pi < μ' ρ)
    (hGc : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * exp (μ t * I))
    (hGc' : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G' (c (s, t)) = g s * exp (μ' t * I))
    (hGG' : ∀ x, ρ / 2 ≤ |arg (F x)| → G' x = G x) (hconn : IsConnected {x | G x = 1}) :
    IsConnected {x | G' x = 1} := by
  have hρ0 := hc.pos
  have key : ∀ {E : N → ℂ} {m : ℝ → ℝ}, ContDiff ℝ ∞ m → (∀ t, 0 < deriv m t) →
      m (-ρ) + 2 * Real.pi < m ρ →
      (∀ s, ∀ t ∈ Ioo (-ρ) ρ, E (c (s, t)) = g s * exp (m t * I)) →
      IsConnected {x | |arg (F x)| < ρ ∧ E x = 1} := fun {E m} hm hp h hE => by
    obtain ⟨e, he⟩ := exists_orderIso hm.continuous (strictMono_of_deriv_pos hp) hρ0
    refine hc.isConnected_inter hρ.le hg (μ := e) ?_ fun s t ht => ?_
    · rwa [he _ ⟨le_rfl, by linarith⟩, he _ ⟨by linarith, le_rfl⟩]
    · rw [hE s t ht, he t (Ioo_subset_Icc_self ht)]
  have hO := isOpen_lt hF.continuous_abs_arg (continuous_const (y := ρ))
  have hU := isOpen_lt (continuous_const (y := ρ / 2)) hF.continuous_abs_arg
  refine isConnected_of_inter hconn hO hU (eq_univ_of_forall fun x => ?_)
    (fun x hx => (congrArg (· = 1) (hGG' x (le_of_lt hx))).symm.to_iff) ?_ ?_
  · rcases lt_or_ge |arg (F x)| ρ with h | h
    · exact Or.inl h
    · exact Or.inr (show ρ / 2 < _ by linarith)
  · rw [inter_comm]
    exact key hμ' hpos' h2' hGc'
  · rw [inter_comm]
    exact (key hμ hpos h2 hGc).nonempty

end Turn

/-- **Fewer sheets.**  Let `G` turn often enough in a collar of the fibre of `F`.  Then `j` sheets
can be taken away there: `G` is the product of a map with a regular connected fibre and a map in the
class of `F ^ j`. -/
theorem IsCollar.exists_fewer_sheets [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] (hF : IsCircleMap F)
    (hc : IsCollar F c ρ) (hρ : ρ < Real.pi) (hg : IsCrossing g b) (j : ℕ) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ {κ : ℂ} {G : N → ℂ}, ‖κ‖ = 1 → IsCircleMap G →
      (∀ x, G x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G x ≠ 0) → IsConnected {x | G x = 1} →
      (∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * (κ * exp (n * t * I))) →
      ∃ (L G' : N → ℂ) (f : N → ℝ), IsCircleMap L ∧ IsCircleMap G' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ x, G x = G' x * L x) ∧ (∀ x, L x = F x ^ j * exp (f x * I)) ∧
        (∀ x, ρ ≤ |arg (F x)| → L x = 1) ∧ (∀ x, G' x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G' x ≠ 0) ∧
        IsConnected {x | G' x = 1} ∧ complexity G = complexity G' - j * eulerCharacteristic S := by
  have hρ0 := hc.pos
  obtain ⟨l, hl, hl0, hl1, -, C, hC⟩ := exists_step hρ0 j
  obtain ⟨f, hf, hLf⟩ := hF.exists_eq_pow_mul_exp hρ hl hl0 hl1
  let L : N → ℂ := fun x => exp (l (arg (F x)) * I)
  have hL : IsCircleMap L := by
    rw [show L = fun x => F x ^ j * exp (f x * I) from funext hLf]
    exact (hF.pow j).mul (.exp hf)
  have hL1 : ∀ x, ρ / 2 ≤ |arg (F x)| → L x = 1 := fun x hx => by
    rcases le_abs.1 hx with h | h
    · simp only [L]
      rw [hl1 _ h, exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    · simp only [L]
      rw [hl0 _ (by linarith), ofReal_zero, zero_mul, exp_zero]
  obtain ⟨K, hK⟩ := exists_nat_gt (max C ((2 * Real.pi * j + 2 * Real.pi) / (2 * ρ)))
  refine ⟨K, fun n hn κ G hκ hG hreg hconn hGc => ?_⟩
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, κ = exp (θ * I) := ⟨arg κ, by
    have := norm_mul_exp_arg_mul_I κ
    rwa [hκ, ofReal_one, one_mul, eq_comm] at this⟩
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hnC : C < n := ((le_max_left _ _).trans_lt hK).trans_le hnK
  have hnj : 2 * Real.pi * j + 2 * Real.pi < n * (2 * ρ) :=
    (div_lt_iff₀ (by positivity)).1 (((le_max_right _ _).trans_lt hK).trans_le hnK)
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (lt_trans (by positivity) hnj) (by positivity)
  let G' : N → ℂ := fun x => G x * conj (L x)
  have hG' : IsCircleMap G' := hG.mul hL.star
  have hGG' : ∀ x, ρ / 2 ≤ |arg (F x)| → G' x = G x := fun x hx => by
    simp only [G', hL1 x hx, map_one, mul_one]
  let μ : ℝ → ℝ := fun t => n * t + θ
  let μ' : ℝ → ℝ := fun t => n * t + θ - l t
  have hμ : ContDiff ℝ ∞ μ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hμ' : ContDiff ℝ ∞ μ' := hμ.sub hl
  have hdμ : ∀ t, HasDerivAt μ n t := fun t => by
    have := ((hasDerivAt_id t).const_mul (n : ℝ)).add_const θ
    rwa [mul_one] at this
  have hdμ' : ∀ t, HasDerivAt μ' (n - deriv l t) t := fun t =>
    (hdμ t).sub (hl.differentiable (by simp) t).hasDerivAt
  have hpos' : ∀ t, 0 < deriv μ' t := fun t => by
    rw [(hdμ' t).deriv]
    linarith [hC t]
  have hGμ : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * exp (μ t * I) := fun s t ht => by
    rw [hGc s t ht, ← exp_add]
    simp only [μ]
    push_cast
    ring_nf
  have hGμ' : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G' (c (s, t)) = g s * exp (μ' t * I) := fun s t ht => by
    simp only [G', L]
    rw [hGμ s t ht, hc.arg_apply hρ.le s ht, ← exp_conj, mul_assoc, ← exp_add]
    simp only [μ, μ', map_mul, conj_ofReal, conj_I]
    push_cast
    ring_nf
  have hpos : ∀ t, 0 < deriv μ t := fun t => by
    rw [(hdμ t).deriv]
    exact hn0
  have hreg' : ∀ x, G' x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G' x ≠ 0 := fun x =>
    hc.mfderiv_ne_zero_of_turn hF hg.norm_eq_one hG' hμ' hpos' hGμ' hGG' hreg
  have hconn' : IsConnected {x | G' x = 1} := by
    refine hc.isConnected_of_turn hF hρ hg hμ hμ' hpos hpos' ?_ ?_ hGμ hGμ' hGG' hconn
    · have : 0 ≤ 2 * Real.pi * j := by positivity
      simp only [μ]
      linarith
    · simp only [μ', hl1 ρ (by linarith), hl0 (-ρ) (by linarith)]
      linarith
  refine ⟨L, G', f, hL, hG', hf, fun x => ?_, hLf, fun x hx => hL1 x (by linarith), hreg', hconn',
    hc.complexity_eq_sub hg hG hG' hreg hreg' hμ hμ' hpos hpos' (fun t ht => ?_)
      (fun t ht => ?_) hGμ hGμ' hGG'⟩
  · simp only [G']
    rw [mul_assoc, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hL.norm_eq_one, one_pow,
      ofReal_one, mul_one]
  · simp only [μ, μ', hl0 t ht, sub_zero]
  · simp only [μ, μ', hl1 t ht]

end FurtherProofs.PropertyP
