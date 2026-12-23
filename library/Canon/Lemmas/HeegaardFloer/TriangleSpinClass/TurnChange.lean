/-
The change of the turns against the fields of a moving tuple.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceField
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleBands
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleField

/-!
# The change of the turns against the fields of a moving tuple

While a tuple of points moves on a Riemann surface, the turns of a field along a closed curve
against the tangent fields of the tuple change by two whenever a point of the tuple passes the curve
from its right to its left.

For a fixed tuple the ratio of the two fields winds twice about each of its points.  Divided by the
squares of glued differences of coordinates it continues without zeros over small discs about them,
so its turns along a moving closed curve change as twice those of the differences.  For a moving
tuple and short pushes of one curve the difference of both numbers is therefore locally constant in
the time.

## Main results

* `FloerAnalysis.TriangleSpinClass.sub_eq_two_mul_sum_turns`: a moving curve and fixed points.
* `FloerAnalysis.TriangleSpinClass.IsTupleField.eventually_turn_sub_eq`: a moving tuple.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily PoleDegree FurtherNotions.TriangleChern
  SymmetricProductSpace FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  FloerAnalysis.SpinPairing FloerAnalysis.SpinClass
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

/-- The turns along a closed curve are the increment over its path of one turn. -/
theorem increment_loopAt_of_winds {S : Type*} {G : S → ℂ} {γ : Circle → S} {n : ℤ}
    (h : Winds (fun θ => G (γ (Circle.exp θ))) n) :
    increment (fun t => G (loopAt γ 0 t)) 0 1 = n * (2 * π * Complex.I) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  rw [increment_eq (f := fun t => G (loopAt γ 0 t)) (L := fun t => ℓ (0 + t * (2 * π)))
    (hℓ.comp (by fun_prop)).continuousOn fun t _ => he _]
  simpa using hn

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The ratio of two fields is that of their components. -/
theorem div_eq_component_div {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (V Y : S → ℂ) {p : S} (hp : p ∈ φ.source) :
    V p / Y p = component V φ p / component Y φ p :=
  (mul_div_mul_left _ _ (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hφ
    (mem_chart_source ℂ p) hp)).symm

variable {V : S → ℂ} {Φ : ℝ → S → S} {a : Fin d → Circle → S} {z : S} {q : ℝ → Fin d → S}
  {Y : ℝ → S → ℂ}

/-- The ratio of a field to the fields of a tuple is continuous off their poles. -/
theorem IsTupleField.continuousOn_div_field (hV : IsContinuousField V)
    (hY : IsTupleField V Φ a z q Y) :
    ContinuousOn (fun x : ℝ × S => V x.2 / Y x.1 x.2)
      {x | x.1 ∈ Icc 0 1 ∧ x.2 ∉ insert z (range (q x.1))} := by
  intro x hx
  set φ := chartAt ℂ x.2
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x.2
  have hs : x.2 ∈ φ.source := mem_chart_source ℂ x.2
  have hmem : ∀ᶠ y in 𝓝[{x | x.1 ∈ Icc 0 1 ∧ x.2 ∉ insert z (range (q x.1))}] x,
      y.2 ∈ φ.source := nhdsWithin_le_nhds
    (continuous_snd.continuousAt.eventually_mem (φ.open_source.mem_nhds hs))
  have h := ((hV φ hφ).comp (f := fun x : ℝ × S => x.2) (s := {x | x.1 ∈ Icc 0 1 ∧ x.2 ∈ φ.source ∧
    x.2 ∉ insert z (range (q x.1))}) continuous_snd.continuousOn fun y hy => hy.2.1).div
    (hY.continuousOn φ hφ) fun y hy => mul_ne_zero (ChartChange.deriv_ne_zero
      (IsManifold.chart_mem_maximalAtlas y.2) hφ (mem_chart_source ℂ y.2) hy.2.1)
      (hY.ne_zero _ hy.1 _ hy.2.2)
  refine ((h x ⟨hx.1, hs, hx.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
    (div_eq_component_div hφ _ _ hs)
  · filter_upwards [hmem, self_mem_nhdsWithin] with y hy hy' using ⟨hy'.1, hy, hy'.2⟩
  · filter_upwards [hmem] with y hy using div_eq_component_div hφ _ _ hy

/-- The ratio of a field to the fields of a tuple winds twice about the points of the tuple. -/
theorem IsTupleField.eventually_winds_div (hV : IsContinuousField V)
    (hY : IsTupleField V Φ a z q Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : Fin d}
    (h0 : V (q t i) ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ =>
      V ((chartAt ℂ (q t i)).symm (chartAt ℂ (q t i) (q t i) + r * rim θ)) /
        Y t ((chartAt ℂ (q t i)).symm (chartAt ℂ (q t i) (q t i) + r * rim θ))) 2 := by
  set φ := chartAt ℂ (q t i)
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (q t i)
  have hs : q t i ∈ φ.source := mem_chart_source ℂ _
  have hc : ContinuousOn (fun u => component V φ (φ.symm u)) φ.target :=
    (hV φ hφ).comp φ.continuousOn_symm fun u hu => φ.map_target hu
  have hne : component V φ (φ.symm (φ (q t i))) ≠ 0 := by
    rw [φ.left_inv hs, component_chartAt]
    exact h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hs)) ((hc.continuousAt
      (φ.open_target.mem_nhds (φ.map_source hs))).preimage_mem_nhds (isOpen_ne.mem_nhds hne)))
  filter_upwards [hY.winds t ht i, Ioo_mem_nhdsGT hδ] with r hr hrδ
  have hm : ∀ θ, φ (q t i) + r * rim θ ∈ ball (φ (q t i)) δ := fun θ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul_rim hrδ.1.le]
    exact hrδ.2
  have h₁ := winds_zero_of_convex (convex_ball (φ (q t i)) δ)
    (hc.mono fun u hu => (hball hu).1) (fun u hu => (hball hu).2)
    (η := fun θ => φ (q t i) + r * rim θ) (by have := continuous_rim; fun_prop) hm
    fun θ => by simp only [periodic_rim θ]
  refine (congrArg (Winds · (2 : ℤ)) (funext fun θ => ?_)).mp
    ((show (0 + -2 * -1 : ℤ) = 2 by norm_num) ▸ h₁.mul (winds_zpow hr (-1)))
  rw [div_eq_component_div hφ _ _ (φ.map_target (hball (hm θ)).1), zpow_neg_one, div_eq_mul_inv]

variable [Nonempty S]

/-- **The turns along a moving closed curve** of a function that winds twice about fixed points and
has no other zeros change as twice the sum of those of glued differences of coordinates. -/
theorem sub_eq_two_mul_sum_turns {Q : Fin d → S} (hQ : Function.Injective Q) {O : Set S}
    (hO : IsOpen O) {G : S → ℂ} (hG : ContinuousOn G (O \ range Q))
    (hG0 : ∀ p ∈ O \ range Q, G p ≠ 0)
    (hGQ : ∀ k, Q k ∈ O → ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => G ((chartAt ℂ (Q k)).symm
      (chartAt ℂ (Q k) (Q k) + r * rim θ))) 2)
    {Δ : ℝ → ℝ → S} (hΔ : ContinuousOn (fun a : ℝ × ℝ => Δ a.1 a.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hΔO : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Δ a.1 a.2 ∈ O)
    (hcl : ∀ x ∈ Icc (0 : ℝ) 1, Δ x 0 = Δ x 1)
    (h₀ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Δ 0 t ≠ Q k) (h₁ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Δ 1 t ≠ Q k)
    {s : Fin d → IsManifold.maximalAtlas 𝓘(ℂ) ω S → ℝ × ℝ → ℂ} {F : Fin d → ℝ × ℝ → ℂ}
    (hF : ∀ k, IsClosedGluing (Icc 0 1) (fun _ => single (Q k)) Δ (s k) (F k)) {n₀ n₁ : ℤ}
    (hn₀ : increment (fun t => G (Δ 0 t)) 0 1 = n₀ * (2 * π * Complex.I))
    (hn₁ : increment (fun t => G (Δ 1 t)) 0 1 = n₁ * (2 * π * Complex.I)) :
    n₁ - n₀ = 2 * ∑ k, (turns (F k) 1 - turns (F k) 0) := by
  classical
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hK
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have m₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the discs
  have hline : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (Δ x) (Icc 0 1) := fun x hx =>
    hΔ.comp (f := fun t => (x, t)) (by fun_prop) fun t ht => ⟨hx, ht⟩
  set A : Set S := Δ 0 '' Icc 0 1 ∪ Δ 1 '' Icc 0 1 with hA
  have hAc : IsClosed A := ((isCompact_Icc.image_of_continuousOn (hline 0 m₀)).union
    (isCompact_Icc.image_of_continuousOn (hline 1 m₁))).isClosed
  have hAQ : ∀ k, Q k ∉ A := by
    rintro k (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    exacts [h₀ k t ht e, h₁ k t ht e]
  let κ := {k : Fin d // Q k ∈ O}
  obtain ⟨ρ₀, hρ₀, hρ₀t, hρ₀W, hρ₀d⟩ := exists_disc_radii (κ := κ) (c := fun k => Q k.1)
    (fun k l h => Subtype.ext (hQ h)) (W := fun _ => O ∩ Aᶜ)
    fun k => inter_mem (hO.mem_nhds k.2) (hAc.isOpen_compl.mem_nhds (hAQ k.1))
  have hρ : ∀ k : κ, ∃ r : ℝ, r ∈ Ioc 0 (ρ₀ k) ∧ Winds (fun θ => G ((chartAt ℂ (Q k.1)).symm
      (chartAt ℂ (Q k.1) (Q k.1) + r * rim θ))) 2 := fun k =>
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 (ρ₀ k) from Ioc_mem_nhdsGT (hρ₀ k)).and
      (hGQ k.1 k.2)).exists
  choose ρ hρ hρw using hρ
  set φ : κ → OpenPartialHomeomorph S ℂ := fun k => chartAt ℂ (Q k.1) with hφdef
  have hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := fun k =>
    IsManifold.chart_mem_maximalAtlas (Q k.1)
  set B : κ → Set S := fun k => (φ k).symm '' ball (φ k (Q k.1)) (ρ k)
  set D : κ → Set S := fun k => (φ k).symm '' closedBall (φ k (Q k.1)) (ρ k)
  have hDD : ∀ k, D k ⊆ (φ k).symm '' closedBall (φ k (Q k.1)) (ρ₀ k) := fun k =>
    image_mono (closedBall_subset_closedBall (hρ k).2)
  have hBD : ∀ k, B k ⊆ D k := fun k => image_mono ball_subset_closedBall
  have hρt : ∀ k, closedBall (φ k (Q k.1)) (ρ k) ⊆ (φ k).target := fun k =>
    (closedBall_subset_closedBall (hρ k).2).trans (hρ₀t k)
  have hDs : ∀ k, ∀ p ∈ D k, p ∈ (φ k).source := fun k p ⟨u, hu, hup⟩ =>
    hup ▸ (φ k).map_target (hρt k hu)
  have hQB : ∀ k : κ, Q k.1 ∈ B k := fun k => ⟨φ k (Q k.1), mem_ball_self (hρ k).1,
    (φ k).left_inv (mem_chart_source ℂ (Q k.1))⟩
  have hDO : ∀ k, ∀ p ∈ D k, p ∈ O ∧ p ∉ A := fun k p hp => hρ₀W k (hDD k hp)
  have hd : ∀ {k l p}, p ∈ D k → p ∈ D l → k = l := fun {k l p} hk hl => by_contra fun hne =>
    disjoint_left.1 (hρ₀d hne) (hDD k hk) (hDD l hl)
  have hBo : ∀ k, IsOpen (B k) := fun k => (φ k).symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans (hρt k))
  have hDc : ∀ k, IsClosed (D k) := fun k => ((isCompact_closedBall _ _).image_of_continuousOn
    ((φ k).continuousOn_symm.mono (hρt k))).isClosed
  have hrim : ∀ k, ∀ p ∈ D k, p ∉ B k → ‖φ k p - φ k (Q k.1)‖ = ρ k := fun k p ⟨u, hu, hup⟩ hb => by
    rw [← hup, (φ k).right_inv (hρt k hu)]
    refine le_antisymm (by simpa [dist_eq_norm] using hu) (not_lt.1 fun hlt => hb ⟨u, ?_, hup⟩)
    simpa [dist_eq_norm] using hlt
  choose E hEc hE0 hEw using fun k => exists_factor_fill
    (u₀ := φ k (Q k.1)) (q₀ := φ k (Q k.1)) (by simpa using (hρ k).1)
    (w := fun u => G ((φ k).symm u)) (hρw k)
  -- the gluings in the discs
  have hdom : ∀ k, ∀ a ∈ K, Δ a.1 a.2 ∈ D k → a ∈ pathDomain (fun _ : ℝ => single (Q k.1)) Δ
      ⟨φ k, hφ k⟩ := fun k a _ hD => ⟨fun p hp => by
    rw [mem_points_single.1 hp]; exact mem_chart_source ℂ _, fun p hp => by
    rw [mem_points_single.1 hp]; exact hDs k _ hD⟩
  set P : ℝ × ℝ → ℂ := fun a => ∏ i, F i a with hP
  set R : κ → ℝ × ℝ → ℂ := fun k a =>
    s k.1 ⟨φ k, hφ k⟩ a * ∏ i ∈ Finset.univ.erase k.1, F i a with hR
  have hPR : ∀ k, ∀ a ∈ K, Δ a.1 a.2 ∈ D k →
      P a = (φ k (Δ a.1 a.2) - φ k (Q k.1)) * R k a := fun k a ha hD => by
    rw [hP, hR]
    simp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k.1), (hF k.1).eq_mul _ a ha (hdom k a ha hD)]
    simp only [resultant, single, pairProd_mk, Finset.univ_unique, Finset.prod_const,
      Finset.card_singleton, pow_one]
    ring
  have hFne : ∀ i, ∀ a ∈ K, Δ a.1 a.2 ≠ Q i → F i a ≠ 0 := fun i a ha hne =>
    (hF i).apply_ne_zero ha fun h => hne (mem_points_single.1 h)
  have hRne : ∀ k, ∀ a ∈ K, Δ a.1 a.2 ∈ D k → R k a ≠ 0 := fun k a ha hD =>
    mul_ne_zero ((hF k.1).ne_zero _ a ha (hdom k a ha hD)) (Finset.prod_ne_zero_iff.2 fun i hi =>
      hFne i a ha fun e => (Finset.mem_erase.1 hi).1 (by
        have hiO : Q i ∈ O := e ▸ hΔO a ha
        exact congrArg Subtype.val (hd (k := ⟨i, hiO⟩) (l := k) (hBD _ (hQB ⟨i, hiO⟩)) (e ▸ hD))))
  have hRc : ∀ k, ContinuousOn (R k) {a ∈ K | Δ a.1 a.2 ∈ D k} := fun k => by
    refine ContinuousOn.mul (fun a ha => ?_) (continuousOn_finsetProd _ fun i _ =>
      (hF i).continuousOn.mono fun a ha => ha.1)
    exact ((hF k.1).continuousWithinAt _ a ha.1 (hdom k a ha.1 ha.2)).mono fun a ha => ha.1
  -- the factor without zeros
  set U : ℝ × ℝ → ℂ := fun a => if h : ∃ k, Δ a.1 a.2 ∈ B k then
    E h.choose (φ h.choose (Δ a.1 a.2)) / R h.choose a ^ 2 else G (Δ a.1 a.2) / P a ^ 2 with hU
  have hUO : ∀ a, (∀ k, Δ a.1 a.2 ∉ B k) → U a = G (Δ a.1 a.2) / P a ^ 2 := fun a ha =>
    dif_neg fun ⟨k, hk⟩ => ha k hk
  have hUD : ∀ k, ∀ a ∈ K, Δ a.1 a.2 ∈ D k → U a = E k (φ k (Δ a.1 a.2)) / R k a ^ 2 := by
    intro k a ha hD
    by_cases hb : Δ a.1 a.2 ∈ B k
    · have hh : ∃ l, Δ a.1 a.2 ∈ B l := ⟨k, hb⟩
      have hl : hh.choose = k := hd (hBD _ hh.choose_spec) hD
      simp only [hU, dif_pos hh, hl]
    · have hE := hEw k _ (hrim k _ hD hb)
      have hne : φ k (Δ a.1 a.2) - φ k (Q k.1) ≠ 0 := norm_pos_iff.1 (by
        rw [hrim k _ hD hb]; exact (hρ k).1)
      have hRa := hRne k a ha hD
      rw [hUO a fun l hl => hb (hd (hBD l hl) hD ▸ hl), hPR k a ha hD]
      rw [(φ k).left_inv (hDs k _ hD)] at hE
      rw [← hE, mul_pow]
      have h2 : (φ k (Δ a.1 a.2) - φ k (Q k.1)) ^ (2 : ℤ) =
        (φ k (Δ a.1 a.2) - φ k (Q k.1)) ^ 2 := by norm_cast
      rw [h2]
      field_simp
  have hΔQ : ∀ a ∈ K, (∀ k, Δ a.1 a.2 ∉ B k) → Δ a.1 a.2 ∈ O \ range Q := fun a ha hb =>
    ⟨hΔO a ha, fun ⟨i, hi⟩ => by
      have hiO : Q i ∈ O := by rw [hi]; exact hΔO a ha
      exact hb ⟨i, hiO⟩ (by rw [← hi]; exact hQB ⟨i, hiO⟩)⟩
  have hPne : ∀ a ∈ K, (∀ k, Δ a.1 a.2 ∉ B k) → P a ≠ 0 := fun a ha hb =>
    Finset.prod_ne_zero_iff.2 fun i _ => hFne i a ha fun e => (hΔQ a ha hb).2 ⟨i, e.symm⟩
  have hUc : ContinuousOn U K := by
    let Z : Option κ → Set S := fun o => o.elim (⋃ k, B k)ᶜ D
    have hZ : ∀ o, IsClosed (Z o) := by
      rintro (_ | k)
      exacts [(isOpen_iUnion hBo).isClosed_compl, hDc k]
    have hX : K ⊆ ⋃ o, K ∩ (fun a : ℝ × ℝ => Δ a.1 a.2) ⁻¹' Z o := fun a ha => by
      by_cases h : Δ a.1 a.2 ∈ (⋃ k, B k)ᶜ
      · exact mem_iUnion.2 ⟨none, ha, h⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 h)
        exact mem_iUnion.2 ⟨some k, ha, hBD k hk⟩
    have hon : ∀ o, ContinuousOn U (K ∩ (fun a : ℝ × ℝ => Δ a.1 a.2) ⁻¹' Z o) := by
      rintro (_ | k)
      · have hb : ∀ a ∈ K ∩ (fun a : ℝ × ℝ => Δ a.1 a.2) ⁻¹' Z none, ∀ k, Δ a.1 a.2 ∉ B k :=
          fun a ha k hk => ha.2 (mem_iUnion.2 ⟨k, hk⟩)
        refine ((hG.comp (hΔ.mono inter_subset_left) fun a ha => hΔQ a ha.1 (hb a ha)).div
          ((continuousOn_finsetProd _ fun i _ => (hF i).continuousOn.mono inter_subset_left).pow 2)
          fun a ha => pow_ne_zero 2 (hPne a ha.1 (hb a ha))).congr fun a ha => hUO a (hb a ha)
      · exact (((hEc k).comp_continuousOn ((φ k).continuousOn.comp (hΔ.mono inter_subset_left)
          fun a ha => hDs k _ ha.2)).div ((hRc k).pow 2)
          fun a ha => pow_ne_zero 2 (hRne k a ha.1 ha.2)).congr fun a ha => hUD k a ha.1 ha.2
    intro a ha
    refine ContinuousWithinAt.mono ?_ hX
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro o
    by_cases h : a ∈ K ∩ (fun a : ℝ × ℝ => Δ a.1 a.2) ⁻¹' Z o
    · exact hon o a h
    · exact continuousWithinAt_of_notMem_closure fun hc => h ((hΔ.preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) (hZ o)).closure_subset hc)
  have hU0 : ∀ a ∈ K, U a ≠ 0 := fun a ha => by
    by_cases hb : ∃ k, Δ a.1 a.2 ∈ B k
    · obtain ⟨k, hk⟩ := hb
      rw [hUD k a ha (hBD k hk)]
      exact div_ne_zero (hE0 k _) (pow_ne_zero 2 (hRne k a ha (hBD k hk)))
    · have hb' : ∀ k, Δ a.1 a.2 ∉ B k := fun k hk => hb ⟨k, hk⟩
      rw [hUO a hb']
      exact div_ne_zero (hG0 _ (hΔQ a ha hb')) (pow_ne_zero 2 (hPne a ha hb'))
  have hUcl : ∀ x ∈ Icc (0 : ℝ) 1, U (x, 1) = U (x, 0) := fun x hx => by
    have hFe : ∀ i, F i (x, 1) = F i (x, 0) := fun i => (hF i).apply_one hx (hcl x hx)
    have e : Δ x 1 = Δ x 0 := (hcl x hx).symm
    by_cases hb : ∃ k, Δ x 0 ∈ B k
    · obtain ⟨k, hk⟩ := hb
      have hD := hBD k hk
      rw [hUD k (x, 0) ⟨hx, m₀⟩ hD, hUD k (x, 1) ⟨hx, m₁⟩ (show Δ x 1 ∈ D k from e ▸ hD)]
      simp only [hR, e, hFe, (hF k.1).closed _ x hx (hdom k (x, 0) ⟨hx, m₀⟩ hD)]
    · have hb' : ∀ k, Δ x 0 ∉ B k := fun k hk => hb ⟨k, hk⟩
      rw [hUO (x, 0) hb', hUO (x, 1) (show ∀ k, Δ x 1 ∉ B k from e ▸ hb')]
      simp only [hP, e, hFe]
  -- the increments
  have key : ∀ x ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) 1, Δ x t ∈ A) →
      increment (fun t => G (Δ x t)) 0 1 = increment (fun t => U (x, t)) 0 1 +
        ((2 * ∑ k, turns (F k) x : ℤ) : ℂ) * (2 * π * Complex.I) := by
    intro x hx hxA
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, Δ x t ∉ B k := fun t ht k hk =>
      (hDO k _ (hBD k hk)).2 (hxA t ht)
    have hFl : ∀ i, ContinuousOn (fun t => F i (x, t)) (uIcc 0 1) := fun i => hI ▸
      (hF i).continuousOn.comp (f := fun t => (x, t)) (by fun_prop) fun t ht => ⟨hx, ht⟩
    have hoff : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Δ x t ≠ Q i := fun i t ht e => hAQ i (e ▸ hxA t ht)
    have hF0 : ∀ i, ∀ t ∈ uIcc (0 : ℝ) 1, F i (x, t) ≠ 0 := fun i t ht =>
      hFne i (x, t) ⟨hx, hI ▸ ht⟩ (hoff i t (hI ▸ ht))
    have hPl : ContinuousOn (fun t => P (x, t)) (uIcc 0 1) :=
      continuousOn_finsetProd _ fun i _ => hFl i
    have hP0 : ∀ t ∈ uIcc (0 : ℝ) 1, P (x, t) ≠ 0 := fun t ht =>
      hPne (x, t) ⟨hx, hI ▸ ht⟩ (hb t (hI ▸ ht))
    have hUl : ContinuousOn (fun t => U (x, t)) (uIcc 0 1) := hI ▸
      hUc.comp (f := fun t => (x, t)) (by fun_prop) fun t ht => ⟨hx, ht⟩
    have e : EqOn (fun t => G (Δ x t)) (fun t => U (x, t) * (P (x, t) * P (x, t))) (uIcc 0 1) :=
      fun t ht => by
        have := hP0 t ht
        simp only [hUO (x, t) (hb t (hI ▸ ht))]
        field_simp
    have hsum : increment (fun t => P (x, t)) 0 1 =
        ((∑ k, turns (F k) x : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [show (fun t => P (x, t)) = fun t => ∏ i, F i (x, t) from rfl,
        increment_prod _ (fun i _ => hFl i) fun i _ => hF0 i, Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => ((hF i).turns_mul hx (hcl x hx) fun t ht h =>
        hoff i t ht (mem_points_single.1 h)).symm
    rw [increment_congr e, increment_mul (g := fun t => P (x, t) * P (x, t)) hUl
      (fun t ht => hU0 _ ⟨hx, hI ▸ ht⟩) (hPl.mul hPl)
      fun t ht => mul_ne_zero (hP0 t ht) (hP0 t ht), increment_mul hPl hP0 hPl hP0, hsum]
    push_cast
    ring
  have e₀ := key 0 m₀ fun t ht => Or.inl ⟨t, ht, rfl⟩
  have e₁ := key 1 m₁ fun t ht => Or.inr ⟨t, ht, rfl⟩
  have eU := increment_eq_of_ne_zero (c := id) (a := 0) (b := 1) hUc continuousOn_id
    (fun x hx => hI ▸ hx) (fun x hx t ht => hU0 _ ⟨hI ▸ hx, ht⟩) fun x hx => hUcl x (hI ▸ hx)
  simp only [id] at eU
  rw [hn₀] at e₀
  rw [hn₁] at e₁
  have : ((n₁ - n₀ : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((2 * ∑ k, (turns (F k) 1 - turns (F k) 0) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [Finset.sum_sub_distrib]
    push_cast at e₀ e₁ ⊢
    linear_combination e₁ - e₀ - eU
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero this

/-- **The change of the turns**: along a circle pushed to the left the turns against the fields of a
moving tuple change by two whenever a point of the tuple passes the pushed circle from its right to
its left. -/
theorem IsTupleField.eventually_turn_sub_eq (hV : IsContinuousField V) (hΦ : IsPush Φ V)
    (hq : ∀ k, ContinuousOn (fun t => q t k) (Icc 0 1))
    (hqi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (q t))
    (hY : IsTupleField V Φ a z q Y) {g : Fin d → Circle → S} (hg : IsCurveFamily g)
    (hPg : PointsTo g (fun _ => 1) V) (hz : ∀ k t, g k t ≠ z) {k : Fin d} {n₀ n₁ : ℤ}
    (h₀ : IsPushedTurn V Φ (Y 0) (g k) n₀) (h₁ : IsPushedTurn V Φ (Y 1) (g k) n₁) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, n₁ - n₀ =
      2 * passNumber (fun t => SymmetricProductSpace.mk (q t)) (fun _ => loopAt (Φ r ∘ g k) 0) := by
  have m₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hgc := hg.continuous k
  -- the field has no zeros on the pushed curves
  set O : Set S := {p | V p ≠ 0} \ {z} with hOdef
  have hO : IsOpen O := by
    refine IsOpen.sdiff (isOpen_iff_mem_nhds.2 fun p hp => ?_) isClosed_singleton
    set φ := chartAt ℂ p
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hs := φ.open_source.mem_nhds (mem_chart_source ℂ p)
    filter_upwards [((hV φ hφ).continuousAt hs).eventually_ne (by rwa [component_chartAt])]
      with w hw hw0 using hw (by rw [component, hw0, mul_zero])
  have hΔc : Continuous fun x : ℝ × Circle => Φ x.1 (g k x.2) :=
    hΦ.continuous.comp (f := fun x : ℝ × Circle => (x.1, g k x.2)) (by fun_prop)
  have near : ∀ {U : Set S}, IsOpen U → (∀ u, g k u ∈ U) →
      ∀ᶠ r : ℝ in 𝓝 0, ∀ u, Φ r (g k u) ∈ U := by
    intro U hU hgU
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (K := univ)
      (P := fun r u => Φ r (g k u) ∈ U) fun u _ => hΔc.continuousAt.eventually_mem
        (hU.mem_nhds (by simpa [hΦ.apply_zero] using hgU u))
    simpa using this
  have hgO : ∀ u, g k u ∈ O := fun u => ⟨fun h => by simpa [h] using hPg k u, hz k u⟩
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ r ∈ Icc 0 ε, ∀ u, Φ r (g k u) ∈ O := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (near hO hgO)
    refine ⟨ε / 2, half_pos hε, fun r hr => h ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    linarith [hr.2]
  have good : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i u, Φ r (g k u) ≠ q t i := by
    refine fun t _ => eventually_all.2 fun i => ?_
    by_cases hi : q t i ∈ range (g k)
    · obtain ⟨w, hw⟩ := hi
      obtain ⟨δ, hδ, hsep⟩ := hΦ.exists_separation hg hPg
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr u e
      refine hsep r 0 (by rw [abs_of_pos hr.1]; exact hr.2) (by simpa using hδ) (by simp)
        (fun h => hr.1.ne' h.1) k k u w ?_
      rw [e, hΦ.apply_zero, hw]
    · exact nhdsWithin_le_nhds (near isOpen_compl_singleton fun u hu => hi ⟨u, hu⟩)
  -- the turns along the pushed curves
  set W : ℝ → ℝ → ℤ → Prop := fun t r n =>
    Winds (fun θ => V (Φ r (g k (Circle.exp θ))) / Y t (Φ r (g k (Circle.exp θ)))) n with hW
  have hexp : ∀ r, Continuous fun θ : ℝ => Φ r (g k (Circle.exp θ)) := fun r =>
    hΔc.comp (f := fun θ : ℝ => (r, Circle.exp θ)) (by fun_prop)
  have hoff : ∀ {t r}, r ∈ Icc 0 ε → (∀ i u, Φ r (g k u) ≠ q t i) →
      ∀ u, Φ r (g k u) ∉ insert z (range (q t)) := fun hr h u hu =>
    hu.elim (hεO _ hr u).2 fun ⟨i, hi⟩ => h i u hi.symm
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 ε, (∀ i u, Φ r (g k u) ≠ q t i) → ∃ n, W t r n :=
    fun t ht r hr h => exists_winds ((hY.continuousOn_div_field hV).comp_continuous
      (f := fun θ : ℝ => (t, Φ r (g k (Circle.exp θ)))) (continuous_const.prodMk (hexp r))
      fun θ => ⟨ht, hoff hr h _⟩)
      (fun θ => div_ne_zero (hεO r hr _).1 (hY.ne_zero t ht _ (hoff hr h _)))
      fun θ => by simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- the gluings
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 ε with hK
  have hfam : ∀ i, IsClosedFamily K (fun x : ℝ × ℝ => single (q x.1 i))
      fun x => loopAt (Φ x.2 ∘ g k) 0 := fun i =>
    ⟨(IND.continuous_single continuous_id).comp_continuousOn ((hq i).comp
      continuous_fst.continuousOn fun x hx => hx.1),
      (hΔc.comp (f := fun a : (ℝ × ℝ) × ℝ => (a.1.2, Circle.exp (0 + a.2 * (2 * π))))
        (by fun_prop)).continuousOn, fun x _ => loopAt_zero_eq _ _⟩
  have hray : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ K := fun x hx t ht =>
    ⟨smul_mem_unitInterval _ hx.1 t ht, mul_nonneg ht.1 hx.2.1,
      (mul_le_of_le_one_left hx.2.1 ht.2).trans hx.2.2⟩
  choose s F hF using fun i =>
    exists_isClosedGluing (isCompact_Icc.prod isCompact_Icc) hray (hfam i)
  have hsame : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 ε, ∀ r' ∈ Icc 0 ε, (∀ i u, Φ r (g k u) ≠ q t i) →
      (∀ i u, Φ r' (g k u) ≠ q t i) → ∀ n n', W t r n → W t r' n' →
      n' - n = 2 * ∑ i, (turns (F i) (t, r') - turns (F i) (t, r)) := by
    intro t ht r hr r' hr' h h' n n' hn hn'
    have hm : ∀ x ∈ Icc (0 : ℝ) 1, r + x * (r' - r) ∈ Icc 0 ε := fun x hx =>
      ⟨by nlinarith [hx.1, hx.2, hr.1, hr'.1], by nlinarith [hx.1, hx.2, hr.2, hr'.2]⟩
    have hc : ContinuousOn (fun x : ℝ => (t, r + x * (r' - r))) (Icc 0 1) := by fun_prop
    have hcK : MapsTo (fun x : ℝ => (t, r + x * (r' - r))) (Icc 0 1) K := fun x hx => ⟨ht, hm x hx⟩
    have key := sub_eq_two_mul_sum_turns (hqi t ht) hO (G := fun p => V p / Y t p)
      ((hY.continuousOn_div_field hV).comp (f := fun p => (t, p)) (by fun_prop)
        fun p hp => ⟨ht, fun h => h.elim hp.1.2 hp.2⟩)
      (fun p hp => div_ne_zero hp.1.1 (hY.ne_zero t ht p fun h => h.elim hp.1.2 hp.2))
      (fun i hi => hY.eventually_winds_div hV ht hi.1)
      (Δ := fun x => loopAt (Φ (r + x * (r' - r)) ∘ g k) 0)
      (hΔc.comp (f := fun a : ℝ × ℝ => (r + a.1 * (r' - r), Circle.exp (0 + a.2 * (2 * π))))
        (by fun_prop)).continuousOn (fun a ha => hεO _ (hm _ ha.1) _)
      (fun x _ => loopAt_zero_eq _ _) (fun i u _ => by simpa [loopAt] using h i _)
      (fun i u _ => by simpa [loopAt] using h' i _) (fun i => (hF i).comp hc hcK)
      (n₀ := n) (n₁ := n')
      (by simpa using increment_loopAt_of_winds (G := fun p => V p / Y t p) (γ := Φ r ∘ g k) hn)
      (by simpa using increment_loopAt_of_winds (G := fun p => V p / Y t p) (γ := Φ r' ∘ g k) hn')
    simpa [turns] using key
  -- the difference does not depend on the push
  have hIoc : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Icc 0 ε :=
    mem_of_superset (Ioc_mem_nhdsGT hε) Ioc_subset_Icc_self
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, ∃ N : ℤ, ∀ r ∈ Icc 0 ε, (∀ i u, Φ r (g k u) ≠ q t i) →
      ∀ n, W t r n → n - 2 * ∑ i, turns (F i) (t, r) = N := by
    intro t ht
    obtain ⟨r, h, hr⟩ := ((good t ht).and hIoc).exists
    obtain ⟨n, hn⟩ := hex t ht r hr h
    refine ⟨n - 2 * ∑ i, turns (F i) (t, r), fun r' hr' h' n' hn' => ?_⟩
    have := hsame t ht r hr r' hr' h h' n n' hn hn'
    rw [Finset.sum_sub_distrib] at this
    linarith
  choose! N hN using hN
  have hNc : ContinuousOn N (Icc 0 1) := by
    intro t ht
    obtain ⟨r, h, hr⟩ := ((good t ht).and hIoc).exists
    obtain ⟨n, hn⟩ := hex t ht r hr h
    have hcl : IsClosed (range fun u => Φ r (g k u)) :=
      (isCompact_range (hΔc.comp (f := fun u => (r, u)) (by fun_prop))).isClosed
    have hev : ∀ᶠ t' in 𝓝[Icc 0 1] t, ∀ i u, Φ r (g k u) ≠ q t' i := eventually_all.2 fun i => by
      filter_upwards [(hq i t ht).eventually_mem (hcl.isOpen_compl.mem_nhds
        fun ⟨u, hu⟩ => h i u hu)] with t' ht' u hu using ht' ⟨u, hu⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine (tendsto_const_nhds (x := N t)).congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hδ)] with t' ht'
    have hseg : ∀ x ∈ uIcc t t', x ∈ Icc (0 : ℝ) 1 ∧ ∀ i u, Φ r (g k u) ≠ q x i := fun x hx => by
      have hx₁ : x ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht ht'.1 hx
      have hx₂ : x ∈ ball t δ := by
        rw [← segment_eq_uIcc] at hx
        exact (convex_ball t δ).segment_subset (mem_ball_self hδ) ht'.2 hx
      exact ⟨hx₁, hball ⟨hx₂, hx₁⟩⟩
    have hm : ∀ τ ∈ Icc (0 : ℝ) 1, t + τ * (t' - t) ∈ uIcc t t' := fun τ hτ => by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨τ, hτ, rfl⟩
    have hn' : W t' r n := by
      have := winds_of_homotopy (n := n)
        (G := fun τ θ => V (Φ r (g k (Circle.exp θ))) /
          Y (t + τ * (t' - t)) (Φ r (g k (Circle.exp θ))))
        ((hY.continuousOn_div_field hV).comp
          (f := fun x : ℝ × ℝ => (t + x.1 * (t' - t), Φ r (g k (Circle.exp x.2))))
          (Continuous.prodMk (by fun_prop) ((hexp r).comp continuous_snd)).continuousOn
          fun x hx => ⟨(hseg _ (hm _ hx.1)).1, hoff hr (hseg _ (hm _ hx.1)).2 _⟩)
        (fun τ hτ θ => div_ne_zero (hεO r hr _).1
          (hY.ne_zero _ (hseg _ (hm _ hτ)).1 _ (hoff hr (hseg _ (hm _ hτ)).2 _)))
        (fun τ _ θ => by simp only [Circle.exp_add, Circle.exp_two_pi, mul_one])
        (by simpa using hn)
      simpa using this
    rw [← hN t ht r hr h n hn, ← hN t' ht'.1 r hr (hseg t' right_mem_uIcc).2 n hn']
    refine congrArg (fun m => n - 2 * m) (Finset.sum_congr rfl fun i _ => ?_)
    exact (hF i).turns_eq (hfam i) (c := fun x => (x, r)) (by fun_prop)
      (fun x hx => ⟨(hseg x hx).1, hr⟩) fun x hx u _ hu =>
        (hseg x hx).2 i _ (mem_points_single.1 hu)
  have hN01 : N 0 = N 1 := isPreconnected_Icc.constant hNc m₀ m₁
  filter_upwards [h₀, h₁, good 0 m₀, good 1 m₁, hIoc] with r a₀ a₁ g₀ g₁ hr
  have e₀ := hN 0 m₀ r hr g₀ n₀ a₀
  have e₁ := hN 1 m₁ r hr g₁ n₁ a₁
  have e : passNumber (fun t => SymmetricProductSpace.mk (q t)) (fun _ => loopAt (Φ r ∘ g k) 0) =
      ∑ i, (turns (F i) (1, r) - turns (F i) (0, r)) :=
    (passNumber_mk (p := fun i t => q t i) (Δ := fun _ => loopAt (Φ r ∘ g k) 0) hq
      (hΔc.comp (f := fun a : ℝ × ℝ => (r, Circle.exp (0 + a.2 * (2 * π))))
        (by fun_prop)).continuousOn (fun x _ => loopAt_zero_eq _ _) (fun i u _ => g₀ i _)
      fun i u _ => g₁ i _).trans (Finset.sum_congr rfl fun i _ => passNumber_comp (hfam i) (hF i)
        (c := fun x => (x, r)) (by fun_prop) (fun x hx => ⟨hx, hr⟩)
        (fun u _ hu => g₀ i _ (mem_points_single.1 hu))
        fun u _ hu => g₁ i _ (mem_points_single.1 hu))
  rw [e, Finset.sum_sub_distrib]
  linarith

end FloerAnalysis.TriangleSpinClass

end
