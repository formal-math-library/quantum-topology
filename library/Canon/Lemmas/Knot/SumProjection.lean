/-
Knots in sum position with regular vertical projections.
-/
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.SumPosition

/-!
# Sum positions in general position

Three knots in sum position (`Knot.IsSumPosition`) can be moved, all three by one linear shear of
`ℝ³`, to a sum position in which each of them has a regular vertical projection.  The shears
`p ↦ p - z(p) w` along horizontal vectors `w` fix the plane `z = 0` pointwise, hence the unit
circle of that plane along which the summands are capped; for small `w` they keep the rest of the
first summand on the left of the plane `x = 0` and the rest of the second on its right; and the
vertical projection of a sheared curve is the projection of the curve along `(w, 1)`, which is a
regular direction for the three knots at once for almost every `w`.

## Main results

* `Knot.IsSumPosition.exists_shear`: small horizontal shears keep a sum position.
* `Knot.IsSumPosition.exists_isotopic_isProjectionOf`: three knots in sum position are isotopic to
  three knots in sum position that are projected onto plane diagrams.
-/

open scoped Manifold ContDiff

namespace Knot

open RegularProjection

/-- The first coordinate of a sheared point. -/
theorem shear_one_apply_zero (w p : EuclideanSpace ℝ (Fin 3)) :
    shear w 1 p 0 = p 0 - p 2 * w 0 := by
  simp [shear_apply]

/-- A shear along any vector fixes the points of the plane `z = 0`. -/
theorem shear_eq_self_of_apply_two_eq_zero (w : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) : shear w u p = p := by
  simp [shear_apply, hp]

/-- Let `k` be a closed curve in `ℝ³` and `a` a periodic continuous function of the parameter
such that `k` lies in the open half-space `x < 0` at the parameters with `a ≤ 0`.  Then the shears
of `ℝ³` along all sufficiently small vectors keep `k` in that half-space at these parameters. -/
theorem exists_forall_shear_apply_zero_neg {k : ℝ → EuclideanSpace ℝ (Fin 3)} {a : ℝ → ℝ}
    (hk : Continuous k) (ha : Continuous a) (hkper : Function.Periodic k (2 * Real.pi))
    (haper : Function.Periodic a (2 * Real.pi)) (h : ∀ t, a t ≤ 0 → (k t) 0 < 0) :
    ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), |w 0| < ε → ∀ t, a t ≤ 0 →
      shear w 1 (k t) 0 < 0 := by
  have hf : Continuous fun t => (k t) 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hk
  have hg : Continuous fun t => (k t) 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous.comp hk
  set K : Set ℝ := Set.Icc 0 (2 * Real.pi) ∩ {t | a t ≤ 0} with hK
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le ha continuous_const)
  -- the curve stays at a definite distance from the plane `x = 0` over `K`
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ t ∈ K, (k t) 0 ≤ -δ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun t ht => absurd ht (by rw [hKe]; exact Set.notMem_empty t)⟩
    · obtain ⟨t₁, ht₁, hmax⟩ := hKc.exists_isMaxOn hKne hf.continuousOn
      refine ⟨-(k t₁) 0, neg_pos.2 (h t₁ ht₁.2), fun t ht => ?_⟩
      rw [neg_neg]
      exact hmax ht
  -- the height is bounded over a period
  obtain ⟨Z, hZ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hg.continuousOn
  have hZ0 : 0 ≤ |Z| := abs_nonneg Z
  refine ⟨δ / (|Z| + 1), div_pos hδ (by linarith), fun w hw t hat => ?_⟩
  -- reduce the parameter to a period
  have hper : Function.Periodic (fun t => (k t, a t)) (2 * Real.pi) := fun t => by
    show (k (t + 2 * Real.pi), a (t + 2 * Real.pi)) = (k t, a t)
    rw [hkper t, haper t]
  obtain ⟨t₀, ht₀, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  have hk0 : k t = k t₀ := congrArg Prod.fst heq
  have ha0 : a t = a t₀ := congrArg Prod.snd heq
  have ht₀K : t₀ ∈ K := ⟨⟨ht₀.1, ht₀.2.le⟩, by rw [Set.mem_ofPred_eq, ← ha0]; exact hat⟩
  have h1 : (k t₀) 0 ≤ -δ := hδK t₀ ht₀K
  have h2 : |(k t₀) 2| ≤ |Z| := by
    have := hZ t₀ ⟨ht₀.1, ht₀.2.le⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self Z)
  have h3 : |(k t₀) 2 * w 0| ≤ |Z| * (δ / (|Z| + 1)) := by
    rw [abs_mul]
    exact mul_le_mul h2 hw.le (abs_nonneg _) hZ0
  have h4 : |Z| * (δ / (|Z| + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  rw [hk0, shear_one_apply_zero]
  have h5 := neg_abs_le ((k t₀) 2 * w 0)
  linarith

/-- The shears of `ℝ³` along all sufficiently small horizontal vectors keep a right-capped closed
curve right-capped. -/
theorem IsRightCapped.exists_shear {k : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : Continuous k)
    (hper : Function.Periodic k (2 * Real.pi)) (h : IsRightCapped k) :
    ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), |w 0| < ε →
      IsRightCapped fun t => shear w 1 (k t) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  obtain ⟨ε, hε, hsh⟩ := exists_forall_shear_apply_zero_neg (a := fun t => Real.cos t - c) hk
    (Real.continuous_cos.sub continuous_const) hper
    (fun t => by show Real.cos (t + 2 * Real.pi) - c = Real.cos t - c; rw [Real.cos_add_two_pi])
    (fun t ht => hrest t (by linarith [show Real.cos t - c ≤ 0 from ht]))
  refine ⟨ε, hε, fun w hw => ⟨c, hc, fun t ht => ?_, fun t ht => ?_⟩⟩
  · show shear w 1 (k t) = _
    rw [hcap t ht]
    exact shear_eq_self_of_apply_two_eq_zero w 1 (by simp)
  · show shear w 1 (k t) 0 < 0
    by_cases hct : c < Real.cos t
    · rw [hcap t hct, shear_eq_self_of_apply_two_eq_zero w 1 (by simp)]
      simpa using ht
    · exact hsh w hw t (by show Real.cos t - c ≤ 0; linarith [not_lt.1 hct])

/-- The shears of `ℝ³` along all sufficiently small horizontal vectors keep a left-capped closed
curve left-capped. -/
theorem IsLeftCapped.exists_shear {k : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : Continuous k)
    (hper : Function.Periodic k (2 * Real.pi)) (h : IsLeftCapped k) :
    ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), |w 0| < ε →
      IsLeftCapped fun t => shear w 1 (k t) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  obtain ⟨ε, hε, hsh⟩ := exists_forall_shear_apply_zero_neg (k := fun t => -k t)
    (a := fun t => c - Real.cos t) hk.neg (continuous_const.sub Real.continuous_cos)
    (fun t => by show -k (t + 2 * Real.pi) = -k t; rw [hper t])
    (fun t => by show c - Real.cos (t + 2 * Real.pi) = c - Real.cos t; rw [Real.cos_add_two_pi])
    (fun t ht => by
      have h1 := hrest t (by linarith [show c - Real.cos t ≤ 0 from ht])
      simpa using h1)
  refine ⟨ε, hε, fun w hw => ⟨c, hc, fun t ht => ?_, fun t ht => ?_⟩⟩
  · show shear w 1 (k t) = _
    rw [hcap t ht]
    exact shear_eq_self_of_apply_two_eq_zero w 1 (by simp)
  · show 0 < shear w 1 (k t) 0
    by_cases hct : Real.cos t < c
    · rw [hcap t hct, shear_eq_self_of_apply_two_eq_zero w 1 (by simp)]
      simpa using ht
    · have h1 := hsh w hw t (by show c - Real.cos t ≤ 0; linarith [not_lt.1 hct])
      rw [map_neg] at h1
      simpa using h1

/-- The shears of `ℝ³` along all sufficiently small horizontal vectors keep three closed curves
in sum position. -/
theorem IsSumPosition.exists_shear {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) (hper₁ : Function.Periodic k₁ (2 * Real.pi))
    (hper₂ : Function.Periodic k₂ (2 * Real.pi)) (h : IsSumPosition k₁ k₂ k) :
    ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), |w 0| < ε →
      IsSumPosition (fun t => shear w 1 (k₁ t)) (fun t => shear w 1 (k₂ t))
        fun t => shear w 1 (k t) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.1.exists_shear hk₁ hper₁
  obtain ⟨ε₂, hε₂, h₂⟩ := h.2.1.exists_shear hk₂ hper₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw => ⟨h₁ w (hw.trans_le (min_le_left _ _)),
    h₂ w (hw.trans_le (min_le_right _ _)), fun t ht => ?_, fun t ht => ?_⟩⟩
  · show shear w 1 (k t) = shear w 1 (k₂ t)
    rw [h.2.2.1 t ht]
  · show shear w 1 (k t) = shear w 1 (k₁ t)
    rw [h.2.2.2 t ht]

/-- **Sum positions in general position.**  Three knots of `ℝ³` in sum position are isotopic to
three knots in sum position each of which is projected vertically onto a plane diagram. -/
theorem IsSumPosition.exists_isotopic_isProjectionOf
    {k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    ∃ (k₁' k₂' k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D₁ D₂ D : Diagram.PlaneDiagram 1),
      k₁.IsotopicB k₁' ∧ k₂.IsotopicB k₂' ∧ k.IsotopicB k' ∧
        IsSumPosition (k₁' 0) (k₂' 0) (k' 0) ∧
        D₁.IsProjectionOf k₁' ∧ D₂.IsProjectionOf k₂' ∧ D.IsProjectionOf k' := by
  obtain ⟨ε, hε, hsum⟩ := h.exists_shear (k₁.contDiff 0).continuous (k₂.contDiff 0).continuous
    (k₁.periodic 0) (k₂.periodic 0)
  -- a direction close to the vertical that is regular for the three knots at once
  set γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := ![k₁ 0, k₂ 0, k 0] with hγdef
  have hγ : ∀ i, ContDiff ℝ 2 (γ i) := by
    intro i
    fin_cases i
    · exact (k₁.contDiff 0).of_le (WithTop.coe_le_coe.2 le_top)
    · exact (k₂.contDiff 0).of_le (WithTop.coe_le_coe.2 le_top)
    · exact (k.contDiff 0).of_le (WithTop.coe_le_coe.2 le_top)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2 ∧ |v 0| < ε * v 2} :=
    (isOpen_lt continuous_const (coord 2).continuous).inter
      (isOpen_lt (continuous_abs.comp (coord 0).continuous)
        (continuous_const.mul (coord 2).continuous))
  have hne : {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2 ∧ |v 0| < ε * v 2}.Nonempty :=
    ⟨EuclideanSpace.single 2 1, by simp, by simpa using hε⟩
  obtain ⟨v, ⟨hv2, hv0⟩, hv1, hv2', hv3⟩ :=
    (dense_regular_directions hγ).inter_open_nonempty _ hopen hne
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw0 : |w 0| < ε := by
    have : w 0 = v 0 / v 2 := by simp [hw]
    rw [this, abs_div, abs_of_pos hv2, div_lt_iff₀ hv2]
    exact hv0
  -- the three sheared knots
  have key : ∀ (j : Fin 3)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1), L 0 = γ j →
      ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PlaneDiagram 1), L.IsotopicB L' ∧ (L' 0 = fun t => shear w 1 (L 0 t)) ∧
        D.IsProjectionOf L' := by
    intro j L hL
    have hLi : ∀ i : Fin 1, L i = γ j := fun i => by rw [Subsingleton.elim i 0, hL]
    obtain ⟨L', hiso, happ, h1, h2, h3⟩ := exists_isotopic_shear_regular L hv2.ne'
      (fun i t => by rw [hLi i]; exact hv1 j t)
      (fun i i' s t r hr => by rw [hLi i, hLi i']; exact hv2' j j s t r hr)
      (fun i i' i'' s t u a b ha hb hab => by
        rw [hLi i, hLi i', hLi i'']; exact hv3 j j j s t u a b ha hb hab)
    exact ⟨L', Diagram.PlaneDiagram.ofLink L' h1 h2 h3, hiso, funext fun t => happ 0 t,
      Diagram.PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3⟩
  obtain ⟨k₁', D₁, hiso₁, happ₁, hD₁⟩ := key 0 k₁ rfl
  obtain ⟨k₂', D₂, hiso₂, happ₂, hD₂⟩ := key 1 k₂ rfl
  obtain ⟨k', D, hiso, happ, hD⟩ := key 2 k rfl
  refine ⟨k₁', k₂', k', D₁, D₂, D, hiso₁, hiso₂, hiso, ?_, hD₁, hD₂, hD⟩
  rw [happ₁, happ₂, happ]
  exact hsum w hw0

end Knot
