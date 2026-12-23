/-
Framed charts of a knot at a presented sphere, inside a prescribed open set.
-/
import Canon.Lemmas.Knot.SumPrinciple.FramedChart
import Canon.Lemmas.Knot.SumPrinciple.SphereSides
import Canon.Lemmas.Knot.SumPrinciple.Transversal
import Canon.Lemmas.Knot.SumPrinciple.CornerChart

/-!
# Existence of framed charts

A knot that crosses a presented sphere `S` exactly at the parameters `π / 2` and `3π / 2` has a
framed chart at `S` (`Knot.IsFramedChart`), and the chart can be found inside any open set `V`
that contains the two crossing points and in which `S` is a connected piece of surface.

The chart is built from a box chart of `S` inside `V` through the two crossing points
(`Knot.exists_boxChart`) by `Knot.exists_isFramedChart_of_isBoxChart`, which asks that the knot
enter the negative side of the box chart at `π / 2` and leave it at `3π / 2`.  Transversality
at the crossings is given in arbitrary charts and does not depend on the chart
(`Knot.IsBoxChart.exists_velocity_ne_zero`); the direction of the first crossing is arranged by
a half turn of the box chart, and the direction of the second one is then forced, because `S`
has two sides and the knot stays on one of them between the crossings
(`Knot.IsBoxChart.pos_of_neg_of_forall_notMem`).

## Main statements

* `Knot.IsBoxChart.exists_velocity_ne_zero`: transversality does not depend on the box chart.
* `Knot.IsBoxChart.pos_of_neg_of_forall_notMem`: consecutive crossings have opposite
  directions.
* `Knot.exists_isFramedChart_subset`: the framed chart inside `V`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- A function with negative derivative at a zero is positive just before the zero. -/
theorem eventually_pos_left_of_hasDerivAt_neg {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (hd : d < 0) (hx : f x = 0) : ∀ᶠ t in 𝓝[<] x, 0 < f t := by
  have h1 : ∀ᶠ t in 𝓝[≠] x, slope f x t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds hd)
  have h2 : ∀ᶠ t in 𝓝[<] x, slope f x t < 0 :=
    h1.filter_mono (nhdsWithin_mono x fun t ht => ne_of_lt ht)
  filter_upwards [h2, eventually_mem_nhdsWithin] with t ht htx
  rw [slope_def_field, hx, sub_zero] at ht
  have h3 : t - x < 0 := sub_neg.2 htx
  by_contra hcon
  have h4 : f t ≤ 0 := not_lt.1 hcon
  have h5 : 0 ≤ f t / (t - x) := div_nonneg_of_nonpos h4 h3.le
  linarith

/-- A function with negative derivative at a zero is negative just after the zero. -/
theorem eventually_neg_right_of_hasDerivAt_neg {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (hd : d < 0) (hx : f x = 0) : ∀ᶠ t in 𝓝[>] x, f t < 0 := by
  have h1 : ∀ᶠ t in 𝓝[≠] x, slope f x t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds hd)
  have h2 : ∀ᶠ t in 𝓝[>] x, slope f x t < 0 :=
    h1.filter_mono (nhdsWithin_mono x fun t ht => ne_of_gt ht)
  filter_upwards [h2, eventually_mem_nhdsWithin] with t ht htx
  rw [slope_def_field, hx, sub_zero] at ht
  have h3 : 0 < t - x := sub_pos.2 htx
  by_contra hcon
  have h4 : 0 ≤ f t := not_lt.1 hcon
  have h5 : 0 ≤ f t / (t - x) := div_nonneg h4 h3.le
  linarith

namespace IsBoxChart

variable {S N N' U V : Set (EuclideanSpace ℝ (Fin 3))}
  {κ κ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {j : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Transversality does not depend on the box chart.**  If the velocity of a smooth curve `j`
at a point of `S` is, in one box chart of `S`, a vector with nonzero first coordinate, then the
same holds in every box chart of `S` through the point. -/
theorem exists_velocity_ne_zero (hκ : IsBoxChart S N κ) (hκ' : IsBoxChart S N' κ')
    (hj : ContDiff ℝ ∞ j) {t₀ : ℝ} {c c' v' : EuclideanSpace ℝ (Fin 3)} (hc : κ c = j t₀)
    (hc' : κ' c' = j t₀) (hS : j t₀ ∈ S) (hv' : fderiv ℝ κ' c' v' = deriv j t₀)
    (hv'0 : v' 0 ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin 3), fderiv ℝ κ c v = deriv j t₀ ∧ v 0 ≠ 0 := by
  obtain ⟨g, hUo, hgs, hgx, -⟩ := hκ.exists_germ hj
  obtain ⟨g', hUo', hgs', hgx', hgd'⟩ := hκ'.exists_germ hj
  have ht : t₀ ∈ j ⁻¹' range κ := ⟨c, hc⟩
  have ht' : t₀ ∈ j ⁻¹' range κ' := ⟨c', hc'⟩
  have hg0 : g t₀ = c := hgx t₀ c hc.symm
  have hg'0 : g' t₀ = c' := hgx' t₀ c' hc'.symm
  have hgdiff : DifferentiableAt ℝ g t₀ :=
    (hgs.contDiffAt (hUo.mem_nhds ht)).differentiableAt (by simp)
  have hg'd : HasDerivAt g' v' t₀ := hgd' t₀ c' v' hc'.symm hv'
  have hproj : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)},
      HasDerivAt γ w t₀ → HasDerivAt (fun s => (γ s) 0) (w 0) t₀ := fun h =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ h
  -- near `t₀` the curve is the image of its germs
  have hev : ∀ᶠ s in 𝓝 t₀, κ (g s) = j s ∧ κ' (g' s) = j s := by
    filter_upwards [hUo.mem_nhds ht, hUo'.mem_nhds ht'] with s hs hs'
    obtain ⟨x, hx⟩ := hs
    obtain ⟨x', hx'⟩ := hs'
    rw [hgx s x hx.symm, hgx' s x' hx'.symm]
    exact ⟨hx, hx'⟩
  have hc'0 : (g' t₀) 0 = 0 := by
    rw [hg'0]
    exact (hκ'.mem_iff c').1 (hc' ▸ hS)
  have hne : deriv (fun s => (g s) 0) t₀ ≠ 0 := by
    refine deriv_apply_zero_ne_zero_of_flattening (G := κ) (τ := κ') (S := S) (c := g')
      hκ'.contDiff.contDiffAt (hκ'.det_pos _).ne'
      ((hκ.contDiff.differentiable (by simp)) _) (Filter.Eventually.of_forall hκ.mem_iff)
      (Filter.Eventually.of_forall hκ'.mem_iff) hgdiff hg'd.differentiableAt ?_ hc'0 ?_
    · filter_upwards [hev] with s hs
      rw [hs.1, hs.2]
    · rw [(hproj hg'd).deriv]
      exact hv'0
  refine ⟨deriv g t₀, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => κ (g s)) (fderiv ℝ κ (g t₀) (deriv g t₀)) t₀ :=
      ((hκ.contDiff.differentiable (by simp)) (g t₀)).hasFDerivAt.comp_hasDerivAt t₀
        hgdiff.hasDerivAt
    have h2 : (fun s => κ (g s)) =ᶠ[𝓝 t₀] j := by
      filter_upwards [hev] with s hs
      exact hs.1
    rw [← hg0, ← h2.deriv_eq]
    exact h1.deriv.symm
  · rw [← (hproj hgdiff.hasDerivAt).deriv]
    exact hne

/-- **Consecutive crossings have opposite directions.**  Let `κ` be a box chart of `S` that
sends the half-space `x < 0` into `U` and the half-space `x > 0` into `V`, where `U` and `V` are
disjoint open sets with union the complement of `S`.  If a smooth curve `j` passes through the
chart at the parameters `s < t`, does not meet `S` between them, and at `s` moves towards the
negative side of the chart, then at `t` its velocity in the chart, if it is not tangent to the
plane, points to the positive side. -/
theorem pos_of_neg_of_forall_notMem (hκ : IsBoxChart S N κ) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hUVS : U ∪ V = Sᶜ) (h1 : κ '' {x | x 0 < 0} ⊆ U)
    (h2 : κ '' {x | 0 < x 0} ⊆ V) (hj : ContDiff ℝ ∞ j) {s t : ℝ} (hst : s < t)
    (hjS : ∀ r ∈ Ioo s t, j r ∉ S) {a b va vb : EuclideanSpace ℝ (Fin 3)} (ha : κ a = j s)
    (hb : κ b = j t) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hva : fderiv ℝ κ a va = deriv j s)
    (hva0 : va 0 < 0) (hvb : fderiv ℝ κ b vb = deriv j t) (hvb0 : vb 0 ≠ 0) : 0 < vb 0 := by
  obtain ⟨g, hUo, -, hgx, hgd⟩ := hκ.exists_germ hj
  have hproj : ∀ {r : ℝ} {w : EuclideanSpace ℝ (Fin 3)}, HasDerivAt g w r →
      HasDerivAt (fun r => (g r) 0) (w 0) r := fun h =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt _ h
  have hκg : ∀ r ∈ j ⁻¹' range κ, κ (g r) = j r := by
    rintro r ⟨x, hx⟩
    rw [hgx r x hx.symm, hx]
  -- just after `s` the curve is on the side `U`
  obtain ⟨r₁, hr₁, hr₁U⟩ : ∃ r₁ ∈ Ioo s t, j r₁ ∈ U := by
    have e1 : ∀ᶠ r in 𝓝[>] s, (g r) 0 < 0 :=
      eventually_neg_right_of_hasDerivAt_neg (hproj (hgd s a va ha.symm hva)) hva0
        (by rw [hgx s a ha.symm]; exact ha0)
    have e2 : ∀ᶠ r in 𝓝[>] s, r ∈ j ⁻¹' range κ :=
      nhdsWithin_le_nhds (hUo.mem_nhds ⟨a, ha⟩)
    have e3 : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s t := Ioo_mem_nhdsGT hst
    obtain ⟨r, hr1, hr2, hr3⟩ := (e1.and (e2.and e3)).exists
    exact ⟨r, hr3, h1 ⟨g r, hr1, hκg r hr2⟩⟩
  by_contra hcon
  have hvb0' : vb 0 < 0 := lt_of_le_of_ne (not_lt.1 hcon) hvb0
  -- just before `t` the curve would be on the side `V`
  obtain ⟨r₂, hr₂, hr₂V⟩ : ∃ r₂ ∈ Ioo s t, j r₂ ∈ V := by
    have e1 : ∀ᶠ r in 𝓝[<] t, 0 < (g r) 0 :=
      eventually_pos_left_of_hasDerivAt_neg (hproj (hgd t b vb hb.symm hvb)) hvb0'
        (by rw [hgx t b hb.symm]; exact hb0)
    have e2 : ∀ᶠ r in 𝓝[<] t, r ∈ j ⁻¹' range κ :=
      nhdsWithin_le_nhds (hUo.mem_nhds ⟨b, hb⟩)
    have e3 : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo s t := Ioo_mem_nhdsLT hst
    obtain ⟨r, hr1, hr2, hr3⟩ := (e1.and (e2.and e3)).exists
    exact ⟨r, hr3, h2 ⟨g r, hr1, hκg r hr2⟩⟩
  -- but the arc between the crossings stays on one side
  have hpre : IsPreconnected (j '' Ioo s t) :=
    isPreconnected_Ioo.image _ hj.continuous.continuousOn
  have hsub : j '' Ioo s t ⊆ U ∪ V := by
    rw [hUVS]
    rintro _ ⟨r, hr, rfl⟩
    exact hjS r hr
  have hr₂U : j r₂ ∈ U :=
    hpre.subset_left_of_subset_union hU hV hUV hsub ⟨_, ⟨r₁, hr₁, rfl⟩, hr₁U⟩ ⟨r₂, hr₂, rfl⟩
  exact Set.disjoint_left.1 hUV hr₂U hr₂V

end IsBoxChart

/-- **A framed chart inside a prescribed open set.**  Let `S` be a presented sphere and `V` an
open set such that `S ∩ V` is a connected piece of surface.  Let the knot `K` meet `S` only at
parameters with `cos t = 0`, and let it cross `S` at the parameters `π / 2` and `3π / 2`, at
points of `V`: at each of the two parameters there is a smooth injective chart with positive
Jacobian determinant that flattens `S` to the plane `x = 0` and in which the velocity of the
knot has nonzero first coordinate.  Then `K` has a framed chart at `S` with image in `V`. -/
theorem exists_isFramedChart_subset {S V : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPresentedSphere S) (hV : IsOpen V) (hsurf : ∀ p ∈ S ∩ V, IsSurfaceAt S p)
    (hconn : IsPreconnected (S ∩ V)) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ t, K 0 t ∈ S → Real.cos t = 0) (h₁V : K 0 (Real.pi / 2) ∈ V)
    (h₂V : K 0 (3 * Real.pi / 2) ∈ V)
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {c₁ c₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₁i : Function.Injective κ₁)
    (hκ₁d : ∀ x, 0 < (fderiv ℝ κ₁ x).det) (hκ₁S : ∀ x, κ₁ x ∈ S ↔ x 0 = 0)
    (hc₁ : κ₁ c₁ = K 0 (Real.pi / 2)) (hc₁0 : c₁ 0 = 0)
    (hv₁ : fderiv ℝ κ₁ c₁ v₁ = deriv (K 0) (Real.pi / 2)) (hv₁0 : v₁ 0 ≠ 0)
    (hκ₂ : ContDiff ℝ ∞ κ₂) (hκ₂i : Function.Injective κ₂)
    (hκ₂d : ∀ x, 0 < (fderiv ℝ κ₂ x).det) (hκ₂S : ∀ x, κ₂ x ∈ S ↔ x 0 = 0)
    (hc₂ : κ₂ c₂ = K 0 (3 * Real.pi / 2)) (hc₂0 : c₂ 0 = 0)
    (hv₂ : fderiv ℝ κ₂ c₂ v₂ = deriv (K 0) (3 * Real.pi / 2)) (hv₂0 : v₂ 0 ≠ 0) :
    ∃ τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsFramedChart S (K 0) τ ∧ range τ ⊆ V := by
  have hπ := Real.pi_pos
  have hKs : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have h₁S : K 0 (Real.pi / 2) ∈ S := hc₁ ▸ (hκ₁S c₁).2 hc₁0
  have h₂S : K 0 (3 * Real.pi / 2) ∈ S := hc₂ ▸ (hκ₂S c₂).2 hc₂0
  -- the two crossing points are different
  have hne : K 0 (Real.pi / 2) ≠ K 0 (3 * Real.pi / 2) := by
    intro h1
    obtain ⟨-, k, hk⟩ := K.injective h1
    have h2 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      have h3 : (2 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 hπ.ne'
    have h5 : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  -- the knot does not meet the sphere between the crossings
  have harc : ∀ r ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2), K 0 r ∉ S := fun r hr hrS => by
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hr.1 (by linarith [hr.2])
    linarith [hK r hrS]
  -- a box chart inside `V` through the two crossing points
  obtain ⟨κ, hκs, hκi, hκd, hκS, hκV, hκp, hκq⟩ :=
    exists_boxChart hV hsurf hconn ⟨h₁S, h₁V⟩ ⟨h₂S, h₂V⟩ hne
  have hκ : IsBoxChart S V κ := ⟨hκs, hκi, hκd, hκS, hκV⟩
  obtain ⟨w₁, hw₁, hw₁0⟩ := hκ.exists_velocity_ne_zero
    (⟨hκ₁, hκ₁i, hκ₁d, hκ₁S, subset_univ _⟩ : IsBoxChart S univ κ₁) hKs hκp hc₁ h₁S hv₁ hv₁0
  obtain ⟨w₂, hw₂, hw₂0⟩ := hκ.exists_velocity_ne_zero
    (⟨hκ₂, hκ₂i, hκ₂d, hκ₂S, subset_univ _⟩ : IsBoxChart S univ κ₂) hKs hκq hc₂ h₂S hv₂ hv₂0
  obtain ⟨A, B, hA, hB, -, -, hAB, hABS, hcA, hcB, -⟩ := hS.exists_sides
  -- a box chart in which the knot enters the negative side at `π / 2` gives the framed chart
  have key : ∀ (κ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (u₁ u₂ : EuclideanSpace ℝ (Fin 3)), IsBoxChart S V κ' →
      κ' !₂[0, 1, 0] = K 0 (Real.pi / 2) → κ' !₂[0, -1, 0] = K 0 (3 * Real.pi / 2) →
      fderiv ℝ κ' !₂[0, 1, 0] u₁ = deriv (K 0) (Real.pi / 2) → u₁ 0 < 0 →
      fderiv ℝ κ' !₂[0, -1, 0] u₂ = deriv (K 0) (3 * Real.pi / 2) → u₂ 0 ≠ 0 →
      ∃ τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsFramedChart S (K 0) τ ∧ range τ ⊆ V := by
    intro κ' u₁ u₂ hκ' hp hq hu₁ hu₁0 hu₂ hu₂0
    have hst : Real.pi / 2 < 3 * Real.pi / 2 := by linarith
    have hpos : 0 < u₂ 0 := by
      rcases image_halfSpaces_subset_sides hA hB hAB hABS (hcA ▸ subset_union_right)
          (hcB ▸ subset_union_right) hκ'.contDiff.continuous
          (SmoothPush.isOpenMap_of_det_ne_zero hκ'.contDiff fun x => (hκ'.det_pos x).ne')
          hκ'.mem_iff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hκ'.pos_of_neg_of_forall_notMem hA hB hAB hABS h1 h2 hKs hst harc hp hq (by simp)
          (by simp) hu₁ hu₁0 hu₂ hu₂0
      · exact hκ'.pos_of_neg_of_forall_notMem hB hA hAB.symm (by rw [union_comm]; exact hABS) h1
          h2 hKs hst harc hp hq (by simp) (by simp) hu₁ hu₁0 hu₂ hu₂0
    obtain ⟨τ, hτ, -, hτκ, -⟩ := exists_isFramedChart_of_isBoxChart hκ' K hK hp hq (by simp)
      (by simp) hu₁ hu₁0 hu₂ hpos isOpen_univ (fun _ _ => mem_univ _)
    exact ⟨τ, hτ, hτκ.trans hκ'.range_subset⟩
  rcases lt_or_gt_of_ne hw₁0 with hneg | hpos
  · exact key κ w₁ w₂ hκ hκp hκq hw₁ hneg hw₂ hw₂0
  · -- otherwise turn the chart by half a turn about the `y`-axis
    obtain ⟨R, hR0, hR1, hR2, hRdet⟩ := exists_halfTurn
    have hRR : ∀ x, R (R x) = x := fun x => by
      ext i
      fin_cases i <;> simp [hR0, hR1, hR2]
    have hRa : R !₂[0, 1, 0] = !₂[0, 1, 0] := by
      ext i
      fin_cases i <;> simp [hR0, hR1, hR2]
    have hRb : R !₂[0, -1, 0] = !₂[0, -1, 0] := by
      ext i
      fin_cases i <;> simp [hR0, hR1, hR2]
    have hκR : IsBoxChart S V (κ ∘ R) :=
      hκ.comp_right R.contDiff (fun x y hxy => by rw [← hRR x, ← hRR y, hxy])
        (fun y => by rw [R.fderiv, hRdet]; exact one_pos)
        (fun y => by rw [hR0, neg_eq_zero])
    have hfd : ∀ x w, fderiv ℝ (κ ∘ R) x w = fderiv ℝ κ (R x) (R w) := fun x w => by
      rw [fderiv_comp x ((hκs.differentiable (by simp)) (R x)) R.differentiableAt, R.fderiv]
      rfl
    exact key (κ ∘ R) (R w₁) (R w₂) hκR (by rw [Function.comp_apply, hRa, hκp])
      (by rw [Function.comp_apply, hRb, hκq]) (by rw [hfd, hRa, hRR, hw₁])
      (by rw [hR0]; linarith) (by rw [hfd, hRb, hRR, hw₂]) (by rw [hR0]; exact neg_ne_zero.2 hw₂0)

end Knot
