/-
A curve and a chart circle that leave a surface to the same side.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.SumPrinciple.Crossing
import Canon.Lemmas.Knot.SumPrinciple.SidePair

/-!
# Leaving a surface to the same side

Let `S` be a surface with two sides, `τ` a chart that flattens `S` to the plane `x = 0`, and `j`
a closed curve of period `2π` that meets `S` exactly where the cosine vanishes, like the image
`τ ∘ unknotCurve` of the unit circle under the chart.  If the curve and the image of the circle
pass through the same point off `S` at one parameter `ta`, then they leave `S` to the same side
at every zero `t₀` of the cosine at which the curve is in the image of the chart: arbitrarily
close to `t₀` the curve is at points `τ x` whose first coordinate `x 0` has the sign of
`cos t`, the first coordinate of the circle.

## Main statements

* `Knot.exists_int_sub_mem_Ioo_of_cos_pos`: a number with positive cosine differs by a multiple
  of `2π` from a number between `-π / 2` and `π / 2`.
* `Knot.IsSidePair.frequently_exists_chart_of_cos`: the statement above.
-/

open Set Filter Topology

namespace Knot

/-- A real number with positive cosine differs by a multiple of `2π` from a number between
`-π / 2` and `π / 2`. -/
theorem exists_int_sub_mem_Ioo_of_cos_pos {u : ℝ} (hu : 0 < Real.cos u) :
    ∃ n : ℤ, u - n * (2 * Real.pi) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨toIocDiv hp (-(Real.pi / 2)) u, ?_⟩
  have hmem := toIocMod_mem_Ioc hp (-(Real.pi / 2)) u
  rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul] at hmem
  refine ⟨hmem.1, ?_⟩
  by_contra hcon
  have h1 : Real.cos (u - toIocDiv hp (-(Real.pi / 2)) u * (2 * Real.pi)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hcon) (by linarith [hmem.2])
  rw [Real.cos_sub_int_mul_two_pi] at h1
  exact absurd hu (not_lt.2 h1)

variable {S A B : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A curve and a chart circle leave a surface to the same side.**  Let `A`, `B` be the two
sides of `S`, let `τ` be a continuous open map of `ℝ³` under which the points of `S` correspond
to the plane `x = 0`, and let `j` be a continuous curve of period `2π` that meets `S` exactly at
the zeros of the cosine.  Let `j` pass at a parameter `ta` with `cos ta ≠ 0` through the point
`τ (unknotCurve ta)` of the image of the unit circle.  Then at every zero `t₀` of the cosine
with `j t₀` in the image of `τ` there are parameters `t ≠ t₀` arbitrarily close to `t₀` with
`j t = τ x` for a point `x` whose first coordinate has the sign of `cos t`. -/
theorem IsSidePair.frequently_exists_chart_of_cos (hAB : IsSidePair S A B)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : Continuous τ)
    (hτo : IsOpenMap τ) (hτS : ∀ x, τ x ∈ S ↔ x 0 = 0) {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : Continuous j) (hper : Function.Periodic j (2 * Real.pi))
    (hjS : ∀ t, j t ∈ S ↔ Real.cos t = 0) {ta : ℝ} (hta : j ta = τ (unknotCurve ta))
    (hcos : Real.cos ta ≠ 0) {t₀ : ℝ} (ht₀ : Real.cos t₀ = 0) (hjτ : j t₀ ∈ range τ) :
    ∃ᶠ t in 𝓝[≠] t₀, ∃ x, j t = τ x ∧ 0 < x 0 * unknotCurve t 0 := by
  have hjaS : j ta ∉ S := fun h => hcos ((hjS ta).1 h)
  -- the side of `S` on which the curve is at the parameter `ta` is called `A`
  wlog hA : j ta ∈ A generalizing A B
  · exact this hAB.symm ((hAB.mem_or_mem hjaS).resolve_left hA)
  -- the parameters at which the cosine has the sign of `cos ta`, up to a shift
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ t, 0 < Real.cos t * Real.cos ta ↔ 0 < Real.cos (t - c₀) := by
    rcases lt_or_gt_of_ne hcos with hneg | hpos
    · refine ⟨Real.pi, fun t => ?_⟩
      rw [Real.cos_sub_pi]
      constructor <;> intro h <;> nlinarith
    · exact ⟨0, fun t => by rw [sub_zero, mul_pos_iff_of_pos_right hpos]⟩
  have hshift : ∀ t, 0 < Real.cos t * Real.cos ta →
      j t ∈ (fun u => j (u + c₀)) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_int_sub_mem_Ioo_of_cos_pos ((hc₀ t).1 ht)
    refine ⟨_, hn, ?_⟩
    have h1 : t - c₀ - n * (2 * Real.pi) + c₀ = t - n * (2 * Real.pi) := by ring
    show j (t - c₀ - n * (2 * Real.pi) + c₀) = j t
    rw [h1, hper.sub_int_mul_eq]
  -- at these parameters the curve is on the side `A`
  have hZ : ∀ t, 0 < Real.cos t * Real.cos ta → j t ∈ A := by
    have hpre : IsPreconnected ((fun u => j (u + c₀)) '' Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
      isPreconnected_Ioo.image _ (hj.comp (continuous_id.add continuous_const)).continuousOn
    have hdisj : Disjoint ((fun u => j (u + c₀)) '' Ioo (-(Real.pi / 2)) (Real.pi / 2)) S := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hS
      have h1 : 0 < Real.cos (u + c₀) * Real.cos ta := by
        rw [hc₀, add_sub_cancel_right]
        exact Real.cos_pos_of_mem_Ioo hu
      rw [(hjS _).1 hS, zero_mul] at h1
      exact lt_irrefl _ h1
    have hsub := hAB.subset_left_of_nonempty hpre hdisj
      ⟨j ta, hshift ta (mul_self_pos.2 hcos), hA⟩
    exact fun t ht => hsub (hshift t ht)
  -- the half of the chart that contains the point of the circle goes to `A`
  have hK : ∀ x, τ x ∈ A → 0 < x 0 * Real.cos ta := by
    intro x hx
    have hx0 : x 0 ≠ 0 := fun h => Set.disjoint_left.1 hAB.disjoint_left hx ((hτS x).2 h)
    have hu : τ (unknotCurve ta) ∈ A := hta ▸ hA
    rcases hAB.image_inter_halfSpaces hτ hτo isOpen_univ convex_univ (fun x _ => hτS x)
      (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) (by simp) with ⟨-, hpos⟩ | ⟨hneg, -⟩
    · have h1 : x 0 < 0 := by
        by_contra hcon
        exact Set.disjoint_left.1 hAB.disjoint hx
          (hpos ⟨x, ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hx0)⟩, rfl⟩)
      have h2 : Real.cos ta < 0 := by
        by_contra hcon
        exact Set.disjoint_left.1 hAB.disjoint hu
          (hpos ⟨unknotCurve ta, ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hcos)⟩,
            rfl⟩)
      exact mul_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < x 0 := by
        by_contra hcon
        exact Set.disjoint_left.1 hAB.disjoint hx
          (hneg ⟨x, ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hcon) hx0⟩, rfl⟩)
      have h2 : 0 < Real.cos ta := by
        by_contra hcon
        exact Set.disjoint_left.1 hAB.disjoint hu
          (hneg ⟨unknotCurve ta, ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hcon) hcos⟩, rfl⟩)
      exact mul_pos h1 h2
  -- the cosine changes sign at `t₀`
  have hsin : Real.sin t₀ ≠ 0 := fun h => by
    have h1 := Real.sin_sq_add_cos_sq t₀
    rw [h, ht₀] at h1
    norm_num at h1
  obtain ⟨ε, hε, hsign⟩ :=
    exists_forall_neg_pos_of_hasDerivAt (Real.hasDerivAt_cos t₀) ht₀ (neg_ne_zero.2 hsin)
  have hright : (∀ t ∈ Ioo t₀ (t₀ + ε), 0 < Real.cos t * Real.cos ta) →
      ∃ᶠ t in 𝓝[≠] t₀, 0 < Real.cos t * Real.cos ta := fun h =>
    ((eventually_of_mem (Ioo_mem_nhdsGT (by linarith)) h).frequently).filter_mono
      (nhdsGT_le_nhdsNE t₀)
  have hleft : (∀ t ∈ Ioo (t₀ - ε) t₀, 0 < Real.cos t * Real.cos ta) →
      ∃ᶠ t in 𝓝[≠] t₀, 0 < Real.cos t * Real.cos ta := fun h =>
    ((eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) h).frequently).filter_mono
      (nhdsLT_le_nhdsNE t₀)
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, 0 < Real.cos t * Real.cos ta := by
    rcases lt_or_gt_of_ne hcos with hneg | hpos
    · rcases hsign with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hleft fun t ht => mul_pos_of_neg_of_neg (h1 t ht) hneg
      · exact hright fun t ht => mul_pos_of_neg_of_neg (h2 t ht) hneg
    · rcases hsign with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hright fun t ht => mul_pos (h2 t ht) hpos
      · exact hleft fun t ht => mul_pos (h1 t ht) hpos
  -- near `t₀` the curve is in the image of the chart
  have hnear : ∀ᶠ t in 𝓝[≠] t₀, j t ∈ range τ :=
    nhdsWithin_le_nhds (hj.continuousAt (hτo.isOpen_range.mem_nhds hjτ))
  refine (hfreq.and_eventually hnear).mono ?_
  rintro t ⟨hpos, x, hx⟩
  refine ⟨x, hx.symm, ?_⟩
  have h1 : 0 < x 0 * Real.cos ta := hK x (hx ▸ hZ t hpos)
  have h2 : x 0 * Real.cos t * Real.cos ta ^ 2 = x 0 * Real.cos ta * (Real.cos t * Real.cos ta) :=
    by ring
  have h3 : 0 < Real.cos ta ^ 2 := by positivity
  show 0 < x 0 * Real.cos t
  exact (mul_pos_iff_of_pos_right h3).1 (h2 ▸ mul_pos h1 hpos)

end Knot
