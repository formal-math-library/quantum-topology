/-
The linking number of a closed curve with a polygon.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.OffsetLinking
import Canon.Lemmas.Links2.Proofs.Knot.ContinuousLinking

/-!
# The linking number of a closed curve with a polygon

A closed curve off a polygon links all small roundings of the polygon equally often
(`LowDimensionalTopology.Tower.LinksTimes`). The official linking number `Knot.lk` is defined for smooth
closed curves, by the integral of Gauss. The curve and the polygon can be deformed to smooth closed
curves, staying disjoint, and the number of times that they are linked is the official linking
number of each such pair.

## Main results

* `Published2.Links.PolygonLinking.linksTimes_iff_lk_of_deforms`: the two numbers agree.
* `Published2.Links.PolygonLinking.exists_linksTimes_iff_lk`: smooth closed curves as above exist.
-/

open Set Function Filter Reidemeister LowDimensionalTopology LowDimensionalTopology.Tower
open Published2.Links.ContinuousLinking (Deforms exists_deforms loopLinking_eq_lk_of_deforms)
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.PolygonLinking

variable {k m : ℕ} [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {i : Fin k}
  {c α β : ℝ → EuclideanSpace ℝ (Fin 3)} {n : ℤ}

/-- The small roundings of a polygon have one and the same linking number with a closed curve off
the polygon, the linking number of the polygon with the curve. -/
theorem eventually_linkingWith_eq (hc : Continuous c) (pc : Periodic c (2 * Real.pi))
    (h : ∀ s t, polyCurve v i s ≠ c t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (K : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
      (hp : Periodic K (2 * Real.pi)), (∀ u, K u = roundedCurve δ v i (u * (m / (2 * Real.pi)))) →
        ∀ ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)), (∀ t, ℓ (Circle.exp t) = c t) →
          ∃ h, Knot.linkingWith hK hp ℓ h =
            Port.loopLinking (fun s => polyCurve v i (m * s)) fun s => c (2 * Real.pi * s) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hcR : IsCompact (range c) := by
    rw [← pc.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image hc
  have hP : IsCompact (range (polyCurve v i)) := by
    rw [← (periodic_polyCurve v i).image_Icc hm 0]
    exact isCompact_Icc.image (continuous_polyCurve v i)
  have hdisj : Disjoint (range (polyCurve v i)) (range c) :=
    disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => h s t (hs.trans ht.symm)
  obtain ⟨η, hη, hd⟩ := hdisj.exists_thickenings hP hcR.isClosed
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_isNearPolygon_roundedCurve v (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ K hK hp hKe ℓ hℓ
  have hball : ∀ x, roundedCurve δ v i x ∈ Metric.ball (polyCurve v i x) η := fun x => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((hnear δ hδ v fun a => by simpa using hδ₀).norm_sub_le i x).trans_lt (half_lt_self hη)
  have hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      AffineMap.lineMap (roundedCurve δ v i s) (polyCurve v i s) u ≠ c t := fun u hu s t e =>
    disjoint_left.1 hd (Metric.ball_subset_thickening (mem_range_self s) η
      ((convex_ball _ _).lineMap_mem (hball s) (Metric.mem_ball_self hη) hu))
      (e ▸ Metric.self_subset_thickening hη _ (mem_range_self t))
  have hℓK : ∀ z, ℓ z ∉ range K := fun z ⟨s, hs⟩ => by
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    refine hmiss 0 (left_mem_Icc.2 zero_le_one) (s * (m / (2 * Real.pi))) t ?_
    rw [AffineMap.lineMap_apply_zero, ← hKe, hs, hℓ]
  refine ⟨hℓK, (loopLinking_eq_port hK hp ⟨fun z => ⟨ℓ z, hℓK z⟩, by fun_prop⟩).trans ?_⟩
  have hr : Continuous (roundedCurve δ v i) :=
    ((hnear δ hδ v fun a => by simpa using hδ₀).contDiff i).continuous
  have hq := continuous_polyCurve v i
  have key := Port.loopLinking_eq_of_homotopy
    (Γ := fun u s => AffineMap.lineMap (roundedCurve δ v i (m * s)) (polyCurve v i (m * s)) u)
    (Δ := fun _ s => c (2 * Real.pi * s)) (by
      simp only [uncurry_def, AffineMap.lineMap_apply_module]
      fun_prop) (by fun_prop)
    (fun u s => by
      simp only [mul_add, mul_one, periodic_roundedCurve δ v i _, periodic_polyCurve v i _])
    (fun _ s => by simp only [mul_add, mul_one, pc _]) fun u hu s t => hmiss u hu _ _
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at key
  refine Eq.trans ?_ key
  congr 1
  · funext s
    rw [hKe]
    congr 1
    field_simp
  · funext s
    exact hℓ _

/-- A closed curve off a polygon links the small roundings of the polygon `n` times exactly if `n`
is the linking number of the polygon with the curve. -/
theorem linksTimes_iff_loopLinking (hc : Continuous c) (pc : Periodic c (2 * Real.pi))
    (h : ∀ s t, polyCurve v i s ≠ c t) : LinksTimes v i c n ↔
      Port.loopLinking (fun s => polyCurve v i (m * s)) (fun s => c (2 * Real.pi * s)) = n := by
  have key := eventually_linkingWith_eq hc pc h
  refine ⟨fun hn => ?_, fun hn => by subst hn; exact key⟩
  obtain ⟨δ, h₁, h₂, hδ⟩ :=
    (key.and (hn.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  have hK : ContDiff ℝ 1 fun u => roundedCurve δ v i (u * (m / (2 * Real.pi))) :=
    ((contDiff_roundedCurve hδ.1 hδ.2 v i).of_le (by simp)).comp (contDiff_id.mul contDiff_const)
  have hp : Periodic (fun u => roundedCurve δ v i (u * (m / (2 * Real.pi)))) (2 * Real.pi) :=
    fun u => by
      simp only [add_mul, show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp,
        periodic_roundedCurve δ v i _]
  obtain ⟨_, e₁⟩ := h₁ _ hK hp (fun _ => rfl) _ (Knot.curveLoop_exp c hc pc)
  obtain ⟨_, e₂⟩ := h₂ _ hK hp (fun _ => rfl) _ (Knot.curveLoop_exp c hc pc)
  exact e₁.symm.trans e₂

/-- If a polygon and a closed curve can be deformed to continuously differentiable closed curves,
staying disjoint, then the curve links the polygon `n` times exactly if `n` is the official linking
number of the latter. -/
theorem linksTimes_iff_lk_of_deforms
    (h : Deforms (fun s => polyCurve v i (m * s)) (fun s => c (2 * Real.pi * s)) α β)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) : LinksTimes v i c n ↔
      Knot.lk (fun t => α ((2 * Real.pi)⁻¹ * t)) (fun t => β ((2 * Real.pi)⁻¹ * t)) = n := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [← loopLinking_eq_lk_of_deforms h hα hβ]
  obtain ⟨Γ, Δ, -, hΔ, -, pΔ, hne, hΓ₀, hΔ₀, -, -⟩ := h
  have hc : ∀ t, c t = Δ 0 ((2 * Real.pi)⁻¹ * t) := fun t => by
    simp only [hΔ₀, mul_inv_cancel_left₀ hπ]
  refine linksTimes_iff_loopLinking ?_ (fun t => ?_) fun s t e => ?_
  · rw [funext hc]
    exact hΔ.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  · rw [hc, hc, mul_add, inv_mul_cancel₀ hπ, pΔ]
  · refine hne 0 (left_mem_Icc.2 zero_le_one) ((m : ℝ)⁻¹ * s) ((2 * Real.pi)⁻¹ * t) ?_
    rw [← hc, hΓ₀, ← e]
    simp only [mul_inv_cancel_left₀ hm]

/-- A polygon and a closed curve off it can be deformed to smooth closed curves, staying disjoint.
The curve links the polygon `n` times exactly if `n` is the official linking number of these. -/
theorem exists_linksTimes_iff_lk (hc : Continuous c) (pc : Periodic c (2 * Real.pi))
    (h : ∀ s t, polyCurve v i s ≠ c t) : ∃ α β, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      Deforms (fun s => polyCurve v i (m * s)) (fun s => c (2 * Real.pi * s)) α β ∧
      ∀ n, LinksTimes v i c n ↔
        Knot.lk (fun t => α ((2 * Real.pi)⁻¹ * t)) (fun t => β ((2 * Real.pi)⁻¹ * t)) = n := by
  have hq := continuous_polyCurve v i
  obtain ⟨α, β, hα, hβ, hd⟩ := exists_deforms (γ := fun s => polyCurve v i (m * s))
    (δ := fun s => c (2 * Real.pi * s)) (by fun_prop) (by fun_prop)
    (fun s => by simp only [mul_add, mul_one, periodic_polyCurve v i _])
    (fun s => by simp only [mul_add, mul_one, pc _]) fun _ _ => h _ _
  exact ⟨α, β, hα, hβ, hd, fun n =>
    linksTimes_iff_lk_of_deforms hd (hα.of_le (by simp)) (hβ.of_le (by simp))⟩

end Published2.Links.PolygonLinking
