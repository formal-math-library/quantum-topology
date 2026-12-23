/-
Links with a crossing in the standard ball, and oriented skein triples.
-/
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.CrossingBand.Position
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SkeinTripleSphere
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.GridAnalysis

/-!
# Links with a crossing in the standard ball, and oriented skein triples

A link `L` of `ℝ³` which is the standard smoothing in the standard ball has a companion with the
standard crossing there and one with its mirror image (`Knot.IsCrossingOf`).  These are the first
two links of an oriented skein triple whose third link is `L`.

The definition compares the directions of the two links at all their common points, a skein
triple only outside the ball.  The two agree: in the ball the common points lie on the four arms
of the crossing, and the direction of `L` along an arm is continuous.

## Main results

* `isCrossingOf_iff`: it is enough to compare the directions outside the ball.
* `isCrossingOf_and_iff`: the two companions of `L`, parametrized alike outside the ball, are
  exactly the first two links of a skein triple in the standard ball.
* `isOrientedSkeinTriple_of_isCrossingOf`: the three links of the 3-sphere are an oriented skein
  triple.
-/

open Set Filter Topology Knot Skein
open scoped Manifold ContDiff

namespace Published3.Links.CrossingOf

variable {n m : ℕ}

/-- The velocities of a link of `ℝ³` are the values of a continuous field along the link. -/
theorem exists_velocityField (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContinuousOn V L.carrier ∧
      ∀ i u, V (L i u) = deriv (L i) u := by
  classical
  have hper : ∀ i j u v, L i u = L j v → deriv (L i) u = deriv (L j) v := by
    intro i j u v h
    obtain ⟨rfl, k, hk⟩ := L.injective h
    have h1 : (fun s => L i (s + k * (2 * Real.pi))) = L i :=
      funext fun s => (L.periodic i).int_mul k s
    have h2 := deriv_comp_add_const (L i) (k * (2 * Real.pi)) v
    rw [h1] at h2
    rw [h2, ← hk]
    congr 1
    ring
  let V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    if h : ∃ q : Fin m × ℝ, L q.1 q.2 = p then deriv (L h.choose.1) h.choose.2 else 0
  have hV : ∀ i u, V (L i u) = deriv (L i) u := by
    intro i u
    have h : ∃ q : Fin m × ℝ, L q.1 q.2 = L i u := ⟨(i, u), rfl⟩
    simp only [V, dif_pos h]
    exact hper _ _ _ _ h.choose_spec
  refine ⟨V, ?_, hV⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let f : Fin m × Icc (0 : ℝ) (2 * Real.pi) → L.carrier := fun q =>
    ⟨L q.1 q.2, mem_iUnion.2 ⟨q.1, mem_range_self _⟩⟩
  have hf : Continuous f := continuous_prod_of_discrete_left.2 fun i =>
    ((L.contDiff i).continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [L.range_eq_image_Icc i] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    exact ⟨(i, ⟨u, hu⟩), rfl⟩
  rw [(IsQuotientMap.of_surjective_continuous hs hf).continuous_iff]
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  have : (fun u : Icc (0 : ℝ) (2 * Real.pi) => (Set.domRestrict L.carrier V ∘ f) (i, u)) =
      fun u : Icc (0 : ℝ) (2 * Real.pi) => deriv (L i) (u : ℝ) := funext fun u => hV i u
  rw [this]
  exact ((L.contDiff i).continuous_deriv (by simp)).comp continuous_subtype_val

/-- Near a point of a horizontal axis at distance more than `√2` from the origin the standard
smoothing is that axis. -/
theorem eventually_axis {ν : Fin 3} (hν : ν ≠ 2) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : ∀ k ≠ ν, p k = 0) (h2 : 2 < p ν * p ν) :
    ∀ᶠ q in 𝓝 p, q ∈ smoothingArcs → ∀ k ≠ ν, q k = 0 := by
  have hc : ∀ k : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k).continuous
  have hsum : 2 < (p 0 + p 1) * (p 0 + p 1) := by
    fin_cases ν
    · have h1 := h0 1 (by decide)
      rw [h1, add_zero]
      exact h2
    · have h1 := h0 0 (by decide)
      rw [h1, zero_add]
      exact h2
    · exact absurd rfl hν
  have hne : p ν ≠ 0 := by
    intro h
    rw [h] at h2
    linarith
  filter_upwards [(((hc 0).add (hc 1)).mul ((hc 0).add (hc 1))).continuousAt.eventually
    (lt_mem_nhds hsum), (hc ν).continuousAt.eventually_ne hne] with q hq hqν hqs k hk
  obtain ⟨hz, hk2⟩ := hqs
  have hq2 : 2 ≤ (q 0 + q 1) * (q 0 + q 1) := le_of_lt hq
  rw [smoothAbs_eq_abs hq2] at hk2
  have h01 : q 0 = 0 ∨ q 1 = 0 := by
    rcases abs_eq_abs.1 hk2 with h | h
    · left; linarith
    · right; linarith
  fin_cases ν <;> fin_cases k <;> simp_all

/-- The points of the horizontal axes of the standard ball at distance at least `√2` from the
origin are points of the standard smoothing. -/
theorem mem_smoothingArcs_of_axis {ν : Fin 3} (hν : ν ≠ 2) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : ∀ k ≠ ν, p k = 0) (h2 : 2 ≤ p ν * p ν) : p ∈ smoothingArcs := by
  refine ⟨h0 2 hν.symm, ?_⟩
  fin_cases ν
  · have h1 := h0 1 (by decide)
    have h3 : 2 ≤ p 0 * p 0 := h2
    rw [h1, add_zero, smoothAbs_eq_abs h3, zero_sub, abs_neg]
  · have h1 := h0 0 (by decide)
    have h3 : 2 ≤ p 1 * p 1 := h2
    rw [h1, zero_add, smoothAbs_eq_abs h3, sub_zero]
  · exact absurd rfl hν

/-- A link which is the standard smoothing in the standard ball runs along the axes at their
points at distance between `√2` and `3` from the origin. -/
theorem deriv_off_axis {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : L.carrier ∩ standardBall = smoothingArcs ∩ standardBall) {ν : Fin 3} (hν : ν ≠ 2)
    {i : Fin m} {u : ℝ} (h0 : ∀ k ≠ ν, L i u k = 0) (h2 : 2 < L i u ν * L i u ν)
    (h3 : |L i u ν| < 3) : ∀ k ≠ ν, deriv (L i) u k = 0 := by
  intro k hk
  have hc : Continuous (L i) := (L.contDiff i).continuous
  have hball : ∀ᶠ s in 𝓝 u, L i s ∈ standardBall := by
    refine eventually_all.2 fun l => ?_
    have hcl : Continuous fun s => |L i s l| :=
      ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hc).abs
    refine (hcl.continuousAt.eventually (gt_mem_nhds (?_ : |L i u l| < 3))).mono fun s hs =>
      le_of_lt hs
    by_cases hl : l = ν
    · exact hl ▸ h3
    · rw [h0 l hl, abs_zero]
      norm_num
  have hz : (fun s => L i s k) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hball, hc.continuousAt.eventually (eventually_axis hν h0 h2)] with s hs1 hs2
    exact hs2 (hL.subset ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, hs1⟩).1 k hk
  have hd : HasDerivAt (L i) (deriv (L i) u) u :=
    ((L.contDiff i).differentiable (by simp) u).hasDerivAt
  exact ((hasDerivAt_euclidean_iff.1 hd k).congr_of_eventuallyEq hz.symm).unique
    (hasDerivAt_const u 0)

/-- **The directions on an arm of the crossing are those outside the ball.**  Let `L` be the
standard smoothing in the standard ball, and let the curve `γ` run along a horizontal axis from
the distance `√2` to the distance `3` from the origin and leave the ball there.  If `γ` is on `L`
outside the ball, with the direction of `L` there, or everywhere with the opposite one
(the sign of `μ`), the same holds along the axis. -/
theorem direction_arm {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : L.carrier ∩ standardBall = smoothingArcs ∩ standardBall)
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hVc : ContinuousOn V L.carrier)
    (hV : ∀ i u, V (L i u) = deriv (L i) u) {ν : Fin 3} (hν : ν ≠ 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) {ρ : ℝ} (hρ : ρ * ρ = 1)
    (hγν : ∀ t ∈ Icc (√2) 3, γ t ν = ρ * t) (hγ0 : ∀ t ∈ Icc (√2) 3, ∀ k ≠ ν, γ t k = 0)
    {μ : ℝ} (hμ : μ ≠ 0)
    (hout : ∀ t, γ t ∉ standardBall → γ t ∈ L.carrier ∧
      ∃ r : ℝ, 0 < r ∧ deriv γ t = (μ * r) • V (γ t)) :
    ∀ t ∈ Icc (√2) 3, ∃ r : ℝ, 0 < r ∧ deriv γ t = (μ * r) • V (γ t) := by
  have h23 : √2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h20 : 0 < √2 := by positivity
  have hsq : ∀ {t : ℝ}, t ∈ Icc (√2) 3 → 2 ≤ γ t ν * γ t ν := by
    intro t ht
    rw [hγν t ht]
    have h1 : √2 * √2 ≤ t * t := mul_self_le_mul_self h20.le ht.1
    rw [Real.mul_self_sqrt (by norm_num)] at h1
    calc (2 : ℝ) ≤ t * t := h1
      _ = ρ * ρ * (t * t) := by rw [hρ, one_mul]
      _ = ρ * t * (ρ * t) := by ring
  have habs : ∀ {t : ℝ}, t ∈ Icc (√2) 3 → |γ t ν| = t := by
    intro t ht
    have hρ1 : |ρ| = 1 := by
      rcases mul_self_eq_one_iff.1 hρ with h | h <;> simp [h]
    rw [hγν t ht, abs_mul, hρ1, one_mul, abs_of_nonneg (h20.le.trans ht.1)]
  -- the arm is on the link
  have hmem : ∀ t ∈ Icc (√2) 3, γ t ∈ L.carrier := by
    intro t ht
    refine (hL.superset ⟨mem_smoothingArcs_of_axis hν (hγ0 t ht) (hsq ht), fun k => ?_⟩).1
    by_cases hk : k = ν
    · rw [hk, habs ht]
      exact ht.2
    · rw [hγ0 t ht k hk, abs_zero]
      norm_num
  have hVγ : ContinuousOn (fun t => V (γ t)) (Icc (√2) 3) :=
    hVc.comp hγ.continuous.continuousOn hmem
  have hproj : ∀ k : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k).continuous
  -- the velocity of the link is along the axis
  have hV0 : ∀ t ∈ Icc (√2) 3, ∀ k ≠ ν, V (γ t) k = 0 := by
    intro t ht k hk
    have h1 : EqOn (fun t => V (γ t) k) (fun _ => 0) (Ioo (√2) 3) := by
      intro s hs
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨i, u, hu⟩ : ∃ i u, L i u = γ s := by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem s hs')
        exact ⟨i, hi⟩
      have h2 : 2 < γ s ν * γ s ν := by
        refine lt_of_le_of_ne (hsq hs') fun h => ?_
        rw [← abs_mul_abs_self, habs hs'] at h
        have h3 : √2 * √2 < s * s := mul_self_lt_mul_self h20.le hs.1
        rw [Real.mul_self_sqrt (by norm_num)] at h3
        linarith
      show V (γ s) k = 0
      rw [← hu, hV]
      refine deriv_off_axis hL hν ?_ ?_ ?_ k hk
      · rw [hu]; exact hγ0 s hs'
      · rw [hu]; exact h2
      · rw [hu, habs hs']; exact hs.2
    exact h1.of_subset_closure ((hproj k).comp_continuousOn hVγ) continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo h23.ne).superset ht
  have hVν : ∀ t ∈ Icc (√2) 3, V (γ t) ν ≠ 0 := by
    intro t ht h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem t ht)
    obtain ⟨u, hu⟩ := hi
    refine L.deriv_ne_zero i u ?_
    rw [← hV, hu]
    ext k
    by_cases hk : k = ν
    · rw [hk]; exact h
    · exact hV0 t ht k hk
  -- the velocity of the curve
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable one_ne_zero t).hasDerivAt
  have hu : ∀ t ∈ Icc (√2) 3, UniqueDiffWithinAt ℝ (Icc (√2) 3) t := uniqueDiffOn_Icc h23
  have hdν : ∀ t ∈ Icc (√2) 3, deriv γ t ν = ρ := by
    intro t ht
    have h1 : HasDerivWithinAt (fun t => ρ * t) ρ (Icc (√2) 3) t := by
      simpa using ((hasDerivAt_id t).const_mul ρ).hasDerivWithinAt
    exact (hu t ht).eq_deriv _ (hasDerivAt_euclidean_iff.1 (hγd t) ν).hasDerivWithinAt
      (h1.congr hγν (hγν t ht))
  have hd0 : ∀ t ∈ Icc (√2) 3, ∀ k ≠ ν, deriv γ t k = 0 := by
    intro t ht k hk
    exact (hu t ht).eq_deriv _ (hasDerivAt_euclidean_iff.1 (hγd t) k).hasDerivWithinAt
      ((hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun s hs => hγ0 s hs k hk) (hγ0 t ht k hk))
  -- the sign at the end of the arm is that outside the ball
  have h3 : (3 : ℝ) ∈ Icc (√2) 3 := ⟨h23.le, le_rfl⟩
  have hg : ContinuousOn (fun t => μ * ρ * V (γ t) ν) (Icc (√2) 3) :=
    continuousOn_const.mul ((hproj ν).comp_continuousOn hVγ)
  have hend : 0 ≤ μ * ρ * V (γ 3) ν := by
    have hd1 : HasDerivAt (fun t => ρ * γ t ν) 1 3 := by
      have h := (hasDerivAt_euclidean_iff.1 (hγd 3) ν).const_mul ρ
      rwa [hdν 3 h3, hρ] at h
    have hleave : ∀ᶠ t in 𝓝[>] (3 : ℝ), γ t ∉ standardBall := by
      have h1 : ∀ᶠ t in 𝓝[>] (3 : ℝ), 0 < slope (fun t => ρ * γ t ν) 3 t :=
        ((hasDerivAt_iff_tendsto_slope.1 hd1).mono_left (nhdsWithin_mono _ fun t ht =>
          ne_of_gt ht)).eventually (lt_mem_nhds one_pos)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht1 ht2 hb
      rw [slope_def_field, hγν 3 h3, ← mul_assoc, hρ, one_mul] at ht1
      have h4 : 3 < ρ * γ t ν := by
        have := (div_pos_iff_of_pos_right (sub_pos.2 ht2)).1 ht1
        linarith
      have h5 : |ρ * γ t ν| ≤ 3 := by
        have hρ1 : |ρ| = 1 := by
          rcases mul_self_eq_one_iff.1 hρ with h | h <;> simp [h]
        rw [abs_mul, hρ1, one_mul]
        exact hb ν
      exact absurd (le_abs_self _) (not_le.2 (h5.trans_lt h4))
    have hdpos : ∀ᶠ t in 𝓝[>] (3 : ℝ), 0 < ρ * deriv γ t ν := by
      have h1 : Continuous fun t => ρ * deriv γ t ν :=
        continuous_const.mul ((hproj ν).comp (hγ.continuous_deriv le_rfl))
      refine (h1.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show 0 < ρ * deriv γ 3 ν
      rw [hdν 3 h3, hρ]
      exact one_pos
    have hlim : Tendsto (fun t => μ * ρ * V (γ t) ν) (𝓝[>] (3 : ℝ)) (𝓝 (μ * ρ * V (γ 3) ν)) := by
      refine (((hproj ν).tendsto _).comp ((hVc (γ 3) (hmem 3 h3)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))).const_mul _
      · exact (hγ.continuous.tendsto 3).mono_left nhdsWithin_le_nhds
      · exact hleave.mono fun t ht => (hout t ht).1
    refine ge_of_tendsto hlim ?_
    filter_upwards [hleave, hdpos] with t ht1 ht2
    obtain ⟨-, r, hr, h⟩ := hout t ht1
    rw [h] at ht2
    have h6 : ρ * ((μ * r) • V (γ t)) ν = r * (μ * ρ * V (γ t) ν) := by
      show ρ * (μ * r * V (γ t) ν) = _
      ring
    rw [h6] at ht2
    exact le_of_lt ((pos_iff_pos_of_mul_pos ht2).1 hr)
  have hpos : ∀ t ∈ Icc (√2) 3, 0 < μ * ρ * V (γ t) ν := by
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      norm_num at hρ
    have hne : ∀ t ∈ Icc (√2) 3, μ * ρ * V (γ t) ν ≠ 0 := fun t ht =>
      mul_ne_zero (mul_ne_zero hμ hρ0) (hVν t ht)
    intro t ht
    by_contra hle
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc ht.2
      (hg.mono (Icc_subset_Icc_left ht.1)) ⟨not_lt.1 hle, hend⟩
    exact hne s ⟨ht.1.trans hs.1, hs.2⟩ h0
  intro t ht
  refine ⟨(μ * ρ * V (γ t) ν)⁻¹, inv_pos.2 (hpos t ht), ?_⟩
  ext k
  by_cases hk : k = ν
  · rw [hk, hdν t ht]
    have hne := (hpos t ht).ne'
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      norm_num at hρ
    have hV1 := hVν t ht
    show ρ = μ * (μ * ρ * V (γ t) ν)⁻¹ * V (γ t) ν
    field_simp
    linarith
  · rw [hd0 t ht k hk]
    show 0 = μ * (μ * ρ * V (γ t) ν)⁻¹ * V (γ t) k
    rw [hV0 t ht k hk, mul_zero]

/-- The direction of a component of a link `K` on an arm of the crossing in the ball is that of
the link `L` with the smoothing, when this is so at the common points outside the ball. -/
theorem direction_strand {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.carrier ∩ standardBall = smoothingArcs ∩ standardBall)
    (hKL : K.carrier \ standardBall ⊆ L.carrier)
    (hdir : ∀ k s i u, K k s = L i u → K k s ∉ standardBall →
      ∃ r : ℝ, 0 < r ∧ deriv (K k) s = r • deriv (L i) u)
    {ν : Fin 3} (hν : ν ≠ 2) {k : Fin n} {a μ ρ : ℝ} (hμ : μ ≠ 0) (hρ : ρ * ρ = 1)
    (hKν : ∀ t ∈ Icc (√2) 3, K k (a + μ * t) ν = ρ * t)
    (hK0 : ∀ t ∈ Icc (√2) 3, ∀ l ≠ ν, K k (a + μ * t) l = 0) {t : ℝ} (ht : t ∈ Icc (√2) 3)
    {k' : Fin n} {s : ℝ} {i : Fin m} {u : ℝ} (h1 : K k' s = K k (a + μ * t))
    (h2 : K k' s = L i u) : ∃ r : ℝ, 0 < r ∧ deriv (K k') s = r • deriv (L i) u := by
  obtain ⟨V, hVc, hV⟩ := exists_velocityField L
  obtain ⟨W, -, hW⟩ := exists_velocityField K
  have hd : ∀ t, deriv (fun t => K k (a + μ * t)) t = μ • deriv (K k) (a + μ * t) := by
    intro t
    have h := (((K.contDiff k).differentiable (by simp) (a + μ * t)).hasDerivAt.scomp t
      (((hasDerivAt_id' t).const_mul μ).const_add a)).deriv
    rwa [mul_one] at h
  obtain ⟨r, hr, h⟩ := direction_arm hL hVc hV hν (γ := fun t => K k (a + μ * t))
    (((K.contDiff k).of_le (by simp)).comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    hρ hKν hK0 hμ (fun t ht => by
      have hmem : K k (a + μ * t) ∈ L.carrier :=
        hKL ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩, ht⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      obtain ⟨u, hu⟩ := hi
      obtain ⟨r, hr, h⟩ := hdir k _ i u hu.symm ht
      refine ⟨hmem, r, hr, ?_⟩
      rw [hd, h, smul_smul, ← hu, hV]) t ht
  refine ⟨r, hr, ?_⟩
  rw [hd, mul_smul] at h
  have h3 := smul_right_injective _ hμ h
  rw [← hW, h1, hW, h3, ← hV, ← h2, h1]

/-- A point of a horizontal axis on the standard smoothing is at distance at least `√2` from the
origin. -/
theorem sqrt_two_le_abs {x : ℝ} (h : |x| = smoothAbs x) : √2 ≤ |x| := by
  have h1 := smoothAbs_mul_self x
  rw [← h, abs_mul_abs_self] at h1
  have h2 : ¬ 0 < 2 - x * x := fun h2 => by
    have := Real.smoothTransition.pos_of_pos h2
    linarith
  refine Real.sqrt_le_iff.2 ⟨abs_nonneg x, ?_⟩
  rw [sq_abs]
  nlinarith

/-- **A link with the crossing of sign `σ` in the ball.**  When `L` is the standard smoothing in
the standard ball, the directions of `K` and `L` need only be compared outside the ball. -/
theorem isCrossingOf_iff {σ : ℝ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
    (hL : L.carrier ∩ standardBall = smoothingArcs ∩ standardBall)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}
    (hc : 0 < c) : IsCrossingOf σ L K k a₁ a₂ c ↔
      (∀ t ∈ Icc (-3 : ℝ) 3, K k (a₁ + c * t) = !₂[t, 0, σ * hill t]) ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, K k (a₂ + c * t) = !₂[0, t, -(σ * hill t)]) ∧
      K.carrier ∩ standardBall = crossingEdge σ ∩ standardBall ∧
      K.carrier \ standardBall = L.carrier \ standardBall ∧
      ∀ k' s i u, K k' s = L i u → K k' s ∉ standardBall →
        ∃ r : ℝ, 0 < r ∧ deriv (K k') s = r • deriv (L i) u := by
  refine ⟨fun h => ⟨h.overStrand, h.underStrand, h.inter, h.sdiff, fun k' s i u hs _ =>
    h.direction k' s i u hs⟩, fun ⟨hov, hun, hin, hout, hdir⟩ =>
    ⟨hov, hun, hin, hout, fun k' s i u hs => ?_⟩⟩
  by_cases hb : K k' s ∈ standardBall
  swap
  · exact hdir k' s i u hs hb
  have hKL : K.carrier \ standardBall ⊆ L.carrier := fun p hp => (hout.subset hp).1
  have h20 : 0 < √2 := by positivity
  have hhill : ∀ {t : ℝ}, √2 ≤ |t| → hill t = 0 := fun h =>
    hill_of_one_le (le_trans (Real.one_le_sqrt.2 one_le_two) h)
  obtain ⟨hz, hsm⟩ : K k' s ∈ smoothingArcs :=
    (hL.subset ⟨mem_iUnion.2 ⟨i, u, hs.symm⟩, hb⟩).1
  rcases (hin.subset ⟨mem_iUnion.2 ⟨k', s, rfl⟩, hb⟩).1 with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · -- the point lies on the upper strand
    have ht := abs_le.1 (hb 0)
    rw [h1, zero_sub, abs_neg, add_zero] at hsm
    have h3 := sqrt_two_le_abs hsm
    have hp : K k' s = K k (a₁ + c * K k' s 0) := by
      rw [hov _ ht]
      ext l
      fin_cases l
      · rfl
      · exact h1
      · exact h2
    rcases le_abs.1 h3 with h4 | h4
    · refine direction_strand hL hKL hdir (ν := 0) (by decide) hc.ne' (one_mul 1)
        (fun t ht => ?_) (fun t ht l hl => ?_) ⟨h4, ht.2⟩ hp hs
      · rw [hov t ⟨by linarith [ht.1], ht.2⟩, one_mul]
        rfl
      · rw [hov t ⟨by linarith [ht.1], ht.2⟩, hhill (ht.1.trans (le_abs_self t)), mul_zero]
        fin_cases l
        · exact absurd rfl hl
        · rfl
        · rfl
    · have hp' : K k' s = K k (a₁ + -c * -K k' s 0) := by rwa [neg_mul_neg]
      refine direction_strand hL hKL hdir (ν := 0) (by decide) (neg_ne_zero.2 hc.ne')
        (by norm_num : (-1 : ℝ) * -1 = 1) (fun t ht => ?_) (fun t ht l hl => ?_)
        ⟨h4, by linarith [ht.1]⟩ hp' hs
      · rw [neg_mul_comm, hov (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_one_mul]
        rfl
      · rw [neg_mul_comm, hov (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          hhill (ht.1.trans (by rw [abs_neg]; exact le_abs_self t)), mul_zero]
        fin_cases l
        · exact absurd rfl hl
        · rfl
        · rfl
  · -- the point lies on the lower strand
    have ht := abs_le.1 (hb 1)
    rw [h0, sub_zero, zero_add] at hsm
    have h3 := sqrt_two_le_abs hsm
    have hp : K k' s = K k (a₂ + c * K k' s 1) := by
      rw [hun _ ht]
      ext l
      fin_cases l
      · exact h0
      · rfl
      · exact h2
    rcases le_abs.1 h3 with h4 | h4
    · refine direction_strand hL hKL hdir (ν := 1) (by decide) hc.ne' (one_mul 1)
        (fun t ht => ?_) (fun t ht l hl => ?_) ⟨h4, ht.2⟩ hp hs
      · rw [hun t ⟨by linarith [ht.1], ht.2⟩, one_mul]
        rfl
      · rw [hun t ⟨by linarith [ht.1], ht.2⟩, hhill (ht.1.trans (le_abs_self t)), mul_zero,
          neg_zero]
        fin_cases l
        · rfl
        · exact absurd rfl hl
        · rfl
    · have hp' : K k' s = K k (a₂ + -c * -K k' s 1) := by rwa [neg_mul_neg]
      refine direction_strand hL hKL hdir (ν := 1) (by decide) (neg_ne_zero.2 hc.ne')
        (by norm_num : (-1 : ℝ) * -1 = 1) (fun t ht => ?_) (fun t ht l hl => ?_)
        ⟨h4, by linarith [ht.1]⟩ hp' hs
      · rw [neg_mul_comm, hun (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_one_mul]
        rfl
      · rw [neg_mul_comm, hun (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          hhill (ht.1.trans (by rw [abs_neg]; exact le_abs_self t)), mul_zero, neg_zero]
        fin_cases l
        · rfl
        · exact absurd rfl hl
        · rfl

/-- The pictures of a skein triple in the standard ball of `ℝ³` itself. -/
theorem isSkeinTripleIn_id {Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} : IsSkeinTripleIn id Lp Lm L ↔
      (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
        (∀ t ∈ Icc (-3 : ℝ) 3, Lp i (a + c * t) = overArc t ∧
          Lm i (a + c * t) = mirrorMap (overArc t)) ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, Lp j (b + d * t) = underArc t ∧
          Lm j (b + d * t) = mirrorMap (underArc t)) ∧
      Lp.carrier ∩ standardBall = crossingArcs ∩ standardBall ∧
      (∀ k s, Lp k s ∉ standardBall → Lm k s = Lp k s) ∧
      L.carrier ∩ standardBall = smoothingArcs ∩ standardBall ∧
      L.carrier \ standardBall = Lp.carrier \ standardBall ∧
      ∀ k s i u, Lp k s = L i u → Lp k s ∉ standardBall →
        ∃ r : ℝ, 0 < r ∧ deriv (Lp k) s = r • deriv (L i) u := by
  have hflip : ∀ v w : EuclideanSpace ℝ (Fin 3), (∃ r : ℝ, 0 < r ∧ v = r • w) →
      ∃ r : ℝ, 0 < r ∧ w = r • v := by
    rintro v w ⟨r, hr, rfl⟩
    exact ⟨r⁻¹, inv_pos.2 hr, (inv_smul_smul₀ hr.ne' w).symm⟩
  unfold IsSkeinTripleIn
  rw [image_id, image_id, image_id]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_right' ⟨fun h k s i u hs hb => hflip _ _ ?_, fun h i u k s hs hb => ?_⟩))))
  · have h1 := h i u k s hs.symm hb
    rwa [mfderiv_apply_one_eq_deriv, mfderiv_apply_one_eq_deriv] at h1
  · rw [mfderiv_apply_one_eq_deriv, mfderiv_apply_one_eq_deriv]
    exact hflip _ _ (h k s i u hs.symm hb)

/-- **The links with the two crossings are the links of a skein triple.**  Let the link `L` be
the standard smoothing in the standard ball, and let `Kp` and `Km` have the same parametrization
outside the ball.  The link `Kp` is `L` with the standard crossing and the link `Km` is `L` with
its mirror image, on the component `k` at the speed `c`, exactly when `Kp`, `Km`, `L` show the
pictures of an oriented skein triple in the standard ball, on that component at that speed. -/
theorem isCrossingOf_and_iff {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
    {Kp Km : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}
    (hc : 0 < c) : (L.carrier ∩ standardBall = smoothingArcs ∩ standardBall ∧
        IsCrossingOf 1 L Kp k a₁ a₂ c ∧ IsCrossingOf (-1) L Km k a₁ a₂ c ∧
        ∀ k' s, Kp k' s ∉ standardBall → Km k' s = Kp k' s) ↔
      (∀ t ∈ Icc (-3 : ℝ) 3, Kp k (a₁ + c * t) = overArc t ∧
        Km k (a₁ + c * t) = mirrorMap (overArc t)) ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, Kp k (a₂ + c * t) = underArc t ∧
        Km k (a₂ + c * t) = mirrorMap (underArc t)) ∧ IsSkeinTripleIn id Kp Km L := by
  have e1 : crossingEdge 1 = crossingArcs := by simp [crossingEdge, crossingArcs]
  have e2 : ∀ t, (!₂[t, 0, (1 : ℝ) * hill t] : EuclideanSpace ℝ (Fin 3)) = overArc t := fun t => by
    rw [one_mul]; rfl
  have e3 : ∀ t, (!₂[0, t, -((1 : ℝ) * hill t)] : EuclideanSpace ℝ (Fin 3)) = underArc t :=
    fun t => by rw [one_mul]; rfl
  have e4 : ∀ t, (!₂[t, 0, (-1 : ℝ) * hill t] : EuclideanSpace ℝ (Fin 3)) =
      mirrorMap (overArc t) := fun t => by
    rw [neg_one_mul]; rfl
  have e5 : ∀ t, (!₂[0, t, -((-1 : ℝ) * hill t)] : EuclideanSpace ℝ (Fin 3)) =
      mirrorMap (underArc t) := fun t => by
    rw [neg_one_mul]; rfl
  rw [isSkeinTripleIn_id]
  constructor
  · rintro ⟨hL, hp, hm, hout⟩
    have h1 : ∀ t ∈ Icc (-3 : ℝ) 3, Kp k (a₁ + c * t) = overArc t ∧
        Km k (a₁ + c * t) = mirrorMap (overArc t) := fun t ht =>
      ⟨(hp.overStrand t ht).trans (e2 t), (hm.overStrand t ht).trans (e4 t)⟩
    have h2 : ∀ t ∈ Icc (-3 : ℝ) 3, Kp k (a₂ + c * t) = underArc t ∧
        Km k (a₂ + c * t) = mirrorMap (underArc t) := fun t ht =>
      ⟨(hp.underStrand t ht).trans (e3 t), (hm.underStrand t ht).trans (e5 t)⟩
    exact ⟨h1, h2, ⟨k, k, a₁, a₂, c, c, hc, hc, h1, h2⟩, e1 ▸ hp.inter, hout, hL,
      hp.sdiff.symm, fun k' s i u hs _ => hp.direction k' s i u hs⟩
  · rintro ⟨h1, h2, -, hin, hout, hL, hsd, hdir⟩
    -- the link `Km` in the ball
    have hper : ∀ {k' s s₀}, Kp k' s = Kp k s₀ → Km k' s = Km k s₀ := by
      intro k' s s₀ h
      obtain ⟨rfl, z, hz⟩ := Kp.injective h
      rw [show s = s₀ + z * (2 * Real.pi) by linarith]
      exact (Km.periodic k').int_mul z s₀
    have hmir : ∀ k' s, Kp k' s ∈ standardBall → Km k' s ∈ crossingEdge (-1) ∩ standardBall := by
      intro k' s hs
      rcases (hin.subset ⟨mem_iUnion.2 ⟨k', s, rfl⟩, hs⟩).1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have ht := abs_le.1 (hs 0)
        have h5 : Kp k' s = Kp k (a₁ + c * Kp k' s 0) := by
          rw [(h1 _ ht).1]
          ext l
          fin_cases l
          · rfl
          · exact h3
          · exact h4
        rw [hper h5, (h1 _ ht).2]
        refine ⟨Or.inl ⟨rfl, ?_⟩, mirrorMap_mem_standardBall (overArc_mem_standardBall ht)⟩
        rw [neg_one_mul]
        rfl
      · have ht := abs_le.1 (hs 1)
        have h5 : Kp k' s = Kp k (a₂ + c * Kp k' s 1) := by
          rw [(h2 _ ht).1]
          ext l
          fin_cases l
          · exact h3
          · rfl
          · exact h4
        rw [hper h5, (h2 _ ht).2]
        refine ⟨Or.inr ⟨rfl, ?_⟩, mirrorMap_mem_standardBall (underArc_mem_standardBall ht)⟩
        rw [neg_one_mul]
        rfl
    have hnot : ∀ {k' s}, Km k' s ∉ standardBall → Kp k' s ∉ standardBall := fun h h' =>
      h (hmir _ _ h').2
    refine ⟨hL, (isCrossingOf_iff hL hc).2 ⟨fun t ht => (h1 t ht).1.trans (e2 t).symm,
      fun t ht => (h2 t ht).1.trans (e3 t).symm, e1 ▸ hin, hsd.symm, hdir⟩,
      (isCrossingOf_iff hL hc).2 ⟨fun t ht => (h1 t ht).2.trans (e4 t).symm,
      fun t ht => (h2 t ht).2.trans (e5 t).symm, Subset.antisymm ?_ ?_, ?_, ?_⟩, hout⟩
    · rintro p ⟨hp, hb⟩
      obtain ⟨k', s, rfl⟩ := mem_iUnion.1 hp
      by_cases hb' : Kp k' s ∈ standardBall
      · exact hmir k' s hb'
      · exact absurd hb (by rwa [hout k' s hb'])
    · rintro p ⟨hp, hb⟩
      refine ⟨?_, hb⟩
      rcases hp with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine mem_iUnion.2 ⟨k, a₁ + c * p 0, ?_⟩
        rw [(h1 _ (abs_le.1 (hb 0))).2, ← e4]
        ext l
        fin_cases l
        · rfl
        · exact h3.symm
        · exact h4.symm
      · refine mem_iUnion.2 ⟨k, a₂ + c * p 1, ?_⟩
        rw [(h2 _ (abs_le.1 (hb 1))).2, ← e5]
        ext l
        fin_cases l
        · exact h3.symm
        · rfl
        · exact h4.symm
    · rw [hsd]
      refine Subset.antisymm ?_ ?_
      · rintro p ⟨hp, hb⟩
        obtain ⟨k', s, rfl⟩ := mem_iUnion.1 hp
        exact ⟨mem_iUnion.2 ⟨k', s, (hout k' s (hnot hb)).symm⟩, hb⟩
      · rintro p ⟨hp, hb⟩
        obtain ⟨k', s, rfl⟩ := mem_iUnion.1 hp
        exact ⟨mem_iUnion.2 ⟨k', s, hout k' s hb⟩, hb⟩
    · intro k' s i u hs hb
      have hb' := hnot hb
      have hcl : IsClosed {t | ∀ l, |Kp k' t l| ≤ 3} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun l => isClosed_le ((EuclideanSpace.proj l :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp (Kp.contDiff k').continuous).abs
          continuous_const
      have hnear : Km k' =ᶠ[𝓝 s] Kp k' := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hb'] with s' hs'
        exact hout k' s' hs'
      rw [hnear.deriv_eq]
      exact hdir k' s i u ((hout k' s hb').symm.trans hs) hb'

/-- **A link with a crossing, its mirror image and the smoothing are an oriented skein triple.**
If `Kp` is the link `L` with the standard crossing in place of the standard smoothing, `Km` is `L`
with its mirror image, and the two are parametrized alike outside the ball, the three links of the
3-sphere form an oriented skein triple. -/
theorem isOrientedSkeinTriple_of_isCrossingOf
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
    {Kp Km : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}
    (hc : 0 < c) (hL : L.carrier ∩ standardBall = smoothingArcs ∩ standardBall)
    (hp : IsCrossingOf 1 L Kp k a₁ a₂ c) (hm : IsCrossingOf (-1) L Km k a₁ a₂ c)
    (hout : ∀ k' s, Kp k' s ∉ standardBall → Km k' s = Kp k' s) :
    IsOrientedSkeinTriple Kp.toSphere Km.toSphere L.toSphere :=
  ⟨_, _, Link.IsReparametrization.refl _, Link.IsReparametrization.refl _,
    IsSkeinTriple.toSphere (isSkeinTriple_iff_exists_isSkeinTripleIn.2
      ⟨id, isOrientedBall_id, ((isCrossingOf_and_iff hc).1 ⟨hL, hp, hm, hout⟩).2.2⟩)⟩

end Published3.Links.CrossingOf
