/-
Linear projections of a Morse knot that are injective near a level of the height.
-/
import Canon.Lemmas.Knot.DividingPlane

/-!
# Projections injective near a level

Let `K` be a Morse knot of `ℝ³` and `z₀` a height.  For suitable slopes `τ`, `κ` the linear form
`u = x + τ y + κ z` has non-zero derivative along the part of the knot in a thin slab
`|z - z₀| ≤ ν`, and takes different values at different points of that part: the part of the knot
in the slab is a graph over `u`.

## Main results

* `Knot.LevelProjection.exists_pos_forall_of_eventually`: a property that holds near every zero
  of a non-negative continuous function on a compact set holds wherever the function is small.
* `Knot.LevelProjection.finite_level`: a `C²` function with non-degenerate critical points takes
  each value finitely often on a compact interval.
* `Knot.LevelProjection.exists_injective_near_level`: the statement for the three coordinates of
  a closed curve.
* `Knot.exists_injective_projection_near_level`: the statement for a Morse knot.
-/

open Real Set Filter Topology
open scoped Manifold ContDiff

namespace Knot

namespace LevelProjection

/-- Let `g` be a non-negative continuous function and `K` a compact set.  A property that holds
near every zero of `g` in `K` holds at all points of `K` where `g` is small. -/
theorem exists_pos_forall_of_eventually {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ p, 0 ≤ g p) {P : X → Prop}
    (hP : ∀ p ∈ K, g p = 0 → ∀ᶠ q in 𝓝 p, P q) : ∃ ν > 0, ∀ q ∈ K, g q ≤ ν → P q := by
  have hC : IsCompact (K \ interior {q | P q}) := hK.diff isOpen_interior
  have hpos : ∀ q ∈ K \ interior {q | P q}, 0 < g q := fun q hq =>
    lt_of_le_of_ne (hg0 q) fun h => hq.2 (mem_interior_iff_mem_nhds.2 (hP q hq.1 h.symm))
  obtain ⟨m, hm, hm'⟩ := hC.exists_forall_le' hg.continuousOn hpos
  refine ⟨m / 2, half_pos hm, fun q hq hgq => ?_⟩
  by_contra hPq
  have hmem : q ∈ K \ interior {q | P q} := ⟨hq, fun h => hPq (interior_subset h)⟩
  linarith [hm' q hmem]

/-- A `C²` function with non-degenerate critical points takes the value at `a` at no other point
near `a`. -/
theorem eventually_ne_level {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hM : ∀ t, deriv z t = 0 → deriv (deriv z) t ≠ 0) (a : ℝ) : ∀ᶠ s in 𝓝[≠] a, z s ≠ z a := by
  by_cases h : deriv z a = 0
  · have hev := NondegenerateCritical.eventually_deriv_ne_zero hz (hM a h)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev ⊢
    obtain ⟨ε, hε, hε'⟩ := hev
    refine ⟨ε, hε, fun s hs hsa hzs => ?_⟩
    rw [Real.dist_eq, abs_lt] at hs
    rcases lt_or_gt_of_ne (show s ≠ a from hsa) with hlt | hgt
    · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero hlt hz.continuous.continuousOn hzs
      refine hε' (y := c) ?_ (ne_of_lt hc.2) hc'
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2]
    · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero hgt hz.continuous.continuousOn hzs.symm
      refine hε' (y := c) ?_ (ne_of_gt hc.1) hc'
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2]
  · exact (hz.differentiable (by norm_num) a).hasDerivAt.eventually_ne h

/-- A `C²` function with non-degenerate critical points takes each value finitely often on a
compact interval. -/
theorem finite_level {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hM : ∀ t, deriv z t = 0 → deriv (deriv z) t ≠ 0) (z₀ a b : ℝ) :
    {t ∈ Icc a b | z t = z₀}.Finite := by
  have hclosed : IsClosed {t ∈ Icc a b | z t = z₀} :=
    isClosed_Icc.inter (isClosed_eq hz.continuous continuous_const)
  have hcompact : IsCompact {t ∈ Icc a b | z t = z₀} :=
    isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_ne_level hz hM t] with s hs hmem
  exact hs (hmem.2.trans ht.2.symm)

/-- A linear equation with non-zero slope has at most one solution. -/
theorem finite_setOf_linear (p q : ℝ) : {t : ℝ | q ≠ 0 ∧ p + t * q = 0}.Finite := by
  refine Set.Subsingleton.finite fun s hs t ht => ?_
  have h : (s - t) * q = 0 := by linarith [hs.2, ht.2]
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact absurd h hs.1

/-- Every real number differs from a point of `[0, 2π]` by a multiple of `2π`. -/
theorem exists_mem_Icc_add_int_mul (s : ℝ) :
    ∃ s' ∈ Icc (0 : ℝ) (2 * π), ∃ k : ℤ, s = s' + k * (2 * π) := by
  have hT : (0 : ℝ) < 2 * π := Real.two_pi_pos
  refine ⟨toIcoMod hT 0 s, ?_, toIcoDiv hT 0 s, ?_⟩
  · have h := toIcoMod_mem_Ico hT 0 s
    exact ⟨h.1, by simpa using h.2.le⟩
  · have h := toIcoMod_add_toIcoDiv_zsmul hT 0 s
    rw [zsmul_eq_mul] at h
    exact h.symm

/-- Let `(x, y, z)` be a closed space curve of class `C²`, with non-zero velocity and without
double points, on which `z` has only non-degenerate critical points, and let `z₀` be a level.  For
suitable slopes `τ`, `κ` and a thin slab `|z - z₀| ≤ ν`, the linear form `x + τ y + κ z` has
non-zero derivative along the part of the curve in the slab and is injective on it. -/
theorem exists_injective_near_level {x y z : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hz : ContDiff ℝ 2 z) (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π))
    (hzp : Function.Periodic z (2 * π))
    (himm : ∀ s, deriv x s ≠ 0 ∨ deriv y s ≠ 0 ∨ deriv z s ≠ 0)
    (hinj : ∀ s t, x s = x t → y s = y t → z s = z t → ∃ k : ℤ, s - t = k * (2 * π))
    (hM : ∀ t, deriv z t = 0 → deriv (deriv z) t ≠ 0) (z₀ : ℝ) :
    ∃ τ κ ν : ℝ, 0 < ν ∧
      (∀ s, |z s - z₀| ≤ ν → deriv x s + τ * deriv y s + κ * deriv z s ≠ 0) ∧
      ∀ s₁ s₂, |z s₁ - z₀| ≤ ν → |z s₂ - z₀| ≤ ν →
        x s₁ + τ * y s₁ + κ * z s₁ = x s₂ + τ * y s₂ + κ * z s₂ →
        ∃ k : ℤ, s₁ - s₂ = k * (2 * π) := by
  -- the level set in a period is finite
  obtain ⟨F, hFdef⟩ : ∃ F : Set ℝ, F = {t ∈ Icc 0 (2 * π) | z t = z₀} := ⟨_, rfl⟩
  have hF : F.Finite := hFdef ▸ finite_level hz hM z₀ 0 (2 * π)
  have hFz : ∀ a ∈ F, z a = z₀ := fun a ha => (hFdef ▸ ha : a ∈ {t ∈ Icc 0 (2 * π) | z t = z₀}).2
  have hFmem : ∀ a ∈ Icc (0 : ℝ) (2 * π), z a = z₀ → a ∈ F := fun a ha h => by
    rw [hFdef]
    exact ⟨ha, h⟩
  -- the slope `τ`: `x + τ y` separates the points of the level set, and its derivative does not
  -- vanish at the critical points of the level set
  have hB₁ : ((⋃ a ∈ F, ⋃ b ∈ F, {τ : ℝ | y a ≠ y b ∧ x a + τ * y a = x b + τ * y b}) ∪
      ⋃ a ∈ F, {τ : ℝ | deriv y a ≠ 0 ∧ deriv x a + τ * deriv y a = 0}).Finite := by
    refine (hF.biUnion fun a _ => hF.biUnion fun b _ => ?_).union (hF.biUnion fun a _ => ?_)
    · exact (finite_setOf_linear (x a - x b) (y a - y b)).subset fun τ h =>
        ⟨sub_ne_zero.2 h.1, by linarith [h.2]⟩
    · exact finite_setOf_linear (deriv x a) (deriv y a)
  obtain ⟨τ, hτ⟩ := hB₁.infinite_compl.nonempty
  have hτ₁ : ∀ a ∈ F, ∀ b ∈ F, x a + τ * y a = x b + τ * y b → y a = y b := by
    intro a ha b hb h
    by_contra hne
    exact hτ (Or.inl (mem_biUnion ha (mem_biUnion hb ⟨hne, h⟩)))
  have hτ₂ : ∀ a ∈ F, deriv x a + τ * deriv y a = 0 → deriv y a = 0 := by
    intro a ha h
    by_contra hne
    exact hτ (Or.inr (mem_biUnion ha ⟨hne, h⟩))
  -- the slope `κ`: the derivative of `x + τ y + κ z` does not vanish on the level set
  have hB₂ : (⋃ a ∈ F,
      {κ : ℝ | deriv z a ≠ 0 ∧ deriv x a + τ * deriv y a + κ * deriv z a = 0}).Finite :=
    hF.biUnion fun a _ => finite_setOf_linear (deriv x a + τ * deriv y a) (deriv z a)
  obtain ⟨κ, hκ⟩ := hB₂.infinite_compl.nonempty
  have hκ₁ : ∀ a ∈ F, deriv x a + τ * deriv y a + κ * deriv z a = 0 → deriv z a = 0 := by
    intro a ha h
    by_contra hne
    exact hκ (mem_biUnion ha ⟨hne, h⟩)
  -- the linear form and its derivative
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ s, u s = x s + τ * y s + κ * z s := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, ∀ s, v s = deriv x s + τ * deriv y s + κ * deriv z s :=
    ⟨_, fun _ => rfl⟩
  have hu1 : ContDiff ℝ 1 u := by
    have : u = fun s => x s + τ * y s + κ * z s := funext hu
    rw [this]
    exact ((hx.add (contDiff_const.mul hy)).add (contDiff_const.mul hz)).of_le (by norm_num)
  have hderiv : ∀ s, deriv u s = v s := by
    intro s
    have : u = fun s => x s + τ * y s + κ * z s := funext hu
    rw [this, hv]
    have hxs := (hx.differentiable (by norm_num) s).hasDerivAt
    have hys := (hy.differentiable (by norm_num) s).hasDerivAt
    have hzs := (hz.differentiable (by norm_num) s).hasDerivAt
    exact ((hxs.add (hys.const_mul τ)).add (hzs.const_mul κ)).deriv
  have hvc : Continuous v := by
    have : v = fun s => deriv x s + τ * deriv y s + κ * deriv z s := funext hv
    rw [this]
    exact ((NondegenerateCritical.continuous_deriv hx).add
      (continuous_const.mul (NondegenerateCritical.continuous_deriv hy))).add
      (continuous_const.mul (NondegenerateCritical.continuous_deriv hz))
  have hup : Function.Periodic u (2 * π) := fun s => by rw [hu, hu, hxp s, hyp s, hzp s]
  have hvp : Function.Periodic v (2 * π) := fun s => by
    rw [hv, hv, NondegenerateCritical.periodic_deriv hxp s,
      NondegenerateCritical.periodic_deriv hyp s, NondegenerateCritical.periodic_deriv hzp s]
  -- the two properties on the level set
  have hQ₁ : ∀ a ∈ F, v a ≠ 0 := by
    intro a ha h0
    rw [hv] at h0
    have hz0 : deriv z a = 0 := hκ₁ a ha h0
    have h1 : deriv x a + τ * deriv y a = 0 := by rw [hz0] at h0; linarith
    have hy0 : deriv y a = 0 := hτ₂ a ha h1
    have hx0 : deriv x a = 0 := by rw [hy0] at h1; linarith
    rcases himm a with h | h | h
    · exact h hx0
    · exact h hy0
    · exact h hz0
  have hQ₂ : ∀ a ∈ F, ∀ b ∈ F, u a = u b → ∃ k : ℤ, a - b = k * (2 * π) := by
    intro a ha b hb h
    have hzab : z a = z b := (hFz a ha).trans (hFz b hb).symm
    rw [hu, hu, hzab] at h
    have h1 : x a + τ * y a = x b + τ * y b := by linarith
    have hyab : y a = y b := hτ₁ a ha b hb h1
    have hxab : x a = x b := by rw [hyab] at h1; linarith
    exact hinj a b hxab hyab hzab
  -- the derivative does not vanish in a thin slab
  obtain ⟨ν₁, hν₁, hA⟩ := exists_pos_forall_of_eventually (K := Icc (0 : ℝ) (2 * π))
    isCompact_Icc (g := fun s => |z s - z₀|)
    (continuous_abs.comp (hz.continuous.sub continuous_const)) (fun s => abs_nonneg _)
    (P := fun s => v s ≠ 0) (fun a ha hga =>
      hvc.continuousAt.eventually_ne (hQ₁ a (hFmem a ha (sub_eq_zero.1 (abs_eq_zero.1 hga)))))
  -- the form is injective in a thin slab
  have hgc : Continuous fun p : ℝ × ℝ => max |z p.1 - z₀| |z p.2 - z₀| :=
    (continuous_abs.comp ((hz.continuous.comp continuous_fst).sub continuous_const)).max
      (continuous_abs.comp ((hz.continuous.comp continuous_snd).sub continuous_const))
  obtain ⟨ν₂, hν₂, hB⟩ := exists_pos_forall_of_eventually
    (K := Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) (isCompact_Icc.prod isCompact_Icc)
    (g := fun p : ℝ × ℝ => max |z p.1 - z₀| |z p.2 - z₀|) hgc
    (fun p => le_max_of_le_left (abs_nonneg _))
    (P := fun p : ℝ × ℝ => u p.1 = u p.2 → ∃ k : ℤ, p.1 - p.2 = k * (2 * π)) (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩ hg0
      have hg0' : max |z a - z₀| |z b - z₀| = 0 := hg0
      have ha0 : |z a - z₀| = 0 :=
        le_antisymm (hg0' ▸ le_max_left _ _) (abs_nonneg _)
      have hb0 : |z b - z₀| = 0 :=
        le_antisymm (hg0' ▸ le_max_right _ _) (abs_nonneg _)
      have haF : a ∈ F := hFmem a ha (sub_eq_zero.1 (abs_eq_zero.1 ha0))
      have hbF : b ∈ F := hFmem b hb (sub_eq_zero.1 (abs_eq_zero.1 hb0))
      by_cases hab : u a = u b
      · obtain ⟨k, hk⟩ := hQ₂ a haF b hbF hab
        obtain ⟨ρ, hρ, hρ'⟩ := DividingPlane.exists_pos_forall_eq_of_deriv_ne_zero hu1
          (a := a) (by rw [hderiv]; exact hQ₁ a haF)
        have hO : IsOpen {p : ℝ × ℝ | |p.1 - a| < ρ ∧ |p.2 + k * (2 * π) - a| < ρ} :=
          (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
            continuous_const).and
            (isOpen_lt (continuous_abs.comp
              ((continuous_snd.add continuous_const).sub continuous_const)) continuous_const)
        have hmem : ((a, b) : ℝ × ℝ) ∈
            {p : ℝ × ℝ | |p.1 - a| < ρ ∧ |p.2 + k * (2 * π) - a| < ρ} := by
          refine ⟨by simpa using hρ, ?_⟩
          have : b + k * (2 * π) - a = 0 := by linarith
          show |b + k * (2 * π) - a| < ρ
          rw [this, abs_zero]
          exact hρ
        filter_upwards [hO.mem_nhds hmem] with p hp hpu
        have h2 : u p.1 = u (p.2 + k * (2 * π)) := hpu.trans ((hup.int_mul k) p.2).symm
        exact ⟨k, by linarith [hρ' p.1 (p.2 + k * (2 * π)) hp.1 hp.2 h2]⟩
      · have hO : IsOpen {p : ℝ × ℝ | u p.1 ≠ u p.2} :=
          isOpen_ne_fun (hu1.continuous.comp continuous_fst) (hu1.continuous.comp continuous_snd)
        filter_upwards [hO.mem_nhds (show ((a, b) : ℝ × ℝ) ∈ {p : ℝ × ℝ | u p.1 ≠ u p.2} from hab)]
          with p hp hpu
        exact absurd hpu hp)
  -- from a period to the whole line
  refine ⟨τ, κ, min ν₁ ν₂, lt_min hν₁ hν₂, fun s hs => ?_, fun s₁ s₂ h1 h2 h => ?_⟩
  · obtain ⟨a, ha, k, rfl⟩ := exists_mem_Icc_add_int_mul s
    rw [(hzp.int_mul k) a] at hs
    have := hA a ha (hs.trans (min_le_left _ _))
    rw [← (hvp.int_mul k) a, hv] at this
    exact this
  · obtain ⟨a, ha, k₁, rfl⟩ := exists_mem_Icc_add_int_mul s₁
    obtain ⟨b, hb, k₂, rfl⟩ := exists_mem_Icc_add_int_mul s₂
    rw [(hzp.int_mul k₁) a] at h1
    rw [(hzp.int_mul k₂) b] at h2
    have hab : u a = u b := by
      rw [← (hup.int_mul k₁) a, ← (hup.int_mul k₂) b, hu, hu]
      exact h
    obtain ⟨k, hk⟩ := hB (a, b) ⟨ha, hb⟩
      (max_le (h1.trans (min_le_right _ _)) (h2.trans (min_le_right _ _))) hab
    refine ⟨k + k₁ - k₂, ?_⟩
    have hk' : a - b = k * (2 * π) := hk
    push_cast
    linarith

end LevelProjection

/-- Let `K` be a Morse knot of `ℝ³` and `z₀` a height.  For suitable slopes `τ`, `κ` and a thin
slab `|z - z₀| ≤ ν`, the linear form `u = x + τ y + κ z` has non-zero derivative along the part
of the knot in the slab, and takes different values at different points of that part. -/
theorem exists_injective_projection_near_level
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse)
    (z₀ : ℝ) :
    ∃ τ κ ν : ℝ, 0 < ν ∧
      (∀ s, |K 0 s 2 - z₀| ≤ ν →
        deriv (fun s => K 0 s 0 + τ * K 0 s 1 + κ * K 0 s 2) s ≠ 0) ∧
      ∀ s₁ s₂, |K 0 s₁ 2 - z₀| ≤ ν → |K 0 s₂ 2 - z₀| ≤ ν →
        K 0 s₁ 0 + τ * K 0 s₁ 1 + κ * K 0 s₁ 2 = K 0 s₂ 0 + τ * K 0 s₂ 1 + κ * K 0 s₂ 2 →
        K 0 s₁ = K 0 s₂ := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 fun s => K 0 s j := fun j =>
    (K.contDiff_coord 0 j).of_le (by norm_cast)
  have hd : ∀ (j : Fin 3) (s : ℝ), deriv (fun s => K 0 s j) s = deriv (K 0) s j := fun j s =>
    (deriv_euclidean_apply ((K.contDiff 0).differentiable (by simp) s) j).symm
  obtain ⟨τ, κ, ν, hν, h1, h2⟩ := LevelProjection.exists_injective_near_level (hc 0) (hc 1) (hc 2)
    (K.periodic_coord 0 0) (K.periodic_coord 0 1) (K.periodic_coord 0 2)
    (fun s => by
      by_contra h
      simp only [not_or, not_not] at h
      refine K.deriv_ne_zero 0 s ?_
      ext j
      fin_cases j
      · simpa [hd] using h.1
      · simpa [hd] using h.2.1
      · simpa [hd] using h.2.2)
    (fun s t hx hy hz => by
      have hst : K 0 s = K 0 t := by
        ext j
        fin_cases j
        · exact hx
        · exact hy
        · exact hz
      exact (K.injective' 0 0 s t hst).2)
    (hK 0) z₀
  refine ⟨τ, κ, ν, hν, fun s hs => ?_, fun s₁ s₂ hs₁ hs₂ h => ?_⟩
  · have hxs := ((hc 0).differentiable (by norm_num) s).hasDerivAt
    have hys := ((hc 1).differentiable (by norm_num) s).hasDerivAt
    have hzs := ((hc 2).differentiable (by norm_num) s).hasDerivAt
    have hds : deriv (fun s => K 0 s 0 + τ * K 0 s 1 + κ * K 0 s 2) s =
        deriv (fun s => K 0 s 0) s + τ * deriv (fun s => K 0 s 1) s +
          κ * deriv (fun s => K 0 s 2) s :=
      ((hxs.add (hys.const_mul τ)).add (hzs.const_mul κ)).deriv
    rw [hds]
    exact h1 s hs
  · obtain ⟨k, hk⟩ := h2 s₁ s₂ hs₁ hs₂ h
    have : s₁ = s₂ + k * (2 * π) := by linarith
    rw [this, ((K.periodic 0).int_mul k) s₂]

end Knot
