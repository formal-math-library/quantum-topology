/-
A periodic parametrization of a simple closed polygon with the same speed on both sides of every
vertex.
-/
import Canon.Knot.Polygonal
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Knot.Polygonal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

/-!
# A parametrization of a closed polygon adapted to its vertices

A simple closed polygon with vertices `v 0, …, v n` is run through by a continuous curve
`p : ℝ → E` of period `n + 1` that passes through the vertex `v k` at the parameter `k`, is
injective on a period, and is smooth with nonvanishing velocity at every parameter that is not
an integer.  Near each integer `k` the curve runs straight with one and the same speed `c` on
both sides: `p (k + x) = p k + (c x) • d k` for `0 ≤ x ≤ 1/3`, and
`p (k + x) = p k + (c x) • d (k - 1)` for `-1/3 ≤ x ≤ 0`, with unit vectors `d k`.

* `Knot.apply_floor_fract_eq_of_mem_Icc`, `Knot.continuous_apply_floor_fract`: a chain of arcs
  indexed by the integers, as one curve on the real line.
* `Knot.exists_periodic_param_of_injOn_polygonPath`: the parametrization;
  `Knot.exists_periodic_param_edges` says in addition that it follows the edges in turn.
-/

open scoped ContDiff

namespace Knot

/-- A chain of arcs indexed by the integers, each ending where the next one starts, is run
through on the interval `[k, k + 1]` by its `k`-th arc. -/
theorem apply_floor_fract_eq_of_mem_Icc {X : Type*} (F : ℤ → ℝ → X)
    (hglue : ∀ k, F k 1 = F (k + 1) 0) (k : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) (k + 1)) :
    F ⌊t⌋ (Int.fract t) = F k (t - k) := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    have h1 : ⌊(k : ℝ) + 1⌋ = k + 1 := by
      rw [Int.floor_add_one, Int.floor_intCast]
    have h2 : Int.fract ((k : ℝ) + 1) = 0 := by
      rw [Int.fract_add_one, Int.fract_intCast]
    rw [h1, h2, ← hglue, add_sub_cancel_left]
  · have h1 : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨ht.1, h⟩
    rw [Int.fract, h1]

/-- A chain of continuous arcs indexed by the integers, each ending where the next one starts,
is a continuous curve on the real line. -/
theorem continuous_apply_floor_fract {X : Type*} [TopologicalSpace X] (F : ℤ → ℝ → X)
    (hF : ∀ k, Continuous (F k)) (hglue : ∀ k, F k 1 = F (k + 1) 0) :
    Continuous fun t : ℝ => F ⌊t⌋ (Int.fract t) := by
  have hon : ∀ k : ℤ, ContinuousOn (fun t : ℝ => F ⌊t⌋ (Int.fract t))
      (Set.Icc (k : ℝ) (k + 1)) := by
    intro k
    have hc : Continuous fun s : ℝ => F k (s - k) :=
      (hF k).comp (continuous_id.sub continuous_const)
    exact hc.continuousOn.congr fun s hs => apply_floor_fract_eq_of_mem_Icc F hglue k hs
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h3 : ContinuousOn (fun t : ℝ => F ⌊t⌋ (Int.fract t))
      (Set.Icc ((⌊t⌋ : ℝ) - 1) (⌊t⌋ + 1)) := by
    have h := (hon (⌊t⌋ - 1)).union_of_isClosed (hon ⌊t⌋) isClosed_Icc isClosed_Icc
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel,
      Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
    exact h
  exact h3.continuousAt (Icc_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t))

/-- A simple closed polygon with the vertices `v 0, …, v n` is run through by a periodic curve
with one speed `c` next to all vertices, smooth and immersed between them, that passes through the
vertex `v k` at the parameter `k` and follows the `k`-th edge on `[k, k + 1]`. -/
theorem exists_periodic_param_edges {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E)
    (hinj : Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) :
    ∃ (p : ℝ → E) (c : ℝ) (d : ℤ → E), 0 < c ∧ Continuous p ∧
      Function.Periodic p (n + 1) ∧
      (∀ s t, p s = p t → ∃ k : ℤ, s - t = k * (n + 1)) ∧
      Set.range p = polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      (∀ k, ‖d k‖ = 1) ∧
      (∀ (k : ℤ) (x : ℝ), 0 ≤ x → x ≤ 1 / 3 → p (k + x) = p k + (c * x) • d k) ∧
      (∀ (k : ℤ) (x : ℝ), -(1 / 3) ≤ x → x ≤ 0 → p (k + x) = p k + (c * x) • d (k - 1)) ∧
      (∀ t : ℝ, (∀ k : ℤ, t ≠ k) → ContDiffAt ℝ ∞ p t ∧ deriv p t ≠ 0) ∧
      ∀ i : Fin (n + 1), p (i : ℕ) = v i ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, p ((i : ℕ) + x) ∈ segment ℝ (v i) (v (i + 1)) := by
  -- the edges, their lengths, and the common speed `c`, the least length
  have hne : ∀ i, v (i + 1) - v i ≠ 0 := fun i =>
    sub_ne_zero.2 (polygonPath_vertex_ne hinj i).symm
  have hl : ∀ i, 0 < ‖v (i + 1) - v i‖ := fun i => norm_pos_iff.2 (hne i)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ‖v (i + 1) - v i‖
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖v (i₀ + 1) - v i₀‖ := ⟨_, rfl⟩
  have hcpos : 0 < c := hc ▸ hl i₀
  have hr : ∀ i, 0 < c / ‖v (i + 1) - v i‖ := fun i => div_pos hcpos (hl i)
  have hr1 : ∀ i, c / ‖v (i + 1) - v i‖ ≤ 1 := fun i => (div_le_one (hl i)).2 (hc ▸ hi₀ i)
  -- the reparametrization `ψ i` of the `i`-th edge: speed `c` near both ends
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ 1 / 3 → φ t = c / ‖v (i + 1) - v i‖ * t + 0) ∧
      ∀ t, 2 / 3 ≤ t → φ t = c / ‖v (i + 1) - v i‖ * t + (1 - c / ‖v (i + 1) - v i‖) := by
    intro i
    refine SmoothReparam.exists_contDiff_deriv_pos_eq_affine (by norm_num) (hr i) (hr i) ?_
    nlinarith [hr i, hr1 i]
  choose ψ hψs hψd hψ0 hψ1 using hex
  have hmono : ∀ i, StrictMono (ψ i) := fun i => strictMono_of_deriv_pos (hψd i)
  have hψz : ∀ i, ψ i 0 = 0 := fun i => by rw [hψ0 i 0 (by norm_num)]; ring
  have hψo : ∀ i, ψ i 1 = 1 := fun i => by rw [hψ1 i 1 (by norm_num)]; ring
  have hmem : ∀ i s, s ∈ Set.Ico (0 : ℝ) 1 → ψ i s ∈ Set.Ico (0 : ℝ) 1 := by
    intro i s hs
    refine ⟨?_, ?_⟩
    · rw [← hψz i]
      exact (hmono i).monotone hs.1
    · rw [← hψo i]
      exact hmono i hs.2
  have hsurj : ∀ i y, y ∈ Set.Ico (0 : ℝ) 1 → ∃ s ∈ Set.Ico (0 : ℝ) 1, ψ i s = y := by
    intro i y hy
    have hcont : ContinuousOn (ψ i) (Set.Icc 0 1) := (hψs i).continuous.continuousOn
    obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc zero_le_one hcont
      (show y ∈ Set.Icc (ψ i 0) (ψ i 1) by rw [hψz, hψo]; exact ⟨hy.1, hy.2.le⟩)
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩, hsy⟩
    rintro rfl
    rw [hψo] at hsy
    exact hy.2.ne hsy.symm
  -- the class of an integer modulo `n + 1`
  obtain ⟨cls, hcls⟩ : ∃ cls : ℤ → Fin (n + 1), cls = fun k : ℤ => (k : ZMod (n + 1)) :=
    ⟨_, rfl⟩
  have hcls1 : ∀ k, cls (k + 1) = cls k + 1 := by
    intro k
    rw [hcls]
    change ((k + 1 : ℤ) : ZMod (n + 1)) = (k : ZMod (n + 1)) + 1
    push_cast
    rfl
  have hclsN : ∀ k, cls (k + (n + 1 : ℕ)) = cls k := by
    intro k
    rw [hcls]
    change ((k + (n + 1 : ℕ) : ℤ) : ZMod (n + 1)) = (k : ZMod (n + 1))
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  -- the chain of reparametrized edges
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℝ → E,
      F = fun k s => v (cls k) + ψ (cls k) s • (v (cls k + 1) - v (cls k)) := ⟨_, rfl⟩
  have hFpoly : ∀ k s, F k s = polygonPath v (cls k, ψ (cls k) s) := by
    intro k s
    rw [hF]
    change _ = AffineMap.lineMap _ _ _
    rw [AffineMap.lineMap_apply_module']
    exact add_comm _ _
  have hglue : ∀ k, F k 1 = F (k + 1) 0 := by
    intro k
    simp only [hF, hψz, hψo, hcls1, one_smul, zero_smul, add_zero, add_sub_cancel]
  have hFcont : ∀ k, Continuous (F k) := by
    intro k
    rw [hF]
    exact continuous_const.add ((hψs (cls k)).continuous.smul continuous_const)
  have hFz : ∀ k : ℤ, F ⌊(k : ℝ)⌋ (Int.fract (k : ℝ)) = v (cls k) := by
    intro k
    rw [Int.floor_intCast, Int.fract_intCast, hF]
    simp only [hψz, zero_smul, add_zero]
  refine ⟨fun t => F ⌊t⌋ (Int.fract t), c,
    fun k => ‖v (cls k + 1) - v (cls k)‖⁻¹ • (v (cls k + 1) - v (cls k)), hcpos,
    continuous_apply_floor_fract F hFcont hglue, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the period
    intro t
    have h : t + ((n : ℝ) + 1) = t + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    change F ⌊t + ((n : ℝ) + 1)⌋ (Int.fract (t + ((n : ℝ) + 1))) = F ⌊t⌋ (Int.fract t)
    rw [h, Int.floor_add_natCast, Int.fract_add_natCast, hFpoly, hFpoly, hclsN]
  · -- injectivity modulo the period
    intro s t h
    have h' : F ⌊s⌋ (Int.fract s) = F ⌊t⌋ (Int.fract t) := h
    rw [hFpoly, hFpoly] at h'
    have h0 := hinj
      (Set.mk_mem_prod (Set.mem_univ _) (hmem _ _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩))
      (Set.mk_mem_prod (Set.mem_univ _) (hmem _ _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩)) h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    rw [h1] at h2
    have h3 : Int.fract s = Int.fract t := (hmono _).injective h2
    rw [hcls] at h1
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊s⌋ ⌊t⌋ (n + 1)).1 h1
    refine ⟨-m, ?_⟩
    have hm' : (⌊t⌋ : ℝ) - ⌊s⌋ = ((n : ℝ) + 1) * m := by exact_mod_cast hm
    have hs := Int.floor_add_fract s
    have ht := Int.floor_add_fract t
    push_cast
    linarith
  · -- the set of points
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(cls ⌊t⌋, ψ (cls ⌊t⌋) (Int.fract t)), Set.mk_mem_prod (Set.mem_univ _)
        (hmem _ _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩), (hFpoly _ _).symm⟩
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hsurj i s hs
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := n + 1) i
      refine ⟨k + u, (apply_floor_fract_eq_of_mem_Icc F hglue k (t := k + u)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans ?_⟩
      rw [add_sub_cancel_left, hFpoly, hcls]
  · -- the directions are unit vectors
    intro k
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hl _).ne']
  · -- straight after an integer
    intro k x hx0 hx1
    have h := apply_floor_fract_eq_of_mem_Icc F hglue k (t := k + x) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left] at h
    change F ⌊(k : ℝ) + x⌋ (Int.fract ((k : ℝ) + x)) = F ⌊(k : ℝ)⌋ (Int.fract (k : ℝ)) + _
    rw [h, hFz, hF]
    simp only
    rw [hψ0 _ x hx1]
    module
  · -- straight before an integer
    intro k x hx0 hx1
    have h := apply_floor_fract_eq_of_mem_Icc F hglue (k - 1) (t := k + x)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hx : (k : ℝ) + x - ((k - 1 : ℤ) : ℝ) = x + 1 := by push_cast; ring
    have hk : cls k = cls (k - 1) + 1 := by rw [← hcls1, sub_add_cancel]
    change F ⌊(k : ℝ) + x⌋ (Int.fract ((k : ℝ) + x)) = F ⌊(k : ℝ)⌋ (Int.fract (k : ℝ)) + _
    rw [h, hx, hFz, hk, hF]
    simp only
    rw [hψ1 _ (x + 1) (by linarith)]
    module
  · -- smoothness and velocity away from the integers
    intro t ht
    have hk : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (ht ⌊t⌋).symm
    have hk' : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
    have hev : (fun s : ℝ => F ⌊s⌋ (Int.fract s)) =ᶠ[nhds t] fun s => F ⌊t⌋ (s - ⌊t⌋) :=
      Filter.mem_of_superset (Ioo_mem_nhds hk hk') fun s hs =>
        apply_floor_fract_eq_of_mem_Icc F hglue ⌊t⌋ ⟨hs.1.le, hs.2.le⟩
    have hsm : ContDiff ℝ ∞ fun s : ℝ => F ⌊t⌋ (s - ⌊t⌋) := by
      rw [hF]
      exact contDiff_const.add
        (((hψs _).comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
    have h1 : HasDerivAt (fun s : ℝ => ψ (cls ⌊t⌋) (s - ⌊t⌋))
        (deriv (ψ (cls ⌊t⌋)) (t - ⌊t⌋)) t := by
      have hd : DifferentiableAt ℝ (ψ (cls ⌊t⌋)) (t - ⌊t⌋) :=
        ((hψs (cls ⌊t⌋)).differentiable (by simp)).differentiableAt
      exact HasDerivAt.comp_sub_const t (⌊t⌋ : ℝ) hd.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => F ⌊t⌋ (s - ⌊t⌋))
        (deriv (ψ (cls ⌊t⌋)) (t - ⌊t⌋) • (v (cls ⌊t⌋ + 1) - v (cls ⌊t⌋))) t := by
      rw [hF]
      exact (h1.smul_const _).const_add _
    refine ⟨hsm.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.deriv_eq, h2.deriv]
    exact smul_ne_zero (hψd _ _).ne' (hne _)
  · -- the vertices and the edges
    intro i
    have hci : cls ((i : ℕ) : ℤ) = i := by
      rw [hcls]
      change (((i : ℕ) : ℤ) : ZMod (n + 1)) = i
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val (n := n + 1) i
    refine ⟨?_, fun x hx => ?_⟩
    · have h := hFz ((i : ℕ) : ℤ)
      rw [hci, Int.cast_natCast] at h
      exact h
    · have h := apply_floor_fract_eq_of_mem_Icc F hglue ((i : ℕ) : ℤ) (t := (i : ℕ) + x)
        ⟨by simpa using hx.1, by push_cast; linarith [hx.2]⟩
      change F ⌊((i : ℕ) : ℝ) + x⌋ (Int.fract (((i : ℕ) : ℝ) + x)) ∈ _
      rw [h, Int.cast_natCast, add_sub_cancel_left, hFpoly, hci, segment_eq_image_lineMap]
      refine Set.mem_image_of_mem _ ⟨?_, ?_⟩
      · rw [← hψz i]
        exact (hmono i).monotone hx.1
      · rw [← hψo i]
        exact (hmono i).monotone hx.2

/-- A simple closed polygon with `n + 1` vertices is the image of a continuous curve `p` of
period `n + 1`, injective modulo the period, smooth with nonvanishing velocity outside the
integers, that runs straight at one speed `c > 0` on both sides of every integer `k`, in the unit
direction `d k` after `k` and `d (k - 1)` before `k`. -/
theorem exists_periodic_param_of_injOn_polygonPath {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E)
    (hinj : Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) :
    ∃ (p : ℝ → E) (c : ℝ) (d : ℤ → E), 0 < c ∧ Continuous p ∧
      Function.Periodic p (n + 1) ∧
      (∀ s t, p s = p t → ∃ k : ℤ, s - t = k * (n + 1)) ∧
      Set.range p = polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      (∀ k, ‖d k‖ = 1) ∧
      (∀ (k : ℤ) (x : ℝ), 0 ≤ x → x ≤ 1 / 3 → p (k + x) = p k + (c * x) • d k) ∧
      (∀ (k : ℤ) (x : ℝ), -(1 / 3) ≤ x → x ≤ 0 → p (k + x) = p k + (c * x) • d (k - 1)) ∧
      ∀ t : ℝ, (∀ k : ℤ, t ≠ k) → ContDiffAt ℝ ∞ p t ∧ deriv p t ≠ 0 := by
  obtain ⟨p, c, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := exists_periodic_param_edges v hinj
  exact ⟨p, c, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

end Knot
