/-
A closed curve of space that is cut into arcs over graphs of the plane, each passing over or
under all the arcs that it crosses, is carried onto the curve of a bridge system by a
homeomorphism of space.
-/
import Canon.Lemmas.Knot.BridgeSystem
import Canon.Knot.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# From an arc decomposition to a bridge system

Let a closed curve of `ℝ³` be cut into `N` arcs as in `Knot.IsArcDecomposition`: every arc
projects onto a plane arc that is a graph, and an arc with `up = true` is higher than every arc
with `up = false` at every crossing of their projections.  Then the height of the curve over a
point of the projection of the upper arcs is a continuous function `G⁺` on this compact set, and
likewise `G⁻` over the projection of the lower arcs; where both are defined, `G⁻ ≤ G⁺`, with
equality exactly at the projections of the cut points.  The Tietze extension theorem gives a
continuous function `ε ≥ 0` on the plane that vanishes exactly at these points and is
`(G⁺ - G⁻) / 2` where both heights are defined, and then a continuous function `g` on the plane
that is `G⁺ - ε` over the upper arcs and `G⁻ + ε` over the lower arcs.  The homeomorphism
`(q, z) ↦ (q, z - g q)` of space carries the upper arcs to the height `ε` and the lower arcs to
the height `-ε`.

## Main results

* `Knot.BridgeFlatten.exists_descend`: a continuous function on a compact set that is constant
  on the fibres of a continuous map descends to a continuous function on the image.
* `Knot.BridgeFlatten.exists_heights`: the two functions `ε` and `g`, for abstract data.
* `Knot.BridgeFlatten.exists_bridgeSystem`: the statement for a continuous periodic curve.
* `Knot.Link.exists_bridgeSystem_of_isArcDecomposition`: a knot of `ℝ³` with an arc
  decomposition is carried onto the curve of a bridge system by a homeomorphism of space.
-/

open scoped Manifold
open Set Metric

namespace Knot

namespace BridgeFlatten

/-- The parameter of a closed curve of period `2π`, rescaled so that the `k`-th of `N` equal
arcs starting at `θ` is the interval from `k` to `k + 1`. -/
noncomputable def scaled (N : ℕ) (θ t : ℝ) : ℝ := (t - θ) * N / (2 * Real.pi)

/-- A parameter lies in the `k`-th arc exactly when its rescaled value lies between `k` and
`k + 1`. -/
theorem mem_Icc_iff_scaled {N : ℕ} (hN : 0 < N) (θ : ℝ) (k : Fin N) (t : ℝ) :
    t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) ↔
      (k : ℝ) ≤ scaled N θ t ∧ scaled N θ t ≤ k + 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [mem_Icc, scaled, le_div_iff₀ hpi, div_le_iff₀ hpi, ← sub_le_iff_le_add', ← le_sub_iff_add_le',
    div_le_iff₀ hN', le_div_iff₀ hN']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- A parameter lies strictly inside the `k`-th arc exactly when its rescaled value lies strictly
between `k` and `k + 1`. -/
theorem mem_Ioo_iff_scaled {N : ℕ} (hN : 0 < N) (θ : ℝ) (k : Fin N) (t : ℝ) :
    t ∈ Ioo (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) ↔
      (k : ℝ) < scaled N θ t ∧ scaled N θ t < k + 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [mem_Ioo, scaled, lt_div_iff₀ hpi, div_lt_iff₀ hpi, ← sub_lt_iff_lt_add', ← lt_sub_iff_add_lt',
    div_lt_iff₀ hN', lt_div_iff₀ hN']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Two parameters differ by `m` periods exactly when their rescaled values differ by `m * N`. -/
theorem scaled_sub_scaled {N : ℕ} (hN : 0 < N) (θ t t' : ℝ) (m : ℤ) :
    t - t' = m * (2 * Real.pi) ↔ scaled N θ t - scaled N θ t' = m * N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : scaled N θ t - scaled N θ t' = (t - t') * N / (2 * Real.pi) := by
    rw [scaled, scaled]
    ring
  rw [e, div_eq_iff hpi]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have h2 : (t - t') * N = (m * (2 * Real.pi)) * N := by rw [h]; ring
    exact mul_right_cancel₀ hN' h2

/-- The rescaled value of the parameter `θ + 2πx/N` is `x`. -/
theorem scaled_cut {N : ℕ} (hN : 0 < N) (θ x : ℝ) :
    scaled N θ (θ + 2 * Real.pi * x / N) = x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [scaled]
  field_simp
  ring

/-- A parameter with rescaled value `x` is `θ + 2πx/N`. -/
theorem eq_cut_of_scaled {N : ℕ} (hN : 0 < N) (θ t x : ℝ) (h : scaled N θ t = x) :
    t = θ + 2 * Real.pi * x / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [← h, scaled]
  field_simp
  ring

/-- An integer multiple `m * N` of absolute value at most `N` has `m` among `-1`, `0`, `1`. -/
theorem int_abs_le_one {N : ℕ} (hN : 0 < N) {m : ℤ} (h1 : (m : ℝ) * N ≤ N)
    (h2 : -(N : ℝ) ≤ (m : ℝ) * N) : -1 ≤ m ∧ m ≤ 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  constructor
  · have : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    exact_mod_cast this
  · have : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    exact_mod_cast this

/-- Two rescaled parameters in two different arcs that differ by a multiple of `N` are whole
numbers. -/
theorem exists_nat_of_scaled {N : ℕ} {k k' : ℕ} (hk : k < N) (hk' : k' < N) (hkk' : k ≠ k')
    {x x' : ℝ} (hx : (k : ℝ) ≤ x ∧ x ≤ k + 1) (hx' : (k' : ℝ) ≤ x' ∧ x' ≤ k' + 1) {m : ℤ}
    (hm : x - x' = m * N) : ∃ n : ℕ, n ≤ N ∧ x = n := by
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hk1' : (k' : ℝ) + 1 ≤ N := by exact_mod_cast hk'
  have h0k : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0k' : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hk
  have hm1 : (m : ℝ) * N ≤ N := by rw [← hm]; linarith
  have hm2 : -(N : ℝ) ≤ (m : ℝ) * N := by rw [← hm]; linarith
  obtain ⟨hm2', hm1'⟩ := int_abs_le_one hN hm1 hm2
  interval_cases m
  · refine ⟨0, Nat.zero_le _, ?_⟩
    push_cast at hm ⊢
    linarith
  · push_cast at hm
    rcases lt_or_gt_of_ne hkk' with hlt | hgt
    · have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      refine ⟨k + 1, hk, ?_⟩
      push_cast
      linarith
    · have h1 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      exact ⟨k, hk.le, by linarith⟩
  · refine ⟨N, le_rfl, ?_⟩
    push_cast at hm
    linarith

/-- Every real number is carried by a multiple of `N` into one of the `N` unit intervals. -/
theorem exists_scaled_mem {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∃ (k : ℕ) (m : ℤ), k < N ∧ (k : ℝ) ≤ x + m * N ∧ x + m * N ≤ k + 1 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (0 : ℤ) ≤ ⌊x⌋ % N := Int.emod_nonneg _ hN'.ne'
  have h2 : ⌊x⌋ % N < N := Int.emod_lt_of_pos _ hN'
  have h3 : ⌊x⌋ % N + N * (⌊x⌋ / N) = ⌊x⌋ := Int.emod_add_mul_ediv _ _
  have h4 : ((⌊x⌋ % N).toNat : ℤ) = ⌊x⌋ % N := Int.toNat_of_nonneg h1
  refine ⟨(⌊x⌋ % N).toNat, -(⌊x⌋ / N), ?_, ?_, ?_⟩
  · have : ((⌊x⌋ % N).toNat : ℤ) < N := by rw [h4]; exact h2
    exact_mod_cast this
  · have e1 : (((⌊x⌋ % N).toNat : ℕ) : ℝ) = ((⌊x⌋ % N : ℤ) : ℝ) := by exact_mod_cast h4
    have e2 : ((⌊x⌋ : ℤ) : ℝ) = ((⌊x⌋ % N : ℤ) : ℝ) + N * ((⌊x⌋ / N : ℤ) : ℝ) := by
      exact_mod_cast h3.symm
    have := Int.floor_le x
    rw [e1]
    push_cast
    linarith
  · have e1 : (((⌊x⌋ % N).toNat : ℕ) : ℝ) = ((⌊x⌋ % N : ℤ) : ℝ) := by exact_mod_cast h4
    have e2 : ((⌊x⌋ : ℤ) : ℝ) = ((⌊x⌋ % N : ℤ) : ℝ) + N * ((⌊x⌋ / N : ℤ) : ℝ) := by
      exact_mod_cast h3.symm
    have := Int.lt_floor_add_one x
    rw [e1]
    push_cast
    linarith

/-- A continuous function on a compact set that is constant on the fibres of a continuous map
into a Hausdorff space descends to a continuous function on the image. -/
theorem exists_descend {T X : Type*} [TopologicalSpace T] [T2Space T] [TopologicalSpace X]
    [T2Space X] {K : Set T} (hK : IsCompact K) {u : T → X} (hu : ContinuousOn u K) {w : T → ℝ}
    (hw : ContinuousOn w K) (hfib : ∀ t ∈ K, ∀ t' ∈ K, u t = u t' → w t = w t') :
    ∃ G : X → ℝ, ContinuousOn G (u '' K) ∧ ∀ t ∈ K, G (u t) = w t := by
  classical
  let G : X → ℝ := fun q => if hq : ∃ t ∈ K, u t = q then w hq.choose else 0
  have hG : ∀ t ∈ K, G (u t) = w t := by
    intro t ht
    have hq : ∃ t' ∈ K, u t' = u t := ⟨t, ht, rfl⟩
    have e : G (u t) = w hq.choose := dif_pos hq
    rw [e]
    exact hfib _ hq.choose_spec.1 _ ht hq.choose_spec.2
  refine ⟨G, ?_, hG⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hcl : IsClosed (K ∩ w ⁻¹' C) := hw.preimage_isClosed_of_isClosed hK.isClosed hC
  have hcp : IsCompact (K ∩ w ⁻¹' C) := hK.of_isClosed_subset hcl inter_subset_left
  refine ⟨u '' (K ∩ w ⁻¹' C), (hcp.image_of_continuousOn (hu.mono inter_subset_left)).isClosed, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht, ?_⟩, rfl⟩, t, ht, rfl⟩
    have : G (u t) ∈ C := hq
    rwa [hG t ht] at this
  · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, -⟩
    refine ⟨?_, t, ht, rfl⟩
    show G (u t) ∈ C
    rw [hG t ht]
    exact htC

/-- The heights of a curve over the plane can be made symmetric.  Let `u` and `z` be continuous
on the compact sets `Kp` and `Km`, with `z` constant on the fibres of `u` in each of them, and
let the value of `z` at a point of `Kp` be at least its value at a point of `Km` in the same
fibre of `u`, with equality exactly over the finite set `P`.  Then there are continuous functions
`ε ≥ 0`, vanishing exactly on `P`, and `g` such that `z - g ∘ u` is `ε ∘ u` on `Kp` and `-ε ∘ u`
on `Km`. -/
theorem exists_heights {T X : Type*} [TopologicalSpace T] [T2Space T] [MetricSpace X]
    {Kp Km : Set T} (hKp : IsCompact Kp) (hKm : IsCompact Km) {u : T → X} (hu : Continuous u)
    {z : T → ℝ} (hz : Continuous z) {P : Set X} (hP : P.Finite) (hPne : P.Nonempty)
    (h1 : ∀ t ∈ Kp, ∀ t' ∈ Kp, u t = u t' → z t = z t')
    (h2 : ∀ t ∈ Km, ∀ t' ∈ Km, u t = u t' → z t = z t')
    (h3 : ∀ t ∈ Kp, ∀ t' ∈ Km, u t = u t' → z t' ≤ z t ∧ (z t' = z t ↔ u t ∈ P)) :
    ∃ ε g : X → ℝ, Continuous ε ∧ Continuous g ∧ (∀ q, 0 ≤ ε q) ∧ (∀ q, ε q = 0 ↔ q ∈ P) ∧
      (∀ t ∈ Kp, z t - g (u t) = ε (u t)) ∧ ∀ t ∈ Km, z t - g (u t) = -ε (u t) := by
  classical
  obtain ⟨Gp, hGpc, hGp⟩ := exists_descend hKp hu.continuousOn hz.continuousOn h1
  obtain ⟨Gm, hGmc, hGm⟩ := exists_descend hKm hu.continuousOn hz.continuousOn h2
  have hZp : IsClosed (u '' Kp) := (hKp.image hu).isClosed
  have hZm : IsClosed (u '' Km) := (hKm.image hu).isClosed
  have hPc : IsClosed P := hP.isClosed
  -- the half difference of the two heights, on the closed set `F`
  set F : Set X := (u '' Kp ∩ u '' Km) ∪ P with hF
  have hFc : IsClosed F := (hZp.inter hZm).union hPc
  have hFne : F.Nonempty := hPne.mono subset_union_right
  let d : X → ℝ := fun q => if q ∈ P then 0 else (Gp q - Gm q) / 2
  have hd0 : ∀ q ∈ u '' Kp ∩ u '' Km, 0 ≤ (Gp q - Gm q) / 2 ∧ ((Gp q - Gm q) / 2 = 0 ↔ q ∈ P) := by
    rintro q ⟨⟨t, ht, rfl⟩, ⟨t', ht', htt'⟩⟩
    obtain ⟨hle, hiff⟩ := h3 t ht t' ht' htt'.symm
    rw [hGp t ht, ← htt', hGm t' ht']
    refine ⟨by linarith, ?_⟩
    rw [htt', ← hiff]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have hd1 : ∀ q ∈ u '' Kp ∩ u '' Km, d q = (Gp q - Gm q) / 2 := by
    intro q hq
    by_cases hqP : q ∈ P
    · have : d q = 0 := if_pos hqP
      rw [this, ((hd0 q hq).2.2 hqP)]
    · exact if_neg hqP
  have hdc : ContinuousOn d F := by
    refine ContinuousOn.union_of_isClosed ?_ (hP.continuousOn d) (hZp.inter hZm) hPc
    have hc : ContinuousOn (fun q => (Gp q - Gm q) / 2) (u '' Kp ∩ u '' Km) :=
      ((hGpc.mono inter_subset_left).sub (hGmc.mono inter_subset_right)).div_const 2
    exact hc.congr hd1
  obtain ⟨dt, hdt⟩ := ContinuousMap.exists_restrict_eq hFc
    ⟨F.domRestrict d, continuousOn_iff_continuous_domRestrict.1 hdc⟩
  have hdt' : ∀ q ∈ F, dt q = d q := fun q hq => DFunLike.congr_fun hdt ⟨q, hq⟩
  let ε : X → ℝ := fun q => |dt q| + infDist q F
  have hεc : Continuous ε := (continuous_abs.comp dt.continuous).add (continuous_infDist_pt F)
  have hε0 : ∀ q, 0 ≤ ε q := fun q => add_nonneg (abs_nonneg _) infDist_nonneg
  have hεF : ∀ q ∈ F, ε q = |d q| := by
    intro q hq
    show |dt q| + infDist q F = |d q|
    rw [hdt' q hq, infDist_zero_of_mem hq, add_zero]
  have hεP : ∀ q, ε q = 0 ↔ q ∈ P := by
    intro q
    constructor
    · intro h
      have h1' : |dt q| = 0 := by
        have := abs_nonneg (dt q)
        have := infDist_nonneg (x := q) (s := F)
        have h' : |dt q| + infDist q F = 0 := h
        linarith
      have h2' : infDist q F = 0 := by
        have h' : |dt q| + infDist q F = 0 := h
        linarith
      have hqF : q ∈ F := (hFc.mem_iff_infDist_zero hFne).2 h2'
      rw [hdt' q hqF, abs_eq_zero] at h1'
      rcases hqF with hq | hq
      · rw [hd1 q hq] at h1'
        exact (hd0 q hq).2.1 h1'
      · exact hq
    · intro hq
      rw [hεF q (Or.inr hq)]
      have : d q = 0 := if_pos hq
      rw [this, abs_zero]
  have hεZ : ∀ q ∈ u '' Kp ∩ u '' Km, ε q = (Gp q - Gm q) / 2 := by
    intro q hq
    rw [hεF q (Or.inl hq), hd1 q hq, abs_of_nonneg (hd0 q hq).1]
  -- the function `g`
  let g0 : X → ℝ := fun q => if q ∈ u '' Kp then Gp q - ε q else Gm q + ε q
  have hg0p : ∀ q ∈ u '' Kp, g0 q = Gp q - ε q := fun q hq => if_pos hq
  have hg0m : ∀ q ∈ u '' Km, g0 q = Gm q + ε q := by
    intro q hq
    by_cases hqp : q ∈ u '' Kp
    · rw [hg0p q hqp, hεZ q ⟨hqp, hq⟩]
      ring
    · exact if_neg hqp
  have hg0c : ContinuousOn g0 (u '' Kp ∪ u '' Km) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hZp hZm
    · exact (hGpc.sub hεc.continuousOn).congr hg0p
    · exact (hGmc.add hεc.continuousOn).congr hg0m
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hZp.union hZm)
    ⟨(u '' Kp ∪ u '' Km).domRestrict g0, continuousOn_iff_continuous_domRestrict.1 hg0c⟩
  have hg' : ∀ q ∈ u '' Kp ∪ u '' Km, g q = g0 q := fun q hq => DFunLike.congr_fun hg ⟨q, hq⟩
  refine ⟨ε, g, hεc, g.continuous, hε0, hεP, ?_, ?_⟩
  · intro t ht
    have hq : u t ∈ u '' Kp := mem_image_of_mem u ht
    rw [hg' _ (Or.inl hq), hg0p _ hq, hGp t ht]
    ring
  · intro t ht
    have hq : u t ∈ u '' Km := mem_image_of_mem u ht
    rw [hg' _ (Or.inr hq), hg0m _ hq, hGm t ht]
    ring

section Decomposition

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {N : ℕ} {θ : ℝ} {arc : Fin N → PlaneArc}
  {up : Fin N → Bool}

/-- The `k`-th cut parameter is at most the next one. -/
theorem cut_le (θ : ℝ) (k : Fin N) :
    θ + 2 * Real.pi * k / N ≤ θ + 2 * Real.pi * (k + 1) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 k.pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : 2 * Real.pi * k / N ≤ 2 * Real.pi * (k + 1) / N := by
    apply div_le_div_of_nonneg_right _ hN'.le
    nlinarith
  linarith

/-- The `k`-th plane arc of an arc decomposition is the projection of the `k`-th arc of the
curve. -/
theorem carrier_eq (h : IsArcDecomposition γ N θ arc up) (k : Fin N) :
    (arc k).carrier = (fun t => planePt (γ t)) ''
      Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) := by
  obtain ⟨ξ, hmono, hcont, hlo, hhi, hpt⟩ := h.param k
  have hab := cut_le θ k
  have hivt := intermediate_value_Icc hab hcont
  rw [hlo, hhi] at hivt
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨τ, hτ, rfl⟩ := hivt hx
    exact ⟨τ, hτ, hpt τ hτ⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨ξ τ, ⟨?_, ?_⟩, (hpt τ hτ).symm⟩
    · rw [← hlo]
      exact hmono.monotoneOn (left_mem_Icc.2 hab) hτ hτ.1
    · rw [← hhi]
      exact hmono.monotoneOn hτ (right_mem_Icc.2 hab) hτ.2

/-- A point of the `k`-th plane arc between its end points is the projection of a point of the
curve with parameter strictly between the cuts. -/
theorem exists_mem_Ioo (h : IsArcDecomposition γ N θ arc up) (k : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (arc k).lo (arc k).hi) :
    ∃ τ ∈ Ioo (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      planePt (γ τ) = (arc k).point x := by
  obtain ⟨ξ, hmono, hcont, hlo, hhi, hpt⟩ := h.param k
  have hab := cut_le θ k
  have hivt := intermediate_value_Icc hab hcont
  rw [hlo, hhi] at hivt
  obtain ⟨τ, hτ, rfl⟩ := hivt ⟨hx.1.le, hx.2.le⟩
  refine ⟨τ, ⟨lt_of_le_of_ne hτ.1 ?_, lt_of_le_of_ne hτ.2 ?_⟩, hpt τ hτ⟩
  · intro e
    rw [← e, hlo] at hx
    exact lt_irrefl _ hx.1
  · intro e
    rw [e, hhi] at hx
    exact lt_irrefl _ hx.2

/-- The left end point of the `k`-th plane arc is the projection of the `k`-th cut point. -/
theorem point_lo (h : IsArcDecomposition γ N θ arc up) (k : Fin N) :
    (arc k).point (arc k).lo = planePt (γ (θ + 2 * Real.pi * k / N)) := by
  obtain ⟨ξ, hmono, hcont, hlo, hhi, hpt⟩ := h.param k
  rw [hpt _ (left_mem_Icc.2 (cut_le θ k)), hlo]

/-- The right end point of the `k`-th plane arc is the projection of the next cut point. -/
theorem point_hi (h : IsArcDecomposition γ N θ arc up) (k : Fin N) :
    (arc k).point (arc k).hi = planePt (γ (θ + 2 * Real.pi * (k + 1) / N)) := by
  obtain ⟨ξ, hmono, hcont, hlo, hhi, hpt⟩ := h.param k
  rw [hpt _ (right_mem_Icc.2 (cut_le θ k)), hhi]

/-- The projections of the cut points of an arc decomposition are pairwise different. -/
theorem cut_injective (h : IsArcDecomposition γ N θ arc up) {k k' : Fin N}
    (hkk' : planePt (γ (θ + 2 * Real.pi * k / N)) = planePt (γ (θ + 2 * Real.pi * k' / N))) :
    k = k' := by
  have hN : 0 < N := k.pos
  obtain ⟨m, hm⟩ := h.simple k' _ hkk'
  rw [scaled_sub_scaled hN θ, scaled_cut hN, scaled_cut hN] at hm
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  have hk1' : ((k' : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k'.isLt
  have h0k : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have h0k' : (0 : ℝ) ≤ (k' : ℕ) := Nat.cast_nonneg _
  have hm1 : (m : ℝ) * N ≤ N := by rw [← hm]; linarith
  have hm2 : -(N : ℝ) ≤ (m : ℝ) * N := by rw [← hm]; linarith
  obtain ⟨hm2', hm1'⟩ := int_abs_le_one hN hm1 hm2
  interval_cases m
  · push_cast at hm
    linarith
  · push_cast at hm
    have : ((k : ℕ) : ℝ) = (k' : ℕ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · push_cast at hm
    linarith

/-- A point of the curve with parameter strictly between two cuts does not project to the
projection of a cut point. -/
theorem ne_cut_of_mem_Ioo (h : IsArcDecomposition γ N θ arc up) {k : Fin N} {t : ℝ}
    (ht : t ∈ Ioo (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) (j : Fin N) :
    planePt (γ t) ≠ planePt (γ (θ + 2 * Real.pi * j / N)) := by
  have hN : 0 < N := k.pos
  intro e
  obtain ⟨m, hm⟩ := h.simple j t e
  rw [scaled_sub_scaled hN θ, scaled_cut hN] at hm
  rw [mem_Ioo_iff_scaled hN] at ht
  have e1 : scaled N θ t = (((j : ℕ) + m * N : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [e1] at ht
  have h1 : ((k : ℕ) : ℤ) < (j : ℕ) + m * N := by exact_mod_cast ht.1
  have h2 : ((j : ℕ) : ℤ) + m * N < (k : ℕ) + 1 := by exact_mod_cast ht.2
  omega

/-- Two parameters in two different arcs of an arc decomposition that differ by a multiple of
the period are parameters of a cut point. -/
theorem exists_cut_of_sub_eq (hγ : Function.Periodic γ (2 * Real.pi)) {k k' : Fin N}
    (hkk' : k ≠ k') {t t' : ℝ}
    (ht : t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N))
    (ht' : t' ∈ Icc (θ + 2 * Real.pi * k' / N) (θ + 2 * Real.pi * (k' + 1) / N)) {m : ℤ}
    (hm : t - t' = m * (2 * Real.pi)) : ∃ j : Fin N, γ t = γ (θ + 2 * Real.pi * j / N) := by
  have hN : 0 < N := k.pos
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [mem_Icc_iff_scaled hN] at ht ht'
  rw [scaled_sub_scaled hN θ] at hm
  obtain ⟨n, hn, hx⟩ := exists_nat_of_scaled k.isLt k'.isLt (fun e => hkk' (Fin.ext e)) ht ht' hm
  have ht0 := eq_cut_of_scaled hN θ t n hx
  rcases hn.lt_or_eq with hlt | rfl
  · exact ⟨⟨n, hlt⟩, by rw [ht0]⟩
  · refine ⟨⟨0, hN⟩, ?_⟩
    have e1 : t = θ + 2 * Real.pi := by
      rw [ht0]
      field_simp
    have e2 : θ + 2 * Real.pi * ((⟨0, hN⟩ : Fin n) : ℕ) / n = θ := by
      simp
    rw [e1, e2]
    exact hγ θ

/-- The right end of every plane arc is the projection of the next cut point in the cyclic
order. -/
theorem point_hi_eq_cut (h : IsArcDecomposition γ N θ arc up)
    (hγ : Function.Periodic γ (2 * Real.pi)) (k : Fin N) :
    (arc k).point (arc k).hi = planePt (γ (θ + 2 * Real.pi * finRotate N k / N)) := by
  rw [point_hi h]
  obtain _ | n := N
  · exact k.elim0
  · rw [coe_finRotate]
    split_ifs with hk
    · have e : θ + 2 * Real.pi * ((k : ℕ) + 1) / (n + 1 : ℕ) = θ + 2 * Real.pi := by
        rw [hk, Fin.val_last]
        push_cast
        field_simp
      rw [e, hγ θ]
      simp
    · push_cast
      rfl

/-- Every point of a closed curve of period `2π` has a parameter in one of the `N` arcs. -/
theorem exists_mem_Icc (hγ : Function.Periodic γ (2 * Real.pi)) (hN : 0 < N) (θ t : ℝ) :
    ∃ (k : Fin N) (t' : ℝ),
      t' ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) ∧ γ t' = γ t := by
  obtain ⟨k, m, hk, h1, h2⟩ := exists_scaled_mem hN (scaled N θ t)
  refine ⟨⟨k, hk⟩, t + m * (2 * Real.pi), ?_, (hγ.int_mul m) t⟩
  rw [mem_Icc_iff_scaled hN]
  have e : scaled N θ (t + m * (2 * Real.pi)) - scaled N θ t = m * N :=
    (scaled_sub_scaled hN θ _ _ m).1 (by ring)
  have e' : scaled N θ (t + m * (2 * Real.pi)) = scaled N θ t + m * N := by linarith
  rw [e']
  exact ⟨h1, h2⟩


/-- Two points of arcs of the same kind with the same projection are the same point of the
curve. -/
theorem eq_of_up_eq (h : IsArcDecomposition γ N θ arc up)
    (hγ : Function.Periodic γ (2 * Real.pi)) {k k' : Fin N} (hup : up k = up k') {t t' : ℝ}
    (ht : t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N))
    (ht' : t' ∈ Icc (θ + 2 * Real.pi * k' / N) (θ + 2 * Real.pi * (k' + 1) / N))
    (e : planePt (γ t) = planePt (γ t')) : γ t = γ t' := by
  by_cases hm : ∃ m : ℤ, t - t' = m * (2 * Real.pi)
  · obtain ⟨m, hm⟩ := hm
    have e1 : t = t' + m * (2 * Real.pi) := by linarith
    rw [e1]
    exact (hγ.int_mul m) t'
  · exact absurd hup (h.crossing k k' t t' ht ht' e hm).1

/-- A point of an upper arc is at least as high as a point of a lower arc with the same
projection, and they have the same height exactly over the projection of a cut point. -/
theorem height_le (h : IsArcDecomposition γ N θ arc up)
    (hγ : Function.Periodic γ (2 * Real.pi)) {k k' : Fin N} (hk : up k = true)
    (hk' : up k' = false) {t t' : ℝ}
    (ht : t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N))
    (ht' : t' ∈ Icc (θ + 2 * Real.pi * k' / N) (θ + 2 * Real.pi * (k' + 1) / N))
    (e : planePt (γ t) = planePt (γ t')) :
    (γ t') 2 ≤ (γ t) 2 ∧ ((γ t') 2 = (γ t) 2 ↔
      planePt (γ t) ∈ range fun j : Fin N => planePt (γ (θ + 2 * Real.pi * j / N))) := by
  have hkk' : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    exact Bool.noConfusion hk'
  by_cases hm : ∃ m : ℤ, t - t' = m * (2 * Real.pi)
  · obtain ⟨m, hm⟩ := hm
    have e1 : γ t = γ t' := by
      have e2 : t = t' + m * (2 * Real.pi) := by linarith
      rw [e2]
      exact (hγ.int_mul m) t'
    obtain ⟨j, hj⟩ := exists_cut_of_sub_eq hγ hkk' ht ht' hm
    refine ⟨by rw [e1], iff_of_true (by rw [e1]) ⟨j, by rw [hj]⟩⟩
  · have hlt := (h.crossing k k' t t' ht ht' e hm).2 hk
    refine ⟨hlt.le, iff_of_false hlt.ne ?_⟩
    rintro ⟨j, hj⟩
    obtain ⟨m1, hm1⟩ := h.simple j t hj.symm
    obtain ⟨m2, hm2⟩ := h.simple j t' (e.symm.trans hj.symm)
    refine hm ⟨m1 - m2, ?_⟩
    push_cast
    linarith

/-- The heights of a curve with an arc decomposition can be made symmetric: there are continuous
functions `ε ≥ 0` on the plane, vanishing exactly at the projections of the cut points, and `g`
such that the height of a point of the curve, lowered by `g`, is `ε` on the upper arcs and `-ε`
on the lower arcs. -/
theorem exists_height_functions (h : IsArcDecomposition γ N θ arc up)
    (hγ : Function.Periodic γ (2 * Real.pi)) (hc : Continuous γ) (hN : 0 < N) :
    ∃ ε g : ℝ × ℝ → ℝ, Continuous ε ∧ Continuous g ∧ (∀ q, 0 ≤ ε q) ∧
      (∀ q, ε q = 0 ↔ q ∈ range fun j : Fin N => planePt (γ (θ + 2 * Real.pi * j / N))) ∧
      ∀ (k : Fin N), ∀ t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
        (γ t) 2 - g (planePt (γ t)) =
          if up k = true then ε (planePt (γ t)) else -ε (planePt (γ t)) := by
  have hu : Continuous fun t => planePt (γ t) := by
    unfold planePt
    fun_prop
  have hz : Continuous fun t => (γ t) 2 := by fun_prop
  have hcp : ∀ b : Bool, IsCompact (⋃ k : Fin N, ⋃ (_ : up k = b),
      Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) := fun b =>
    isCompact_iUnion fun k => isCompact_iUnion fun _ => isCompact_Icc
  have hmem : ∀ (b : Bool) (t : ℝ), (t ∈ ⋃ k : Fin N, ⋃ (_ : up k = b),
      Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ↔
      ∃ k : Fin N, up k = b ∧
        t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) := by
    intro b t
    simp only [mem_iUnion, exists_prop]
  have h1 : ∀ t ∈ ⋃ k : Fin N, ⋃ (_ : up k = true),
      Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      ∀ t' ∈ ⋃ k : Fin N, ⋃ (_ : up k = true),
        Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      planePt (γ t) = planePt (γ t') → (γ t) 2 = (γ t') 2 := by
    intro t ht t' ht' e
    obtain ⟨k, hk, ht⟩ := (hmem true t).1 ht
    obtain ⟨k', hk', ht'⟩ := (hmem true t').1 ht'
    rw [eq_of_up_eq h hγ (hk.trans hk'.symm) ht ht' e]
  have h2 : ∀ t ∈ ⋃ k : Fin N, ⋃ (_ : up k = false),
      Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      ∀ t' ∈ ⋃ k : Fin N, ⋃ (_ : up k = false),
        Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      planePt (γ t) = planePt (γ t') → (γ t) 2 = (γ t') 2 := by
    intro t ht t' ht' e
    obtain ⟨k, hk, ht⟩ := (hmem false t).1 ht
    obtain ⟨k', hk', ht'⟩ := (hmem false t').1 ht'
    rw [eq_of_up_eq h hγ (hk.trans hk'.symm) ht ht' e]
  have h3 : ∀ t ∈ ⋃ k : Fin N, ⋃ (_ : up k = true),
      Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      ∀ t' ∈ ⋃ k : Fin N, ⋃ (_ : up k = false),
        Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      planePt (γ t) = planePt (γ t') → (γ t') 2 ≤ (γ t) 2 ∧ ((γ t') 2 = (γ t) 2 ↔
        planePt (γ t) ∈ range fun j : Fin N => planePt (γ (θ + 2 * Real.pi * j / N))) := by
    intro t ht t' ht' e
    obtain ⟨k, hk, ht⟩ := (hmem true t).1 ht
    obtain ⟨k', hk', ht'⟩ := (hmem false t').1 ht'
    exact height_le h hγ hk hk' ht ht' e
  obtain ⟨ε, g, hεc, hgc, hε0, hεP, hp, hm⟩ := exists_heights (hcp true) (hcp false) hu hz
    (finite_range _) ⟨_, mem_range_self (⟨0, hN⟩ : Fin N)⟩ h1 h2 h3
  refine ⟨ε, g, hεc, hgc, hε0, hεP, fun k t ht => ?_⟩
  cases hk : up k
  · rw [if_neg (by simp)]
    exact hm t ((hmem false t).2 ⟨k, hk, ht⟩)
  · rw [if_pos rfl]
    exact hp t ((hmem true t).2 ⟨k, hk, ht⟩)

/-- The arcs of one kind of an arc decomposition form a family of arcs with end points in the
set of the projections of the cut points. -/
theorem isArcFamily_comp (h : IsArcDecomposition γ N θ arc up)
    (hγ : Function.Periodic γ (2 * Real.pi)) {ι : Type*} {f : ι → Fin N}
    (hf : Function.Injective f) (b : Bool) (hb : ∀ i, up (f i) = b) :
    IsArcFamily (range fun j : Fin N => planePt (γ (θ + 2 * Real.pi * j / N)))
      fun i => arc (f i) where
  lo_mem i := ⟨f i, (point_lo h (f i)).symm⟩
  hi_mem i := ⟨finRotate N (f i), (point_hi_eq_cut h hγ (f i)).symm⟩
  notMem i x hx := by
    obtain ⟨τ, hτ, hτx⟩ := exists_mem_Ioo h (f i) hx
    rintro ⟨j, hj⟩
    exact ne_cut_of_mem_Ioo h hτ j (hτx.trans hj.symm)
  inter_subset i j hij := by
    rintro q ⟨hq, hq'⟩
    rw [carrier_eq h] at hq hq'
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨t', ht', e⟩ := hq'
    by_cases hm : ∃ m : ℤ, t - t' = m * (2 * Real.pi)
    · obtain ⟨m, hm⟩ := hm
      obtain ⟨j', hj'⟩ := exists_cut_of_sub_eq hγ (fun e' => hij (hf e')) ht ht' hm
      exact ⟨j', congrArg planePt hj'.symm⟩
    · exact absurd ((hb i).trans (hb j).symm) (h.crossing _ _ t t' ht ht' e.symm hm).1

/-- The homeomorphism from `ℝ³` to `(ℝ × ℝ) × ℝ` that sends a point to its vertical projection
and its height, lowered by the value of `g` at the projection. -/
noncomputable def shear (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ where
  toFun v := (planePt v, v 2 - g (planePt v))
  invFun p := !₂[p.1.1, p.1.2, p.2 + g p.1]
  left_inv v := by
    ext i
    fin_cases i <;> simp [planePt]
  right_inv p := by simp [planePt]
  continuous_toFun := by
    unfold planePt
    fun_prop
  continuous_invFun := by fun_prop

/-- A continuous closed curve of period `2π` with an arc decomposition is carried onto the curve
of a bridge system by a homeomorphism of space. -/
theorem exists_bridgeSystem (h : IsArcDecomposition γ N θ arc up)
    (hγ : Function.Periodic γ (2 * Real.pi)) (hc : Continuous γ) (hN : 0 < N) :
    ∃ (S : BridgeSystem) (e : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ),
      e '' range γ = S.carrier := by
  classical
  obtain ⟨ε, g, hεc, hgc, hε0, hεP, hheight⟩ := exists_height_functions h hγ hc hN
  let eu := Fintype.equivFin {k : Fin N // up k = true}
  let el := Fintype.equivFin {k : Fin N // up k = false}
  -- the arc of either kind at a given number
  let f := Sum.elim (fun i => (eu.symm i).1) fun i => (el.symm i).1
  have hf : ∀ k, ∃! i, f i = k := fun k => by
    cases hk : up k
    · refine ⟨Sum.inr (el ⟨k, hk⟩), by simp [f], ?_⟩
      rintro (i | i) rfl
      · exact absurd ((eu.symm i).2.symm.trans hk) (by simp)
      · simp [f]
    · refine ⟨Sum.inl (eu ⟨k, hk⟩), by simp [f], ?_⟩
      rintro (i | i) rfl
      · simp [f]
      · exact absurd ((el.symm i).2.symm.trans hk) (by simp)
  have harc : ∀ i, Sum.elim (fun i => arc (eu.symm i).1) (fun i => arc (el.symm i).1) i =
      arc (f i) := by rintro (i | i) <;> rfl
  let S : BridgeSystem :=
    { P := Finset.univ.image fun j : Fin N => planePt (γ (θ + 2 * Real.pi * j / N))
      nu := Fintype.card {k : Fin N // up k = true}
      nl := Fintype.card {k : Fin N // up k = false}
      upper := fun i => arc (eu.symm i).1
      lower := fun i => arc (el.symm i).1
      ε := ε
      nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))⟩
      isArcFamily_upper := by
        rw [Finset.coe_image, Finset.coe_univ, image_univ]
        exact isArcFamily_comp h hγ (f := fun i => (eu.symm i).1)
          (Subtype.val_injective.comp eu.symm.injective) true fun i => (eu.symm i).2
      isArcFamily_lower := by
        rw [Finset.coe_image, Finset.coe_univ, image_univ]
        exact isArcFamily_comp h hγ (f := fun i => (el.symm i).1)
          (Subtype.val_injective.comp el.symm.injective) false fun i => (el.symm i).2
      existsUnique_lo := by
        intro q hq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        refine (existsUnique_congr fun i => ?_).1 (hf j)
        rw [harc, point_lo h]
        exact ⟨fun e => by rw [e], cut_injective h⟩
      existsUnique_hi := by
        intro q hq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        refine (existsUnique_congr fun i => ?_).1 (hf ((finRotate N).symm j))
        rw [harc, point_hi_eq_cut h hγ, Equiv.eq_symm_apply]
        exact ⟨fun e => by rw [e], cut_injective h⟩
      continuous_ε := hεc
      ε_nonneg := hε0
      ε_eq_zero_iff := by
        intro q
        rw [hεP q, ← Finset.mem_coe, Finset.coe_image, Finset.coe_univ, image_univ] }
  refine ⟨S, shear g hgc, ?_⟩
  ext p
  constructor
  · rintro ⟨v, ⟨t, rfl⟩, rfl⟩
    obtain ⟨k, t', ht', e⟩ := exists_mem_Icc hγ hN θ t
    rw [← e]
    have hq : planePt (γ t') ∈ (arc k).carrier := by
      rw [carrier_eq h]
      exact mem_image_of_mem _ ht'
    have hh := hheight k t' ht'
    cases hk : up k
    · right
      rw [hk, if_neg (by simp)] at hh
      refine ⟨mem_iUnion.2 ⟨el ⟨k, hk⟩, ?_⟩, hh⟩
      show planePt (γ t') ∈ (arc (el.symm (el ⟨k, hk⟩)).1).carrier
      rw [Equiv.symm_apply_apply]
      exact hq
    · left
      rw [hk, if_pos rfl] at hh
      refine ⟨mem_iUnion.2 ⟨eu ⟨k, hk⟩, ?_⟩, hh⟩
      show planePt (γ t') ∈ (arc (eu.symm (eu ⟨k, hk⟩)).1).carrier
      rw [Equiv.symm_apply_apply]
      exact hq
  · rintro (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp1
      have hi' : p.1 ∈ (arc (eu.symm i).1).carrier := hi
      rw [carrier_eq h] at hi'
      obtain ⟨t, ht, htp⟩ := hi'
      refine ⟨γ t, mem_range_self t, ?_⟩
      have hh := hheight _ t ht
      rw [if_pos (eu.symm i).2] at hh
      refine Prod.ext htp ?_
      show (γ t) 2 - g (planePt (γ t)) = p.2
      rw [hh, hp2]
      exact congrArg ε htp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp1
      have hi' : p.1 ∈ (arc (el.symm i).1).carrier := hi
      rw [carrier_eq h] at hi'
      obtain ⟨t, ht, htp⟩ := hi'
      refine ⟨γ t, mem_range_self t, ?_⟩
      have hh := hheight _ t ht
      rw [if_neg (by simp [(el.symm i).2])] at hh
      refine Prod.ext htp ?_
      show (γ t) 2 - g (planePt (γ t)) = p.2
      rw [hh, hp2]
      exact congrArg (fun q => -ε q) htp

end Decomposition

end BridgeFlatten

/-- A knot of `ℝ³` with an arc decomposition is carried onto the curve of a bridge system by a
homeomorphism of space. -/
theorem Link.exists_bridgeSystem_of_isArcDecomposition
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {N : ℕ} {θ : ℝ} {arc : Fin N → PlaneArc} {up : Fin N → Bool} (hN : 0 < N)
    (h : IsArcDecomposition (L 0) N θ arc up) :
    ∃ (S : BridgeSystem) (e : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ),
      e '' L.carrier = S.carrier := by
  have hcar : L.carrier = range (L 0) := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨t, by rw [Subsingleton.elim i 0]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [hcar]
  exact BridgeFlatten.exists_bridgeSystem h (L.periodic 0) (L.contMDiff 0).continuous hN

end Knot
