/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.InteriorPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth paths of a planar surface

Every path of a planar surface is homotopic, with fixed ends, to a smooth path that runs in the
interior except at its ends, and is straight near them, in given directions into the surface.

## Main result

* `GoldmanTuraev.PlanarSurface.exists_smooth_path`
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace GoldmanTuraev.PlanarSurface

variable {n : ℕ} {P : PlanarSurface n}

theorem mem_carrier_of_mem_openPart {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P.openPart) :
    x ∈ P.carrier :=
  (P.inclusion ⟨x, hx⟩).2

/-- The straight path into the interior. -/
private def straight (p : P.carrier) (v : EuclideanSpace ℝ (Fin 2)) (h : ℝ)
    (hv : ∀ s ∈ Ioc 0 h, (p : EuclideanSpace ℝ (Fin 2)) + s • v ∈ P.openPart) (h0 : 0 < h) :
    Path p (P.inclusion ⟨_, hv h (right_mem_Ioc.2 h0)⟩) where
  toFun t := ⟨p + (t * h) • v, by
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · rw [← ht, zero_mul, zero_smul, add_zero]
      exact p.2
    · exact mem_carrier_of_mem_openPart
        (hv _ ⟨mul_pos ht h0, mul_le_of_le_one_left h0.le t.2.2⟩)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [inclusion])

/-- Two paths with the same ends that are joined by segments in the surface are homotopic. -/
theorem homotopic_of_segment {p q : P.carrier} (c d : Path p q)
    (h : ∀ (t : I) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      (c t : EuclideanSpace ℝ (Fin 2)) + u • ((d t : EuclideanSpace ℝ (Fin 2)) - c t) ∈ P.carrier) :
    c.Homotopic d :=
  ⟨{
    toFun := fun x => ⟨_, h x.2 x.1 x.1.2⟩
    continuous_toFun := by
      have h1 : Continuous fun x : I × I => (c x.2 : EuclideanSpace ℝ (Fin 2)) :=
        continuous_subtype_val.comp (c.continuous.comp continuous_snd)
      have h2 : Continuous fun x : I × I => (d x.2 : EuclideanSpace ℝ (Fin 2)) :=
        continuous_subtype_val.comp (d.continuous.comp continuous_snd)
      exact (h1.add ((continuous_subtype_val.comp continuous_fst).smul (h2.sub h1))).subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun u t ht => Subtype.ext (by rcases ht with rfl | rfl <;> simp) }⟩

/-- A plane curve with the ends of a path, joined to it by segments in the interior between them, is
a homotopic path. -/
theorem exists_path_of_segment {p q : P.carrier} (d : Path p q)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : Continuous c) (h0 : c 0 = p) (h1 : c 1 = q)
    (h : ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ u ∈ Icc (0 : ℝ) 1,
      (d t : EuclideanSpace ℝ (Fin 2)) + u • (c t - d t) ∈ P.openPart) :
    ∃ γ : Path p q, (∀ t : I, (γ t : EuclideanSpace ℝ (Fin 2)) = c t) ∧ γ.Homotopic d := by
  have hC : ∀ t : I, ∀ u ∈ Icc (0 : ℝ) 1,
      (d t : EuclideanSpace ℝ (Fin 2)) + u • (c t - d t) ∈ P.carrier := fun t u hu => by
    by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
    · exact mem_carrier_of_mem_openPart (h t ht u hu)
    · have hcd : c t = d t := by
        rcases eq_or_lt_of_le t.2.1 with h' | h'
        · rw [← h', h0, show t = 0 from Subtype.ext h'.symm, d.source]
        · have h1' : (t : ℝ) = 1 := t.2.2.antisymm (not_lt.1 fun h'' => ht ⟨h', h''⟩)
          rw [h1', h1, show t = 1 from Subtype.ext h1', d.target]
      rw [hcd, sub_self, smul_zero, add_zero]
      exact (d t).2
  have hcC : ∀ t : I, c t ∈ P.carrier := fun t => by
    simpa using hC t 1 (right_mem_Icc.2 zero_le_one)
  let γ : Path p q :=
    { toFun := fun t => ⟨c t, hcC t⟩
      continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext h0
      target' := Subtype.ext h1 }
  exact ⟨γ, fun t => rfl, Path.Homotopic.symm (homotopic_of_segment d γ hC)⟩

variable {p q : P.carrier} {v w : EuclideanSpace ℝ (Fin 2)}

/-- **A smooth path in the class of a given path.**  It runs in the interior except at its ends,
and near them it is straight, with velocities that are positive multiples of `v` and of `-w`. -/
theorem exists_smooth_path
    (hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), (p : EuclideanSpace ℝ (Fin 2)) + s • v ∈ P.openPart)
    (hq : ∀ᶠ s in 𝓝[>] (0 : ℝ), (q : EuclideanSpace ℝ (Fin 2)) + s • w ∈ P.openPart)
    (X : Path p q) :
    ∃ (c : ℝ → EuclideanSpace ℝ (Fin 2)) (r s : ℝ) (γ : Path p q), ContDiff ℝ ∞ c ∧
      0 < r ∧ 0 < s ∧ (∀ t ≤ 1 / 8, c t = p + t • r • v) ∧
      (∀ t, 7 / 8 ≤ t → c t = q + (1 - t) • s • w) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ P.openPart) ∧
      (∀ t : I, (γ t : EuclideanSpace ℝ (Fin 2)) = c t) ∧ γ.Homotopic X := by
  obtain ⟨h₁, h₁0, hv₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hp
  obtain ⟨h₂, h₂0, hw₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hq
  rw [mem_Ioi] at h₁0 h₂0
  set h := min h₁ h₂
  have h0 : 0 < h := lt_min h₁0 h₂0
  have hv : ∀ s ∈ Ioc 0 h, (p : EuclideanSpace ℝ (Fin 2)) + s • v ∈ P.openPart := fun s hs =>
    hv₁ ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hw : ∀ s ∈ Ioc 0 h, (q : EuclideanSpace ℝ (Fin 2)) + s • w ∈ P.openPart := fun s hs =>
    hw₂ ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  -- the given path, with straight ends and in the interior between them
  set A := straight p v h hv h0
  set B := straight q w h hw h0
  obtain ⟨e, he⟩ := P.exists_interior_path ((A.symm.trans X).trans B)
  set Q : Path p q := (A.trans (e.map P.inclusion.continuous)).trans B.symm
  have hQX : Q.Homotopic X := by
    refine Path.Homotopic.Quotient.exact ?_
    simp only [Q, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.eq.2 he]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hQ0 : ∀ t : I, (t : ℝ) ≤ 1 / 4 →
      (Q t : EuclideanSpace ℝ (Fin 2)) = p + (t : ℝ) • (4 * h) • v := fun t ht => by
    simp only [Q]
    rw [Path.trans_apply, dif_pos (by linarith), Path.trans_apply, dif_pos (by simp; linarith)]
    show (p : EuclideanSpace ℝ (Fin 2)) + (2 * (2 * (t : ℝ)) * h) • v = _
    rw [smul_smul]
    ring_nf
  have hQ1 : ∀ t : I, 1 / 2 ≤ (t : ℝ) →
      (Q t : EuclideanSpace ℝ (Fin 2)) = q + (1 - (t : ℝ)) • (2 * h) • w := fun t ht => by
    rcases eq_or_lt_of_le ht with h' | h'
    · have e1 : Q t = (A.trans (e.map P.inclusion.continuous)) 1 := by
        simp only [Q]
        rw [Path.trans_apply, dif_pos (by linarith)]
        congr 1
        exact Subtype.ext (by simp [← h'])
      rw [e1, Path.target, ← h']
      show (q : EuclideanSpace ℝ (Fin 2)) + h • w = _
      rw [smul_smul]
      ring_nf
    · simp only [Q]
      rw [Path.trans_apply, dif_neg (by linarith)]
      show (q : EuclideanSpace ℝ (Fin 2)) + ((1 - (2 * (t : ℝ) - 1)) * h) • w = _
      rw [smul_smul]
      ring_nf
  have hQin : ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (Q t : EuclideanSpace ℝ (Fin 2)) ∈ P.openPart := by
    intro t ht
    rcases le_or_gt (t : ℝ) (1 / 4) with h1 | h1
    · rw [hQ0 t h1, smul_smul]
      exact hv _ ⟨by nlinarith [ht.1], by nlinarith⟩
    rcases le_or_gt (1 / 2) (t : ℝ) with h2 | h2
    · rw [hQ1 t h2, smul_smul]
      exact hw _ ⟨by nlinarith [ht.2], by nlinarith⟩
    simp only [Q]
    rw [Path.trans_apply, dif_pos h2.le, Path.trans_apply, dif_neg (by simp; linarith)]
    exact (e _).2
  -- continued straight beyond its ends, it is a continuous curve on the line
  set c₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    (Q.extend t : EuclideanSpace ℝ (Fin 2)) + (min t 0 • (4 * h) • v + min (1 - t) 0 • (2 * h) • w)
  have hc₀ : Continuous c₀ := by
    refine (continuous_subtype_val.comp Q.continuous_extend).add (Continuous.add ?_ ?_) <;> fun_prop
  have hc₀I : ∀ t : I, c₀ t = Q t := fun t => by
    simp only [c₀]
    rw [min_eq_right t.2.1, min_eq_right (sub_nonneg.2 t.2.2), zero_smul, zero_smul, add_zero,
      add_zero, Path.extend_apply _ t.2]
  have hc₀0 : ∀ t ≤ 1 / 4, c₀ t = p + t • (4 * h) • v := fun t ht => by
    rcases le_or_gt 0 t with h1 | h1
    · exact (hc₀I ⟨t, h1, by linarith⟩).trans (hQ0 _ ht)
    · simp only [c₀]
      rw [Q.extend_of_le_zero h1.le, min_eq_left h1.le, min_eq_right (by linarith), zero_smul,
        add_zero]
  have hc₀1 : ∀ t, 1 / 2 ≤ t → c₀ t = q + (1 - t) • (2 * h) • w := fun t ht => by
    rcases le_or_gt t 1 with h1 | h1
    · exact (hc₀I ⟨t, by linarith, h1⟩).trans (hQ1 _ ht)
    · simp only [c₀]
      rw [Q.extend_of_one_le h1.le, min_eq_right (by linarith), min_eq_left (by linarith),
        zero_smul, zero_add]
  -- room around the middle part
  obtain ⟨δ, hδ, hδP⟩ := ((isCompact_Icc (a := (1 / 8 : ℝ)) (b := 7 / 8)).image hc₀
    ).exists_thickening_subset_open P.openPart.2 (image_subset_iff.2 fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      show c₀ t ∈ P.openPart
      rw [hc₀I ⟨t, ht'⟩]
      exact hQin _ ⟨by show 0 < t; linarith [ht.1], by show t < 1; linarith [ht.2]⟩)
  obtain ⟨f, hf, hfd, hfS, -⟩ := hc₀.exists_contDiff_approx_and_eqOn (ε := fun _ => δ) ⊤
    continuous_const (fun _ => hδ) (isClosed_Iic.union isClosed_Ici)
    (S := Iic (1 / 8 : ℝ) ∪ Ici (7 / 8)) (U := Iio (1 / 4) ∪ Ioi (1 / 2))
    ((isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.2 (union_subset_union
      (fun x (hx : x ≤ 1 / 8) => show x < 1 / 4 by linarith)
      fun x (hx : 7 / 8 ≤ x) => show 1 / 2 < x by linarith)) (by
    refine ContDiffOn.union_of_isOpen ?_ ?_ isOpen_Iio isOpen_Ioi
    · refine ContDiffOn.congr (f := fun t : ℝ => (p : EuclideanSpace ℝ (Fin 2)) + t • (4 * h) • v)
        ?_ fun t ht => hc₀0 t (le_of_lt ht)
      fun_prop
    · refine ContDiffOn.congr
        (f := fun t : ℝ => (q : EuclideanSpace ℝ (Fin 2)) + (1 - t) • (2 * h) • w)
        ?_ fun t ht => hc₀1 t (le_of_lt ht)
      fun_prop)
  have hf0 : ∀ t ≤ 1 / 8, f t = p + t • (4 * h) • v := fun t ht =>
    (hfS (.inl ht)).trans (hc₀0 t (by linarith))
  have hf1 : ∀ t, 7 / 8 ≤ t → f t = q + (1 - t) • (2 * h) • w := fun t ht =>
    (hfS (.inr ht)).trans (hc₀1 t (by linarith))
  -- the segments between the two curves
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, c₀ t + u • (f t - c₀ t) ∈ P.openPart := by
    intro t ht u hu
    by_cases hS : t ∈ Iic (1 / 8 : ℝ) ∪ Ici (7 / 8)
    · rw [hfS hS, sub_self, smul_zero, add_zero, hc₀I ⟨t, ht.1.le, ht.2.le⟩]
      exact hQin _ ht
    · have ht' : t ∈ Icc (1 / 8 : ℝ) (7 / 8) :=
        ⟨le_of_not_ge fun h => hS (.inl h), le_of_not_ge fun h => hS (.inr h)⟩
      refine hδP (mem_thickening_iff.2 ⟨c₀ t, mem_image_of_mem _ ht', ?_⟩)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (dist_eq_norm (f t) _ ▸ hfd t)
  have hfin : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ P.openPart := fun t ht => by
    simpa using hseg t ht 1 (right_mem_Icc.2 zero_le_one)
  have hfc : ∀ t : I, f t ∈ P.carrier := fun t => by
    rcases eq_or_lt_of_le t.2.1 with h0' | h0'
    · rw [← h0', hf0 0 (by norm_num), zero_smul, add_zero]
      exact p.2
    rcases eq_or_lt_of_le t.2.2 with h1' | h1'
    · rw [h1', hf1 1 (by norm_num), sub_self, zero_smul, add_zero]
      exact q.2
    exact mem_carrier_of_mem_openPart (hfin t ⟨h0', h1'⟩)
  let γ : Path p q :=
    { toFun := fun t => ⟨f t, hfc t⟩
      continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hf0 0 (by norm_num))
      target' := Subtype.ext (by simpa using hf1 1 (by norm_num)) }
  refine ⟨f, 4 * h, 2 * h, γ, hf, by positivity, by positivity, hf0, hf1, hfin, fun t => rfl,
    Path.Homotopic.trans (Path.Homotopic.symm ?_) hQX⟩
  refine homotopic_of_segment Q γ fun t u hu => ?_
  show (Q t : EuclideanSpace ℝ (Fin 2)) + u • (f t - Q t) ∈ P.carrier
  rcases eq_or_lt_of_le t.2.1 with h0' | h0'
  · have e0 : f t = Q t := by rw [hQ0 t (by linarith), hf0 t (by linarith)]
    rw [e0, sub_self, smul_zero, add_zero]
    exact (Q t).2
  rcases eq_or_lt_of_le t.2.2 with h1' | h1'
  · have e0 : f t = Q t := by rw [hQ1 t (by linarith), hf1 t (by linarith)]
    rw [e0, sub_self, smul_zero, add_zero]
    exact (Q t).2
  rw [← hc₀I]
  exact mem_carrier_of_mem_openPart (hseg t ⟨h0', h1'⟩ u hu)

end GoldmanTuraev.PlanarSurface

end
