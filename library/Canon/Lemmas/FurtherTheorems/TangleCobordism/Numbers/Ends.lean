/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Box
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.ExteriorEuler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A closed tangle near the end points of the tangle

Near its end points a tangle that is closed by its exterior runs along its prolonged arcs.

## Main definitions

* `FurtherTheorems.TangleCobordism.endMap T₀`: these parts of the arcs, at all times from `0` to `1`.

## Main results

* `FurtherTheorems.TangleCobordism.exists_eq_arc_endPar`: the exterior meets the closed box in the end
  points.
* `FurtherTheorems.TangleCobordism.exists_isClosed_exterior`: the rest of the exterior keeps away from
  these parts.
-/

open Set Topology
open scoped unitInterval

namespace FurtherTheorems.TangleCobordism

open TangleB (openBox)

variable {k l : ℕ} {T₀ : TangleB k l}

/-- The parameter of the point of an arc at the distance `d` from its start or its end, outside the
box for positive `d`. -/
def endPar (b : Fin 2) (d : ℝ) : ℝ := if b = 0 then -d else 1 + d

theorem eq_of_endPar_eq {b b' : Fin 2} {d d' : ℝ} (hd : -(1 / 2) < d) (hd' : -(1 / 2) < d')
    (h : endPar b d = endPar b' d') : b = b' ∧ d = d' := by
  fin_cases b <;> fin_cases b' <;> simp [endPar] at h ⊢ <;> linarith

theorem exists_arc_endPar_eq (h₀ : HasRays T₀) (i : Fin k) (b : Fin 2) :
    ∃ t ∈ ({0, 1} : Set ℝ), endPar b 0 = t ∧
      ∀ d ≥ 0, T₀.arc i (endPar b d) = rayPoint (T₀.arc i t) d := by
  fin_cases b
  · exact ⟨0, by simp, by simp [endPar], fun d hd => by simpa [endPar] using h₀.start i d hd⟩
  · exact ⟨1, by simp, by simp [endPar], fun d hd => by simpa [endPar] using h₀.stop i d hd⟩

/-- Near the ends of an arc the exterior is a half-line. -/
theorem outerSpace_arc_endPar (h₀ : HasRays T₀) (i : Fin k) (b : Fin 2) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) 1) :
    outerSpace T₀.height (T₀.arc i (endPar b (4 - d))) = T₀.arc i (endPar b d) := by
  obtain ⟨t, ht, -, h⟩ := exists_arc_endPar_eq h₀ i b
  rw [h d hd.1, h _ (by linarith [hd.2]), outerSpace_rayPoint T₀.height_pos (height_of_mem T₀ i ht)
    (by linarith [hd.2]), sub_sub_cancel]

theorem arc_endPar_mem_exterior (h₀ : HasRays T₀) (i : Fin k) (b : Fin 2) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) 1) : T₀.arc i (endPar b d) ∈ exterior T₀ := by
  obtain ⟨t, ht, -, h⟩ := exists_arc_endPar_eq h₀ i b
  exact Or.inl ⟨i, t, ht, d, hd, h d hd.1⟩

/-- Outside its ends an arc leaves the box. -/
theorem arc_endPar_notMem (h₀ : HasRays T₀) (i : Fin k) (b : Fin 2) {d : ℝ} (hd : 0 < d) :
    T₀.arc i (endPar b d) ∉ closure (openBox T₀.width T₀.height) := by
  obtain ⟨t, ht, -, h⟩ := exists_arc_endPar_eq h₀ i b
  intro hb
  have h1 := ((mem_closure_openBox T₀.width_pos T₀.height_pos).1 hb).2.2
  rw [h d hd.le] at h1
  rcases rayPoint_height T₀.height_pos (height_of_mem T₀ i ht) d with h2 | h2 <;> rw [h2] at h1 <;>
    linarith [h1.1, h1.2]

/-- The exterior meets the closed box in the end points. -/
theorem exists_eq_arc_endPar (h₀ : HasRays T₀) {p : ℝ × ℝ × ℝ} (hp : p ∈ exterior T₀)
    (hb : p ∈ closure (openBox T₀.width T₀.height)) : ∃ i b, T₀.arc i (endPar b 0) = p := by
  obtain ⟨⟨hx, -⟩, -, h1, h2⟩ := (mem_closure_openBox T₀.width_pos T₀.height_pos).1 hb
  have hray : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∀ d ≥ 0, p = rayPoint (T₀.arc i t) d → d = 0 := by
    rintro i t ht d hd rfl
    rcases rayPoint_height T₀.height_pos (height_of_mem T₀ i ht) d with h | h <;>
      rw [h] at h1 h2 <;> linarith
  rcases hp with ⟨i, t, ht, d, hd, e⟩ | ⟨x, u, hu, e⟩
  · obtain rfl := hray i t ht d hd.1 e
    have hb : ∃ b : Fin 2, endPar b 0 = t := by
      rcases ht with rfl | rfl
      exacts [⟨0, by simp [endPar]⟩, ⟨1, by simp [endPar]⟩]
    obtain ⟨b, rfl⟩ := hb
    refine ⟨i, b, e.symm ▸ ?_⟩
    simp [rayPoint]
  · exfalso
    by_cases h3 : (∃ j, x = Sum.inr j) ∨ 0 < u
    · have h4 := boxPiece_inr_notMem (T := T₀) h₀ x hu h3
      rw [boxPiece_inr, ← e] at h4
      rcases h4 hx with h4 | h4 <;> linarith
    · obtain ⟨h4, h5⟩ := not_or.1 h3
      obtain rfl : u = 0 := le_antisymm (not_lt.1 h5) hu.1
      rcases x with i | j
      · exact one_ne_zero (hray i 1 (by simp) 1 zero_le_one
          (e.trans (outerSpace_arc_backPar_zero h₀ i)))
      · exact h4 ⟨j, rfl⟩

/-- The points of the prolonged arcs near their ends, at all times from `0` to `1`. -/
noncomputable def endMap (T₀ : TangleB k l) (p : (Fin k × (Fin 2 × I)) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  (T₀.arc p.1.1 (endPar p.1.2.1 p.2), p.1.2.2)

theorem continuous_endMap (T₀ : TangleB k l) : Continuous (endMap T₀) := by
  refine Continuous.prodMk ?_ (by fun_prop)
  have h1 : ∀ b, Continuous (endPar b) := fun b => by
    fin_cases b
    · exact (continuous_neg : Continuous fun d : ℝ => -d).congr fun d => by simp [endPar]
    · exact (continuous_const.add continuous_id : Continuous fun d : ℝ => 1 + d).congr fun d => by
        simp [endPar]
  have h2 : Continuous fun q : Fin k × (Fin 2 × ℝ) => T₀.arc q.1 (endPar q.2.1 q.2.2) :=
    continuous_prod_of_discrete_left.2 fun i => (T₀.arc_contDiff i).continuous.comp
      (continuous_prod_of_discrete_left.2 h1)
  exact h2.comp (by fun_prop : Continuous fun p : (Fin k × (Fin 2 × I)) × ℝ =>
    (p.1.1, (p.1.2.1, p.2)))

theorem continuous_arc_endPar (T₀ : TangleB k l) (i : Fin k) (b : Fin 2) :
    Continuous fun d => T₀.arc i (endPar b d) :=
  (continuous_endMap T₀).fst.comp (by fun_prop : Continuous fun d : ℝ => ((i, (b, (0 : I))), d))

theorem eq_of_endMap_eq (h₀ : HasRays T₀) {p p' : (Fin k × (Fin 2 × I)) × ℝ}
    (hp : -(1 / 2) < p.2) (hp' : -(1 / 2) < p'.2) (h : endMap T₀ p = endMap T₀ p') : p = p' := by
  obtain ⟨⟨i, b, u⟩, d⟩ := p
  obtain ⟨⟨i', b', u'⟩, d'⟩ := p'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : u = u' := Subtype.ext h2
  obtain ⟨rfl, h3⟩ := h₀.arc_injective h1
  obtain ⟨rfl, rfl⟩ := eq_of_endPar_eq hp hp' h3
  rfl

/-- Away from its ends the exterior keeps away from the ends of the tangle. -/
theorem exists_isClosed_exterior (h₀ : HasRays T₀) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ M : Set ((ℝ × ℝ × ℝ) × ℝ), IsClosed M ∧
      exterior T₀ ×ˢ Icc 0 1 ⊆ endMap T₀ '' (univ ×ˢ Ico 0 δ) ∪ M ∧
      ∀ p, p.2 ∈ Ioo (-δ) δ → endMap T₀ p ∉ M := by
  have hsub : (⋃ i, T₀.arc i '' Icc (-4 + δ) (5 - δ)) ∪ ⋃ j, range (T₀.circle j) ⊆
      (⋃ i, T₀.arc i '' Icc (-4) 5) ∪ ⋃ j, range (T₀.circle j) :=
    union_subset_union_left _ (iUnion_mono fun i => image_mono (Icc_subset_Icc
      (by linarith [hδ.1]) (by linarith [hδ.1])))
  have hcirc : ∀ j, IsCompact (range (T₀.circle j)) := fun j =>
    (T₀.circle_periodic j).image_Icc one_pos 0 ▸
      isCompact_Icc.image (T₀.circle_contDiff j).continuous
  refine ⟨(outerSpace T₀.height ''
    ((⋃ i, T₀.arc i '' Icc (-4 + δ) (5 - δ)) ∪ ⋃ j, range (T₀.circle j))) ×ˢ Icc 0 1,
    (((isCompact_iUnion fun i => isCompact_Icc.image (T₀.arc_contDiff i).continuous).union
      (isCompact_iUnion hcirc)).image (contDiff_outerSpace _).continuous |>.prod
        isCompact_Icc).isClosed, ?_, ?_⟩
  · rintro ⟨p, u⟩ ⟨hp, hu⟩
    rw [exterior_eq h₀] at hp
    obtain ⟨q, hq | hq, rfl⟩ := hp
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq
      rcases lt_or_ge s (-4 + δ) with h1 | h1
      · refine Or.inl ⟨((i, 0, ⟨u, hu⟩), 4 + s), ⟨trivial, by linarith [hs.1], by linarith⟩, ?_⟩
        have h2 := outerSpace_arc_endPar h₀ i 0 (d := 4 + s)
          ⟨by linarith [hs.1], by linarith [hδ.2]⟩
        rw [show endPar 0 (4 - (4 + s)) = s by simp [endPar]] at h2
        exact Prod.ext h2.symm rfl
      rcases lt_or_ge (5 - δ) s with h2 | h2
      · refine Or.inl ⟨((i, 1, ⟨u, hu⟩), 5 - s), ⟨trivial, by linarith [hs.2], by linarith⟩, ?_⟩
        have h3 := outerSpace_arc_endPar h₀ i 1 (d := 5 - s)
          ⟨by linarith [hs.2], by linarith [hδ.2]⟩
        rw [show endPar 1 (4 - (5 - s)) = s by simp [endPar]; ring] at h3
        exact Prod.ext h3.symm rfl
      · exact Or.inr ⟨⟨_, Or.inl (mem_iUnion.2 ⟨i, s, ⟨h1, h2⟩, rfl⟩), rfl⟩, hu⟩
    · exact Or.inr ⟨⟨_, Or.inr hq, rfl⟩, hu⟩
  · rintro ⟨⟨i, b, u⟩, d⟩ hd ⟨hM, -⟩
    change T₀.arc i (endPar b d) ∈ _ at hM
    rcases lt_or_ge d 0 with h1 | h1
    · have h2 : T₀.arc i (endPar b d) ∈ exterior T₀ := by
        rw [exterior_eq h₀]
        exact image_mono hsub hM
      have h3 : endPar b d ∈ Ioo (0 : ℝ) 1 := by
        fin_cases b <;> simp [endPar] <;> constructor <;> linarith [hd.1, hδ.2]
      obtain ⟨i', b', h4⟩ := exists_eq_arc_endPar h₀ h2 (subset_closure (T₀.arc_mem_openBox i _ h3))
      exact h1.ne (eq_of_endPar_eq (by norm_num) (by linarith [hd.1, hδ.2])
        (h₀.arc_injective h4).2).2.symm
    · obtain ⟨q, hq, h2⟩ := hM
      have h3 : endPar b (4 - d) ∈ Icc (-4 : ℝ) 5 := by
        fin_cases b <;> simp [endPar] <;> constructor <;> linarith [hd.2, hδ.2]
      rw [← outerSpace_arc_endPar h₀ i b ⟨h1, by linarith [hd.2, hδ.2]⟩] at h2
      rcases hq with hq | hq
      · obtain ⟨i', s, hs, rfl⟩ := mem_iUnion.1 hq
        have h4 := (h₀.arc_injective (eq_of_outerSpace_eq T₀.height_pos
          (h₀.arc_mem_outerStrip i' ⟨by linarith [hs.1, hδ.1], by linarith [hs.2, hδ.1]⟩)
          (h₀.arc_mem_outerStrip i h3) h2)).2
        rw [h4] at hs
        fin_cases b <;> simp [endPar] at hs <;> linarith [hs.1, hs.2, hd.2]
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
        exact h₀.arc_ne_circle _ _ _ _ (eq_of_outerSpace_eq T₀.height_pos
          (circle_mem_outerStrip T₀ j t) (h₀.arc_mem_outerStrip i h3) h2).symm

/-- An increasing bijection of the line onto a bounded interval. -/
noncomputable def shrink (δ s : ℝ) : ℝ := δ * (2 / Real.pi * Real.arctan s)

theorem strictMono_shrink {δ : ℝ} (hδ : 0 < δ) : StrictMono (shrink δ) := fun s t h => by
  have hpi := Real.pi_pos
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.arctan_strictMono h)
    (by positivity)) hδ

theorem shrink_zero (δ : ℝ) : shrink δ 0 = 0 := by simp [shrink]

theorem isEmbedding_shrink {δ : ℝ} (hδ : 0 < δ) :
    IsEmbedding (shrink δ) ∧ range (shrink δ) = Ioo (-δ) δ := by
  have hpi := Real.pi_pos
  have hr : range (shrink δ) = Ioo (-δ) δ := by
    ext d
    constructor
    · rintro ⟨s, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan s
      have h2 := Real.arctan_lt_pi_div_two s
      have h3 : shrink δ s = δ * (Real.arctan s / (Real.pi / 2)) := by
        rw [shrink]
        field_simp
      rw [h3]
      have h4 : -1 < Real.arctan s / (Real.pi / 2) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have h5 : Real.arctan s / (Real.pi / 2) < 1 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨Real.tan (Real.pi / 2 * (d / δ)), ?_⟩
      have h3 : -1 < d / δ := by rw [lt_div_iff₀ hδ]; linarith
      have h4 : d / δ < 1 := by rw [div_lt_iff₀ hδ]; linarith
      rw [shrink, Real.arctan_tan (by nlinarith) (by nlinarith)]
      field_simp
  exact ⟨(strictMono_shrink hδ).isEmbedding_of_ordConnected (hr ▸ ordConnected_Ioo), hr⟩

end FurtherTheorems.TangleCobordism
