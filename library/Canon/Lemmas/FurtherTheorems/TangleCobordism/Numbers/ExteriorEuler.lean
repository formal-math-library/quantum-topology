/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Carrier
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# The Euler characteristic of the exterior

The part of a closed tangle outside the box consists of an arc for every arc and of a circle for
every circle of the tangle.

## Main results

* `FurtherTheorems.TangleCobordism.exterior_eq`
* `FurtherTheorems.TangleCobordism.eulerCharacteristic_exterior`
-/

open Set Topology AlgebraicTopology
open scoped unitInterval

namespace FurtherTheorems.TangleCobordism

variable {k l : ℕ} {T₀ : TangleB k l}

/-- The arcs of the mirror image are run through once. -/
theorem exists_backPar_eq {s : ℝ} (hs : s ∈ Ioc (-3 : ℝ) 4) :
    ∃ u ∈ Ico (0 : ℝ) 1, backPar u = s := by
  have h0 : backPar 0 = 4 := by rw [backPar_of_le (by norm_num)]; norm_num
  have h1 : backPar 1 = -3 := by rw [backPar_of_ge (by norm_num)]; norm_num
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' zero_le_one
    contDiff_backPar.continuous.continuousOn
    (show s ∈ Icc (backPar 1) (backPar 0) from h0 ▸ h1 ▸ Ioc_subset_Icc_self hs)
  refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
  rintro rfl
  exact absurd hs.1 (h1 ▸ lt_irrefl _)

/-- The exterior of a tangle is the mirror image of the tangle, with its half-lines up to the
distance `4` from the box. -/
theorem exterior_eq (h₀ : HasRays T₀) : exterior T₀ = outerSpace T₀.height ''
    ((⋃ i, T₀.arc i '' Icc (-4) 5) ∪ ⋃ j, range (T₀.circle j)) := by
  apply subset_antisymm
  · rintro _ (⟨i, t, rfl | rfl, d, hd, rfl⟩ | ⟨i | j, u, hu, rfl⟩)
    · refine ⟨_, Or.inl (mem_iUnion.2 ⟨i, -(4 - d), ⟨by linarith [hd.1], by linarith [hd.2]⟩,
        rfl⟩), ?_⟩
      rw [h₀.start i _ (by linarith [hd.2]), outerSpace_rayPoint T₀.height_pos
        (height_arc_zero T₀ i) (by linarith [hd.2]), sub_sub_cancel]
    · refine ⟨_, Or.inl (mem_iUnion.2 ⟨i, 1 + (4 - d), ⟨by linarith [hd.2], by linarith [hd.1]⟩,
        rfl⟩), ?_⟩
      rw [h₀.stop i _ (by linarith [hd.2]), outerSpace_rayPoint T₀.height_pos
        (height_arc_one T₀ i) (by linarith [hd.2]), sub_sub_cancel]
    · have h := backPar_mem hu
      exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, backPar u, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩),
        rfl⟩
    · exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, -u, rfl⟩), rfl⟩
  · rintro _ ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
      rcases le_or_gt s (-3) with h1 | h1
      · refine Or.inl ⟨i, 0, by simp, 4 + s, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
        have := h₀.start i (-s) (by linarith)
        rw [neg_neg] at this
        rw [this, outerSpace_rayPoint T₀.height_pos (height_arc_zero T₀ i) (by linarith),
          sub_neg_eq_add]
      rcases le_or_gt s 4 with h2 | h2
      · obtain ⟨u, hu, rfl⟩ := exists_backPar_eq ⟨h1, h2⟩
        exact Or.inr ⟨Sum.inl i, u, hu, rfl⟩
      · refine Or.inl ⟨i, 1, by simp, 5 - s, ⟨by linarith [hs.2], by linarith⟩, ?_⟩
        have := h₀.stop i (s - 1) (by linarith)
        rw [add_sub_cancel] at this
        rw [this, outerSpace_rayPoint T₀.height_pos (height_arc_one T₀ i) (by linarith)]
        congr 1
        ring
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      refine Or.inr ⟨Sum.inr j, Int.fract (-t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      have h1 := (T₀.circle_periodic j).int_mul ⌊-t⌋ t
      rw [mul_one] at h1
      rw [← h1]
      refine congrArg (fun s => outerSpace T₀.height (T₀.circle j s)) ?_
      show t + ⌊-t⌋ = -Int.fract (-t)
      rw [Int.fract]
      ring

/-- The points of the exterior at all times from `0` to `1`, by the parameters of the components and
the time. -/
noncomputable def exteriorMap (T₀ : TangleB k l) :
    (Fin k × (Icc (-4 : ℝ) 5 × I)) ⊕ (Fin l × (UnitAddCircle × I)) → (ℝ × ℝ × ℝ) × ℝ :=
  Sum.elim (fun p => (outerSpace T₀.height (T₀.arc p.1 p.2.1), p.2.2))
    fun p => (outerSpace T₀.height ((T₀.circle_periodic p.1).lift p.2.1), p.2.2)

theorem continuous_exteriorMap (T₀ : TangleB k l) : Continuous (exteriorMap T₀) := by
  have ho := (contDiff_outerSpace T₀.height).continuous
  refine Continuous.sumElim ?_ ?_
  · refine (ho.comp ?_).prodMk (by fun_prop)
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (T₀.arc_contDiff i).continuous.comp (by fun_prop)
  · refine (ho.comp ?_).prodMk (by fun_prop)
    refine continuous_prod_of_discrete_left.2 fun j => ?_
    have h : Continuous (T₀.circle_periodic j).lift :=
      continuous_quot_lift _ (T₀.circle_contDiff j).continuous
    exact h.comp (by fun_prop)

/-- The arcs with their half-lines, up to the distance `4` from the box, lie over the strip that is
moved outside the box injectively. -/
theorem HasRays.arc_mem_outerStrip (h₀ : HasRays T₀) (i : Fin k) {s : ℝ} (hs : s ∈ Icc (-4 : ℝ) 5) :
    TangleB.proj (T₀.arc i s) ∈ outerStrip T₀.height :=
  h₀.arc_mem_strip i (by norm_num) hs.1 (by linarith [hs.2])

theorem circle_mem_outerStrip (T₀ : TangleB k l) (j : Fin l) (t : ℝ) :
    TangleB.proj (T₀.circle j t) ∈ outerStrip T₀.height := by
  obtain ⟨h1, -, -, -, h2, h3⟩ := T₀.circle_mem_openBox j t
  exact ⟨h1, (by norm_num : (-4 : ℝ) ≤ 0).trans h2.le, h3.le.trans (by linarith)⟩

theorem injective_exteriorMap (h₀ : HasRays T₀) : Function.Injective (exteriorMap T₀) := by
  rintro (⟨i, s, u⟩ | ⟨j, ⟨s⟩, u⟩) (⟨i', s', u'⟩ | ⟨j', ⟨s'⟩, u'⟩) h
  all_goals
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : u = u' := Subtype.ext h2
  · obtain ⟨rfl, h3⟩ := h₀.arc_injective
      (eq_of_outerSpace_eq T₀.height_pos (h₀.arc_mem_outerStrip _ s.2)
        (h₀.arc_mem_outerStrip _ s'.2) h1)
    rw [Subtype.ext h3]
  · exact absurd (eq_of_outerSpace_eq T₀.height_pos (h₀.arc_mem_outerStrip _ s.2)
        (circle_mem_outerStrip T₀ _ _) h1)
      (h₀.arc_ne_circle _ _ _ _)
  · exact absurd (eq_of_outerSpace_eq T₀.height_pos (h₀.arc_mem_outerStrip _ s'.2)
        (circle_mem_outerStrip T₀ _ _) h1.symm)
      (h₀.arc_ne_circle _ _ _ _)
  · obtain ⟨rfl, n, hn⟩ := T₀.circle_eq_imp
      (eq_of_outerSpace_eq T₀.height_pos (circle_mem_outerStrip T₀ _ _)
        (circle_mem_outerStrip T₀ _ _) h1)
    have h3 : (s : UnitAddCircle) = s' := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, hn, AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp⟩
    exact congrArg (fun z => Sum.inr (j, z, u)) h3

theorem range_exteriorMap (h₀ : HasRays T₀) :
    range (exteriorMap T₀) = exterior T₀ ×ˢ Icc 0 1 := by
  rw [exterior_eq h₀]
  ext ⟨p, u⟩
  constructor
  · rintro ⟨⟨i, s, u⟩ | ⟨j, ⟨s⟩, u⟩, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · exact ⟨⟨_, Or.inl (mem_iUnion.2 ⟨i, s, s.2, rfl⟩), rfl⟩, u.2⟩
    · exact ⟨⟨_, Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩), rfl⟩, u.2⟩
  · rintro ⟨⟨_, hp | hp, rfl⟩, hu⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inl (i, ⟨s, hs⟩, ⟨u, hu⟩), rfl⟩
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inr (j, (s : UnitAddCircle), ⟨u, hu⟩), rfl⟩

/-- **The Euler characteristic of the exterior** is the number of its arcs. -/
theorem eulerCharacteristic_exterior (h₀ : HasRays T₀) :
    eulerCharacteristic (exterior T₀ ×ˢ Icc (0 : ℝ) 1 : Set ((ℝ × ℝ × ℝ) × ℝ)) = k := by
  have e : (Fin k × (Icc (-4 : ℝ) 5 × I)) ⊕ (Fin l × (UnitAddCircle × I)) ≃ₜ
      (exterior T₀ ×ˢ Icc (0 : ℝ) 1 : Set ((ℝ × ℝ × ℝ) × ℝ)) :=
    ((continuous_exteriorMap T₀).isClosedEmbedding
      (injective_exteriorMap h₀)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_exteriorMap h₀))
  have hI : ContractibleSpace (Icc (-4 : ℝ) 5) :=
    (convex_Icc (-4 : ℝ) 5).contractibleSpace ⟨0, by norm_num, by norm_num⟩
  have hI' : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨f1, e1⟩ := (isHomologyFinite_of_contractibleSpace
    (X := Icc (-4 : ℝ) 5)).prod_of_contractibleSpace (Y := I)
  obtain ⟨f2, e2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := I))
  let c : UnitAddCircle × I ≃ₜ Circle × I :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl I)
  obtain ⟨f3, e3⟩ := f1.fin_prod k
  obtain ⟨f4, e4⟩ := (f2.of_homeomorph c.symm).fin_prod l
  obtain ⟨-, e5⟩ := (f3.mono (Nat.le_add_right (1 + k) (1 + 2 + l))).sum
    (f4.mono (Nat.le_add_left (1 + 2 + l) (1 + k)))
  rw [← eulerCharacteristic_eq_of_homeomorph e, e5, e3, e4, e1,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace,
    eulerCharacteristic_eq_of_homeomorph c, e2]
  simp

end FurtherTheorems.TangleCobordism
