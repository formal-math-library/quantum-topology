/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.Seam

/-!
# The halves of a cylinder with a coupon

The cylinder over a surface with a marked point is cut at half the height.  The graph with a coupon
there is made of the vertical arcs of both halves.

## Main results

* `FurtherTheory.GraphHQFT.seam_arc_false`, `FurtherTheory.GraphHQFT.seam_arc_true`: its arcs.
* `FurtherTheory.GraphHQFT.seam_coupon_false`, `FurtherTheory.GraphHQFT.seam_coupon_true`: the
  middle line of its coupon.
* `FurtherTheory.GraphHQFT.mem_support_seam`: it contains the line over the marked point.
-/

open Set RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

open DefectTQFT.SurfaceModel (sub toProd_sub ext_cyl)
open FieldTheoryResults.SurgeryHQFT (box)

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}

theorem upright_mem_range₁ {e : Bool} :
    upright M i (1 / 2, level e, 0) ∈ range M.cylinderCobordism.incl₁ ↔ e = true := by
  constructor
  · rintro ⟨m, hm⟩
    have ht : (⊤ : Icc (0 : ℝ) 1) = projIcc 0 1 zero_le_one (level e) :=
      congrArg (fun w => (pair (M := M) w).1) hm
    cases e with
    | false => exact absurd (congrArg Subtype.val ht) (by simp [level])
    | true => rfl
  · rintro rfl
    exact ⟨i (1 / 2, 0), congrArg (fun t => M.slice t (i (1 / 2, 0))) (projIcc_right _).symm⟩

theorem upright_mem_range₀ {e : Bool} :
    upright M i (1 / 2, level e, 0) ∈ range M.cylinderCobordism.incl₀ ↔ e = false := by
  constructor
  · rintro ⟨m, hm⟩
    have ht : (⊥ : Icc (0 : ℝ) 1) = projIcc 0 1 zero_le_one (level e) :=
      congrArg (fun w => (pair (M := M) w).1) hm
    cases e with
    | false => rfl
    | true => exact absurd (congrArg Subtype.val ht) (by simp [level])
  · rintro rfl
    exact ⟨i (1 / 2, 0), congrArg (fun t => M.slice t (i (1 / 2, 0))) (projIcc_left _).symm⟩

theorem upright_mem_boundary (e : Bool) : upright M i (1 / 2, level e, 0) ∈
    (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W := by
  rw [← M.cylinderCobordism.range_union]
  cases e with
  | false => exact .inl (upright_mem_range₀.2 rfl)
  | true => exact .inr (upright_mem_range₁.2 rfl)

/-- The middle third of a square. -/
def third (i : ℝ × ℝ → M.M) (q : ℝ × ℝ) : M.M :=
  i (1 / 3 + 1 / 3 * q.1, q.2)

theorem isThick_third (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i)) :
    IsThick M.cylinderCobordism.toCobordism univ (upright M (third i)) := by
  convert hi.comp_subBox (a := 1 / 3) (b := 1 / 3) (c := 0) (d := 1) (F' := univ) (by norm_num) ?_
    isOpen_univ (subset_univ _) ?_ using 1
  · funext p
    simp [upright, third, subBox]
    rfl
  · rintro p ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> simp only [subBox] <;> linarith
  · rintro p ⟨-, hp⟩
    simpa [within, subBox] using hp

theorem third_notMem
    (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
    (e : Bool) : upright M (third i) (1 / 2, level e, 0) ∉
      boundaryPoints M.cylinderCobordism.toCobordism := by
  convert h e using 2
  norm_num [upright, third]
  rfl

/-- A point of a half of the cylinder. -/
theorem sub_slice {c t u : ℝ} (hc : c = 0 ∨ c = 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : c + 1 / 2 * t = u) (m : M.M) :
    sub PUnit.unit M c (1 / 2) (M.slice (projIcc 0 1 zero_le_one t) m) =
      M.slice (projIcc 0 1 zero_le_one u) m := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := by
    rcases hc with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  refine ext_cyl PUnit.unit ((toProd_sub PUnit.unit M c hc _).1.trans ?_)
    ((toProd_sub PUnit.unit M c hc _).2.trans rfl)
  show c + 1 / 2 * ((projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) =
    (projIcc 0 1 zero_le_one u : Icc (0 : ℝ) 1)
  rw [projIcc_of_mem _ ht, projIcc_of_mem _ hu', hu]

/-- The ends of the arcs at half the height are in the interior of the cylinder. -/
theorem sub_upright_mem {c : ℝ} {e : Bool} (hc : c = 0 ∨ c = 1 / 2)
    (h : c + 1 / 2 * level e = 1 / 2) :
    sub PUnit.unit M c (1 / 2) (upright M i (1 / 2, level e, 0)) ∈
      (𝓡∂ (2 + 1)).interior M.cylinderCobordism.W := by
  rw [upright, sub_slice hc (RibbonGraph.level_mem e) h, ← ModelWithCorners.compl_boundary,
    ← M.cylinderCobordism.range_union]
  have h' : ((projIcc 0 1 zero_le_one (1 / 2) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
    rw [projIcc_of_mem zero_le_one (by norm_num)]
  rintro (⟨m, hm⟩ | ⟨m, hm⟩)
  · exact (one_half_pos.trans_eq h'.symm).ne (congrArg (fun w => ((pair (M := M) w).1 : ℝ)) hm)
  · exact (h'.trans_lt one_half_lt_one).ne' (congrArg (fun w => ((pair (M := M) w).1 : ℝ)) hm)

variable (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)

theorem half_lt_shorten {t : ℝ} (ht : 1 / 2 < t) : 1 / 2 < shorten t :=
  (shorten_of_le le_rfl).symm.trans_lt (strictMono_shorten ht)

/-- The lower arc lies on that of the lower half. -/
theorem seam_arc_false {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    (seam hi h).arc (0 : Fin 2) p =
      sub PUnit.unit M 0 (1 / 2) (upright M (third i) (p.1, t, p.2.2)) ∧
        (t = p.2.1 ∨ |p.2.1 - level true| < 1 / 2 ∧ |t - level true| < 1 / 2) := by
  have hs := shorten_mem hp.2.1
  have ht : shorten p.2.1 ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num) hs
  refine ⟨_, ht, (sub_slice (.inl rfl) ht (show 0 + 1 / 2 * shorten p.2.1 =
    shorten p.2.1 / 2 by ring) (third i (p.1, p.2.2))).symm,
    (le_or_gt p.2.1 (1 / 2)).imp shorten_of_le fun hp' => ?_⟩
  have := half_lt_shorten hp'
  simp only [level, if_true, abs_lt]
  exact ⟨⟨by linarith, by linarith [hp.2.1.2]⟩, by linarith, by linarith [hs.2]⟩

/-- The upper arc lies on that of the upper half. -/
theorem seam_arc_true {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    (seam hi h).arc (1 : Fin 2) p =
      sub PUnit.unit M (1 / 2) (1 / 2) (upright M (third i) (p.1, t, p.2.2)) ∧
        (t = p.2.1 ∨ |p.2.1 - level false| < 1 / 2 ∧ |t - level false| < 1 / 2) := by
  have hs := shorten_mem (t := 1 - p.2.1) ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩
  have ht : 1 - shorten (1 - p.2.1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨_, ht, (sub_slice (.inr rfl) ht (show 1 / 2 + 1 / 2 *
    (1 - shorten (1 - p.2.1)) = 1 - shorten (1 - p.2.1) / 2 by ring)
      (third i (p.1, p.2.2))).symm, (le_or_gt (1 / 2) p.2.1).imp (fun hp' => ?_) fun hp' => ?_⟩
  · rw [shorten_of_le (by linarith)]
    ring
  · have := half_lt_shorten (t := 1 - p.2.1) (by linarith)
    simp only [level, Bool.false_eq_true, if_false, abs_lt]
    exact ⟨⟨by linarith [hp.2.1.1], by linarith⟩, by linarith [hs.2], by linarith⟩

/-- The lower half of the coupon lies on the arc of the lower half. -/
theorem seam_coupon_false {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (seam hi h).coupon (0 : Fin 1) (1 / 2, t, z) =
      sub PUnit.unit M 0 (1 / 2) (upright M (third i) (1 / 2, 5 / 6 + t / 3, z)) := by
  refine Eq.trans ?_ (sub_slice (.inl rfl) (t := 5 / 6 + t / 3) (u := 5 / 12 + 1 / 6 * t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by ring) (third i (1 / 2, z))).symm
  exact congrArg (fun s => M.slice _ (i (s, z)))
    (show (0 + 1 * (1 / 2) : ℝ) = 1 / 3 + 1 / 3 * (1 / 2) by norm_num)

/-- The upper half of the coupon lies on the arc of the upper half. -/
theorem seam_coupon_true {t z : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (seam hi h).coupon (0 : Fin 1) (1 / 2, t, z) =
      sub PUnit.unit M (1 / 2) (1 / 2) (upright M (third i) (1 / 2, (t - 1 / 2) / 3, z)) := by
  refine Eq.trans ?_ (sub_slice (.inr rfl) (t := (t - 1 / 2) / 3) (u := 5 / 12 + 1 / 6 * t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by ring) (third i (1 / 2, z))).symm
  exact congrArg (fun s => M.slice _ (i (s, z)))
    (show (0 + 1 * (1 / 2) : ℝ) = 1 / 3 + 1 / 3 * (1 / 2) by norm_num)

/-- A point of the lines over the bottom of the square. -/
theorem upright_eq {w : M.cylinderCobordism.W} {q : ℝ} (hw : (pair w).2 = i (q, 0)) {s t : ℝ}
    (hs : s = q) (ht : t = (pair w).1) : upright M i (s, t, 0) = w := by
  subst hs
  show M.slice (projIcc 0 1 zero_le_one t) (i (s, 0)) = w
  rw [ht, projIcc_val, ← hw]
  rfl

/-- The projection of the cylinder off the arc onto the surface off the marked point. -/
def thirdProj :
    C(↥(column (isThick_third hi) (third_notMem h)).supportᶜ, {m // m ≠ i (1 / 2, 0)}) :=
  ⟨fun w => ⟨(pair w.1).2, fun hw => w.2 (.inr (mem_iUnion.2 ⟨(0 : Fin 1),
      (1 / 2, (pair w.1).1, 0), ⟨rfl, (pair w.1).1.2, rfl⟩,
      upright_eq hw (show (1 / 3 + 1 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num) rfl⟩))⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The arc contains no other point. -/
theorem slice_notMem_support {m : M.M} (hm : m ≠ i (1 / 2, 0)) (t : Icc (0 : ℝ) 1) :
    (M.slice t m : M.cylinderCobordism.W) ∉
      (column (isThick_third hi) (third_notMem h)).support := by
  rintro (hw | hw)
  · exact (mem_iUnion.1 hw).choose.elim0
  · obtain ⟨_, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, hp⟩ := mem_iUnion.1 hw
    refine hm ((congrArg (fun w => (pair (M := M) w).2) hp).symm.trans (congrArg i ?_))
    exact Prod.ext (show (1 / 3 + 1 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num) rfl

/-- The graph with a coupon contains the whole line over the marked point. -/
theorem mem_support_seam {w : M.cylinderCobordism.W} (hw : (pair w).2 = i (1 / 2, 0)) :
    w ∈ (seam hi h).support := by
  have hu {s t : ℝ} := upright_eq hw (s := s) (t := t)
  have hs : SurjOn shorten (Icc 0 1) (Icc 0 (5 / 6)) := fun u hu =>
    intermediate_value_Icc zero_le_one contDiff_shorten.continuous.continuousOn
      (by rwa [shorten_zero, shorten_one])
  obtain ⟨h₀, h₁⟩ := (pair w).1.2
  rcases le_or_gt ((pair w).1 : ℝ) (5 / 12) with h₂ | h₂
  · obtain ⟨t, ht, ht'⟩ := hs (a := 2 * (pair w).1) ⟨by linarith, by linarith⟩
    refine .inr (mem_iUnion.2 ⟨(0 : Fin 2), (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, ?_⟩)
    exact hu (show (1 / 3 + 1 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num)
      (show shorten t / 2 = _ by rw [ht']; ring)
  rcases le_or_gt ((pair w).1 : ℝ) (7 / 12) with h₃ | h₃
  · refine .inl (mem_iUnion.2 ⟨(0 : Fin 1), (1 / 2, 6 * (pair w).1 - 5 / 2, 0), ⟨by norm_num,
      ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩)
    exact hu (show (0 + 1 * (1 / 2) : ℝ) = 1 / 2 by norm_num)
      (show 5 / 12 + 1 / 6 * (6 * ((pair w).1 : ℝ) - 5 / 2) = _ by ring)
  · obtain ⟨t, ht, ht'⟩ := hs (a := 2 * (1 - (pair w).1)) ⟨by linarith, by linarith⟩
    refine .inr (mem_iUnion.2 ⟨(1 : Fin 2), (1 / 2, 1 - t, 0), ⟨rfl, ⟨by linarith [ht.2],
      by linarith [ht.1]⟩, rfl⟩, ?_⟩)
    exact hu (show (1 / 3 + 1 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num)
      (show 1 - shorten (1 - (1 - t)) / 2 = _ by rw [sub_sub_cancel, ht']; ring)

/-- The projection of the cylinder off the graph onto the surface off the marked point. -/
def seamProj : C(↥(seam hi h).supportᶜ, {m // m ≠ i (1 / 2, 0)}) :=
  ⟨fun w => ⟨(pair w.1).2, fun hw => w.2 (mem_support_seam hi h hw)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

end FurtherTheory.GraphHQFT
