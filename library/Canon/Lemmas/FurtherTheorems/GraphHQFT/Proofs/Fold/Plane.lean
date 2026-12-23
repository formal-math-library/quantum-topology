/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Outgoing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reading
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# Two triangles of a region in the plane

Two triangles of a region have a common side.  They are read as the halves of a square.  Bijections
of the square that fix its border give isotopies of the triangles of the region.

## Main definitions

* `FurtherTheorems.GraphHQFT.Diamond`: the square.
* `FurtherTheorems.GraphHQFT.Region.IsPair`: two triangles with a common side.
* `FurtherTheorems.GraphHQFT.Region.IsPair.chart`: the triangles in the plane.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsPair.nonempty_rimIsotopy`: the isotopies.
-/

open Function Set DefectTQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **A square in the plane.** -/
abbrev Diamond : Type :=
  {p : ℝ × ℝ // |p.1| + |p.2| ≤ 1}

/-- The weights of a point of the square in its half, for the corner `a` and the others. -/
def diamondWeights (a : Fin 3) : C(Diamond, stdSimplex ℝ (Fin 3)) where
  toFun p := ⟨a.insertNth |p.1.1| ![(1 - |p.1.1| - p.1.2) / 2, (1 - |p.1.1| + p.1.2) / 2],
    fun i => by
      have h := p.2
      have h₁ := neg_abs_le p.1.2
      have h₂ := le_abs_self p.1.2
      refine a.succAboveCases ?_ (fun j => ?_) i
      · rw [Fin.insertNth_apply_same]
        exact abs_nonneg _
      · rw [Fin.insertNth_apply_succAbove]
        fin_cases j
        · show 0 ≤ (1 - |p.1.1| - p.1.2) / 2
          linarith
        · show 0 ≤ (1 - |p.1.1| + p.1.2) / 2
          linarith, by
    rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_two]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    show |p.1.1| + ((1 - |p.1.1| - p.1.2) / 2 + (1 - |p.1.1| + p.1.2) / 2) = 1
    ring⟩
  continuous_toFun := by
    refine (continuous_pi fun i => ?_).subtype_mk _
    refine a.succAboveCases ?_ (fun j => ?_) i
    · simp only [Fin.insertNth_apply_same]
      fun_prop
    · simp only [Fin.insertNth_apply_succAbove]
      fin_cases j
      · show Continuous fun p : Diamond => (1 - |p.1.1| - p.1.2) / 2
        fun_prop
      · show Continuous fun p : Diamond => (1 - |p.1.1| + p.1.2) / 2
        fun_prop

/-- The side of the plane where one of two triangles lies. -/
def hemisphere (o : Bool) : ℝ :=
  bif o then 1 else -1

theorem abs_hemisphere_mul (o : Bool) (r : ℝ) : |hemisphere o * r| = |r| := by
  cases o <;> simp [hemisphere]

theorem sum_succAbove_eq_one (a : Fin 3) (q : stdSimplex ℝ (Fin 3)) :
    q a + (q (a.succAbove 0) + q (a.succAbove 1)) = 1 := by
  rw [← Fin.sum_univ_two fun i => q (a.succAbove i), ← Fin.sum_univ_succAbove]
  exact q.2.2

/-- A triangle as a half of the square. -/
def diamondHalf (a : Fin 3) (o : Bool) : C(stdSimplex ℝ (Fin 3), Diamond) where
  toFun q := ⟨(hemisphere o * q a, q (a.succAbove 1) - q (a.succAbove 0)), by
    have h := sum_succAbove_eq_one a q
    have h₀ : 0 ≤ q (a.succAbove 0) := q.2.1 _
    have h₁ : 0 ≤ q (a.succAbove 1) := q.2.1 _
    have ha : 0 ≤ q a := q.2.1 _
    show |hemisphere o * q a| + |q (a.succAbove 1) - q (a.succAbove 0)| ≤ 1
    rw [abs_hemisphere_mul, abs_of_nonneg ha]
    rcases abs_cases (q (a.succAbove 1) - q (a.succAbove 0)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i, Continuous fun q : stdSimplex ℝ (Fin 3) => q i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact ((hc a).const_mul _).prodMk ((hc _).sub (hc _))

theorem diamondWeights_self (a : Fin 3) (p : Diamond) : diamondWeights a p a = |p.1.1| :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) ..

theorem diamondWeights_zero (a : Fin 3) (p : Diamond) :
    diamondWeights a p (a.succAbove 0) = (1 - |p.1.1| - p.1.2) / 2 :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) ..

theorem diamondWeights_one (a : Fin 3) (p : Diamond) :
    diamondWeights a p (a.succAbove 1) = (1 - |p.1.1| + p.1.2) / 2 :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) ..

theorem diamondWeights_half (a : Fin 3) (o : Bool) (q : stdSimplex ℝ (Fin 3)) :
    diamondWeights a (diamondHalf a o q) = q := by
  have h := sum_succAbove_eq_one a q
  have ha : |hemisphere o * q a| = q a := by
    rw [abs_hemisphere_mul]
    exact abs_of_nonneg (q.2.1 a)
  refine stdSimplex.ext (funext fun i => a.succAboveCases ?_ (fun j => ?_) i)
  · exact (diamondWeights_self a _).trans ha
  · fin_cases j
    · refine (diamondWeights_zero a _).trans ?_
      show (1 - |hemisphere o * q a| - (q (a.succAbove 1) - q (a.succAbove 0))) / 2 =
        q (a.succAbove 0)
      rw [ha]
      linarith
    · refine (diamondWeights_one a _).trans ?_
      show (1 - |hemisphere o * q a| + (q (a.succAbove 1) - q (a.succAbove 0))) / 2 =
        q (a.succAbove 1)
      rw [ha]
      linarith

theorem diamondHalf_weights (a : Fin 3) {o : Bool} {p : Diamond}
    (ho : hemisphere o * |p.1.1| = p.1.1) : diamondHalf a o (diamondWeights a p) = p := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show hemisphere o * diamondWeights a p a = p.1.1
    rwa [diamondWeights_self]
  · show diamondWeights a p (a.succAbove 1) - diamondWeights a p (a.succAbove 0) = p.1.2
    rw [diamondWeights_one, diamondWeights_zero]
    ring

/-- Every point of the square is in one of the halves. -/
theorem exists_hemisphere (p : Diamond) : ∃ o, hemisphere o * |p.1.1| = p.1.1 := by
  rcases abs_cases p.1.1 with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨true, by rw [h]; exact one_mul _⟩
  · exact ⟨false, by rw [h]; exact neg_one_mul (-_) |>.trans (neg_neg _)⟩

/-- The corners are on the border. -/
theorem abs_diamondHalf_vertex (a : Fin 3) (o : Bool) (l : Fin 3) :
    |(diamondHalf a o (stdSimplex.vertex l)).1.1| +
      |(diamondHalf a o (stdSimplex.vertex l)).1.2| = 1 := by
  have key : ∀ m : Fin 3, stdSimplex.vertex (S := ℝ) l m = if m = l then 1 else 0 := fun m =>
    Pi.single_apply ..
  show |hemisphere o * stdSimplex.vertex (S := ℝ) l a| +
    |stdSimplex.vertex (S := ℝ) l (a.succAbove 1) - stdSimplex.vertex l (a.succAbove 0)| = 1
  rw [abs_hemisphere_mul, key, key, key]
  fin_cases a <;> fin_cases l <;> simp [Fin.succAbove]

/-- Inner points of the square are inner points of the triangles or of the common side. -/
theorem diamondWeights_ne_zero {a : Fin 3} {p : Diamond} (hp : |p.1.1| + |p.1.2| < 1) (m : Fin 3)
    (hm : m ≠ a) : diamondWeights a p m ≠ 0 := by
  have h₁ := neg_abs_le p.1.2
  have h₂ := le_abs_self p.1.2
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
  refine ne_of_gt ?_
  fin_cases j
  · refine lt_of_lt_of_eq ?_ (diamondWeights_zero _ p).symm
    linarith
  · refine lt_of_lt_of_eq ?_ (diamondWeights_one _ p).symm
    linarith

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

/-- **Two triangles with a common side**, opposite the first or the last corner of both. -/
structure IsPair (c : Bool → P.Index) (front : Bool) : Prop where
  ne : c true ≠ c false
  face_eq : ∀ q, q (cutSide front) = 0 → P.face (c true) q = P.face (c false) q
  eq_of_face_eq : ∀ {o o' q q'}, P.face (c o) q = P.face (c o') q' → q = q'

variable {P} {c : Bool → P.Index} {front : Bool} (h : P.IsPair c front)

namespace IsPair

include h

theorem injective : Injective c := fun o o' e => by
  cases o <;> cases o'
  exacts [rfl, absurd e.symm h.ne, absurd e h.ne, rfl]

theorem face_eq_not (o : Bool) {q : stdSimplex ℝ (Fin 3)} (hq : q (cutSide front) = 0) :
    P.face (c (!o)) q = P.face (c o) q := by
  cases o
  exacts [h.face_eq q hq, (h.face_eq q hq).symm]

/-- **Inner points of the two triangles and of the common side** are on no other triangle. -/
theorem eq_or_eq (hP : P.IsRegular) {o : Bool} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m ≠ cutSide front, q m ≠ 0) {j : P.Index} {r : stdSimplex ℝ (Fin 3)}
    (e : P.face (c o) q = P.face j r) :
    r = q ∧ (j = c o ∨ q (cutSide front) = 0 ∧ j = c (!o)) := by
  obtain ⟨n, ν, positive, mate, H⟩ := hP.isClosedPattern
  have key : j = c o ∨ q (cutSide front) = 0 ∧ j = c (!o) := by
    rcases eq_or_eq_mate H.mate_mate (Finset.card_le_one.2 fun k hk k' hk' => by
      rw [not_imp_not.1 (hq k) (Finset.mem_filter.1 hk).2,
        not_imp_not.1 (hq k') (Finset.mem_filter.1 hk').2])
      (H.glued (ν.symm (c o), q) (ν.symm j, r) (Subtype.ext (by simpa [rimFace] using e))) with
        ⟨h₁, -⟩ | ⟨k, hk, h₁, -⟩
    · exact .inl (ν.symm.injective h₁).symm
    obtain rfl := not_imp_not.1 (hq k) hk
    refine .inr ⟨hk, ?_⟩
    rcases eq_or_eq_mate_of_side_eq H (a := (ν.symm (c o), cutSide front))
      (b := (ν.symm (c !o), cutSide front)) (ContinuousMap.ext fun q => Subtype.ext (by
        show P.face (ν (ν.symm _)) _ = P.face (ν (ν.symm _)) _
        rw [ν.apply_symm_apply, ν.apply_symm_apply]
        exact h.face_eq_not o (stdSimplex.map_succAbove_apply_self _ _))) with h₂ | h₂
    · exact absurd (h.injective (ν.symm.injective (congrArg Prod.fst h₂))) (Bool.not_ne_self o)
    · exact ν.symm.injective (h₁.trans (congrArg Prod.fst h₂).symm)
  refine ⟨?_, key⟩
  rcases key with rfl | ⟨-, rfl⟩ <;> exact (h.eq_of_face_eq e).symm

/-- **The two triangles in the plane.** -/
def chart : C(Diamond, P.around.W) where
  toFun p := if p.1.1 ≤ 0 then P.face (c false) (diamondWeights (cutSide front) p) else
    P.face (c true) (diamondWeights (cutSide front) p)
  continuous_toFun := Continuous.if_le ((P.face _).continuous.comp (diamondWeights _).continuous)
    ((P.face _).continuous.comp (diamondWeights _).continuous) (by fun_prop) continuous_const
      fun p hp => (h.face_eq _ ((diamondWeights_self _ p).trans (abs_eq_zero.2 hp))).symm

theorem chart_half (o : Bool) (q : stdSimplex ℝ (Fin 3)) :
    h.chart (diamondHalf (cutSide front) o q) = P.face (c o) q := by
  have hq : 0 ≤ q (cutSide front) := q.2.1 _
  have e := diamondWeights_half (cutSide front) o q
  by_cases ho : hemisphere o * q (cutSide front) ≤ 0
  · refine (if_pos ho).trans ?_
    rw [e]
    cases o
    · rfl
    · exact (h.face_eq q (le_antisymm ((one_mul _).symm.trans_le ho) hq)).symm
  · refine (if_neg ho).trans ?_
    rw [e]
    cases o
    · exact absurd ((neg_one_mul _).trans_le (neg_nonpos.2 hq)) ho
    · rfl

theorem exists_chart_eq (p : Diamond) : ∃ o, diamondHalf (cutSide front) o
    (diamondWeights (cutSide front) p) = p ∧
      h.chart p = P.face (c o) (diamondWeights (cutSide front) p) := by
  obtain ⟨o, ho⟩ := exists_hemisphere p
  have e := diamondHalf_weights (cutSide front) ho
  exact ⟨o, e, (congrArg h.chart e).symm.trans (h.chart_half o _)⟩

/-- Inner points of the square are on no other triangle. -/
theorem chart_ne_face (hP : P.IsRegular) {p : Diamond} (hp : |p.1.1| + |p.1.2| < 1) {j : P.Index}
    (hj : j ∉ range c) (r : stdSimplex ℝ (Fin 3)) : h.chart p ≠ P.face j r := fun e => by
  obtain ⟨o, -, ho⟩ := h.exists_chart_eq p
  rcases (h.eq_or_eq hP (diamondWeights_ne_zero hp) (ho.symm.trans e)).2 with rfl | ⟨-, rfl⟩ <;>
    exact hj (mem_range_self _)

/-- Points of the square with the same image have the same weights. -/
theorem weights_eq {p p' : Diamond} (e : h.chart p = h.chart p') :
    diamondWeights (cutSide front) p = diamondWeights (cutSide front) p' := by
  obtain ⟨o, -, ho⟩ := h.exists_chart_eq p
  obtain ⟨o', -, ho'⟩ := h.exists_chart_eq p'
  exact h.eq_of_face_eq (ho.symm.trans (e.trans ho'))

theorem abs_eq {p p' : Diamond} (e : h.chart p = h.chart p') :
    |p.1.1| = |p'.1.1| ∧ p.1.2 = p'.1.2 := by
  have hw := h.weights_eq e
  have h₀ := congrArg (· (cutSide front)) hw
  have h₁ := congrArg (· ((cutSide front).succAbove 1)) hw
  simp only [diamondWeights_self, diamondWeights_one] at h₀ h₁
  exact ⟨h₀, by linarith⟩

/-- Inner points of the square are different. -/
theorem eq_of_chart_eq (hP : P.IsRegular) {p p' : Diamond} (hp : |p.1.1| + |p.1.2| < 1)
    (e : h.chart p = h.chart p') : p = p' := by
  obtain ⟨o, hp₁, ho⟩ := h.exists_chart_eq p
  obtain ⟨o', hp₂, ho'⟩ := h.exists_chart_eq p'
  obtain ⟨hw, h₁ | ⟨h₁, -⟩⟩ := h.eq_or_eq hP (diamondWeights_ne_zero hp)
    (ho.symm.trans (e.trans ho'))
  · rw [← hp₁, ← hp₂, hw, h.injective h₁]
  · obtain ⟨h₂, h₃⟩ := h.abs_eq e
    rw [diamondWeights_self] at h₁
    exact Subtype.ext (Prod.ext ((abs_eq_zero.1 h₁).trans (abs_eq_zero.1 (h₂ ▸ h₁)).symm) h₃)

/-- **Bijections of the square that fix its border** move the triangles. -/
theorem nonempty_rimIsotopy (hP : P.IsRegular) (F : C(I × Diamond, Diamond))
    (hF : ∀ t, Bijective fun p => F (t, p)) (hF₀ : ∀ p, F (0, p) = p)
    (hF₁ : ∀ t p, |p.1.1| + |p.1.2| = 1 → F (t, p) = p)
    {f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W)} (hf : ∀ i ∉ range c, f i = P.face i)
    (hfc : ∀ o q, f (c o) q = h.chart (F (1, diamondHalf (cutSide front) o q))) :
    Nonempty (P.RimIsotopy f P.path) := by
  obtain ⟨n, ν, -, -, -⟩ := hP.isClosedPattern
  have : Finite P.Index := .of_equiv _ ν
  have hr : ∀ p, h.chart p ∈ P.rim := fun p => by
    obtain ⟨o, -, ho⟩ := h.exists_chart_eq p
    exact ho ▸ mem_iUnion.2 ⟨c o, mem_range_self _⟩
  let θ : C(Diamond, P.rim) := ⟨fun p => ⟨h.chart p, hr p⟩, h.chart.continuous.subtype_mk _⟩
  have hθ : ∀ o q, θ (diamondHalf (cutSide front) o q) = P.rimFace (c o) q := fun o q =>
    Subtype.ext (h.chart_half o q)
  let g : P.Index → C(stdSimplex ℝ (Fin 3), C(I, P.rim)) := extend c
    (fun o => (⟨fun z => θ (F (z.2, diamondHalf (cutSide front) o z.1)), by fun_prop⟩ :
      C(stdSimplex ℝ (Fin 3) × I, P.rim)).curry)
    fun i => (⟨fun z => P.rimFace i z.1, by fun_prop⟩ : C(stdSimplex ℝ (Fin 3) × I, P.rim)).curry
  have hgc : ∀ o q t, g (c o) q t = θ (F (t, diamondHalf (cutSide front) o q)) := fun o q t => by
    rw [show g (c o) = _ from h.injective.extend_apply _ _ o]
    rfl
  have hg : ∀ i ∉ range c, ∀ q t, g i q t = P.rimFace i q := fun i hi q t => by
    rw [show g i = _ from extend_apply' _ _ _ hi]
    rfl
  have hmix : ∀ o q, ∀ j ∉ range c, ∀ r t, P.rimFace (c o) q = P.rimFace j r →
      θ (F (t, diamondHalf (cutSide front) o q)) = P.rimFace j r := fun o q j hj r t e => by
    have e' := (hθ o q).trans e
    rw [hF₁ _ _ ((diamondHalf (cutSide front) o q).2.eq_or_lt.resolve_right fun hp =>
      h.chart_ne_face hP hp hj r (congrArg Subtype.val e')), e']
  obtain ⟨H, hH⟩ := exists_map_of_faces (f := P.rimFace) (g := g)
    (fun y => by
      obtain ⟨i, q, hq⟩ := mem_iUnion.1 y.2
      exact ⟨i, q, Subtype.ext hq⟩) fun i j q r e => by
    ext t : 1
    by_cases hi : i ∈ range c <;> by_cases hj : j ∈ range c
    · obtain ⟨o, rfl⟩ := hi
      obtain ⟨o', rfl⟩ := hj
      rw [hgc, hgc]
      rw [← hθ, ← hθ] at e
      rcases (diamondHalf (cutSide front) o q).2.eq_or_lt with hp | hp
      · have := h.abs_eq (congrArg Subtype.val e)
        rw [hF₁ _ _ hp, hF₁ _ _ (this.1 ▸ this.2 ▸ hp), e]
      · rw [h.eq_of_chart_eq hP hp (congrArg Subtype.val e)]
    · obtain ⟨o, rfl⟩ := hi
      rw [hgc, hg j hj]
      exact hmix o q j hj r t e
    · obtain ⟨o, rfl⟩ := hj
      rw [hgc, hg i hi]
      exact (hmix o r i hi q t e.symm).symm
    · rw [hg i hi, hg j hj, e]
  have hm : ∀ t p, H (θ p) t = θ (F (t, p)) := fun t p => by
    obtain ⟨o, hp, -⟩ := h.exists_chart_eq p
    rw [← hp, hθ, hH, hgc]
  have hm' : ∀ t, ∀ j ∉ range c, ∀ r, H (P.rimFace j r) t = P.rimFace j r := fun t j hj r => by
    rw [hH, hg j hj]
  have hcases : ∀ w : P.rim, (∃ p, θ p = w) ∨ ∃ j ∉ range c, ∃ r, P.rimFace j r = w := fun w => by
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 w.2
    by_cases hi : i ∈ range c
    · obtain ⟨o, rfl⟩ := hi
      exact .inl ⟨_, (hθ o q).trans (Subtype.ext hq)⟩
    · exact .inr ⟨i, hi, q, Subtype.ext hq⟩
  -- points on the border stay where they are
  have hfix : ∀ {t p}, |(F (t, p)).1.1| + |(F (t, p)).1.2| = 1 → F (t, p) = p := fun {t p} hp =>
    (hF t).1 (hF₁ t _ hp)
  have hmix' : ∀ p, ∀ j ∉ range c, ∀ r t, θ (F (t, p)) = P.rimFace j r → θ p = P.rimFace j r :=
    fun p j hj r t e => by
      rwa [hfix ((F (t, p)).2.eq_or_lt.resolve_right fun hp =>
        h.chart_ne_face hP hp hj r (congrArg Subtype.val e))] at e
  have hend : ∀ i q, f i q = H (P.rimFace i q) 1 := fun i q => by
    by_cases hi : i ∈ range c
    · obtain ⟨o, rfl⟩ := hi
      rw [hfc, ← hθ, hm]
      rfl
    · rw [hf i hi, hm' 1 i hi]
      rfl
  refine ⟨⟨H.uncurry.comp ContinuousMap.prodSwap, fun w => ?_, fun t => ⟨fun w w' e => ?_,
    fun w => ?_⟩, hend, fun i l => RimIsotopy.exists_way_of_eq ?_⟩⟩
  · show H w 0 = w
    rcases hcases w with ⟨p, rfl⟩ | ⟨j, hj, r, rfl⟩
    · rw [hm, hF₀]
    · exact hm' 0 j hj r
  · change H w t = H w' t at e
    rcases hcases w with ⟨p, rfl⟩ | ⟨j, hj, r, rfl⟩ <;>
      rcases hcases w' with ⟨p', rfl⟩ | ⟨j', hj', r', rfl⟩
    · rw [hm, hm] at e
      rcases (F (t, p)).2.eq_or_lt with hp | hp
      · have := h.abs_eq (congrArg Subtype.val e)
        rwa [hfix hp, hfix (this.1 ▸ this.2 ▸ hp)] at e
      · rw [(hF t).1 (h.eq_of_chart_eq hP hp (congrArg Subtype.val e))]
    · rw [hm, hm' t j' hj'] at e
      exact hmix' p j' hj' r' t e
    · rw [hm, hm' t j hj] at e
      exact (hmix' p' j hj r t e.symm).symm
    · rwa [hm' t j hj, hm' t j' hj'] at e
  · rcases hcases w with ⟨p, rfl⟩ | ⟨j, hj, r, rfl⟩
    · obtain ⟨p', hp'⟩ := (hF t).2 p
      exact ⟨θ p', (hm t p').trans (congrArg θ hp')⟩
    · exact ⟨_, hm' t j hj r⟩
  · -- the vertices do not move
    have hv : ∀ t, H (P.rimFace i (stdSimplex.vertex l)) t = P.rimFace i (stdSimplex.vertex l) := by
      intro t
      by_cases hi : i ∈ range c
      · obtain ⟨o, rfl⟩ := hi
        rw [← hθ, hm, hF₁ _ _ (abs_diamondHalf_vertex _ o l)]
      · exact hm' t i hi _
    have h₀ := hP.vertex_notMem i l
    have h₁ : f i (stdSimplex.vertex l) = P.face i (stdSimplex.vertex l) :=
      (hend i _).trans (congrArg Subtype.val (hv 1))
    obtain ⟨p, hp, hp'⟩ := FurtherTheory.GraphHQFT.RibbonGraph.exists_constant P.path
      (w := ⟨_, h₀⟩) (w' := ⟨_, h₁.symm ▸ h₀⟩) (Subtype.ext h₁)
    exact ⟨h₀, h₁.symm ▸ h₀, p, fun t => (congrArg Subtype.val (hp t)).trans
      (congrArg Subtype.val (hv t)).symm, hp'⟩

end IsPair

end Region

end FurtherTheorems.GraphHQFT

end
