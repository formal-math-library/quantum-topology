/-
Coloured ribbon graphs with a coupon beside a ribbon, and their drawings in the plane.
-/
import Canon.Lemmas.Links2.PlaneDrawing.Features
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.ForkLoop
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.RibbonGraph.EmptyBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Vertical ribbons and round annuli in drawings

* `Published2.RibbonExamples.isGeneric_vsegments_iff`: vertical segments are drawn in general
  position.
* `Published2.RibbonExamples.isGeneric_loopStrand_iff`: so is a round circle.
* `Published2.RibbonExamples.stripAndCoupon`: a vertical ribbon and a coupon behind its plane.
* `Published2.RibbonExamples.loopAndCoupon`: a round annulus and a coupon beside it.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Published2.PlaneDrawing
open RibbonGraphB.Diagram (vertical floatingRect loop loopStrand hasDerivAt_loopStrand
  contDiff_loopStrand loopStrand_eq_iff)

namespace Published2.RibbonExamples

/-- The velocity of a vertical segment in the drawing. -/
theorem deriv_vsegment_snd (p : ℝ × ℝ) (a b s : ℝ) :
    deriv (fun r ↦ (vsegment p a b r).2) s = (0, b - a) :=
  (HasDerivAt.prodMk (hasDerivAt_const s p.2)
    (by simpa using ((hasDerivAt_id' s).const_mul (b - a)).const_add a)).deriv

section

variable {ι : Type*} {K : ι → Set ℝ} {p : ι → ℝ × ℝ} {a b : ι → ℝ} (hab : ∀ i, a i < b i)
  (h : ∀ i j, i ≠ j → ∀ s ∈ K i, ∀ t ∈ K j,
    (vsegment (p i) (a i) (b i) s).2 ≠ (vsegment (p j) (a j) (b j) t).2)

include hab h

/-- Vertical segments that are drawn at different places, or at different heights, have no double
points. -/
theorem not_isDoublePoint_vsegments (x y : ι × ℝ) :
    ¬ IsDoublePoint K (fun i s ↦ (vsegment (p i) (a i) (b i) s).2) x y := by
  obtain ⟨i, s⟩ := x
  obtain ⟨j, t⟩ := y
  rintro ⟨hs, ht, hne, h1⟩
  by_cases hij : i = j
  · subst hij
    have h2 : a i + (b i - a i) * s = a i + (b i - a i) * t := congrArg Prod.snd h1
    exact hne (Prod.ext rfl (mul_left_cancel₀ (sub_pos.2 (hab i)).ne' (add_left_cancel h2)))
  · exact h i j hij s hs t ht h1

/-- Such segments are in general position together with vertices exactly when the vertices have no
heights in common. -/
theorem isGeneric_vsegments_iff {ν : Type*} {v : ν → Set (ℝ × ℝ)} :
    IsGeneric K (fun i s ↦ (vsegment (p i) (a i) (b i) s).2) v ↔
      ∀ j j', ∀ x ∈ v j, ∀ y ∈ v j', x.2 = y.2 → j = j' := by
  refine isGeneric_iff_of_regular (fun i s _ ↦ ?_) (fun i s _ h1 ↦ ?_)
    fun x y hxy ↦ (not_isDoublePoint_vsegments hab h x y hxy).elim
  · exact (contDiff_const.prodMk (by fun_prop)).contDiffAt
  · rw [deriv_vsegment_snd] at h1
    exact (sub_pos.2 (hab i)).ne' h1

end

/-- The velocity of the round circle in the drawing. -/
theorem deriv_loopStrand_snd (s : ℝ) : deriv (fun r ↦ (loopStrand r).2) s =
    (-(Real.pi / 2 * Real.sin (2 * Real.pi * s)), Real.pi / 2 * Real.cos (2 * Real.pi * s)) :=
  ((hasFDerivAt_snd (𝕜 := ℝ) (p := loopStrand s)).comp_hasDerivAt s (hasDerivAt_loopStrand s)).deriv

/-- The height of the round circle is critical at its highest point, at the time `1 / 4`, and at its
lowest point, at the time `3 / 4`. -/
theorem loopStrand_critical {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (deriv (fun r ↦ (loopStrand r).2) s).2 = 0) : s = 1 / 4 ∨ s = 3 / 4 := by
  have hp := Real.pi_pos
  rw [deriv_loopStrand_snd] at h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left (by positivity))
  have h1 : s = (2 * k + 1) / 4 := by
    have h2 : 2 * Real.pi * (s - (2 * k + 1) / 4) = 0 := by
      rw [mul_sub, show 2 * Real.pi * s = _ from hk]
      ring
    linarith [(mul_eq_zero.1 h2).resolve_left (by positivity)]
  have h2 : (0 : ℝ) ≤ s := hs.1
  have h3 : s ≤ 1 := hs.2
  rw [h1] at h2 h3
  have h4 : (-1 : ℝ) < k := by linarith
  have h5 : (k : ℝ) < 2 := by linarith
  have h6 : k = 0 ∨ k = 1 := by
    have h7 : -1 < k := by exact_mod_cast h4
    have h8 : k < 2 := by exact_mod_cast h5
    omega
  rcases h6 with rfl | rfl
  · exact .inl (by rw [h1]; norm_num)
  · exact .inr (by rw [h1]; norm_num)

/-- The height of the round circle is critical at its highest and at its lowest point. -/
theorem loopStrand_critical_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (fun r ↦ (loopStrand r).2) s).2 = 0 ↔ s = 1 / 4 ∨ s = 3 / 4 := by
  refine ⟨loopStrand_critical hs, ?_⟩
  rw [deriv_loopStrand_snd]
  rintro (rfl | rfl)
  · simp only
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  · simp only
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero, mul_zero]

/-- The round circle has no double points. -/
theorem not_isDoublePoint_loopStrand (a b : Fin 1 × ℝ) :
    ¬ IsDoublePoint (times univ) (fun _ s ↦ (loopStrand s).2) a b := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  rintro ⟨hs, ht, hab, h⟩
  rcases loopStrand_eq_iff hs.1 ht.1 (Prod.ext rfl h) with h1 | h1
  · exact hab (Prod.ext (Subsingleton.elim i j) h1)
  · obtain ⟨h2, h3⟩ := hs.1
    obtain ⟨h4, h5⟩ := ht.1
    rcases abs_eq one_pos.le |>.1 h1 with h6 | h6
    · exact hs.2 trivial (by linarith)
    · exact ht.2 trivial (by linarith)

/-- The heights of the highest and the lowest point of the round circle. -/
theorem loopStrand_heights :
    (loopStrand (1 / 4)).2.2 = 3 / 4 ∧ (loopStrand (3 / 4)).2.2 = 1 / 4 := by
  have h1 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have h2 : 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi := by ring
  simp only [loopStrand, h1, h2, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

/-- **The round circle** is in general position together with vertices exactly when the vertices
have no heights in common and none of them has the height of the highest or the lowest point of the
circle. -/
theorem isGeneric_loopStrand_iff {ν : Type*} {v : ν → Set (ℝ × ℝ)} :
    IsGeneric (times (univ : Set (Fin 1))) (fun _ s ↦ (loopStrand s).2) v ↔
      (∀ j j', ∀ x ∈ v j, ∀ y ∈ v j', x.2 = y.2 → j = j') ∧
        ∀ j, ∀ x ∈ v j, x.2 ≠ 1 / 4 ∧ x.2 ≠ 3 / 4 := by
  have hp := Real.pi_pos
  constructor
  · refine fun h ↦ ⟨fun _ _ _ hx _ ↦ h.eq_of_vertex hx, fun j x hx ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩⟩
    · refine h.critical_ne_vertex (a := (0, 3 / 4)) ⟨by norm_num, by norm_num⟩
        ((loopStrand_critical_iff (by norm_num)).2 (.inr rfl)) hx ?_
      rw [h1, ← loopStrand_heights.2]
    · refine h.critical_ne_vertex (a := (0, 1 / 4)) ⟨by norm_num, by norm_num⟩
        ((loopStrand_critical_iff (by norm_num)).2 (.inl rfl)) hx ?_
      rw [h1, ← loopStrand_heights.1]
  · rintro ⟨h1, h2⟩
    refine .of_heights (fun i s _ ↦ (contDiff_snd.comp contDiff_loopStrand).contDiffAt)
      (fun i s _ h3 ↦ ?_) (fun i s _ h3 ↦ ?_)
      (fun a b hab ↦ (not_isDoublePoint_loopStrand a b hab).elim)
      (fun a b ha ha0 hb hb0 hab ↦ Prod.ext (Subsingleton.elim _ _) ?_)
      (fun _ b b' _ _ hb ↦ (not_isDoublePoint_loopStrand b b' hb).elim)
      (fun a a' _ _ ha ↦ (not_isDoublePoint_loopStrand a a' ha).elim) h1
      (fun a ha ha0 j x hx h3 ↦ ?_)
      fun a b hab ↦ (not_isDoublePoint_loopStrand a b hab).elim
    · rw [deriv_loopStrand_snd] at h3
      have h4 := (mul_eq_zero.1 (neg_eq_zero.1 (Prod.mk.inj h3).1)).resolve_left (by positivity)
      have h5 := (mul_eq_zero.1 (Prod.mk.inj h3).2).resolve_left (by positivity)
      simpa [h4, h5] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    · rw [deriv_loopStrand_snd] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
      have h5 : (fun r ↦ (deriv (fun t ↦ (loopStrand t).2) r).2) =
          fun r ↦ Real.pi / 2 * Real.cos (2 * Real.pi * r) :=
        funext fun r ↦ by rw [deriv_loopStrand_snd]
      have h6 : HasDerivAt (fun r ↦ Real.pi / 2 * Real.cos (2 * Real.pi * r))
          (Real.pi / 2 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi))) s := by
        simpa using (((hasDerivAt_id' s).const_mul (2 * Real.pi)).cos).const_mul (Real.pi / 2)
      rw [h5, h6.deriv]
      intro h7
      have h8 : Real.sin (2 * Real.pi * s) = 0 := by simpa [hp.ne'] using h7
      simpa [h4, h8] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    · rcases loopStrand_critical ha.1 ha0 with h3 | h3 <;>
        rcases loopStrand_critical hb.1 hb0 with h4 | h4 <;> rw [h3, h4] <;>
        rw [h3, h4] at hab <;> simp only [loopStrand_heights] at hab <;> norm_num at hab
    · rcases loopStrand_critical ha.1 ha0 with h4 | h4 <;> rw [h4] at h3 <;>
        simp only [loopStrand_heights] at h3
      · exact (h2 j x hx).2 h3.symm
      · exact (h2 j x hx).1 h3.symm

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vertical ribbon over the point `(3 / 4, y)` and, in a plane behind it, a coupon without
ribbons between the second coordinates `1 / 4` and `3 / 4`. -/
noncomputable def stripAndCoupon (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) (X : C) (f : 𝟙_ C ⟶ 𝟙_ C) :
    Diagram (Boundary.single (3 / 4, y) ⟨by norm_num, hy⟩ (1, 0) (by simp) X true)
      (Boundary.single (3 / 4, y) ⟨by norm_num, hy⟩ (1, 0) (by simp) X true) :=
  (vertical (3 / 4, y) ⟨by norm_num, hy⟩ (1, 0) (by simp) X true).union
    (floatingRect (A := ∅) (B := ∅) rfl rfl (1 / 4, 1 / 4, 1 / 3) (1 / 2) (1 / 3) (by norm_num)
      (by norm_num) (by norm_num [openCube, openSquare]) (by norm_num [openCube, openSquare]) f)
    (by
      rw [Set.disjoint_left]
      rintro p (hp | hp) (hp' | hp')
      · exact (mem_iUnion.1 hp').choose.elim0
      · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨c, q, -, h⟩ := mem_iUnion.1 hp'
        have h1 : (1 / 4 : ℝ) = 3 / 4 := congrArg Prod.fst h
        norm_num at h1
      · exact (mem_iUnion.1 hp).choose.elim0
      · exact (mem_iUnion.1 hp).choose.elim0)
    (union_empty _).symm (union_empty _).symm

/-- A round annulus between the heights `1 / 4` and `3 / 4` and, beside it, a coupon without ribbons
between the heights `h` and `h + 1 / 8`. -/
noncomputable def loopAndCoupon (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) (7 / 8)) (X : C)
    (f : 𝟙_ C ⟶ 𝟙_ C) : Diagram (∅ : Boundary C) ∅ :=
  (loop (A := ∅) (B := ∅) rfl rfl X true).union
    (floatingRect (A := ∅) (B := ∅) rfl rfl (1 / 4, 7 / 8, h) (1 / 16) (1 / 8) (by norm_num)
      (by norm_num) ⟨⟨by norm_num, by norm_num⟩, hh.1, by linarith [hh.2]⟩
      ⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [hh.1], by simp only; linarith [hh.2]⟩ f)
    (by
      rw [Set.disjoint_left]
      rintro p (hp | hp) (hp' | hp')
      · exact (mem_iUnion.1 hp').choose.elim0
      · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨c, q, -, h⟩ := mem_iUnion.1 hp'
        have h1 : (1 / 4 : ℝ) = 1 / 2 := congrArg Prod.fst h
        norm_num at h1
      · exact (mem_iUnion.1 hp).choose.elim0
      · exact (mem_iUnion.1 hp).choose.elim0)
    (union_empty _).symm (union_empty _).symm

end Published2.RibbonExamples
