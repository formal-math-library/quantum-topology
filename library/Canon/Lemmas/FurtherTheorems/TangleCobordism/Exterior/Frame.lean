/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureCode
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Points
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Frame

/-!
# The code of a closed tangle

Let the tangle `T` be closed to a link by the mirror image of the tangle `T₀`, and let codes be
placed on the diagrams of `T` and `T₀`.  A code of the link is the union of the code of `T` and the
mirror image of the code of `T₀`.

## Main definitions

* `FurtherTheorems.TangleCobordism.closeFrame`: the link with a code of its diagram.
* `FurtherTheorems.TangleCobordism.exists_closureCode`: this code is the union of the two codes.
-/

open Set KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

open Diagram (planeDet)
open TangleB (proj det2 toDiagramSpace planeEquiv familyDomain)
open TangleB.RawPD (markPoint markDir)

/-- The determinant of two multiples of vectors. -/
theorem planeDet_smul_planeEquiv (r r' : ℝ) (v w : ℝ × ℝ) :
    planeDet (r • planeEquiv v) (r' • planeEquiv w) = r * r' * det2 v w := by
  rw [← map_smul, ← map_smul, TangleB.planeDet_planeEquiv]
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A set of darts with the next one of each of its darts has all darts at their crossings. -/
theorem mem_of_rot_mem {P : Diagram.PD} {S : Set P.Dart} (hS : ∀ d ∈ S, P.rot d ∈ S) {d e : P.Dart}
    (hd : d ∈ S) (h : d.1 = e.1) : e ∈ S := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := e
  obtain rfl : c = c' := h
  have h1 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide
  rcases h1 i j with rfl | rfl | rfl | rfl
  exacts [hd, hS _ hd, hS _ (hS _ hd), hS _ (hS _ (hS _ hd))]

variable {k l k₀ l₀ m m' : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}
  {P₀ P : TangleB.RawPD m m'} {o₀ : P₀.Orientation} {o : P.Orientation}
  {comp₀ : P₀.Dart → Fin k₀ ⊕ Fin l₀} {par₀ : P₀.Dart → ℝ} {comp : P.Dart → Fin k ⊕ Fin l}
  {par : P.Dart → ℝ} (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
  (hg₀ : T₀.HasGenericProjection) (hg : T.HasGenericProjection)

/-- The closed tangle with a code of its diagram. -/
noncomputable def closeFrame : Knot.Frame (diagramCode (closeDiagram h₀ h he hg₀ hg)) :=
  linkFrame (closeLink h₀ h he) (isProjectionOf_closeDiagram h₀ h he hg₀ hg)

/-- A dart at a crossing of `T` is a dart of the closed tangle. -/
theorem exists_innerDart (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) :
    ∃ e, dartPoint (closeFrame h₀ h he hg₀ hg) (.inl e) =
        innerPoint l₀ a b (comp (.inl x)) (par (.inl x)) ∧
      (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out e = o.out (.inl x) := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (innerPoint l₀ a b (comp (.inl x)) (par (.inl x)))
  have h1 : closeDiagram h₀ h he hg₀ hg i θ ∈ (closeDiagram h₀ h he hg₀ hg).crossings := by
    rw [closeDiagram_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain (.inl x)) hi,
      crossings_closeDiagram]
    exact mem_image_of_mem _ (Or.inl (hm.proj_markPoint_mem_crossings x))
  obtain ⟨e, h2, h3⟩ := exists_dartPoint_eq (closeFrame h₀ h he hg₀ hg) h1 (o.out (.inl x))
  exact ⟨e, h2.trans hi, h3⟩

/-- A dart at a crossing of `T₀`, run backwards, is a dart of the closed tangle. -/
theorem exists_outerDart (hm₀ : P₀.IsMarking o₀ T₀ comp₀ par₀) (x : P₀.Crossing × ZMod 4) :
    ∃ e, dartPoint (closeFrame h₀ h he hg₀ hg) (.inl e) =
        outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x)) ∧
      (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out e = !o₀.out (.inl x) := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x)))
  have h1 : closeDiagram h₀ h he hg₀ hg i θ ∈ (closeDiagram h₀ h he hg₀ hg).crossings := by
    rw [closeDiagram_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain (.inl x)) hi,
      crossings_closeDiagram]
    exact mem_image_of_mem _ (Or.inr (mem_image_of_mem _ (hm₀.proj_markPoint_mem_crossings x)))
  obtain ⟨e, h2, h3⟩ := exists_dartPoint_eq (closeFrame h₀ h he hg₀ hg) h1 (!o₀.out (.inl x))
  exact ⟨e, h2.trans hi, h3⟩

/-- The direction of a dart of `T` on the closed tangle. -/
theorem exists_innerDir (hm : P.IsMarking o T comp par) {x : P.Crossing × ZMod 4}
    {e : (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.Dart} {i : Fin (numCyc (closePerm l l₀ a b))}
    {θ : ℝ} (hi : circlePoint i θ = innerPoint l₀ a b (comp (.inl x)) (par (.inl x)))
    (ho : (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out e = o.out (.inl x)) :
    ∃ r > (0 : ℝ), (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.sgn e •
      deriv (closeDiagram h₀ h he hg₀ hg i) θ =
        r • planeEquiv (markDir o T comp par (.inl x)) := by
  obtain ⟨-, r, hr, h1⟩ :=
    closeLink_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain (.inl x)) hi
  refine ⟨r, hr, ?_⟩
  rw [h1, TangleB.RawPD.markDir_eq_smul, Diagram.PD.Orientation.sgn, ho, map_smul, smul_comm]

/-- The direction of a dart of `T₀` on the closed tangle. -/
theorem exists_outerDir (hm₀ : P₀.IsMarking o₀ T₀ comp₀ par₀) {x : P₀.Crossing × ZMod 4}
    {e : (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.Dart} {i : Fin (numCyc (closePerm l l₀ a b))}
    {θ : ℝ} (hi : circlePoint i θ = outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x)))
    (ho : (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out e = !o₀.out (.inl x)) :
    ∃ r > (0 : ℝ), (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.sgn e •
      deriv (closeDiagram h₀ h he hg₀ hg i) θ = r • planeEquiv (fderiv ℝ (outer T₀.height)
        (proj (markPoint T₀ comp₀ par₀ (.inl x))) (markDir o₀ T₀ comp₀ par₀ (.inl x))) := by
  obtain ⟨-, r, hr, h1⟩ :=
    closeLink_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain (.inl x)) hi
  refine ⟨-r, neg_pos.2 hr, ?_⟩
  rw [h1, TangleB.RawPD.markDir_eq_smul, Diagram.PD.Orientation.sgn, ho, map_smul, map_smul,
    smul_comm, neg_smul, ← smul_neg, ← neg_smul]
  refine congrArg _ (congrArg (· • _) ?_)
  cases o₀.out (.inl x) <;> simp

/-- The next dart at a crossing of `T` is the next one at the crossing of the closed tangle. -/
theorem eq_rot_innerDart (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4)
    {d e : (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.Dart}
    (hd : dartPoint (closeFrame h₀ h he hg₀ hg) (.inl d) =
      innerPoint l₀ a b (comp (.inl x)) (par (.inl x)))
    (hdo : (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out d = o.out (.inl x))
    (he' : dartPoint (closeFrame h₀ h he hg₀ hg) (.inl e) =
      innerPoint l₀ a b (comp (.inl (P.rot x))) (par (.inl (P.rot x))))
    (heo : (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out e = o.out (.inl (P.rot x))) :
    e = (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.rot d := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (innerPoint l₀ a b (comp (.inl x)) (par (.inl x)))
  obtain ⟨j, η, hj⟩ := exists_circlePoint_eq
    (innerPoint l₀ a b (comp (.inl (P.rot x))) (par (.inl (P.rot x))))
  refine eq_rot_of_dartPoint_eq (closeFrame h₀ h he hg₀ hg) (hd.trans hi.symm) (he'.trans hj.symm)
    ?_ ?_
  · show closeDiagram h₀ h he hg₀ hg i θ = closeDiagram h₀ h he hg₀ hg j η
    rw [closeDiagram_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain _) hi,
      closeDiagram_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain _) hj]
    exact congrArg _ (hm.proj_markPoint_rot x).symm
  · obtain ⟨r, hr, h1⟩ := exists_innerDir h₀ h he hg₀ hg hm hi hdo
    obtain ⟨r', hr', h2⟩ := exists_innerDir h₀ h he hg₀ hg hm hj heo
    refine lt_of_lt_of_eq ?_ (congrArg₂ planeDet h1 h2).symm
    rw [planeDet_smul_planeEquiv]
    exact mul_pos (mul_pos hr hr') (hm.det2_markDir_rot_pos hg x)

/-- The next dart at a crossing of `T₀` is the one before at the crossing of the closed tangle. -/
theorem eq_rot_outerDart (hm₀ : P₀.IsMarking o₀ T₀ comp₀ par₀) (x : P₀.Crossing × ZMod 4)
    {d e : (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.Dart}
    (hd : dartPoint (closeFrame h₀ h he hg₀ hg) (.inl d) =
      outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x)))
    (hdo : (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out d = !o₀.out (.inl x))
    (he' : dartPoint (closeFrame h₀ h he hg₀ hg) (.inl e) =
      outerPoint l a b (comp₀ (.inl (P₀.rot x))) (par₀ (.inl (P₀.rot x))))
    (heo : (diagramCode (closeDiagram h₀ h he hg₀ hg)).2.out e = !o₀.out (.inl (P₀.rot x))) :
    d = (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.rot e := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x)))
  obtain ⟨j, η, hj⟩ := exists_circlePoint_eq
    (outerPoint l a b (comp₀ (.inl (P₀.rot x))) (par₀ (.inl (P₀.rot x))))
  refine eq_rot_of_dartPoint_eq (closeFrame h₀ h he hg₀ hg) (he'.trans hj.symm) (hd.trans hi.symm)
    ?_ ?_
  · show closeDiagram h₀ h he hg₀ hg j η = closeDiagram h₀ h he hg₀ hg i θ
    rw [closeDiagram_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain _) hi,
      closeDiagram_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain _) hj]
    exact congrArg _ (congrArg _ (hm₀.proj_markPoint_rot x))
  · obtain ⟨r, hr, h1⟩ := exists_outerDir h₀ h he hg₀ hg hm₀ hi hdo
    obtain ⟨r', hr', h2⟩ := exists_outerDir h₀ h he hg₀ hg hm₀ hj heo
    refine lt_of_lt_of_eq ?_ (congrArg₂ planeDet h2 h1).symm
    rw [planeDet_smul_planeEquiv, hm₀.proj_markPoint_rot, det2_map]
    refine mul_pos (mul_pos hr' hr) (mul_pos_of_neg_of_neg
      (det2_fderiv_outer_neg T₀.height_pos (curve_fst_pos h₀ (hm₀.par_mem_familyDomain _))) ?_)
    rw [TangleB.det2_antisymm]
    exact neg_lt_zero.2 (hm₀.det2_markDir_rot_pos hg₀ x)

/-- The strand in front at a crossing of `T` is in front at the crossing of the closed tangle. -/
theorem isOver_innerDart (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4)
    {d : (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.Dart}
    (hd : dartPoint (closeFrame h₀ h he hg₀ hg) (.inl d) =
      innerPoint l₀ a b (comp (.inl x)) (par (.inl x)))
    (hr : dartPoint (closeFrame h₀ h he hg₀ hg)
        (.inl ((diagramCode (closeDiagram h₀ h he hg₀ hg)).1.rot d)) =
      innerPoint l₀ a b (comp (.inl (P.rot x))) (par (.inl (P.rot x)))) :
    (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.isOver d = P.isOver x := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (innerPoint l₀ a b (comp (.inl x)) (par (.inl x)))
  obtain ⟨j, η, hj⟩ := exists_circlePoint_eq
    (innerPoint l₀ a b (comp (.inl (P.rot x))) (par (.inl (P.rot x))))
  refine Bool.eq_iff_iff.2 ((isOver_iff_of_dartPoint_eq (closeFrame h₀ h he hg₀ hg)
    (hd.trans hi.symm) (hr.trans hj.symm)).trans ?_)
  show closeLink h₀ h he j η 2 < closeLink h₀ h he i θ 2 ↔ _
  rw [hm.isOver_iff_lt,
    (closeLink_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain _) hi).1,
    (closeLink_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain _) hj).1]
  exact neg_lt_neg_iff

/-- The strand in front at a crossing of `T₀` is in front at the crossing of the closed tangle. -/
theorem isOver_outerDart (hm₀ : P₀.IsMarking o₀ T₀ comp₀ par₀) (x : P₀.Crossing × ZMod 4)
    {d : (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.Dart}
    (hd : dartPoint (closeFrame h₀ h he hg₀ hg) (.inl d) =
      outerPoint l a b (comp₀ (.inl (P₀.rot x))) (par₀ (.inl (P₀.rot x))))
    (hr : dartPoint (closeFrame h₀ h he hg₀ hg)
        (.inl ((diagramCode (closeDiagram h₀ h he hg₀ hg)).1.rot d)) =
      outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x))) :
    (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.isOver d = P₀.isOver (P₀.rot x) := by
  obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq
    (outerPoint l a b (comp₀ (.inl (P₀.rot x))) (par₀ (.inl (P₀.rot x))))
  obtain ⟨j, η, hj⟩ := exists_circlePoint_eq (outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x)))
  refine Bool.eq_iff_iff.2 ((isOver_iff_of_dartPoint_eq (closeFrame h₀ h he hg₀ hg)
    (hd.trans hi.symm) (hr.trans hj.symm)).trans ?_)
  show closeLink h₀ h he j η 2 < closeLink h₀ h he i θ 2 ↔ _
  have h1 : P₀.rot (P₀.rot x) = P₀.opp x :=
    Prod.ext rfl (by show x.2 + 1 + 1 = x.2 + 2; ring)
  rw [hm₀.isOver_iff_lt, h1, hm₀.markPoint_opp,
    (closeLink_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain _) hi).1,
    (closeLink_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain _) hj).1]
  exact neg_lt_neg_iff

/-- A code of the closed tangle is the union of the code of `T` and the mirror image of the code of
`T₀`, with the darts at the places of the points of `T` and of `T₀`. -/
theorem exists_closureCode {P₀ P : TangleB.PD m m'} {o₀ : P₀.Orientation} {o : P.Orientation}
    {comp₀ : P₀.Dart → Fin k₀ ⊕ Fin l₀} {par₀ : P₀.Dart → ℝ} {comp : P.Dart → Fin k ⊕ Fin l}
    {par : P.Dart → ℝ} (hm₀ : P₀.IsMarking o₀ T₀ comp₀ par₀) (hm : P.IsMarking o T comp par) :
    ∃ C : ClosureCode o₀ o (diagramCode (closeDiagram h₀ h he hg₀ hg)),
      (∀ x, dartPoint (closeFrame h₀ h he hg₀ hg) (.inl (C.dart₀ x)) =
          outerPoint l a b (comp₀ (.inl x)) (par₀ (.inl x))) ∧
        ∀ x, dartPoint (closeFrame h₀ h he hg₀ hg) (.inl (C.dart₁ x)) =
          innerPoint l₀ a b (comp (.inl x)) (par (.inl x)) := by
  have hm₀ : TangleB.RawPD.IsMarking P₀.toRaw o₀.toRaw T₀ comp₀ par₀ := hm₀
  have hm : TangleB.RawPD.IsMarking P.toRaw o.toRaw T comp par := hm
  choose f₀ h1 h2 using exists_outerDart h₀ h he hg₀ hg hm₀
  choose f h3 h4 using exists_innerDart h₀ h he hg₀ hg hm
  have h5 : ∀ x, f₀ x = (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.rot (f₀ (P₀.toRaw.rot x)) :=
    fun x => eq_rot_outerDart h₀ h he hg₀ hg hm₀ x (h1 _) (h2 _) (h1 _) (h2 _)
  have h6 : ∀ x, f (P.toRaw.rot x) = (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.rot (f x) :=
    fun x => eq_rot_innerDart h₀ h he hg₀ hg hm x (h3 _) (h4 _) (h3 _) (h4 _)
  have h7 : ∀ x, (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.isOver (f₀ x) =
      P₀.toRaw.isOver x := by
    intro x
    have e : x = P₀.toRaw.rot (x.1, x.2 - 1) := Prod.ext rfl (sub_add_cancel x.2 1).symm
    rw [e]
    exact isOver_outerDart h₀ h he hg₀ hg hm₀ _ (h1 _) (by rw [← h5]; exact h1 _)
  have h8 : ∀ x, (diagramCode (closeDiagram h₀ h he hg₀ hg)).1.isOver (f x) = P.toRaw.isOver x :=
    fun x => isOver_innerDart h₀ h he hg₀ hg hm x (h3 _) (by rw [← h6]; exact h3 _)
  have h9 : Function.Injective (Sum.elim f₀ f) := by
    have hd₀ := fun x => hm₀.par_mem_familyDomain (.inl x)
    have hd := fun x => hm.par_mem_familyDomain (.inl x)
    rintro (x | x) (y | y) e
    · have e : f₀ x = f₀ y := e
      obtain ⟨h9, h10⟩ := outerPoint_injective (hd₀ x) (hd₀ y) (by rw [← h1, ← h1, e])
      have h11 := hm₀.eq_of_markPoint_eq (d := .inl x) (d' := .inl y)
        ((T₀.curve_eq_of_sameParam h10).trans (by rw [h9]; rfl))
        (Bool.not_inj ((h2 x).symm.trans ((congrArg _ e).trans (h2 y))))
      exact congrArg Sum.inl (Sum.inl.inj h11)
    · have e : f₀ x = f y := e
      exact absurd (by rw [← h1, ← h3, e]) (innerPoint_ne_outerPoint (hd y) (hd₀ x))
    · have e : f x = f₀ y := e
      exact absurd (by rw [← h1, ← h3, e]) (innerPoint_ne_outerPoint (hd x) (hd₀ y))
    · have e : f x = f y := e
      obtain ⟨h9, h10⟩ := innerPoint_injective (hd x) (hd y) (by rw [← h3, ← h3, e])
      have h11 := hm.eq_of_markPoint_eq (d := .inl x) (d' := .inl y)
        ((T.curve_eq_of_sameParam h10).trans (by rw [h9]; rfl))
        ((h4 x).symm.trans ((congrArg _ e).trans (h4 y)))
      exact congrArg Sum.inr (Sum.inl.inj h11)
  have h10 : Function.Surjective (Sum.elim f₀ f) := by
    intro e
    obtain ⟨i, θ, hi⟩ := exists_circlePoint_eq (dartPoint (closeFrame h₀ h he hg₀ hg) (.inl e))
    have h10 : closeDiagram h₀ h he hg₀ hg i θ ∈ (closeDiagram h₀ h he hg₀ hg).crossings :=
      (circlePoint_mem_range_iff (closeFrame h₀ h he hg₀ hg)).1 ⟨.inl e, hi.symm⟩
    rw [crossings_closeDiagram] at h10
    obtain ⟨_, h10 | ⟨q, h10, rfl⟩, hq⟩ := h10
    · obtain ⟨c, -, rfl⟩ := hm.2.2.2.2.2.1.surjOn h10
      obtain ⟨j, η, hj⟩ := exists_circlePoint_eq
        (innerPoint l₀ a b (comp (.inl (c, 0))) (par (.inl (c, 0))))
      have h11 := fst_eq_of_dartPoint_eq (closeFrame h₀ h he hg₀ hg) ((h3 (c, 0)).trans hj.symm)
        hi.symm ((closeDiagram_innerPoint h₀ h he hg₀ hg (hm.par_mem_familyDomain _) hj).trans hq)
      obtain ⟨x, rfl⟩ := mem_of_rot_mem (S := range f) (by
        rintro _ ⟨x, rfl⟩
        exact ⟨_, h6 x⟩) ⟨(c, 0), rfl⟩ h11
      exact ⟨.inr x, rfl⟩
    · obtain ⟨c, -, rfl⟩ := hm₀.2.2.2.2.2.1.surjOn h10
      obtain ⟨j, η, hj⟩ := exists_circlePoint_eq
        (outerPoint l a b (comp₀ (.inl (c, 0))) (par₀ (.inl (c, 0))))
      have h11 := fst_eq_of_dartPoint_eq (closeFrame h₀ h he hg₀ hg) ((h1 (c, 0)).trans hj.symm)
        hi.symm ((closeDiagram_outerPoint h₀ h he hg₀ hg (hm₀.par_mem_familyDomain _) hj).trans hq)
      obtain ⟨x, rfl⟩ := mem_of_rot_mem (S := range f₀) (by
        rintro _ ⟨x, rfl⟩
        refine ⟨(x.1, x.2 - 1), (h5 _).trans ?_⟩
        exact congrArg _ (congrArg f₀ (Prod.ext rfl (sub_add_cancel x.2 1)))) ⟨(c, 0), rfl⟩ h11
      exact ⟨.inl x, rfl⟩
  exact ⟨{
    dart₀ := f₀
    dart₁ := f
    bijective := ⟨h9, h10⟩
    rot₀ := fun c i => (h5 (c, i)).symm
    rot₁ := fun c i => h6 (c, i)
    out₀ := h2
    out₁ := h4
    isOver₀ := h7
    isOver₁ := h8 }, h1, h3⟩

end FurtherTheorems.TangleCobordism
