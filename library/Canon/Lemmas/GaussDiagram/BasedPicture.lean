/-
Based Gauss diagrams as signed arrows on an oriented circle, up to homeomorphism.
-/
import Canon.Lemmas.GaussDiagram.Long.Code
import Canon.Lemmas.GaussDiagram.Picture

/-!
# Based Gauss diagrams as pictures

A based Gauss diagram is a Gauss diagram on one oriented circle with a basepoint, up to
orientation-preserving homeomorphisms of the circle that fix the basepoint.  The library records it
by numbering the ends of the arrows from the basepoint on.  This file shows that the two
descriptions agree.

## Main definition

* `GaussPicture.HasBasedGaussDiagram`: the record of a picture on the round circle with the
  basepoint `1`.

## Main results

* `GaussPicture.exists_hasBasedGaussDiagram`: every picture has a record.
* `BasedGaussDiagram.exists_picture`: every record comes from a picture.
* `GaussPicture.eq_iff_homeomorph`: two pictures have the same record exactly when an
  orientation-preserving homeomorphism that fixes the basepoint carries one to the other.
-/

open Checks.Chords Set

namespace GaussPicture

variable {S T : GaussPicture Circle} {D E : BasedGaussDiagram}

/-- The record `D` is the based Gauss diagram of the picture `S` on the round circle with the
basepoint `1`: the points of `D` lie at increasing angles between `0` and `2π`, and the arrows of
`S` join them as `D` says.

See more: cdm-vassiliev-book p.34 -/
def HasBasedGaussDiagram (S : GaussPicture Circle) (D : BasedGaussDiagram) : Prop :=
  ∃ θ : Fin (2 * D.arrows) → ℝ, StrictMono θ ∧ (∀ i, θ i ∈ Ioo 0 (2 * Real.pi)) ∧
    S.arrows = (fun i => (Circle.exp (θ i), Circle.exp (θ (D.partner i)), D.sign i)) ''
      {i | D.isHead i = false}

/-- Between two passages of the basepoint a point of the circle has one angle. -/
theorem eq_of_exp_eq {s t : ℝ} (hs : s ∈ Ioo 0 (2 * Real.pi)) (ht : t ∈ Ioo 0 (2 * Real.pi))
    (h : Circle.exp s = Circle.exp t) : s = t :=
  eq_of_exp_eq_of_mem_Ico (a := 0) (by simpa using Ioo_subset_Ico_self hs)
    (by simpa using Ioo_subset_Ico_self ht) h

/-- **Every picture has a record**, if the basepoint is not an end of an arrow. -/
theorem exists_hasBasedGaussDiagram (h : ∀ a ∈ S.arrows, a.1 ≠ 1 ∧ a.2.1 ≠ 1) :
    ∃ D, S.HasBasedGaussDiagram D := by
  have hθ (z : Circle) (hz : z ≠ 1) : ∃ t ∈ Ioo 0 (2 * Real.pi), Circle.exp t = z := by
    obtain ⟨t, ht, rfl⟩ := exists_exp_eq 0 z
    rw [zero_add] at ht
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2⟩, rfl⟩
    rintro rfl
    exact hz Circle.exp_zero
  let x (y : S.arrows × Bool) : Circle := bif y.2 then y.1.1.2.1 else y.1.1.1
  have hx (y) : x y ≠ 1 := by
    obtain ⟨a, b⟩ := y
    cases b
    · exact (h a a.2).1
    · exact (h a a.2).2
  have hxi : x.Injective := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h1
    have h2 (a b) : x (a, b) = a.1.1 ∨ x (a, b) = a.1.2.1 := by cases b <;> simp [x]
    obtain rfl := Subtype.ext (S.eq_of_mem _ a.2 _ a'.2 _ (h2 a b) (h1 ▸ h2 a' b'))
    have h3 := S.ne _ a.2
    cases b <;> cases b' <;> simp_all [x, eq_comm]
  choose w hw hwx using fun y => hθ _ (hx y)
  have := S.finite.to_subtype
  have hwi : w.Injective := fun y y' h1 => hxi (by rw [← hwx, ← hwx, h1])
  obtain ⟨D, f, hf, hD⟩ := BasedGaussDiagram.exists_isCodeOf hwi fun a : S.arrows => a.1.2.2
  refine ⟨D, w ∘ f, hf, fun i => hw _, ?_⟩
  have key (i) (hi : D.isHead i = false) :
      (Circle.exp (w (f i)), Circle.exp (w (f (D.partner i))), D.sign i) = (f i).1.1 := by
    rw [hwx, hwx, (hD i).2.1, ← (hD i).2.2]
    simp [x, (hD i).1.trans hi]
  refine Subset.antisymm (fun a ha => ?_) ?_
  · have h1 : D.isHead (f.symm (⟨a, ha⟩, false)) = false := by rw [← (hD _).1]; simp
    exact ⟨_, h1, (key _ h1).trans (by simp)⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact mem_of_eq_of_mem (key i hi) (f i).1.2

/-- Pictures with the same record are carried to each other. -/
theorem exists_homeomorph_of_hasBasedGaussDiagram (hS : S.HasBasedGaussDiagram D)
    (hT : T.HasBasedGaussDiagram D) :
    ∃ φ : Circle ≃ₜ Circle, IsIncreasing φ ∧ φ 1 = 1 ∧ IsCarriedTo φ S T := by
  obtain ⟨θ, hθ, h0, hS⟩ := hS
  obtain ⟨θ', hθ', h0', hT⟩ := hT
  have hturn {θ : Fin (2 * D.arrows) → ℝ} (hθ : StrictMono θ)
      (h0 : ∀ i, θ i ∈ Ioo 0 (2 * Real.pi)) : IsTurn (0 :: List.ofFn θ) := by
    refine ⟨List.pairwise_cons.2 ⟨?_, List.pairwise_ofFn.2 fun i j h => hθ h⟩, ?_⟩
    · simpa [List.mem_ofFn] using fun i => (h0 i).1
    · have h1 : ∀ x ∈ 0 :: List.ofFn θ, 0 ≤ x ∧ x < 2 * Real.pi := by
        simpa [List.mem_ofFn, Real.pi_pos] using fun i => ⟨(h0 i).1.le, (h0 i).2⟩
      exact fun x hx y hy => by linarith [(h1 x hx).2, (h1 y hy).1]
  obtain ⟨φ, hφ, h⟩ := (hturn hθ h0).exists_diffeomorph (hturn hθ' h0') (by simp)
  simp only [List.map_cons, Circle.exp_zero, List.map_ofFn, List.cons.injEq, List.ofFn_inj] at h
  refine ⟨φ.toHomeomorph, isIncreasing_of_preserves hφ, h.1, ?_⟩
  rw [IsCarriedTo, hS, hT, image_image]
  refine image_congr fun i _ => ?_
  have h1 := congrFun h.2
  simp only [Function.comp_apply] at h1
  simp only [← h1]
  rfl

/-- Two records of one picture have the same arrows at the same angles. -/
theorem exists_eq_of_isHead_eq_false {θ : Fin (2 * D.arrows) → ℝ} {θ' : Fin (2 * E.arrows) → ℝ}
    (h0 : ∀ i, θ i ∈ Ioo 0 (2 * Real.pi)) (h0' : ∀ i, θ' i ∈ Ioo 0 (2 * Real.pi))
    (h : (fun i => (Circle.exp (θ i), Circle.exp (θ (D.partner i)), D.sign i)) ''
        {i | D.isHead i = false} =
      (fun i => (Circle.exp (θ' i), Circle.exp (θ' (E.partner i)), E.sign i)) ''
        {i | E.isHead i = false}) {i : Fin (2 * D.arrows)} (hi : D.isHead i = false) :
    ∃ j, E.isHead j = false ∧ θ' j = θ i ∧ θ' (E.partner j) = θ (D.partner i) ∧
      E.sign j = D.sign i := by
  obtain ⟨j, hj, hij⟩ := h.le ⟨i, hi, rfl⟩
  simp only [Prod.mk.injEq] at hij
  exact ⟨j, hj, eq_of_exp_eq (h0' _) (h0 _) hij.1, eq_of_exp_eq (h0' _) (h0 _) hij.2.1, hij.2.2⟩

/-- A picture has one record. -/
theorem HasBasedGaussDiagram.unique (hD : S.HasBasedGaussDiagram D)
    (hE : S.HasBasedGaussDiagram E) : D = E := by
  obtain ⟨θ, hθ, h0, hS⟩ := hD
  obtain ⟨θ', hθ', h0', hS'⟩ := hE
  have key {i} := exists_eq_of_isHead_eq_false (i := i) h0 h0' (hS.symm.trans hS')
  have key' {i} := exists_eq_of_isHead_eq_false (i := i) h0' h0 (hS'.symm.trans hS)
  have hr : range θ = range θ' := by
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨i, rfl⟩
    · cases hi : D.isHead i
      · obtain ⟨j, -, h, -⟩ := key hi
        exact ⟨j, h⟩
      · obtain ⟨j, -, -, h, -⟩ := key (i := D.partner i) (by rw [D.isHead_partner, hi]; rfl)
        exact ⟨_, h.trans (congrArg θ (D.partner_partner i))⟩
    · cases hi : E.isHead i
      · obtain ⟨j, -, h, -⟩ := key' hi
        exact ⟨j, h⟩
      · obtain ⟨j, -, -, h, -⟩ := key' (i := E.partner i) (by rw [E.isHead_partner, hi]; rfl)
        exact ⟨_, h.trans (congrArg θ' (E.partner_partner i))⟩
  have hm : D.arrows = E.arrows := by
    have h1 := Nat.card_range_of_injective hθ.injective
    rw [hr, Nat.card_range_of_injective hθ'.injective, Nat.card_fin, Nat.card_fin] at h1
    omega
  obtain ⟨m, p, hd, s, hpp, hdp, hsp⟩ := D
  obtain ⟨m', p', hd', s', hpp', hdp', hsp'⟩ := E
  dsimp only at hm θ θ'
  subst hm
  obtain rfl : θ = θ' := (hθ.range_inj hθ').1 hr
  have htail {i} (hi : hd i = false) : hd' i = false ∧ p' i = p i ∧ s' i = s i := by
    obtain ⟨j, h1, h2, h3, h4⟩ := key hi
    obtain rfl := hθ.injective h2
    exact ⟨h1, hθ.injective h3, h4⟩
  have hhead {i} (hi : hd i = true) : hd' i = true ∧ p' i = p i ∧ s' i = s i := by
    obtain ⟨h1, h2, h3⟩ := htail (i := p i) (by rw [hdp, hi]; rfl)
    rw [hpp] at h2
    have h4 : p' i = p i := by rw [← hpp' (p i), h2]
    refine ⟨?_, h4, by rw [← hsp', h4, h3, hsp]⟩
    rw [← h4, hdp'] at h1
    simpa using h1
  obtain rfl : hd = hd' := funext fun i => by
    cases hi : hd i
    · exact (htail hi).1.symm
    · exact (hhead hi).1.symm
  obtain rfl : p = p' := funext fun i => by
    cases hi : hd i
    · exact (htail hi).2.1.symm
    · exact (hhead hi).2.1.symm
  obtain rfl : s = s' := funext fun i => by
    cases hi : hd i
    · exact (htail hi).2.2.symm
    · exact (hhead hi).2.2.symm
  rfl

/-- **Based Gauss diagrams are pictures up to orientation-preserving homeomorphism.**  Two pictures
on the round circle have the same record exactly when an orientation-preserving homeomorphism of the
circle that fixes the basepoint carries one to the other. -/
theorem eq_iff_homeomorph (hS : S.HasBasedGaussDiagram D) (hT : T.HasBasedGaussDiagram E) :
    D = E ↔ ∃ φ : Circle ≃ₜ Circle, IsIncreasing φ ∧ φ 1 = 1 ∧ IsCarriedTo φ S T := by
  refine ⟨fun h => exists_homeomorph_of_hasBasedGaussDiagram hS (h ▸ hT), ?_⟩
  rintro ⟨φ, ⟨F, hF, hm, hFe⟩, h1, h⟩
  obtain ⟨θ, hθ, h0, hS⟩ := hS
  have h2 := lift_add_two_pi hF hm hFe 0
  refine HasBasedGaussDiagram.unique ⟨fun i => F (θ i) - F 0, fun i j hij =>
    sub_lt_sub_right (hm (hθ hij)) _, fun i => ?_, ?_⟩ hT
  · have h3 := hm (h0 i).1
    have h4 := hm (h0 i).2
    rw [zero_add] at h2
    constructor <;> linarith
  · have hFe' (t) : Circle.exp (F t - F 0) = φ (Circle.exp t) := by
      rw [Circle.exp_sub, ← hFe, ← hFe, Circle.exp_zero, h1, div_one]
    rw [show T.arrows = _ from h, hS, image_image]
    simp only [hFe']

end GaussPicture

/-- **Every record comes from a picture.** -/
theorem BasedGaussDiagram.exists_picture (D : BasedGaussDiagram) :
    ∃ S : GaussPicture Circle, S.HasBasedGaussDiagram D := by
  let θ (i : Fin (2 * D.arrows)) : ℝ := (i + 1) / (2 * D.arrows + 1)
  have h0 (i) : θ i ∈ Ioo 0 (2 * Real.pi) := by
    have h1 : θ i < 1 := by
      rw [div_lt_one (by positivity)]
      exact add_lt_add_left (by exact_mod_cast i.2) _
    exact ⟨by positivity, by linarith [Real.pi_gt_three]⟩
  have hθ : StrictMono θ := fun i j h => by
    have h1 : (i : ℝ) < j := by exact_mod_cast h
    simp only [θ]
    gcongr
  have hi {i j} (h : Circle.exp (θ i) = Circle.exp (θ j)) : i = j :=
    hθ.injective (GaussPicture.eq_of_exp_eq (h0 i) (h0 j) h)
  refine ⟨⟨(fun i => (Circle.exp (θ i), Circle.exp (θ (D.partner i)), D.sign i)) ''
    {i | D.isHead i = false}, (toFinite _).image _, ?_, ?_⟩, θ, hθ, h0, rfl⟩
  · rintro _ ⟨i, -, rfl⟩ h
    have h1 := D.isHead_partner i
    rw [← hi h] at h1
    simp at h1
  · rintro _ ⟨i, hi', rfl⟩ _ ⟨j, hj, rfl⟩ p hp hp'
    suffices h : i = j by rw [h]
    have h1 := D.isHead_partner i
    have h2 := D.isHead_partner j
    rw [mem_ofPred_eq] at hi' hj
    rcases hp with rfl | rfl <;> rcases hp' with h | h <;> have h := hi h
    · exact h
    · simp_all
    · simp_all
    · rw [← D.partner_partner i, h, D.partner_partner]
