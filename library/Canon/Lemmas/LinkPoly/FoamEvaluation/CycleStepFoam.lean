/-
The foam of a step round a cycle.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepData
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFoam

/-!
# Cycle step foams

Walls over the two webs and the cone over the cycle make up the foam of a cycle step.  It does not
lie in space: at a side of the cycle the membrane counts as lying on the inner side, wherever the
centre is.  So the cyclic orders are those of the right-hand rule for points above the inner
sides of the sides, in place of the centre.

* `GlFoam.cycleApex`, `GlFoam.cycleNext`: the triangles as the orders read them, and the orders.
* `GlFoam.IsCycleStep.foam`: the foam.
* `GlFoam.IsCycleStep.rightHand`: it follows the right hand at the bindings that leave the planes.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  {left : Bool}

/-- A point on the inner side of a side of the cycle. -/
def innerPoint (P : Fin n → ℝ × ℝ) (left : Bool) (k : Fin n) : ℝ × ℝ :=
  P k + innerSign left • (-(P (k + 1) - P k).2, (P (k + 1) - P k).1)

/-- The inner point of a side is on its inner side. -/
theorem isInner_innerPoint (P : Fin n → ℝ × ℝ) (left : Bool) {k : Fin n}
    (hne : P (k + 1) ≠ P k) : IsInner P left (innerPoint P left k) k := by
  have hs : innerSign left * innerSign left = 1 := by
    simp only [innerSign]
    split_ifs <;> norm_num
  have hv : 0 < (P (k + 1) - P k).1 * (P (k + 1) - P k).1 +
      (P (k + 1) - P k).2 * (P (k + 1) - P k).2 := by
    by_contra hle
    refine hne (sub_eq_zero.1 (Prod.ext ?_ ?_)) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      nlinarith [mul_self_nonneg (P (k + 1) - P k).1, mul_self_nonneg (P (k + 1) - P k).2]
  have e : innerSign left * det2 (P (k + 1) - P k) (innerPoint P left k - P k) =
      innerSign left * innerSign left * ((P (k + 1) - P k).1 * (P (k + 1) - P k).1 +
        (P (k + 1) - P k).2 * (P (k + 1) - P k).2) := by
    simp only [innerPoint, add_sub_cancel_left, det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [IsInner, e, hs, one_mul]
  exact hv

omit [NeZero n] in
/-- Different places in the membrane are different triangles. -/
theorem polygonMembrane_injective : Function.Injective (polygonMembrane (n := n) Γ Γ') :=
  (Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)

open Classical in
/-- The triangles as the cyclic orders read them: a triangle of the membrane has its third corner
above the inner side of its side of the cycle. -/
noncomputable def cycleApex (Γ Γ' : PlaneWeb) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) (left : Bool)
    (t : Fin (polygonSize Γ Γ' n)) : Fin 3 → (ℝ × ℝ) × ℝ :=
  if h : ∃ k, t = polygonMembrane Γ Γ' k then
    Function.update (polygonVertex Γ Γ' P C t) 2 (innerPoint P left h.choose, 2 / 3)
  else polygonVertex Γ Γ' P C t

open Classical in
/-- The cyclic orders of a cycle step: by the right hand for the moved corners at the bindings,
trivial elsewhere. -/
noncomputable def cycleNext (Γ Γ' : PlaneWeb) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) (left : Bool)
    (s : Fin (polygonSize Γ Γ' n) × Fin 3) : Fin (polygonSize Γ Γ' n) × Fin 3 :=
  if IsBinding (polygonVertex Γ Γ' P C) s then rightHandNext (cycleApex Γ Γ' P C left) s else s

/-- The first two corners are not moved. -/
theorem cycleApex_rim (t : Fin (polygonSize Γ Γ' n)) {j : Fin 3} (hj : j ≠ 2) :
    cycleApex Γ Γ' P C left t j = polygonVertex Γ Γ' P C t j := by
  unfold cycleApex
  split_ifs
  · exact Function.update_of_ne hj _ _
  · rfl

/-- A wall is not moved. -/
theorem cycleApex_wall {t : Fin (polygonSize Γ Γ' n)} (h : ∀ k, t ≠ polygonMembrane Γ Γ' k) :
    cycleApex Γ Γ' P C left t = polygonVertex Γ Γ' P C t :=
  dif_neg fun ⟨k, hk⟩ => h k hk

/-- The moved corner of a triangle of the membrane. -/
theorem cycleApex_membrane (k : Fin n) :
    cycleApex Γ Γ' P C left (polygonMembrane Γ Γ' k) 2 = (innerPoint P left k, 2 / 3) := by
  have h : ∃ j, polygonMembrane Γ Γ' k = polygonMembrane Γ Γ' j := ⟨k, rfl⟩
  rw [cycleApex, dif_pos h, Function.update_self, ← polygonMembrane_injective h.choose_spec]

/-- The ends of a rim are in one of the planes `z = 0`, `z = 1 / 2`, `z = 1`. -/
theorem rim_level (t : Fin (polygonSize Γ Γ' n)) {j : Fin 3} (hj : j ≠ 2) :
    (polygonVertex Γ Γ' P C t j).2 ≠ 2 / 3 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, i⟩, rfl⟩ | ⟨⟨e, i⟩, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] <;>
      (try rcases fin4_eq i with rfl | rfl | rfl | rfl) <;> simp <;> norm_num

/-- The third corner of a wall at an edge of the middle plane. -/
theorem wall_apex {x : Fin (polygonSize Γ Γ' n)} (hwall : ∀ k, x ≠ polygonMembrane Γ Γ' k)
    {p q : ℝ × ℝ}
    (he : edge (polygonVertex Γ Γ' P C) (x, 0) = s((p, (1 / 2 : ℝ)), (q, 1 / 2))) :
    polygonVertex Γ Γ' P C x 2 = ((1 / 2 : ℝ) • (p + q), 1 / 4) ∨
      polygonVertex Γ Γ' P C x 2 = ((1 / 2 : ℝ) • (p + q), 3 / 4) := by
  have he' := Sym2.eq_iff.1 he
  simp only [tail, head, zero_add] at he'
  rcases polygonTriangle_cases Γ Γ' x with ⟨⟨e, i⟩, rfl⟩ | ⟨⟨e, i⟩, rfl⟩ | ⟨i, rfl⟩
  · simp only [polygonLower_vertices] at he' ⊢
    refine Or.inl (Prod.ext ?_ (by norm_num))
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp at he'
    rcases he' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp [e₁, e₂, add_comm]
  · simp only [polygonUpper_vertices] at he' ⊢
    refine Or.inr (Prod.ext ?_ (by norm_num))
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp at he'
    rcases he' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp [e₁, e₂, add_comm]
  · exact absurd rfl (hwall i)

/-- Two equal vectors are in no cyclic order with a third. -/
theorem RightHandOrder.ne {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) : u ≠ v := by
  rintro rfl
  have h0 : det3 d u u = 0 := by simp only [det3]; ring
  have hs : det3 d w u = -det3 d u w := by simp only [det3]; ring
  simp only [RightHandOrder, h0, hs, lt_self_iff_false, false_and, and_false, false_or,
    or_false] at h
  linarith [h.1, h.2]

namespace IsFlowStep

variable (h : IsFlowStep Γ Γ' m P C) (left : Bool)
include h

/-- The moved triangles have three different corners. -/
theorem cycleApex_injective (t : Fin (polygonSize Γ Γ' n)) :
    Function.Injective (cycleApex Γ Γ' P C left t) := by
  by_cases hm : ∃ k, t = polygonMembrane Γ Γ' k
  · obtain ⟨k, rfl⟩ := hm
    have n01 := h.isFanTriangulation.tail_ne_head (polygonMembrane Γ Γ' k)
    have n2 : ∀ j : Fin 3, j ≠ 2 → polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' k) j ≠
        (innerPoint P left k, 2 / 3) := fun j hj e => rim_level _ hj (congrArg Prod.snd e)
    intro i j e
    obtain rfl | hi : i = 2 ∨ i ≠ 2 := em _
    · obtain rfl | hj : j = 2 ∨ j ≠ 2 := em _
      · rfl
      · rw [cycleApex_membrane, cycleApex_rim _ hj] at e
        exact absurd e.symm (n2 j hj)
    · obtain rfl | hj : j = 2 ∨ j ≠ 2 := em _
      · rw [cycleApex_membrane, cycleApex_rim _ hi] at e
        exact absurd e (n2 i hi)
      · rw [cycleApex_rim _ hi, cycleApex_rim _ hj] at e
        exact h.vertex_injective _ e
  · rw [cycleApex_wall fun k e => hm ⟨k, e⟩]
    exact h.vertex_injective t

/-- Moving corners changes no edge of a rim and the sides along it. -/
theorem sidesAlong_cycleApex (t : Fin (polygonSize Γ Γ' n)) :
    sidesAlong (cycleApex Γ Γ' P C left) (t, 0) =
      sidesAlong (polygonVertex Γ Γ' P C) (t, 0) := by
  have he : ∀ u, edge (cycleApex Γ Γ' P C left) (u, 0) = edge (polygonVertex Γ Γ' P C) (u, 0) :=
    fun u => by
      simp only [edge, tail, head, zero_add, cycleApex_rim u (show (0 : Fin 3) ≠ 2 by decide),
        cycleApex_rim u (show (1 : Fin 3) ≠ 2 by decide)]
  ext ⟨u, k⟩
  by_cases hk : k = 0
  · subst hk
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, he]
  · simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, he]
    by_cases hm : ∃ i, u = polygonMembrane Γ Γ' i
    · obtain ⟨i, rfl⟩ := hm
      constructor <;> intro e
      · have hmem : (innerPoint P left i, (2 / 3 : ℝ)) ∈
            edge (polygonVertex Γ Γ' P C) (t, 0) := by
          rw [← e]
          obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
          all_goals simp [edge, tail, head, cycleApex_membrane]
        rcases Sym2.mem_iff.1 hmem with e' | e'
        · exact absurd (congrArg Prod.snd e').symm (rim_level t (show (0 : Fin 3) ≠ 2 by decide))
        · exact absurd (congrArg Prod.snd e').symm (rim_level t (show (1 : Fin 3) ≠ 2 by decide))
      · exact absurd ((h.isFanTriangulation.mem_sidesAlong_rim t (_, k)).1
          (by simpa [sidesAlong] using e)).1 hk
    · simp only [edge, tail, head, cycleApex_wall fun i e => hm ⟨i, e⟩]

/-- Three sides at a rim are in a right-hand order also for the moved corners. -/
theorem cycle_three {a b c : Fin (polygonSize Γ Γ' n) × Fin 3}
    (h3 : RightHandThree (polygonVertex Γ Γ' P C) (polygonLabel Γ Γ' n m) a b c)
    (ha : a.2 = 0) (hb : b.2 = 0) (hc : c.2 = 0) :
    RightHandThree (cycleApex Γ Γ' P C left) (polygonLabel Γ Γ' n m) a b c ∨
      RightHandThree (cycleApex Γ Γ' P C left) (polygonLabel Γ Γ' n m) a c b := by
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  obtain ⟨c, k⟩ := c
  obtain rfl : i = 0 := ha
  obtain rfl : j = 0 := hb
  obtain rfl : k = 0 := hc
  have ht : ∀ x, tail (cycleApex Γ Γ' P C left) (x, 0) = tail (polygonVertex Γ Γ' P C) (x, 0) ∧
      head (cycleApex Γ Γ' P C left) (x, 0) = head (polygonVertex Γ Γ' P C) (x, 0) := fun x =>
    ⟨cycleApex_rim x (show (0 : Fin 3) ≠ 2 by decide),
      cycleApex_rim x (show (1 : Fin 3) ≠ 2 by decide)⟩
  suffices key : RightHandOrder
      (tail (polygonVertex Γ Γ' P C) (a, 0) - head (polygonVertex Γ Γ' P C) (a, 0))
      (cycleApex Γ Γ' P C left a 2 - head (polygonVertex Γ Γ' P C) (a, 0))
      (cycleApex Γ Γ' P C left b 2 - head (polygonVertex Γ Γ' P C) (a, 0))
      (cycleApex Γ Γ' P C left c 2 - head (polygonVertex Γ Γ' P C) (a, 0)) ∨ RightHandOrder
      (tail (polygonVertex Γ Γ' P C) (a, 0) - head (polygonVertex Γ Γ' P C) (a, 0))
      (cycleApex Γ Γ' P C left a 2 - head (polygonVertex Γ Γ' P C) (a, 0))
      (cycleApex Γ Γ' P C left c 2 - head (polygonVertex Γ Γ' P C) (a, 0))
      (cycleApex Γ Γ' P C left b 2 - head (polygonVertex Γ Γ' P C) (a, 0)) by
    have hs : sidesAlong (cycleApex Γ Γ' P C left) (a, 0) = {(a, 0), (b, 0), (c, 0)} :=
      (h.sidesAlong_cycleApex left a).trans h3.sides
    refine key.imp (fun o => ⟨hs, h3.ne_ab, h3.ne_bc, h3.ne_ac, ?_, ?_, ?_, ?_, h3.flow, ?_⟩)
      fun o => ⟨hs.trans (by ext; simp; tauto), h3.ne_ac, h3.ne_bc.symm, h3.ne_ab, ?_, ?_, ?_, ?_,
        h3.flow.trans (add_comm _ _), ?_⟩
    all_goals simp only [(ht _).1, (ht _).2]
    all_goals first
      | exact h3.tail_b | exact h3.head_b | exact h3.tail_c | exact h3.head_c | exact o
  by_cases hm : ∃ k, a = polygonMembrane Γ Γ' k ∨ b = polygonMembrane Γ Γ' k ∨
      c = polygonMembrane Γ Γ' k
  swap
  · push Not at hm
    rw [cycleApex_wall fun k => (hm k).1, cycleApex_wall fun k => (hm k).2.1,
      cycleApex_wall fun k => (hm k).2.2]
    exact Or.inl h3.order
  obtain ⟨k, hk⟩ := hm
  have hmem : ∀ x, x = a ∨ x = b ∨ x = c →
      edge (polygonVertex Γ Γ' P C) (x, 0) = edge (polygonVertex Γ Γ' P C) (a, 0) := fun x hx => by
    have : (x, (0 : Fin 3)) ∈ sidesAlong (polygonVertex Γ Γ' P C) (a, 0) := by
      rw [h3.sides]
      rcases hx with rfl | rfl | rfl <;> simp
    simpa [sidesAlong] using this
  obtain ⟨x, hx, rfl⟩ : ∃ x, (x = a ∨ x = b ∨ x = c) ∧ x = polygonMembrane Γ Γ' k :=
    hk.elim (fun e => ⟨a, Or.inl rfl, e⟩) fun hk => hk.elim
      (fun e => ⟨b, Or.inr (Or.inl rfl), e⟩) fun e => ⟨c, Or.inr (Or.inr rfl), e⟩
  obtain ⟨p, q, hp, hq, hside⟩ : ∃ p q : ℝ × ℝ,
      head (polygonVertex Γ Γ' P C) (a, 0) = (p, 1 / 2) ∧
      tail (polygonVertex Γ Γ' P C) (a, 0) = (q, 1 / 2) ∧ s(P k, P (k + 1)) = s(p, q) := by
    have e := (hmem _ hx).symm
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp only [tail, head, zero_add, polygonMembrane_vertices] at e₁ e₂
    · exact ⟨_, _, e₂, e₁, Sym2.eq_swap⟩
    · exact ⟨_, _, e₂, e₁, rfl⟩
  set L : (ℝ × ℝ) × ℝ := ((1 / 2 : ℝ) • (p + q), 1 / 4) with hL
  set U : (ℝ × ℝ) × ℝ := ((1 / 2 : ℝ) • (p + q), 3 / 4) with hU
  set M : (ℝ × ℝ) × ℝ := (innerPoint P left k, 2 / 3) with hM
  have hedge : ∀ y, y = a ∨ y = b ∨ y = c →
      edge (polygonVertex Γ Γ' P C) (y, 0) = s((p, (1 / 2 : ℝ)), (q, 1 / 2)) := fun y hy =>
    (hmem y hy).trans (by rw [edge, hp, hq, Sym2.eq_swap])
  have hcases : ∀ y, y = a ∨ y = b ∨ y = c → cycleApex Γ Γ' P C left y 2 = M ∧
      y = polygonMembrane Γ Γ' k ∨ (cycleApex Γ Γ' P C left y 2 = L ∨
        cycleApex Γ Γ' P C left y 2 = U) ∧ cycleApex Γ Γ' P C left y 2 =
          polygonVertex Γ Γ' P C y 2 := by
    intro y hy
    by_cases hw : ∃ i, y = polygonMembrane Γ Γ' i
    · obtain ⟨i, rfl⟩ := hw
      obtain rfl : i = k := by
        refine h.side_inj ?_
        have e := (hmem _ hy).trans (hmem _ hx).symm
        have := congrArg (Sym2.map Prod.fst) e
        simpa [edge, tail, head, polygonMembrane_vertices] using this
      exact Or.inl ⟨cycleApex_membrane i, rfl⟩
    · have hwall : ∀ i, y ≠ polygonMembrane Γ Γ' i := fun i e => hw ⟨i, e⟩
      rw [cycleApex_wall hwall]
      exact Or.inr ⟨wall_apex hwall (hedge y hy), rfl⟩
  have hdet : det2 (q - p) (innerPoint P left k - p) ≠ 0 := by
    have hne : det2 (P (k + 1) - P k) (innerPoint P left k - P k) ≠ 0 := by
      have := isInner_innerPoint P left (h.succ_ne k).1
      intro e
      simp [IsInner, e] at this
    rcases Sym2.eq_iff.1 hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · intro e
      apply hne
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at e ⊢
      linarith
  have key : RightHandOrder ((q, (1 / 2 : ℝ)) - (p, 1 / 2)) (L - (p, 1 / 2)) (U - (p, 1 / 2))
      (M - (p, 1 / 2)) ∨ RightHandOrder ((q, (1 / 2 : ℝ)) - (p, 1 / 2)) (L - (p, 1 / 2))
      (M - (p, 1 / 2)) (U - (p, 1 / 2)) := by
    have k₀ : ((q, (1 / 2 : ℝ)) - (p, 1 / 2) : (ℝ × ℝ) × ℝ) = (q - p, 0) := by simp
    have k₁ : L - (p, 1 / 2) = ((1 / 2 : ℝ) • (q - p), -(1 / 4)) := by
      rw [hL]; ext <;> simp <;> ring
    have k₂ : U - (p, 1 / 2) = ((1 / 2 : ℝ) • (q - p), 1 / 4) := by
      rw [hU]; ext <;> simp <;> ring
    have k₃ : M - (p, 1 / 2) = (innerPoint P left k - p, 1 / 6) := by
      rw [hM, Prod.mk_sub_mk]
      norm_num
    rw [k₀, k₁, k₂, k₃]
    rcases hdet.lt_or_gt with hd | hd
    exacts [Or.inl (rightHandOrder_right hd _), Or.inr (rightHandOrder_left hd _)]
  -- the three corners are the lower, the upper and the moved one
  have nab : (a : Fin (polygonSize Γ Γ' n)) ≠ b := fun e => h3.ne_ab (by rw [e])
  have nbc : (b : Fin (polygonSize Γ Γ' n)) ≠ c := fun e => h3.ne_bc (by rw [e])
  have nac : (a : Fin (polygonSize Γ Γ' n)) ≠ c := fun e => h3.ne_ac (by rw [e])
  have o := h3.order
  simp only [zero_add] at o ⊢
  have vab : polygonVertex Γ Γ' P C a 2 ≠ polygonVertex Γ Γ' P C b 2 := fun e =>
    o.ne (by rw [e])
  have vbc : polygonVertex Γ Γ' P C b 2 ≠ polygonVertex Γ Γ' P C c 2 := fun e =>
    o.rotate.ne (by rw [e])
  have vac : polygonVertex Γ Γ' P C a 2 ≠ polygonVertex Γ Γ' P C c 2 := fun e =>
    o.rotate.rotate.ne (by rw [e])
  rw [hp, hq]
  rcases hcases a (Or.inl rfl) with ⟨ea, ea'⟩ | ⟨ea | ea, ea'⟩ <;>
    rcases hcases b (Or.inr (Or.inl rfl)) with ⟨eb, eb'⟩ | ⟨eb | eb, eb'⟩ <;>
    rcases hcases c (Or.inr (Or.inr rfl)) with ⟨ec, ec'⟩ | ⟨ec | ec, ec'⟩ <;>
    first
      | exact absurd (ea'.trans eb'.symm) nab
      | exact absurd (eb'.trans ec'.symm) nbc
      | exact absurd (ea'.trans ec'.symm) nac
      | exact absurd (ea'.symm.trans (ea.trans (eb.symm.trans eb'))) vab
      | exact absurd (eb'.symm.trans (eb.trans (ec.symm.trans ec'))) vbc
      | exact absurd (ea'.symm.trans (ea.trans (ec.symm.trans ec'))) vac
      | (rcases hx with rfl | rfl | rfl <;> simp_all; done)
      | (rw [ea, eb, ec]
         rcases key with r | r <;> first
           | exact Or.inl r
           | exact Or.inl r.rotate
           | exact Or.inl r.rotate.rotate
           | exact Or.inr r
           | exact Or.inr r.rotate
           | exact Or.inr r.rotate.rotate)

/-- At a binding the orders run through three sides of rims as for the moved corners. -/
theorem cycle_binding {s : Fin (polygonSize Γ Γ' n) × Fin 3}
    (hs : IsBinding (polygonVertex Γ Γ' P C) s) :
    ∃ a b c, RightHandThree (cycleApex Γ Γ' P C left) (polygonLabel Γ Γ' n m) a b c ∧
      (s = a ∨ s = b ∨ s = c) ∧ (a.2 = 0 ∧ b.2 = 0 ∧ c.2 = 0) ∧
      sidesAlong (polygonVertex Γ Γ' P C) s = {a, b, c} ∧
      cycleNext Γ Γ' P C left a = b ∧ cycleNext Γ Γ' P C left b = c ∧
      cycleNext Γ Γ' P C left c = a ∧
      tail (polygonVertex Γ Γ' P C) b = head (polygonVertex Γ Γ' P C) a ∧
      tail (polygonVertex Γ Γ' P C) c = head (polygonVertex Γ Γ' P C) a := by
  obtain ⟨a, b, c, h3, hm⟩ := binding_of_edgeShape h.edgeShape hs
  have hall : ∀ x, x = a ∨ x = b ∨ x = c →
      sidesAlong (polygonVertex Γ Γ' P C) x = {a, b, c} ∧
        IsBinding (polygonVertex Γ Γ' P C) x ∧ x.2 = 0 := fun x hx => by
    have e : sidesAlong (polygonVertex Γ Γ' P C) x = {a, b, c} := by
      rw [sidesAlong_eq_of_mem (s := a) (by rw [h3.sides]; simpa using hx), h3.sides]
    have hb : IsBinding (polygonVertex Γ Γ' P C) x := by
      rw [IsBinding, e]
      exact Finset.card_eq_three.2 ⟨a, b, c, h3.ne_ab, h3.ne_ac, h3.ne_bc, rfl⟩
    exact ⟨e, hb, h.isFanTriangulation.rim_of_binding hb⟩
  obtain ⟨ea, ba, za⟩ := hall a (Or.inl rfl)
  obtain ⟨-, bb, zb⟩ := hall b (Or.inr (Or.inl rfl))
  obtain ⟨-, bc, zc⟩ := hall c (Or.inr (Or.inr rfl))
  have hnext : ∀ x, IsBinding (polygonVertex Γ Γ' P C) x →
      cycleNext Γ Γ' P C left x = rightHandNext (cycleApex Γ Γ' P C left) x := fun x hx =>
    if_pos hx
  rcases h.cycle_three left h3 za zb zc with h' | h'
  · obtain ⟨e₁, e₂, e₃, -⟩ := rightHandNext_spec (h.cycleApex_injective left) h'
    exact ⟨a, b, c, h', hm, ⟨za, zb, zc⟩, (hall s hm).1, (hnext a ba).trans e₁,
      (hnext b bb).trans e₂, (hnext c bc).trans e₃, h3.tail_b, h3.tail_c⟩
  · obtain ⟨e₁, e₂, e₃, -⟩ := rightHandNext_spec (h.cycleApex_injective left) h'
    exact ⟨a, c, b, h', hm.imp_right Or.symm, ⟨za, zc, zb⟩,
      (hall s hm).1.trans (by rw [Finset.pair_comm]), (hnext a ba).trans e₁,
      (hnext c bc).trans e₂, (hnext b bb).trans e₃, h3.tail_c, h3.tail_b⟩

/-- The laws of a foam at bindings: the orders are those of the right-hand rule for the moved
corners, and the thicknesses add up at a thick side. -/
theorem cycleOrder :
    IsOrdered (polygonVertex Γ Γ' P C) (fun s => cycleApex Γ Γ' P C left s.1 (s.2 + 2))
        (cycleNext Γ Γ' P C left) ∧
      ∀ s, IsThick (polygonVertex Γ Γ' P C) (cycleNext Γ Γ' P C left) s →
        polygonLabel Γ Γ' n m s.1 = polygonLabel Γ Γ' n m (cycleNext Γ Γ' P C left s).1 +
          polygonLabel Γ Γ' n m (cycleNext Γ Γ' P C left (cycleNext Γ Γ' P C left s)).1 := by
  have hne : ∀ x, tail (polygonVertex Γ Γ' P C) x ≠ head (polygonVertex Γ Γ' P C) x := fun x e =>
    absurd (h.vertex_injective x.1 e) (by omega)
  have hthick : ∀ s, IsThick (polygonVertex Γ Γ' P C) (cycleNext Γ Γ' P C left) s → ∃ b c,
      RightHandThree (cycleApex Γ Γ' P C left) (polygonLabel Γ Γ' n m) s b c ∧
        cycleNext Γ Γ' P C left s = b ∧ cycleNext Γ Γ' P C left b = c ∧ s.2 = 0 := by
    intro s hs
    obtain ⟨a, b, c, h', hm, ⟨za, -, -⟩, -, e₁, e₂, e₃, tb, tc⟩ := h.cycle_binding left hs.1
    rcases hm with rfl | rfl | rfl
    · exact ⟨b, c, h', e₁, e₂, za⟩
    · exact absurd (by rw [e₂, tc, tb]) hs.2.1
    · exact absurd (by rw [e₃, e₁, tb, tc]) hs.2.2
  refine ⟨⟨h.vertex_injective, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨a, b, c, h', hm, -, hsides, e₁, e₂, e₃, -⟩ := h.cycle_binding left hs
    have he : ∀ x, x = a ∨ x = b ∨ x = c →
        edge (polygonVertex Γ Γ' P C) x = edge (polygonVertex Γ Γ' P C) s := fun x hx => by
      have : x ∈ sidesAlong (polygonVertex Γ Γ' P C) s := by rw [hsides]; simpa using hx
      simpa [sidesAlong] using this
    rcases hm with rfl | rfl | rfl
    · exact ⟨by rw [e₁]; exact he _ (by simp), by rw [e₁]; exact h'.ne_ab.symm,
        by rw [e₁, e₂, e₃]⟩
    · exact ⟨by rw [e₂]; exact he _ (by simp), by rw [e₂]; exact h'.ne_bc.symm,
        by rw [e₂, e₃, e₁]⟩
    · exact ⟨by rw [e₃]; exact he _ (by simp), by rw [e₃]; exact h'.ne_ac,
        by rw [e₃, e₁, e₂]⟩
  · obtain ⟨a, b, c, h', hm, -, hsides, e₁, e₂, e₃, tb, tc⟩ := h.cycle_binding left hs
    have ha : IsThick (polygonVertex Γ Γ' P C) (cycleNext Γ Γ' P C left) a := by
      refine ⟨?_, ?_, ?_⟩
      · rw [IsBinding, sidesAlong_eq_of_mem (s := s) (by rw [hsides]; simp)]
        exact hs
      · rw [e₁, tb]; exact (hne a).symm
      · rw [e₁, e₂, tc]; exact (hne a).symm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr (Or.inr (by rw [e₂, e₃]; exact ha))
    · exact Or.inr (Or.inl (by rw [e₃]; exact ha))
  · obtain ⟨b, c, h', e₁, e₂, z⟩ := hthick s hs
    rw [e₁, e₂]
    obtain ⟨t, i⟩ := s
    obtain rfl : i = 0 := z
    have := h'.order
    simp only [tail, head, zero_add, cycleApex_rim t (show (0 : Fin 3) ≠ 2 by decide),
      cycleApex_rim t (show (1 : Fin 3) ≠ 2 by decide)] at this
    simpa [tail, head] using this
  · obtain ⟨b, c, h', e₁, e₂, -⟩ := hthick s hs
    rw [e₁, e₂]
    exact h'.flow

end IsFlowStep

namespace IsCycleStep

variable (h : IsCycleStep Γ Γ' m P left)
include h

/-- Every point of the two webs has a frame, with the membrane on the inner sides. -/
theorem exists_middleFrame {X : ℝ × ℝ} (hX : IsFlowStep Γ Γ' m P X) {A : Fin n → ℝ × ℝ}
    (hA : ∀ k, IsInner P left (A k) k) {p : ℝ × ℝ}
    (hp : (∃ r, Γ.Joins p r ∨ Γ'.Joins p r) ∨ ∃ j, P j = p) :
    ∃ q b, IsMiddleFrame Γ Γ' P A p q b := by
  by_cases hc : ∃ j, P j = p
  swap
  · exact exists_middleFrame_of_not_corner hX A (hp.resolve_right hc) fun j e => hc ⟨j, e⟩
  obtain ⟨j, rfl⟩ := hc
  have hnext : ∀ k, s(P k, P (k + 1)) = s(P j, P (j + 1)) → k = j := fun k e => hX.side_inj e
  have hprev : ∀ k, s(P k, P (k + 1)) = s(P j, P (j - 1)) → k = j - 1 := fun k e =>
    hX.side_inj (e.trans (by rw [sub_add_cancel, Sym2.eq_swap]))
  have k1 := hA j
  have k2 := hA (j - 1)
  simp only [IsInner, sub_add_cancel] at k1 k2
  have e : det2 (P (j - 1) - P j) (A (j - 1) - P j) =
      -det2 (P j - P (j - 1)) (A (j - 1) - P (j - 1)) := by simp [det2]; ring
  cases left
  · refine hX.exists_middleFrame_corner j (Or.inr ⟨rfl, rfl⟩)
      (fun k => ⟨fun hk => ?_, fun hk => ?_⟩)
      fun r n0 n1 hr => by simpa using h.outside j r n1 n0 hr
    · simp only [innerSign, Bool.false_eq_true, if_false, neg_mul, one_mul] at k2
      rw [hprev k hk, e]
      linarith
    · simp only [innerSign, Bool.false_eq_true, if_false, neg_mul, one_mul] at k1
      rw [hnext k hk]
      linarith
  · refine hX.exists_middleFrame_corner j (Or.inl ⟨rfl, rfl⟩)
      (fun k => ⟨fun hk => ?_, fun hk => ?_⟩)
      fun r n0 n1 hr => by simpa using h.outside j r n0 n1 hr
    · simp only [innerSign, if_true, one_mul] at k1
      rw [hnext k hk]
      exact k1
    · simp only [innerSign, if_true, one_mul] at k2
      rw [hprev k hk, e]
      linarith

/-- The laws of a foam at bindings, with the orders of a cycle step. -/
theorem isOrdered :
    IsOrdered (polygonVertex Γ Γ' P h.centre)
      (fun s => cycleApex Γ Γ' P h.centre left s.1 (s.2 + 2))
      (cycleNext Γ Γ' P h.centre left) :=
  (h.flowStep.cycleOrder left).1

/-- The two laws of a foam at every vertex. -/
theorem vertex_laws {v : (ℝ × ℝ) × ℝ} (hv : v ∈ points (polygonVertex Γ Γ' P h.centre)) :
    (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P h.centre) v) ∨
        IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P h.centre) v)) ∧
      IsCompatibleAt (polygonVertex Γ Γ' P h.centre) (cycleNext Γ Γ' P h.centre left) v :=
  h.flowStep.vertex_laws h.isOrdered (A := innerPoint P left) (za := 2 / 3)
    (fun _ hp => h.exists_middleFrame h.flowStep
      (fun k => isInner_innerPoint P left (h.flowStep.succ_ne k).1) hp)
    (fun s hs => by rw [cycleApex_wall hs]) (fun k => cycleApex_membrane k) hv

/-- The foam without decorations of a cycle step. -/
noncomputable def foam : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := polygonSize Γ Γ' n
  vertex := polygonVertex Γ Γ' P h.centre
  prev := cycleNext Γ Γ' P h.centre left
  vertex_injective := h.flowStep.vertex_injective
  triangle_injective := h.flowStep.triangle_injective
  sides_le := sides_le_of_edgeShape h.flowStep.edgeShape
  regular_opposite := regular_opposite_of_edgeShape h.flowStep.edgeShape
  prev_of_not_binding _ hs := if_neg hs
  prev_of_binding := h.isOrdered.prev_of_binding
  exists_thick := h.isOrdered.exists_thick
  thickness := Quot.lift (polygonLabel Γ Γ' n m) (label_eq_of_edgeShape h.flowStep.edgeShape)
  thickness_pos f := by
    induction f using Quot.ind with
    | _ t => exact h.flowStep.label_pos t
  flow s hs := (h.flowStep.cycleOrder left).2 s hs
  link _ hv := (h.vertex_laws hv).1
  compatible _ hv := (h.vertex_laws hv).2

/-- The facet of the membrane. -/
noncomputable def membraneFacet : Facet h.foam.vertex :=
  h.foam.facet (polygonMembrane Γ Γ' (0 : Fin n))

/-- The membrane is as thick as the flow of the step. -/
theorem thickness_membraneFacet : h.foam.thickness h.membraneFacet = m :=
  polygonLabel_membrane 0

/-- At a binding that leaves one of the planes the facets follow each other by the right hand. -/
theorem rightHand (s : Fin h.foam.numTriangles × Fin 3)
    (hs : IsThick h.foam.vertex h.foam.prev s)
    (hend : ∃ v ∈ edge h.foam.vertex s, v.2 = 0 ∨ v.2 = 1) :
    RightHandOrder (tail h.foam.vertex s - head h.foam.vertex s)
      (h.foam.vertex s.1 (s.2 + 2) - head h.foam.vertex s)
      (h.foam.vertex (h.foam.prev s).1 ((h.foam.prev s).2 + 2) - head h.foam.vertex s)
      (h.foam.vertex (h.foam.prev (h.foam.prev s)).1 ((h.foam.prev (h.foam.prev s)).2 + 2) -
        head h.foam.vertex s) := by
  have hwall : ∀ x : Fin (polygonSize Γ Γ' n) × Fin 3,
      edge h.foam.vertex x = edge h.foam.vertex s → ∀ j, x.1 ≠ polygonMembrane Γ Γ' j := by
    intro x hx j hj
    obtain ⟨v, hv, hz⟩ := hend
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (hx ▸ hv)
    obtain ⟨i, hi⟩ := (mem_range_of_edge hw).1
    change polygonVertex Γ Γ' P h.centre x.1 i = v at hi
    rw [hj, polygonVertex_membrane] at hi
    rw [← hi] at hz
    fin_cases i <;> norm_num at hz
  have hb := hs.1
  obtain ⟨e₁, -⟩ := h.foam.prev_of_binding s hb
  have hb' : IsBinding h.foam.vertex (h.foam.prev s) := by
    unfold IsBinding sidesAlong at hb ⊢
    rwa [e₁]
  have e₂ := (h.foam.prev_of_binding _ hb').1.trans e₁
  have o := h.isOrdered.order s hs
  have w₁ : ∀ j, (cycleNext Γ Γ' P h.centre left s).1 ≠ polygonMembrane Γ Γ' j := hwall _ e₁
  have w₂ : ∀ j, (cycleNext Γ Γ' P h.centre left (cycleNext Γ Γ' P h.centre left s)).1 ≠
      polygonMembrane Γ Γ' j := hwall _ e₂
  simp only [cycleApex_wall (hwall s rfl), cycleApex_wall w₁, cycleApex_wall w₂] at o
  exact o

end IsCycleStep

end GlFoam
