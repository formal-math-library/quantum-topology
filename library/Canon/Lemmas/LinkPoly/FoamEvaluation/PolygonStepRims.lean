/-
The order of the facets at the level bindings of a polygon step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEdges

/-!
# The bindings of a polygon step

An edge of a polygon step lies over a segment of one of the webs, is upright over a point of one of
them, or lies in the middle plane.  At a binding in the middle plane a lower wall, an upper wall and
the membrane meet, and their cyclic order depends on the side of the edge on which the membrane
lies.

* `GlFoam.polygon_rim_middle`, `GlFoam.polygon_rim_lower`, `GlFoam.polygon_rim_upper`: the triangles
  at the edges.
* `GlFoam.IsFlowStep.rim_order`: the order at a binding in the middle plane.
-/

namespace GlFoam

open Triangulation

/-- A wall downwards, one upwards and a level sheet at a level edge follow each other by the
right-hand rule in this order exactly when the sheet is on the right of the edge. -/
theorem rightHandOrder_rim {e w : ℝ × ℝ} {a b z : ℝ} (hz : 0 < z) :
    (RightHandOrder (e, 0) (a • e, -z) (b • e, z) (w, 0) → det2 e w < 0) ∧
      (RightHandOrder (e, 0) (a • e, -z) (w, 0) (b • e, z) → 0 < det2 e w) := by
  have k₁ : det3 (e, 0) (a • e, -z) (b • e, z) = 0 := by simp [det3]; ring
  have k₂ : det3 (e, 0) (b • e, z) (w, 0) = -(z * det2 e w) := by simp [det3, det2]; ring
  have k₃ : det3 (e, 0) (w, 0) (a • e, -z) = -(z * det2 e w) := by simp [det3, det2]; ring
  have k₄ : det3 (e, 0) (b • e, z) (a • e, -z) = 0 := by simp [det3]; ring
  have k₅ : det3 (e, 0) (a • e, -z) (w, 0) = z * det2 e w := by simp [det3, det2]; ring
  have k₆ : det3 (e, 0) (w, 0) (b • e, z) = z * det2 e w := by simp [det3, det2]; ring
  unfold RightHandOrder
  rw [k₁, k₂, k₃, k₄, k₅, k₆]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · nlinarith
    · exact absurd h (lt_irrefl _)
  · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    · exact pos_of_mul_pos_right h hz.le
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The triangles at an edge of the middle plane. -/
theorem polygon_rim_middle {u w : ℝ × ℝ} {t : Fin (polygonSize Γ Γ' n)}
    (he : s(polygonVertex Γ Γ' P C t 0, polygonVertex Γ Γ' P C t 1) =
      s((u, (1 / 2 : ℝ)), (w, 1 / 2))) :
    (∃ e, t = polygonLower Γ Γ' n (e, 2) ∧ s(Γ.tail e, Γ.head e) = s(u, w)) ∨
      (∃ e, t = polygonUpper Γ Γ' n (e, 2) ∧ s(Γ'.tail e, Γ'.head e) = s(u, w)) ∨
        ∃ k, t = polygonMembrane Γ Γ' k ∧ s(P k, P (k + 1)) = s(u, w) := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
    simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
    (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
    simp at he <;> try norm_num at he
  · exact Or.inl ⟨b, rfl, Sym2.eq_iff.2 he⟩
  · exact Or.inr (Or.inl ⟨b, rfl, Sym2.eq_iff.2 (by tauto)⟩)
  · exact Or.inr (Or.inr ⟨x, rfl, Sym2.eq_iff.2 he⟩)

/-- The triangles at an upright edge over a point of the first web. -/
theorem polygon_rim_lower {p : ℝ × ℝ} {t : Fin (polygonSize Γ Γ' n)}
    (he : s(polygonVertex Γ Γ' P C t 0, polygonVertex Γ Γ' P C t 1) =
      s((p, (0 : ℝ)), (p, 1 / 2))) :
    ∃ e, (t = polygonLower Γ Γ' n (e, 1) ∧ Γ.tail e = p) ∨
      (t = polygonLower Γ Γ' n (e, 3) ∧ Γ.head e = p) := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
    simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
    (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
    simp at he <;> try norm_num at he
  · exact ⟨b, Or.inl ⟨rfl, he⟩⟩
  · exact ⟨b, Or.inr ⟨rfl, he⟩⟩

/-- The triangles at an upright edge under a point of the second web. -/
theorem polygon_rim_upper {p : ℝ × ℝ} {t : Fin (polygonSize Γ Γ' n)}
    (he : s(polygonVertex Γ Γ' P C t 0, polygonVertex Γ Γ' P C t 1) =
      s((p, (1 / 2 : ℝ)), (p, 1))) :
    ∃ e, (t = polygonUpper Γ Γ' n (e, 3) ∧ Γ'.tail e = p) ∨
      (t = polygonUpper Γ Γ' n (e, 1) ∧ Γ'.head e = p) := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
    simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
    (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
    simp at he <;> try norm_num at he
  · exact ⟨b, Or.inr ⟨rfl, he⟩⟩
  · exact ⟨b, Or.inl ⟨rfl, he⟩⟩

/-- The triangle at a bottom edge. -/
theorem polygon_rim_bottom {e : Fin Γ.numEdges} {t : Fin (polygonSize Γ Γ' n)}
    (he : s(polygonVertex Γ Γ' P C t 0, polygonVertex Γ Γ' P C t 1) =
      s((Γ.head e, (0 : ℝ)), (Γ.tail e, 0))) : t = polygonLower Γ Γ' n (e, 0) := by
  have hne := Γ.tail_ne_head e
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
    simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
    (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
    simp at he
  obtain rfl : b = e := Γ.eq_of_ends (by rw [Sym2.eq_iff]; tauto)
  rfl

/-- The triangle at a top edge. -/
theorem polygon_rim_top {e : Fin Γ'.numEdges} {t : Fin (polygonSize Γ Γ' n)}
    (he : s(polygonVertex Γ Γ' P C t 0, polygonVertex Γ Γ' P C t 1) =
      s((Γ'.tail e, (1 : ℝ)), (Γ'.head e, 1))) : t = polygonUpper Γ Γ' n (e, 0) := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨b, x⟩, rfl⟩ | ⟨⟨b, x⟩, rfl⟩ | ⟨x, rfl⟩ <;>
    simp only [polygonLower_vertices, polygonUpper_vertices, polygonMembrane_vertices] at he <;>
    (try rcases fin4_eq x with rfl | rfl | rfl | rfl) <;>
    simp at he
  obtain rfl : b = e := Γ'.eq_of_ends (by rw [Sym2.eq_iff]; tauto)
  rfl

/-- Two pairs of points are equal crosswise if their first points differ. -/
theorem eq_swap_of_ne {β : Type*} {p q r s : β} (h : s(p, q) = s(r, s)) (hne : p ≠ r) :
    p = s ∧ q = r :=
  (Sym2.eq_iff.1 h).resolve_left fun e => hne e.1

/-- The sides of a binding in the middle plane: the lower wall, the upper wall and the membrane, in
the order of the right-hand rule.  It depends on the thick one and on the side of the rim on which
the membrane lies. -/
theorem IsFlowStep.rim_order (h : IsFlowStep Γ Γ' m P C)
    {x : Fin (polygonSize Γ Γ' n) × Fin 3}
    (hx : IsThick (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C)) x)
    {u w : ℝ × ℝ} (he : s(polygonVertex Γ Γ' P C x.1 0, polygonVertex Γ Γ' P C x.1 1) =
      s((u, (1 / 2 : ℝ)), (w, 1 / 2))) :
    ∃ e e' k, s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) ∧
      s(Γ'.tail e', Γ'.head e') = s(P k, P (k + 1)) ∧
      let y := rightHandNext (polygonVertex Γ Γ' P C) x
      let z := rightHandNext (polygonVertex Γ Γ' P C) y
      let L := (polygonLower Γ Γ' n (e, 2), (0 : Fin 3))
      let U := (polygonUpper Γ Γ' n (e', 2), (0 : Fin 3))
      let M := (polygonMembrane Γ Γ' k, (0 : Fin 3))
      (0 < det2 (P (k + 1) - P k) (C - P k) ∧
          ((Γ.head e = P k ∧ Γ'.tail e' = P k ∧ x = M ∧ y = L ∧ z = U) ∨
            (Γ.head e = P k ∧ Γ'.head e' = P k ∧ x = L ∧ y = M ∧ z = U) ∨
              (Γ.tail e = P k ∧ Γ'.tail e' = P k ∧ x = U ∧ y = L ∧ z = M))) ∨
        (det2 (P (k + 1) - P k) (C - P k) < 0 ∧
          ((Γ.head e = P k ∧ Γ'.tail e' = P k ∧ x = M ∧ y = U ∧ z = L) ∨
            (Γ.head e = P k ∧ Γ'.head e' = P k ∧ x = L ∧ y = U ∧ z = M) ∨
              (Γ.tail e = P k ∧ Γ'.tail e' = P k ∧ x = U ∧ y = M ∧ z = L))) := by
  have hr := h.isRightHanded
  have hfan := h.isFanTriangulation
  obtain ⟨hb, ht₁, ht₂⟩ := id hx
  have ho := hr.order x hx
  obtain ⟨e₁, n₁, c₁⟩ := hr.prev_of_binding x hb
  have hb' : IsBinding (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C) x) := by
    unfold IsBinding sidesAlong at hb ⊢
    rw [e₁]
    exact hb
  obtain ⟨e₂, n₂, -⟩ := hr.prev_of_binding _ hb'
  have nxz : rightHandNext (polygonVertex Γ Γ' P C)
      (rightHandNext (polygonVertex Γ Γ' P C) x) ≠ x := fun e => by
    rw [e] at c₁
    exact n₁ c₁
  have hk : ∀ s : Fin (polygonSize Γ Γ' n) × Fin 3,
      edge (polygonVertex Γ Γ' P C) s = edge (polygonVertex Γ Γ' P C) x → s.2 = 0 ∧
        s(polygonVertex Γ Γ' P C s.1 0, polygonVertex Γ Γ' P C s.1 1) =
          s((u, (1 / 2 : ℝ)), (w, 1 / 2)) := fun s hs => by
    have hx0 := hfan.rim_of_binding hb
    have := (hfan.mem_sidesAlong_rim x.1 s).1 (by
      rw [← hx0]
      simpa [sidesAlong] using hs)
    exact ⟨this.1, this.2.trans he⟩
  have cl := fun s hs => polygon_rim_middle (hk s hs).2
  have hx0 := (hk x rfl).1
  have hy0 := (hk _ e₁).1
  have hz0 := (hk _ (e₂.trans e₁)).1
  have uL : ∀ {a b}, s(Γ.tail a, Γ.head a) = s(u, w) → s(Γ.tail b, Γ.head b) = s(u, w) → a = b :=
    fun ha hb => Γ.eq_of_ends (ha.trans hb.symm)
  have uU : ∀ {a b}, s(Γ'.tail a, Γ'.head a) = s(u, w) → s(Γ'.tail b, Γ'.head b) = s(u, w) →
    a = b := fun ha hb => Γ'.eq_of_ends (ha.trans hb.symm)
  have uM : ∀ {a b}, s(P a, P (a + 1)) = s(u, w) → s(P b, P (b + 1)) = s(u, w) → a = b := by
    intro a b ha hb
    rcases Sym2.eq_iff.1 (ha.trans hb.symm) with ⟨e, -⟩ | ⟨e, e'⟩
    · exact h.injective e
    · have := h.injective e
      subst this
      exact absurd (h.injective e') (fin_succ_ne h.three_le b).2
  have dswap : ∀ a b : ℝ × ℝ, det2 (a - b) (C - b) = -det2 (b - a) (C - a) := fun a b => by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have vL : ∀ e (r q : ℝ × ℝ), s(Γ.tail e, Γ.head e) = s(r, q) →
      polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, 2)) 2 - (q, (1 / 2 : ℝ)) =
        ((1 / 2 : ℝ) • (r - q), -(1 / 4)) := fun e r q hrq => by
    rw [(polygonLower_vertices e 2).2.2]
    rcases Sym2.eq_iff.1 hrq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> ext <;> simp <;> ring
  have vU : ∀ e (r q : ℝ × ℝ), s(Γ'.tail e, Γ'.head e) = s(r, q) →
      polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, 2)) 2 - (q, (1 / 2 : ℝ)) =
        ((1 / 2 : ℝ) • (r - q), 1 / 4) := fun e r q hrq => by
    rw [(polygonUpper_vertices e 2).2.2]
    rcases Sym2.eq_iff.1 hrq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> ext <;> simp <;> ring
  have vM : ∀ k (q : ℝ × ℝ), polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' k) 2 -
      (q, (1 / 2 : ℝ)) = (C - q, 0) := fun k q => by
    rw [(polygonMembrane_vertices k).2.2]
    simp
  have tL : ∀ e, polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, 2)) 0 = (Γ.tail e, 1 / 2) ∧
      polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, 2)) 1 = (Γ.head e, 1 / 2) := fun e =>
    ⟨(polygonLower_vertices e 2).1, (polygonLower_vertices e 2).2.1⟩
  have tU : ∀ e, polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, 2)) 0 = (Γ'.head e, 1 / 2) ∧
      polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, 2)) 1 = (Γ'.tail e, 1 / 2) := fun e =>
    ⟨(polygonUpper_vertices e 2).1, (polygonUpper_vertices e 2).2.1⟩
  have tM : ∀ k, polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' k) 0 = (P k, 1 / 2) ∧
      polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' k) 1 = (P (k + 1), 1 / 2) := fun k =>
    ⟨(polygonMembrane_vertices k).1, (polygonMembrane_vertices k).2.1⟩
  have psub : ∀ r q : ℝ × ℝ, ((r, (1 / 2 : ℝ)) - (q, (1 / 2 : ℝ)) : (ℝ × ℝ) × ℝ) = (r - q, 0) :=
    fun r q => by simp
  have quarter : (0 : ℝ) < 1 / 4 := by norm_num
  generalize hy : rightHandNext (polygonVertex Γ Γ' P C) x = y at *
  generalize hz : rightHandNext (polygonVertex Γ Γ' P C) y = z at *
  obtain ⟨x, kx⟩ := x
  obtain ⟨y, ky⟩ := y
  obtain ⟨z, kz⟩ := z
  simp only at hx0 hy0 hz0
  subst hx0 hy0 hz0
  simp only [zero_add, tail, head] at ho ht₁ ht₂
  rcases cl _ rfl with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩ <;>
    rcases cl _ e₁ with ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩ <;>
    rcases cl _ (e₂.trans e₁) with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  all_goals first
    | exact absurd (by rw [uL ha hb]) n₁
    | exact absurd (by rw [uU ha hb]) n₁
    | exact absurd (by rw [uM ha hb]) n₁
    | exact absurd (by rw [uL hb hc]) n₂
    | exact absurd (by rw [uU hb hc]) n₂
    | exact absurd (by rw [uM hb hc]) n₂
    | exact absurd (by rw [uL ha hc]) nxz
    | exact absurd (by rw [uU ha hc]) nxz
    | exact absurd (by rw [uM ha hc]) nxz
    | skip
  · -- L U M
    simp only [tL, tU, tM, Ne, Prod.mk.injEq, and_true] at ht₁ ht₂
    obtain ⟨q₁, q₂⟩ := eq_swap_of_ne (hc.trans ha.symm) ht₂
    obtain ⟨q₃, -⟩ := eq_swap_of_ne ((Sym2.eq_swap.trans hb).trans ha.symm) ht₁
    rw [(tL a).1, (tL a).2, psub, vL a _ _ rfl, vU b _ _ (hb.trans ha.symm), vM,
      ← q₁, ← q₂] at ho
    exact ⟨a, b, c, ha.trans hc.symm, hb.trans hc.symm, Or.inr ⟨(rightHandOrder_rim quarter).1 ho,
      Or.inr (Or.inl ⟨q₁.symm, q₃.trans q₁.symm, rfl, rfl, hz⟩)⟩⟩
  · -- L M U
    simp only [tL, tU, tM, Ne, Prod.mk.injEq, and_true] at ht₁ ht₂
    obtain ⟨q₁, q₂⟩ := eq_swap_of_ne (hb.trans ha.symm) ht₁
    obtain ⟨q₃, -⟩ := eq_swap_of_ne ((Sym2.eq_swap.trans hc).trans ha.symm) ht₂
    rw [(tL a).1, (tL a).2, psub, vL a _ _ rfl, vU c _ _ (hc.trans ha.symm), vM,
      ← q₁, ← q₂] at ho
    exact ⟨a, c, b, ha.trans hb.symm, hc.trans hb.symm, Or.inl ⟨(rightHandOrder_rim quarter).2 ho,
      Or.inr (Or.inl ⟨q₁.symm, q₃.trans q₁.symm, rfl, rfl, hz⟩)⟩⟩
  · -- U L M
    simp only [tL, tU, tM, Ne, Prod.mk.injEq, and_true] at ht₁ ht₂
    have ha' := Sym2.eq_swap.trans ha
    obtain ⟨q₁, q₂⟩ := eq_swap_of_ne (hc.trans ha'.symm) ht₂
    obtain ⟨q₃, -⟩ := eq_swap_of_ne (hb.trans ha'.symm) ht₁
    rw [(tU a).1, (tU a).2, psub, vU a _ _ Sym2.eq_swap, vL b _ _ (hb.trans ha'.symm), vM,
      ← q₁, ← q₂] at ho
    exact ⟨b, a, c, hb.trans hc.symm, ha.trans hc.symm, Or.inl
      ⟨(rightHandOrder_rim quarter).2 ho.rotate,
        Or.inr (Or.inr ⟨q₃.trans q₁.symm, q₁.symm, rfl, rfl, hz⟩)⟩⟩
  · -- U M L
    simp only [tL, tU, tM, Ne, Prod.mk.injEq, and_true] at ht₁ ht₂
    have ha' := Sym2.eq_swap.trans ha
    obtain ⟨q₁, q₂⟩ := eq_swap_of_ne (hb.trans ha'.symm) ht₁
    obtain ⟨q₃, -⟩ := eq_swap_of_ne (hc.trans ha'.symm) ht₂
    rw [(tU a).1, (tU a).2, psub, vU a _ _ Sym2.eq_swap, vL c _ _ (hc.trans ha'.symm), vM,
      ← q₁, ← q₂] at ho
    exact ⟨c, a, b, hc.trans hb.symm, ha.trans hb.symm, Or.inr
      ⟨(rightHandOrder_rim quarter).1 ho.rotate.rotate,
        Or.inr (Or.inr ⟨q₃.trans q₁.symm, q₁.symm, rfl, rfl, hz⟩)⟩⟩
  · -- M L U
    simp only [tL, tU, tM, Ne, Prod.mk.injEq, and_true] at ht₁ ht₂
    obtain ⟨q₁, q₂⟩ := eq_swap_of_ne (hb.trans ha.symm) ht₁
    obtain ⟨q₃, q₄⟩ := eq_swap_of_ne ((Sym2.eq_swap.trans hc).trans ha.symm) ht₂
    rw [(tM a).1, (tM a).2, psub, vL b _ _ (hb.trans ha.symm), vU c _ _ (hc.trans ha.symm),
      vM] at ho
    have := (rightHandOrder_rim quarter).1 ho.rotate
    rw [dswap, neg_lt_zero] at this
    exact ⟨b, c, a, hb.trans ha.symm, hc.trans ha.symm, Or.inl
      ⟨this, Or.inl ⟨q₂, q₄, rfl, rfl, hz⟩⟩⟩
  · -- M U L
    simp only [tL, tU, tM, Ne, Prod.mk.injEq, and_true] at ht₁ ht₂
    obtain ⟨q₁, q₂⟩ := eq_swap_of_ne (hc.trans ha.symm) ht₂
    obtain ⟨q₃, q₄⟩ := eq_swap_of_ne ((Sym2.eq_swap.trans hb).trans ha.symm) ht₁
    rw [(tM a).1, (tM a).2, psub, vL c _ _ (hc.trans ha.symm), vU b _ _ (hb.trans ha.symm),
      vM] at ho
    have := (rightHandOrder_rim quarter).2 ho.rotate.rotate
    rw [dswap, neg_pos] at this
    exact ⟨c, b, a, hc.trans ha.symm, hb.trans ha.symm, Or.inr
      ⟨this, Or.inl ⟨q₂, q₄, rfl, rfl, hz⟩⟩⟩

end GlFoam
