/-
Every web in the plane is drawn with straight segments.
-/
import Canon.Lemmas.FoamCategories.WebDrawing.OfPlane
import Canon.LinkPoly.FoamEvaluation.Web

/-!
# Plane webs are drawn with straight segments

A plane trivalent web without boundary is drawn in the plane with straight segments, four for every
segment of the web, that is, by a web in the sense of `GlFoam.PlaneWeb`.  The converse is
`GlFoam.PlaneWeb.exists_isPlaneWeb`.

## Main result

* `FoamCat.MarkedWeb.IsPlaneWeb.exists_planeWeb`

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace FoamCat.MarkedWeb

section Corners

variable {B : Type} {col : B → ℕ} {W : MarkedWeb B col}

/-- The corners of a segment that consists of four straight pieces. -/
def corner (Q X m : W.End → ℂ) (s : B ⊕ W.Inner) : Fin 5 → ℂ :=
  ![Q (s, true), X (s, true), m (s, true), X (s, false), Q (s, false)]

variable {Q X m : W.End → ℂ}

/-- The pieces between the corners. -/
theorem joinHalves_half (hm : ∀ e, m (W.flipEnd e) = m e) (s : B ⊕ W.Inner) (k : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : joinHalves (half Q X m) s (((k : ℕ) + t) / 4) =
      corner Q X m s k.castSucc + t * (corner Q X m s k.succ - corner Q X m s k.castSucc) := by
  obtain ⟨h0, h1⟩ := ht
  have h2 (u : ℝ) (hu : u ≤ 1 / 2) :
      joinHalves (half Q X m) s u = half Q X m (s, true) (2 * u) := if_pos hu
  have h3 (u : ℝ) (hu : 1 / 2 ≤ u) :
      joinHalves (half Q X m) s u = half Q X m (s, false) (2 - 2 * u) := by
    rcases hu.eq_or_lt with rfl | hu
    · rw [h2 _ le_rfl, half_of_ge (by norm_num), half_of_ge (by norm_num),
        show m (s, false) = m (s, true) from hm (s, true)]
      push_cast
      ring
    · exact if_neg hu.not_ge
  obtain ⟨_ | _ | _ | _ | k, hk⟩ := k
  · change joinHalves (half Q X m) s (((0 : ℕ) + t) / 4) =
      Q (s, true) + t * (X (s, true) - Q (s, true))
    rw [h2 _ (by norm_num; linarith), half_of_le (by norm_num; linarith)]
    push_cast
    ring
  · change joinHalves (half Q X m) s (((1 : ℕ) + t) / 4) =
      X (s, true) + t * (m (s, true) - X (s, true))
    rw [h2 _ (by norm_num; linarith), half_of_ge (by norm_num; linarith)]
    push_cast
    ring
  · change joinHalves (half Q X m) s (((2 : ℕ) + t) / 4) =
      m (s, true) + t * (X (s, false) - m (s, true))
    rw [h3 _ (by norm_num; linarith), half_of_ge (by norm_num; linarith),
      show m (s, false) = m (s, true) from hm (s, true)]
    push_cast
    ring
  · change joinHalves (half Q X m) s (((3 : ℕ) + t) / 4) =
      X (s, false) + t * (Q (s, false) - X (s, false))
    rw [h3 _ (by norm_num; linarith), half_of_le (by norm_num; linarith)]
    push_cast
    ring
  · omega

end Corners

variable {W : MarkedWeb Empty Empty.elim}

/-- **Every plane web is drawn with straight segments.**  A plane trivalent web without boundary is
drawn in the plane by a web with straight segments, four for every segment of the web: they run
along it in its direction and have its colour as their thickness. -/
theorem IsPlaneWeb.exists_planeWeb (h : W.IsPlaneWeb) :
    ∃ (Γ : GlFoam.PlaneWeb) (i : Fin Γ.numEdges ≃ W.Inner × Fin 4)
      (γ : Empty ⊕ W.Inner → ℝ → ℂ) (θ : W.End → ℝ), W.IsDrawing γ θ ∧
        ∀ e, Γ.thickness e = W.colInner (i e).1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          γ (.inr (i e).1) ((((i e).2 : ℕ) + t) / 4) =
            ⟨(1 - t) * (Γ.tail e).1 + t * (Γ.head e).1,
              (1 - t) * (Γ.tail e).2 + t * (Γ.head e).2⟩ := by
  classical
  obtain ⟨Q, X, m, θ, hm, hd⟩ := h.1.exists_isDrawing_half
  set γ := joinHalves (half Q X m)
  have hc (s : Empty ⊕ W.Inner) (j : Fin 5) : γ s ((j : ℕ) / 4) = corner Q X m s j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have := joinHalves_half (Q := Q) (X := X) hm s 3 (t := 1) ⟨zero_le_one, le_rfl⟩
      norm_num at this ⊢
      exact this
    · have := joinHalves_half (Q := Q) (X := X) hm s k (t := 0) ⟨le_rfl, zero_le_one⟩
      simpa using this
  have hcc {s s' : Empty ⊕ W.Inner} {j j' : Fin 5} (h0 : j ≠ 0) (h4 : j ≠ 4)
      (e : corner Q X m s j = corner Q X m s' j') : s' = s ∧ j' = j := by
    have h0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
    have h4 : (j : ℕ) < 4 := by
      have := j.2
      have : (j : ℕ) ≠ 4 := fun h => h4 (Fin.ext h)
      omega
    have h0 : (0 : ℝ) < (j : ℕ) := by exact_mod_cast h0
    have h4 : ((j : ℕ) : ℝ) < 4 := by exact_mod_cast h4
    have h4' : ((j' : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j'.2
    obtain ⟨h1, h2⟩ := hd.eq_of_eq s s' ((j : ℕ) / 4) ⟨by linarith, by linarith⟩ ((j' : ℕ) / 4)
      ⟨by positivity, by linarith⟩ (by rw [hc, hc, e])
    exact ⟨h1, Fin.ext (by exact_mod_cast (div_left_inj' (by norm_num)).1 h2)⟩
  let A (x : W.Inner × Fin 4) : ℂ := corner Q X m (.inr x.1) x.2.castSucc
  let Z (x : W.Inner × Fin 4) : ℂ := corner Q X m (.inr x.1) x.2.succ
  have hγ (x : W.Inner × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      γ (.inr x.1) (((x.2 : ℕ) + t) / 4) = A x + t * (Z x - A x) := joinHalves_half hm _ _ ht
  have key (z : ℂ) (hz : z ∈ range A ∪ range Z) :
      ∃ (l l' : List (Empty ⊕ W.Inner)) (k k' : Fin 4), l.Nodup ∧ l'.Nodup ∧ l ≠ [] ∧ l' ≠ [] ∧
        l.length + l'.length ≤ 3 ∧ (l.map W.colour).sum = (l'.map W.colour).sum ∧
          (∀ x, A x = z ↔ x.2 = k ∧ .inr x.1 ∈ l) ∧ ∀ x, Z x = z ↔ x.2 = k' ∧ .inr x.1 ∈ l' := by
    obtain ⟨s, j, rfl⟩ : ∃ (s : W.Inner) (j : Fin 5), corner Q X m (.inr s) j = z := by
      rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
    by_cases hj : j ≠ 0 ∧ j ≠ 4
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hj.2
      obtain ⟨k', hk'⟩ := Fin.exists_succ_eq.2 hj.1
      refine ⟨[.inr s], [.inr s], k, k', List.nodup_singleton _, List.nodup_singleton _,
        List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simp, rfl, fun x => ?_, fun x => ?_⟩
      · rw [List.mem_singleton]
        refine ⟨fun h => ?_, fun h => by simp only [A, h.1, h.2]⟩
        obtain ⟨h1, h2⟩ := hcc hj.1 hj.2 h.symm
        exact ⟨Fin.castSucc_injective _ h2, h1⟩
      · rw [List.mem_singleton]
        refine ⟨fun h => ?_, fun h => by simp only [Z, h.1, h.2, hk']⟩
        obtain ⟨h1, h2⟩ := hcc hj.1 hj.2 h.symm
        exact ⟨Fin.succ_injective _ (h2.trans hk'.symm), h1⟩
    · have hf (s : Empty ⊕ W.Inner) : W.fromEnd γ (s, true) 0 = corner Q X m s 0 ∧
          W.fromEnd γ (s, false) 0 = corner Q X m s 4 := by
        have h0 := hc s 0
        have h4 := hc s 4
        norm_num at h0 h4
        exact ⟨by simpa [fromEnd] using h0, by simpa [fromEnd] using h4⟩
      obtain ⟨v, e, he, hz⟩ : ∃ v, ∃ e ∈ W.star v, W.fromEnd γ e 0 = corner Q X m (.inr s) j := by
        obtain ⟨h1, h2⟩ := W.inner_mem s
        rw [List.mem_flatten] at h1 h2
        simp only [List.mem_ofFn] at h1 h2
        by_cases hj0 : j = 0
        · obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h1
          exact ⟨v, (.inr s, true), W.mem_star.2 (.inl ⟨rfl, hv⟩), by rw [hj0, (hf _).1]⟩
        · obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h2
          have hj4 : j = 4 := by tauto
          exact ⟨v, (.inr s, false), W.mem_star.2 (.inr ⟨rfl, hv⟩), by rw [hj4, (hf _).2]⟩
      have hv := (hd.vertex v e he).2
      refine ⟨W.outs v, W.ins v, 0, 3, (List.nodup_flatten.1 W.outs_nodup).1 _
        (List.mem_ofFn.2 ⟨v, rfl⟩), (List.nodup_flatten.1 W.ins_nodup).1 _
          (List.mem_ofFn.2 ⟨v, rfl⟩), W.outs_ne_nil v, W.ins_ne_nil v, h.2.2 v, W.balanced v,
            fun x => ?_, fun x => ?_⟩
      · have h1 : .inr x.1 ∈ W.outs v ↔ corner Q X m (.inr x.1) 0 = corner Q X m (.inr s) j := by
          rw [← hz, ← (hf _).1, hv, mem_star]
          simp
        rw [h1]
        obtain ⟨x, k⟩ := x
        constructor
        · intro h2
          have h3 : k = 0 := by
            by_contra h3
            have h4 : k.castSucc ≠ 0 ∧ k.castSucc ≠ 4 :=
              ⟨fun h => h3 (Fin.castSucc_injective _ h), (Fin.castSucc_lt_last _).ne⟩
            exact hj ((hcc h4.1 h4.2 h2).2 ▸ h4)
          subst h3
          exact ⟨rfl, h2⟩
        · rintro ⟨rfl, h2⟩
          exact h2
      · have h1 : .inr x.1 ∈ W.ins v ↔ corner Q X m (.inr x.1) 4 = corner Q X m (.inr s) j := by
          rw [← hz, ← (hf _).2, hv, mem_star]
          simp
        rw [h1]
        obtain ⟨x, k⟩ := x
        constructor
        · intro h2
          have h3 : k = 3 := by
            by_contra h3
            have h4 : k.succ ≠ 0 ∧ k.succ ≠ 4 :=
              ⟨Fin.succ_ne_zero _, fun h => h3 (Fin.succ_injective _ h)⟩
            exact hj ((hcc h4.1 h4.2 h2).2 ▸ h4)
          subst h3
          exact ⟨rfl, h2⟩
        · rintro ⟨rfl, h2⟩
          exact h2
  -- the same in coordinates
  let P (z : ℂ) : ℝ × ℝ := (z.re, z.im)
  have hP {z z' : ℂ} : P z = P z' ↔ z = z' := by simp [P, Complex.ext_iff]
  let i := (Fintype.equivFin (W.Inner × Fin 4)).symm
  have hsum (F : W.Inner × Fin 4 → ℂ) {z : ℂ} {l : List (Empty ⊕ W.Inner)} {k : Fin 4}
      (hl : l.Nodup) (hF : ∀ x, F x = z ↔ x.2 = k ∧ .inr x.1 ∈ l) (f : W.Inner → ℕ) :
      ∑ e with P (F (i e)) = P z, f (i e).1 = (l.map (Sum.elim Empty.elim f)).sum := by
    rw [← List.sum_toFinset _ hl, Finset.sum_equiv (t := Finset.univ.filter fun x => F x = z)
      (g := fun x => f x.1) i (by simp [hP]) fun _ _ => rfl]
    refine Finset.sum_nbij' (fun x => .inr x.1) (Sum.elim Empty.elim fun s => (s, k))
      (fun x hx => ?_) ?_ (fun x hx => ?_) ?_ fun _ _ => rfl
    · simpa using ((hF x).1 (Finset.mem_filter.1 hx).2).2
    · rintro (⟨⟨⟩⟩ | s) hs
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hF _).2 ⟨rfl, List.mem_toFinset.1 hs⟩⟩
    · exact Prod.ext rfl ((hF x).1 (Finset.mem_filter.1 hx).2).1.symm
    · rintro (⟨⟨⟩⟩ | s) -
      rfl
  have hne (x : W.Inner × Fin 4) : A x ≠ Z x := by
    intro h1
    by_cases h4 : x.2.succ = 4
    · have h0 : x.2 = 3 := Fin.succ_injective _ h4
      have h2 : x.2.castSucc ≠ 0 := by
        rw [h0]
        decide
      exact (Fin.castSucc_lt_succ (i := x.2)).ne' (hcc h2 (Fin.castSucc_lt_last _).ne h1).2
    · exact (Fin.castSucc_lt_succ (i := x.2)).ne (hcc (Fin.succ_ne_zero _) h4 h1.symm).2
  have hmeet {x x' : W.Inner × Fin 4} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
      (h1 : γ (.inr x.1) (((x.2 : ℕ) + t) / 4) = γ (.inr x'.1) (((x'.2 : ℕ) + t') / 4)) :
      x' = x := by
    have hx (x : W.Inner × Fin 4) : ((x.2 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast Nat.le_of_lt_succ x.2.2
    have hx0 (x : W.Inner × Fin 4) : (0 : ℝ) ≤ (x.2 : ℕ) := Nat.cast_nonneg _
    obtain ⟨h2, h3⟩ := hd.eq_of_eq _ _ _ ⟨by linarith [ht.1, hx0 x], by linarith [ht.2, hx x]⟩ _
      ⟨by linarith [ht'.1, hx0 x'], by linarith [ht'.2, hx x']⟩ h1
    have h4 : ((x'.2 : ℕ) : ℝ) < (x.2 : ℕ) + 1 := by linarith [ht.2, ht'.1]
    have h5 : ((x.2 : ℕ) : ℝ) < (x'.2 : ℕ) + 1 := by linarith [ht.1, ht'.2]
    have h4 : (x'.2 : ℕ) < x.2 + 1 := by exact_mod_cast h4
    have h5 : (x.2 : ℕ) < x'.2 + 1 := by exact_mod_cast h5
    exact Prod.ext (Sum.inr_injective h2) (Fin.ext (by omega))
  have hseg {x : W.Inner × Fin 4} {p : ℝ × ℝ} (hp : p ∈ segment ℝ (P (A x)) (P (Z x))) :
      ∃ t ∈ Icc (0 : ℝ) 1, P (γ (.inr x.1) (((x.2 : ℕ) + t) / 4)) = p ∧
        (t ∉ Ioo (0 : ℝ) 1 → p ∈ ({P (A x), P (Z x)} : Set (ℝ × ℝ))) := by
    rw [segment_eq_image'] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    refine ⟨t, ht, ?_, fun h1 => ?_⟩
    · rw [hγ _ ht]
      simp [P]
    · rcases ht.1.eq_or_lt with rfl | h2
      · simp
      · obtain rfl : t = 1 := ht.2.antisymm (not_lt.1 fun h3 => h1 ⟨h2, h3⟩)
        simp
  have hrange (p : ℝ × ℝ)
      (hp : p ∈ range (fun e => P (A (i e))) ∪ range fun e => P (Z (i e))) :
      ∃ z ∈ range A ∪ range Z, P z = p := by
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    exacts [⟨_, .inl ⟨_, rfl⟩, rfl⟩, ⟨_, .inr ⟨_, rfl⟩, rfl⟩]
  refine ⟨{
    numEdges := Fintype.card (W.Inner × Fin 4)
    tail e := P (A (i e))
    head e := P (Z (i e))
    thickness e := W.colInner (i e).1
    thickness_pos e := h.2.1 (.inr (i e).1)
    tail_ne_head e h1 := hne _ (hP.1 h1)
    meet e e' hee := ?_
    degree p hp := ?_
    flow p := ?_ }, i, γ, θ, hd, fun e => ⟨rfl, fun t ht => ?_⟩⟩
  · rintro p ⟨h1, h2⟩
    obtain ⟨t, ht, h3, h4⟩ := hseg h1
    obtain ⟨t', ht', h3', h4'⟩ := hseg h2
    have h5 := hP.1 (h3.trans h3'.symm)
    exact ⟨h4 fun h => hee (i.injective (hmeet h ht' h5)).symm,
      h4' fun h => hee (i.injective (hmeet h ht h5.symm))⟩
  · obtain ⟨z, hz, rfl⟩ := hrange p hp
    obtain ⟨l, l', k, k', h1, h2, h3, h4, h5, -, h6, h7⟩ := key z hz
    have hone (l : List (Empty ⊕ W.Inner)) :
        (l.map (Sum.elim Empty.elim fun _ => 1)).sum = l.length := by
      rw [show (Sum.elim Empty.elim fun _ => 1 : Empty ⊕ W.Inner → ℕ) = fun _ => 1 from
        funext (by rintro (⟨⟨⟩⟩ | _); rfl)]
      simp
    have h8 := hsum A h1 h6 fun _ => 1
    have h9 := hsum Z h2 h7 fun _ => 1
    rw [hone, ← Finset.card_eq_sum_ones] at h8 h9
    rw [Finset.filter_or, Finset.card_union_of_disjoint (Finset.disjoint_filter.2
      fun e _ h h' => hne _ (hP.1 (h.trans h'.symm))), h8, h9]
    have := List.length_pos_of_ne_nil h3
    have := List.length_pos_of_ne_nil h4
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · by_cases hp : p ∈ range (fun e => P (A (i e))) ∪ range fun e => P (Z (i e))
    · obtain ⟨z, hz, rfl⟩ := hrange p hp
      obtain ⟨l, l', k, k', h1, h2, -, -, -, h5, h6, h7⟩ := key z hz
      rw [hsum Z h2 h7 W.colInner, hsum A h1 h6 W.colInner]
      exact h5.symm
    · rw [Finset.filter_false_of_mem fun e _ h => hp (.inr ⟨e, h⟩),
        Finset.filter_false_of_mem fun e _ h => hp (.inl ⟨e, h⟩)]
  · rw [hγ _ ht]
    refine Complex.ext ?_ ?_ <;> simp [P] <;> ring

end FoamCat.MarkedWeb
