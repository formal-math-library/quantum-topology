/-
The points and pairs of points of the webs of a membrane.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneFans
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides
import Mathlib.Tactic.Module

/-!
# Segments at a point and between two points

At a point of a web two segments pass through or three split, and no two of them leave in the same
direction.  Between two points there is at most one segment, and the flow there is its thickness.

* `GlFoam.PlaneWeb.exists_opposite`, `GlFoam.PlaneWeb.exists_split`: the segments at a point.
* `GlFoam.PlaneWeb.middle_not_ray`: the directions at a point differ.
* `GlFoam.rightHandOrder_vertical_or`, `GlFoam.rightHandOrder_horizontal_or`: such directions are
  in cyclic order one way or the other.
* `GlFoam.TurnsLeft`: three plane vectors met counterclockwise, with
  `GlFoam.rightHandOrder_upright`: the right-hand order about an upright direction.
-/

namespace GlFoam

open Triangulation

namespace PlaneWeb

variable (Δ : PlaneWeb)

/-- The segments at a point. -/
noncomputable def segmentsThrough (p : ℝ × ℝ) : Finset (Fin Δ.numEdges) := by
  classical exact Finset.univ.filter fun e => Δ.tail e = p ∨ Δ.head e = p

variable {Δ} {p q : ℝ × ℝ}

/-- A segment is at its ends. -/
theorem mem_segmentsThrough {e : Fin Δ.numEdges} :
    e ∈ Δ.segmentsThrough p ↔ Δ.tail e = p ∨ Δ.head e = p := by
  simp [segmentsThrough]

/-- Two or three segments meet at an end. -/
theorem card_segmentsThrough {e : Fin Δ.numEdges} (he : e ∈ Δ.segmentsThrough p) :
    (Δ.segmentsThrough p).card = 2 ∨ (Δ.segmentsThrough p).card = 3 := by
  classical
  have hp : p ∈ Set.range Δ.tail ∪ Set.range Δ.head := by
    rcases mem_segmentsThrough.1 he with h | h
    exacts [Or.inl ⟨e, h⟩, Or.inr ⟨e, h⟩]
  have := Δ.degree p hp
  have h' : Δ.segmentsThrough p =
      Finset.univ.filter fun e => Δ.tail e = p ∨ Δ.head e = p := by
    ext x; simp [segmentsThrough]
  rw [h']
  simpa using this

/-- The flow at a point, among the segments there. -/
theorem flow_segmentsThrough (p : ℝ × ℝ) :
    ∑ e ∈ (Δ.segmentsThrough p).filter (fun e => Δ.head e = p), Δ.thickness e =
      ∑ e ∈ (Δ.segmentsThrough p).filter (fun e => Δ.tail e = p), Δ.thickness e := by
  classical
  have h₁ : (Δ.segmentsThrough p).filter (fun e => Δ.head e = p) =
      Finset.univ.filter fun e => Δ.head e = p := by
    ext x; simp [segmentsThrough]; tauto
  have h₂ : (Δ.segmentsThrough p).filter (fun e => Δ.tail e = p) =
      Finset.univ.filter fun e => Δ.tail e = p := by
    ext x; simp [segmentsThrough]; tauto
  rw [h₁, h₂]
  exact Δ.flow p

/-- Of two segments at a point one arrives and one leaves, and they are equally thick. -/
theorem exists_opposite {e : Fin Δ.numEdges} (he : e ∈ Δ.segmentsThrough p)
    (hc : (Δ.segmentsThrough p).card = 2) :
    ∃ e', Δ.segmentsThrough p = {e, e'} ∧ e ≠ e' ∧
      ((Δ.tail e = p ∧ Δ.head e' = p) ∨ (Δ.head e = p ∧ Δ.tail e' = p)) ∧
      Δ.thickness e' = Δ.thickness e := by
  classical
  obtain ⟨e', he'⟩ := Finset.card_eq_one.1
    (show ((Δ.segmentsThrough p).erase e).card = 1 by rw [Finset.card_erase_of_mem he, hc])
  have hA : Δ.segmentsThrough p = {e, e'} := by rw [← Finset.insert_erase he, he']
  have hne : e ≠ e' := fun h => by
    have : e' ∈ (Δ.segmentsThrough p).erase e := by simp [he']
    exact (Finset.mem_erase.1 this).1 h.symm
  have hflow := Δ.flow_segmentsThrough p
  rw [hA, Finset.sum_filter, Finset.sum_filter, Finset.sum_pair hne, Finset.sum_pair hne] at hflow
  have hm' : e' ∈ Δ.segmentsThrough p := by simp [hA]
  have := Δ.thickness_pos e
  have := Δ.thickness_pos e'
  have h₁ := Δ.tail_ne_head e
  have h₂ := Δ.tail_ne_head e'
  refine ⟨e', hA, hne, ?_⟩
  rcases mem_segmentsThrough.1 he with h | h <;>
    rcases mem_segmentsThrough.1 hm' with h' | h'
  · simp [h, h', h ▸ h₁.symm, h' ▸ h₂.symm] at hflow
    omega
  · simp [h, h', h ▸ h₁.symm, h' ▸ h₂] at hflow
    exact ⟨Or.inl ⟨h, h'⟩, hflow⟩
  · simp [h, h', h ▸ h₁, h' ▸ h₂.symm] at hflow
    exact ⟨Or.inr ⟨h, h'⟩, hflow.symm⟩
  · simp [h, h', h ▸ h₁, h' ▸ h₂] at hflow
    omega

/-- Of three segments at a point one, as thick as the two others together, runs against them. -/
theorem exists_split (hc : (Δ.segmentsThrough p).card = 3) :
    ∃ a b c, Δ.segmentsThrough p = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ((Δ.tail a = p ∧ Δ.head b = p ∧ Δ.head c = p) ∨
        (Δ.head a = p ∧ Δ.tail b = p ∧ Δ.tail c = p)) ∧
      Δ.thickness a = Δ.thickness b + Δ.thickness c := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, hA⟩ := Finset.card_eq_three.1 hc
  have hflow := Δ.flow_segmentsThrough p
  rw [hA, Finset.sum_filter, Finset.sum_filter, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_pair hyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hflow
  have hx : x ∈ Δ.segmentsThrough p := by simp [hA]
  have hy : y ∈ Δ.segmentsThrough p := by simp [hA]
  have hz : z ∈ Δ.segmentsThrough p := by simp [hA]
  have := Δ.thickness_pos x
  have := Δ.thickness_pos y
  have := Δ.thickness_pos z
  have e₁ : ({x, y, z} : Finset (Fin Δ.numEdges)) = {y, z, x} := by ext; simp; tauto
  have e₂ : ({x, y, z} : Finset (Fin Δ.numEdges)) = {z, x, y} := by ext; simp; tauto
  have hx' := Δ.tail_ne_head x
  have hy' := Δ.tail_ne_head y
  have hz' := Δ.tail_ne_head z
  rcases mem_segmentsThrough.1 hx with h₁ | h₁ <;>
    rcases mem_segmentsThrough.1 hy with h₂ | h₂ <;>
    rcases mem_segmentsThrough.1 hz with h₃ | h₃ <;>
    rw [h₁] at hx' <;> rw [h₂] at hy' <;> rw [h₃] at hz' <;>
    simp [h₁, h₂, h₃, hx', hx'.symm, hy', hy'.symm, hz', hz'.symm] at hflow
  all_goals first
    | omega
    | exact ⟨x, y, z, hA, hxy, hyz, hxz, by tauto, by omega⟩
    | exact ⟨y, z, x, hA.trans e₁, hyz, hxz.symm, hxy.symm, by tauto, by omega⟩
    | exact ⟨z, x, y, hA.trans e₂, hxz.symm, hxy, hyz.symm, by tauto, by omega⟩

/-- A point strictly inside a segment is no end of it. -/
theorem inner_ne_end {e : Fin Δ.numEdges} (he : e ∈ Δ.segmentsThrough p) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1) :
    p + r • ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - p) ∈ segment ℝ (Δ.tail e) (Δ.head e) ∧
      p + r • ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - p) ≠ Δ.tail e ∧
      p + r • ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - p) ≠ Δ.head e := by
  have hne := Δ.tail_ne_head e
  have key : ∀ a b : ℝ × ℝ, a ≠ b → ∀ t : ℝ, t < 1 → (1 - t) • a + t • b ≠ b :=
    fun a b hab t ht h => hab (by
      have h' : (1 - t) • (a - b) = 0 := by linear_combination (norm := module) h
      rcases smul_eq_zero.1 h' with h'' | h''
      exacts [absurd h'' (by linarith), sub_eq_zero.1 h''])
  rcases mem_segmentsThrough.1 he with h | h <;> subst h
  · have e₁ : Δ.tail e + r • ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - Δ.tail e) =
        (1 - r / 2) • Δ.tail e + (r / 2) • Δ.head e := by module
    rw [e₁]
    refine ⟨⟨1 - r / 2, r / 2, by linarith, by linarith, by ring, rfl⟩, ?_,
      key _ _ hne _ (by linarith)⟩
    have := key _ _ hne.symm (1 - r / 2) (by linarith)
    rwa [show (1 : ℝ) - (1 - r / 2) = r / 2 by ring, add_comm] at this
  · have e₁ : Δ.head e + r • ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - Δ.head e) =
        (r / 2) • Δ.tail e + (1 - r / 2) • Δ.head e := by module
    rw [e₁]
    refine ⟨⟨r / 2, 1 - r / 2, by linarith, by linarith, by ring, rfl⟩, ?_, ?_⟩
    · have := key _ _ hne.symm (r / 2) (by linarith)
      rwa [add_comm] at this
    · have := key _ _ hne (1 - r / 2) (by linarith)
      rwa [show (1 : ℝ) - (1 - r / 2) = r / 2 by ring] at this

/-- Two segments do not leave a point in one direction. -/
theorem middle_not_ray {e e' : Fin Δ.numEdges} (he : e ∈ Δ.segmentsThrough p)
    (he' : e' ∈ Δ.segmentsThrough p) (hne : e ≠ e') (l : ℝ) (hl : 0 < l) :
    (1 / 2 : ℝ) • (Δ.tail e' + Δ.head e') - p ≠
      l • ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - p) := by
  intro h
  obtain ⟨hm, hmt, hmh⟩ := inner_ne_end he (r := min 1 l) (lt_min one_pos hl) (min_le_left _ _)
  obtain ⟨hm', -, -⟩ := inner_ne_end he' (r := min 1 l / l) (div_pos (lt_min one_pos hl) hl)
    ((div_le_one hl).2 (min_le_right _ _))
  rw [h, smul_smul, div_mul_cancel₀ _ hl.ne'] at hm'
  rcases (Δ.meet e e' hne ⟨hm, hm'⟩).1 with hh | hh
  exacts [hmt hh, hmh hh]

/-- The middle of a segment differs from its ends. -/
theorem middle_ne {e : Fin Δ.numEdges} (he : e ∈ Δ.segmentsThrough p) :
    (1 / 2 : ℝ) • (Δ.tail e + Δ.head e) - p ≠ 0 := by
  intro h
  obtain ⟨-, ht, hh⟩ := inner_ne_end he (r := 1) one_pos le_rfl
  rw [h, smul_zero, add_zero] at ht hh
  rcases mem_segmentsThrough.1 he with h' | h'
  exacts [ht h'.symm, hh h'.symm]

/-- The flow along a segment is its thickness. -/
theorem netFlow_eq {e : Fin Δ.numEdges} (ht : Δ.tail e = p) (hh : Δ.head e = q) :
    Δ.netFlow p q = Δ.thickness e := by
  classical
  have h₁ : (Finset.univ.filter fun x => Δ.tail x = p ∧ Δ.head x = q) = {e} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Δ.eq_of_ends (by rw [h.1, h.2, ht, hh]), fun h => h ▸ ⟨ht, hh⟩⟩
  have h₂ : (Finset.univ.filter fun x => Δ.tail x = q ∧ Δ.head x = p) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    obtain rfl : x = e := Δ.eq_of_ends (by rw [h.1, h.2, ht, hh, Sym2.eq_swap])
    exact Δ.tail_ne_head x (by rw [ht, h.2])
  unfold netFlow
  rw [h₁, h₂]
  simp

/-- Without a segment between two points there is no flow. -/
theorem netFlow_eq_zero (h : ∀ x, ¬ (Δ.tail x = p ∧ Δ.head x = q) ∧
    ¬ (Δ.tail x = q ∧ Δ.head x = p)) : Δ.netFlow p q = 0 := by
  classical
  unfold netFlow
  rw [Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (h x).1,
    Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (h x).2, sub_zero]

end PlaneWeb

/-- Three directions in the plane, no two the same, turn one way or the other. -/
theorem det2_two_pos_or_two_neg {a b c : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ l > (0 : ℝ), b ≠ l • a) (hbc : ∀ l > (0 : ℝ), c ≠ l • b)
    (hca : ∀ l > (0 : ℝ), a ≠ l • c)
    (hac : ∀ l > (0 : ℝ), c ≠ l • a) (hc : c ≠ 0) :
    ((0 < det2 a b ∧ 0 < det2 b c) ∨ (0 < det2 b c ∧ 0 < det2 c a) ∨
        (0 < det2 c a ∧ 0 < det2 a b)) ∨
      (det2 a b < 0 ∧ det2 b c < 0) ∨ (det2 b c < 0 ∧ det2 c a < 0) ∨
        (det2 c a < 0 ∧ det2 a b < 0) := by
  have par : ∀ x y : ℝ × ℝ, x ≠ 0 → y ≠ 0 → det2 x y = 0 → (∀ l > (0 : ℝ), y ≠ l • x) →
      ∃ l < (0 : ℝ), y = l • x := by
    intro x y hx hy h hne
    obtain ⟨l, hl⟩ : ∃ l : ℝ, y = l • x := by
      simp only [det2] at h
      by_cases h₁ : x.1 = 0
      · have h₂ : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
        rw [h₁] at h
        refine ⟨y.2 / x.2, Prod.ext ?_ (by simp [h₂])⟩
        have : y.1 = 0 := by simpa [h₂] using (by linarith : x.2 * y.1 = 0)
        simp [h₁, this]
      · refine ⟨y.1 / x.1, Prod.ext (by simp [h₁]) ?_⟩
        simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
        linarith
    refine ⟨l, ?_, hl⟩
    rcases lt_trichotomy l 0 with h' | h' | h'
    exacts [h', absurd (by rw [hl, h', zero_smul]) hy, absurd hl (hne l h')]
  have opp : ∀ x y z : ℝ × ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 → (∀ l > (0 : ℝ), y ≠ l • x) →
      (∀ l > (0 : ℝ), z ≠ l • x) → (∀ l > (0 : ℝ), z ≠ l • y) → det2 x y = 0 →
      (0 < det2 y z ∧ 0 < det2 z x) ∨ (det2 y z < 0 ∧ det2 z x < 0) := by
    intro x y z hx hy hz hxy hxz hyz h
    obtain ⟨l, hl, rfl⟩ := par x y hx hy h hxy
    have e₁ : det2 (l • x) z = -l * det2 z x := by simp [det2]; ring
    have h₀ : det2 z x ≠ 0 := fun h₀ => by
      obtain ⟨m, hm, rfl⟩ := par x z hx hz (by simp only [det2] at h₀ ⊢; linarith) hxz
      exact hyz (m / l) (div_pos_of_neg_of_neg hm hl)
        (by rw [smul_smul, div_mul_cancel₀ _ hl.ne])
    rw [e₁]
    rcases h₀.lt_or_gt with h₁ | h₁
    · exact Or.inr ⟨mul_neg_of_pos_of_neg (by linarith) h₁, h₁⟩
    · exact Or.inl ⟨mul_pos (by linarith) h₁, h₁⟩
  have symm : ∀ x y : ℝ × ℝ, (∀ l > (0 : ℝ), y ≠ l • x) → ∀ l > (0 : ℝ), x ≠ l • y :=
    fun x y h l hl e =>
    h l⁻¹ (inv_pos.2 hl) (by rw [e, smul_smul, inv_mul_cancel₀ hl.ne', one_smul])
  rcases lt_trichotomy (det2 a b) 0 with h₁ | h₁ | h₁
  · rcases lt_trichotomy (det2 b c) 0 with h₂ | h₂ | h₂
    · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
    · rcases opp b c a hb hc ha hbc (symm a b hab) hca h₂ with h | h
      · linarith [h.2]
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, h₁⟩))
    · rcases lt_trichotomy (det2 c a) 0 with h₃ | h₃ | h₃
      · exact Or.inr (Or.inr (Or.inr ⟨h₃, h₁⟩))
      · rcases opp c a b hc ha hb hca (symm b c hbc) hab h₃ with h | h <;>
          linarith [h.1, h.2]
      · exact Or.inl (Or.inr (Or.inl ⟨h₂, h₃⟩))
  · rcases opp a b c ha hb hc hab hac hbc h₁ with h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases lt_trichotomy (det2 b c) 0 with h₂ | h₂ | h₂
    · rcases lt_trichotomy (det2 c a) 0 with h₃ | h₃ | h₃
      · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₃⟩))
      · rcases opp c a b hc ha hb hca (symm b c hbc) hab h₃ with h | h <;>
          linarith [h.1, h.2]
      · exact Or.inl (Or.inr (Or.inr ⟨h₃, h₁⟩))
    · rcases opp b c a hb hc ha hbc (symm a b hab) hca h₂ with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨h.1, h₁⟩))
      · linarith [h.2]
    · exact Or.inl (Or.inl ⟨h₁, h₂⟩)

/-- Three such directions are in right-hand order about a vertical one way or the other. -/
theorem rightHandOrder_vertical_or {a b c : ℝ × ℝ} {d z : ℝ} (hd : d ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hab : ∀ l > (0 : ℝ), b ≠ l • a) (hbc : ∀ l > (0 : ℝ), c ≠ l • b)
    (hca : ∀ l > (0 : ℝ), a ≠ l • c) (hac : ∀ l > (0 : ℝ), c ≠ l • a) :
    RightHandOrder ((0, 0), d) (a, z) (b, z) (c, z) ∨
      RightHandOrder ((0, 0), d) (a, z) (c, z) (b, z) := by
  have key : ∀ x y : ℝ × ℝ, det3 ((0, 0), d) (x, z) (y, z) = d * det2 x y := fun x y => by
    simp [det3, det2]
  have anti : ∀ x y : ℝ × ℝ, det2 x y = -det2 y x := fun x y => by simp [det2]; ring
  simp only [RightHandOrder, key]
  rw [anti a c, anti c b, anti b a]
  simp only [mul_neg, neg_pos]
  rcases det2_two_pos_or_two_neg ha hb hab hbc hca hac hc with h | h <;>
    rcases hd.lt_or_gt with hd | hd
  · right
    rcases h with h | h | h <;>
      first
        | exact Or.inl ⟨mul_neg_of_neg_of_pos hd h.1, mul_neg_of_neg_of_pos hd h.2⟩
        | exact Or.inl ⟨mul_neg_of_neg_of_pos hd h.2, mul_neg_of_neg_of_pos hd h.1⟩
        | exact Or.inr (Or.inl ⟨mul_neg_of_neg_of_pos hd h.1, mul_neg_of_neg_of_pos hd h.2⟩)
        | exact Or.inr (Or.inl ⟨mul_neg_of_neg_of_pos hd h.2, mul_neg_of_neg_of_pos hd h.1⟩)
        | exact Or.inr (Or.inr ⟨mul_neg_of_neg_of_pos hd h.1, mul_neg_of_neg_of_pos hd h.2⟩)
        | exact Or.inr (Or.inr ⟨mul_neg_of_neg_of_pos hd h.2, mul_neg_of_neg_of_pos hd h.1⟩)
  · exact Or.inl (h.imp (fun h => ⟨mul_pos hd h.1, mul_pos hd h.2⟩) (Or.imp
      (fun h => ⟨mul_pos hd h.1, mul_pos hd h.2⟩) fun h => ⟨mul_pos hd h.1, mul_pos hd h.2⟩))
  · exact Or.inl (h.imp (fun h => ⟨mul_pos_of_neg_of_neg hd h.1, mul_pos_of_neg_of_neg hd h.2⟩)
      (Or.imp (fun h => ⟨mul_pos_of_neg_of_neg hd h.1, mul_pos_of_neg_of_neg hd h.2⟩)
        fun h => ⟨mul_pos_of_neg_of_neg hd h.1, mul_pos_of_neg_of_neg hd h.2⟩))
  · right
    rcases h with h | h | h <;>
      first
        | exact Or.inl ⟨mul_neg_of_pos_of_neg hd h.1, mul_neg_of_pos_of_neg hd h.2⟩
        | exact Or.inl ⟨mul_neg_of_pos_of_neg hd h.2, mul_neg_of_pos_of_neg hd h.1⟩
        | exact Or.inr (Or.inl ⟨mul_neg_of_pos_of_neg hd h.1, mul_neg_of_pos_of_neg hd h.2⟩)
        | exact Or.inr (Or.inl ⟨mul_neg_of_pos_of_neg hd h.2, mul_neg_of_pos_of_neg hd h.1⟩)
        | exact Or.inr (Or.inr ⟨mul_neg_of_pos_of_neg hd h.1, mul_neg_of_pos_of_neg hd h.2⟩)
        | exact Or.inr (Or.inr ⟨mul_neg_of_pos_of_neg hd h.2, mul_neg_of_pos_of_neg hd h.1⟩)

/-- Two walls and a membrane are in right-hand order about their edge one way or the other. -/
theorem rightHandOrder_horizontal_or {e w : ℝ × ℝ} {a b s : ℝ} (hs : s ≠ 0)
    (hw : det2 e w ≠ 0) :
    RightHandOrder (e, 0) (a • e, s) (b • e, -s) (w, 0) ∨
      RightHandOrder (e, 0) (a • e, s) (w, 0) (b • e, -s) := by
  have k₁ : det3 (e, 0) (a • e, s) (b • e, -s) = 0 := by simp [det3]; ring
  have k₂ : det3 (e, 0) (b • e, -s) (w, 0) = s * det2 e w := by simp [det3, det2]; ring
  have k₃ : det3 (e, 0) (w, 0) (a • e, s) = s * det2 e w := by simp [det3, det2]; ring
  rcases (mul_ne_zero hs hw).lt_or_gt with h | h
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [det3_swap, k₃]; linarith
    · rw [det3_swap, k₂]; linarith
  · exact Or.inl (Or.inr (Or.inl ⟨by rw [k₂]; exact h, by rw [k₃]; exact h⟩))

/-- A binding whose order is known up to a reversal is one of right-hand type. -/
theorem exists_rightHandThree {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin T → ℕ}
    {a b c : Fin T × Fin 3} (hs : sidesAlong vertex a = {a, b, c})
    (hne : a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hb : tail vertex b = head vertex a ∧ head vertex b = tail vertex a)
    (hc : tail vertex c = head vertex a ∧ head vertex c = tail vertex a)
    (hl : label a.1 = label b.1 + label c.1)
    (ho : RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
        (vertex b.1 (b.2 + 2) - head vertex a) (vertex c.1 (c.2 + 2) - head vertex a) ∨
      RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
        (vertex c.1 (c.2 + 2) - head vertex a) (vertex b.1 (b.2 + 2) - head vertex a))
    {x : Fin T × Fin 3} (hx : x ∈ sidesAlong vertex a) :
    EdgeShape vertex label x := by
  rw [hs] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases ho with ho | ho
  · exact Or.inr (Or.inr ⟨a, b, c,
      ⟨hs, hne.1, hne.2.1, hne.2.2, hb.1, hb.2, hc.1, hc.2, hl, ho⟩, hx⟩)
  · exact Or.inr (Or.inr ⟨a, c, b,
      ⟨by rw [hs, Finset.pair_comm], hne.2.2, hne.2.1.symm, hne.1, hc.1, hc.2, hb.1, hb.2,
        by rw [hl, add_comm], ho⟩, by tauto⟩)

/-- The three vectors are met counterclockwise in this cyclic order. -/
def TurnsLeft (a b c : ℝ × ℝ) : Prop :=
  (0 < det2 a b ∧ 0 < det2 b c) ∨ (0 < det2 b c ∧ 0 < det2 c a) ∨ (0 < det2 c a ∧ 0 < det2 a b)

/-- Stretching the three vectors alike does not change their order. -/
theorem turnsLeft_smul {c : ℝ} (hc : 0 < c) (u v w : ℝ × ℝ) :
    TurnsLeft (c • u) (c • v) (c • w) ↔ TurnsLeft u v w := by
  have key : ∀ a b : ℝ × ℝ, det2 (c • a) (c • b) = c ^ 2 * det2 a b := fun a b => by
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [TurnsLeft, key, mul_pos_iff_of_pos_left (pow_pos hc 2)]

/-- About an upright direction the right hand sees the order in the plane. -/
theorem rightHandOrder_upright {h : ℝ} (hh : h ≠ 0) (u v w : ℝ × ℝ) (a b c : ℝ) :
    RightHandOrder ((0, 0), h) (u, a) (v, b) (w, c) ↔
      if 0 < h then TurnsLeft u v w else TurnsLeft u w v := by
  have key : ∀ (x y : ℝ × ℝ) (r s : ℝ), det3 ((0, 0), h) (x, r) (y, s) = h * det2 x y :=
    fun x y r s => by simp [det3, det2]
  have anti : ∀ x y : ℝ × ℝ, det2 y x = -det2 x y := fun x y => by
    simp only [det2]
    ring
  split_ifs with hp
  · simp only [TurnsLeft, RightHandOrder, key, mul_pos_iff_of_pos_left hp]
  · have hn : h < 0 := lt_of_le_of_ne (not_lt.1 hp) hh
    have flip : ∀ x : ℝ, 0 < h * x ↔ 0 < -x := fun x => by
      rw [← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.2 hn)]
    simp only [TurnsLeft, RightHandOrder, key, flip, ← anti]
    tauto

end GlFoam
