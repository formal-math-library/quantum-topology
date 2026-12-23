/-
The Gauss diagram of a frame.
-/
import Canon.Lemmas.Diagram.Layout.Frame
import Canon.Lemmas.GaussDiagram.Crossings
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Virtual.GaussDiagramOf

/-!
# Frames and Gauss diagrams

A frame `Diagram.Layout.Frame` divides oriented circles into arcs and joins some of their ends in
signed pairs, the crossings, each with an over and an under branch; besides it has a chosen set of
arcs, the forest.  Its crossings are recorded by an official Gauss diagram: an arrow runs from the
over branch to the under branch and has the sign of the crossing.

## Main results

* `Published2.Links.GaussDiagram.exists_isGaussDiagramOf`: every frame has a Gauss diagram.
* `Published2.Links.GaussDiagram.IsGaussDiagramOf.exists_equiv`: it is unique up to the numbering
  of the arrows.
* `Published2.Links.GaussDiagram.isGaussDiagramOf_congr`: it depends only on the crossings, not on
  the arcs and the forest.
* `Published2.Links.GaussDiagram.exists_frame`: every Gauss diagram is that of a frame.
-/

open Diagram Diagram.Layout Set

noncomputable section

namespace Published2.Links.GaussDiagram

variable {k : ℕ}

/-- The points `s` and `t` of two circles are the over and the under branch of a crossing. -/
def IsCrossing (F : Frame k) (i : Fin k) (s : ℝ) (j : Fin k) (t : ℝ) : Prop :=
  ∃ c, SamePoint (i, s) (F.over c) ∧ SamePoint (j, t) (F.under c)

/-- The points `s` and `t` of two circles are the branches of a positive crossing. -/
def IsPositiveCrossing (F : Frame k) (i : Fin k) (s : ℝ) (j : Fin k) (t : ℝ) : Prop :=
  ∃ c, SamePoint (i, s) (F.over c) ∧ SamePoint (j, t) (F.under c) ∧ F.positive c = true

/-- The Gauss diagram `G` records the crossings of the frame `F`: its arrows run from the over
branches to the under branches, in the cyclic order of the circles, and an arrow has the sign `1`
exactly when its crossing is positive. -/
def IsGaussDiagramOf (F : Frame k) (G : GaussDiagramB k) : Prop :=
  Virtual.IsGaussDiagramOfCrossings (IsCrossing F) (IsPositiveCrossing F) G

/-- Two parameters of one period that are one point of the circles agree. -/
theorem eq_of_samePoint {x y z : CirclePoint k} (hx : SamePoint x z) (hy : SamePoint y z)
    (hx' : x.2 ∈ Ico 0 (2 * Real.pi)) (hy' : y.2 ∈ Ico 0 (2 * Real.pi)) : x = y :=
  have h := PlaneDiagram.eq_of_sameParam_of_mem_Ico (hx.trans hy.symm) hx' hy'
  Prod.ext h.1 h.2

/-- **Existence.**  Every frame has a Gauss diagram. -/
theorem exists_isGaussDiagramOf (F : Frame k) : ∃ G, IsGaussDiagramOf F G := by
  refine GaussDiagramB.exists_of_crossings (IsCrossing F) (IsPositiveCrossing F) ?_ ?_ ?_ ?_
  · refine (finite_iUnion fun c : F.Crossing ↦ Subsingleton.finite
      (s := {p : (Fin k × ℝ) × (Fin k × ℝ) | p.1.2 ∈ Ico 0 (2 * Real.pi) ∧
        p.2.2 ∈ Ico 0 (2 * Real.pi) ∧ SamePoint p.1 (F.over c) ∧ SamePoint p.2 (F.under c)})
      ?_).subset ?_
    · rintro p ⟨h₁, h₂, h₃, h₄⟩ q ⟨h₁', h₂', h₃', h₄'⟩
      exact Prod.ext (eq_of_samePoint h₃ h₃' h₁ h₁') (eq_of_samePoint h₄ h₄' h₂ h₂')
    · rintro p ⟨h₁, h₂, c, h₃, h₄⟩
      exact mem_iUnion.2 ⟨c, h₁, h₂, h₃, h₄⟩
  · rintro i s j t j' t' - ht ht' ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    obtain rfl := (F.branch_inj c d).1 (hc.symm.trans hd)
    exact Prod.ext_iff.1 (eq_of_samePoint hc' hd' ht ht')
  · rintro i s i' s' j t hs hs' - ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    obtain rfl := (F.branch_inj c d).2.1 (hc'.symm.trans hd')
    exact Prod.ext_iff.1 (eq_of_samePoint hc hd hs hs')
  · rintro i s j t k u - - - ⟨c, hc, -⟩ ⟨d, -, hd⟩
    exact (F.branch_inj c d).2.2 (hc.symm.trans hd)

/-- **Uniqueness.**  Two Gauss diagrams of one frame differ by a renumbering of the arrows. -/
theorem IsGaussDiagramOf.exists_equiv {F : Frame k} {G G' : GaussDiagramB k}
    (h : IsGaussDiagramOf F G) (h' : IsGaussDiagramOf F G') :
    ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) :=
  GaussDiagramB.exists_equiv_of_crossings (cross := IsCrossing F) (pos := IsPositiveCrossing F) h h'

/-- **The arcs and the forest are free.**  The Gauss diagram depends only on the crossings: two
frames whose crossings have the same branches and the same signs have the same Gauss diagrams,
however they divide the circles into arcs and whatever arcs they choose for the forest. -/
theorem isGaussDiagramOf_congr {F F' : Frame k} (e : F.Crossing ≃ F'.Crossing)
    (ho : ∀ c, SamePoint (F.over c) (F'.over (e c)))
    (hu : ∀ c, SamePoint (F.under c) (F'.under (e c)))
    (hp : ∀ c, F.positive c = F'.positive (e c)) (G : GaussDiagramB k) :
    IsGaussDiagramOf F G ↔ IsGaussDiagramOf F' G := by
  have h₁ : IsCrossing F = IsCrossing F' := by
    ext i s j t
    refine e.exists_congr fun c ↦ ?_
    exact and_congr ⟨fun h ↦ h.trans (ho c), fun h ↦ h.trans (ho c).symm⟩
      ⟨fun h ↦ h.trans (hu c), fun h ↦ h.trans (hu c).symm⟩
  have h₂ : IsPositiveCrossing F = IsPositiveCrossing F' := by
    ext i s j t
    refine e.exists_congr fun c ↦ ?_
    exact and_congr ⟨fun h ↦ h.trans (ho c), fun h ↦ h.trans (ho c).symm⟩
      (and_congr ⟨fun h ↦ h.trans (hu c), fun h ↦ h.trans (hu c).symm⟩ (by rw [hp]))
  rw [IsGaussDiagramOf, IsGaussDiagramOf, h₁, h₂]

/-- `N` equal arcs cover a circle. -/
theorem existsUnique_arc {N : ℕ} (hN : 0 < N) (t : ℝ) : ∃! a : Fin N, ∃ n : ℤ,
    (a : ℝ) * (2 * Real.pi / N) ≤ t + n * (2 * Real.pi) ∧
      t + n * (2 * Real.pi) < ((a : ℝ) + 1) * (2 * Real.pi / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hδ : 0 < 2 * Real.pi / N := div_pos Real.two_pi_pos hN'
  have key : ∀ (a : Fin N) (n : ℤ), ((a : ℝ) * (2 * Real.pi / N) ≤ t + n * (2 * Real.pi) ∧
      t + n * (2 * Real.pi) < ((a : ℝ) + 1) * (2 * Real.pi / N)) ↔
        ⌊t / (2 * Real.pi / N)⌋ + n * N = (a : ℤ) := by
    intro a n
    have h : (t + n * (2 * Real.pi)) / (2 * Real.pi / N) =
        t / (2 * Real.pi / N) + ((n * N : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [← Int.floor_add_intCast, ← h, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
    norm_cast
  have hN₀ : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN₁ : (0 : ℤ) < N := by exact_mod_cast hN
  simp only [key]
  set m := ⌊t / (2 * Real.pi / N)⌋
  have h₀ := Int.emod_nonneg m hN₀
  have h₁ := Int.emod_lt_of_pos m hN₁
  refine ⟨⟨(m % N).toNat, by omega⟩, ⟨-(m / N), ?_⟩, ?_⟩
  · have := Int.emod_add_mul_ediv m N
    show m + -(m / N) * N = ((m % N).toNat : ℤ)
    rw [Int.toNat_of_nonneg h₀]
    linarith
  · rintro ⟨b, hb⟩ ⟨n, hn⟩
    refine Fin.ext ?_
    show b = (m % N).toNat
    have hb' : m % N = b := by
      have : m = b + N * (-n) := by
        have : (m + n * N : ℤ) = b := hn
        linarith
      rw [this, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)
    omega

/-- **Every Gauss diagram is that of a frame.** -/
theorem exists_frame (G : GaussDiagramB k) : ∃ F : Frame k, IsGaussDiagramOf F G := by
  classical
  choose ends hends using fun i ↦ Quotient.exists_rep (G.circle i)
  choose ci hci using G.mem_iff
  have hmem : ∀ e i, e ∈ ends i ↔ i = ci e := fun e i ↦ by
    rw [← hci e i, ← hends i]
    exact Cycle.mem_coe_iff.symm
  have hnd : ∀ i, (ends i).Nodup := fun i ↦ by
    have := G.nodup i
    rwa [← hends i] at this
  let N : Fin k → ℕ := fun i ↦ max 1 (ends i).length
  have hN : ∀ i, 0 < N i := fun i ↦ lt_of_lt_of_le one_pos (le_max_left _ _)
  let δ : Fin k → ℝ := fun i ↦ 2 * Real.pi / N i
  have hδ : ∀ i, 0 < δ i := fun i ↦ div_pos Real.two_pi_pos (Nat.cast_pos.2 (hN i))
  have hNδ : ∀ i, N i * δ i = 2 * Real.pi := fun i ↦
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hN i).ne')
  let idx : Fin G.arrows × Bool → ℕ := fun e ↦ (ends (ci e)).idxOf e
  have hidx : ∀ e, idx e < N (ci e) := fun e ↦
    lt_of_lt_of_le (List.idxOf_lt_length_iff.2 ((hmem e _).2 rfl)) (le_max_right _ _)
  let θ : Fin G.arrows × Bool → ℝ := fun e ↦ idx e * δ (ci e)
  have hθ : ∀ e, θ e ∈ Ico 0 (2 * Real.pi) := fun e ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (hδ _).le, ?_⟩
    rw [← hNδ (ci e)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 (hidx e)) (hδ _)
  have hinj : ∀ {e e'}, SamePoint (ci e, θ e) (ci e', θ e') → e = e' := by
    intro e e' h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (eq_of_samePoint h (SamePoint.refl _) (hθ e) (hθ e'))
    have h₁ : ci e = ci e' := h₁
    have h₂ : (idx e : ℝ) * δ (ci e) = idx e' * δ (ci e') := h₂
    rw [h₁] at h₂
    have h₃ : idx e = idx e' := Nat.cast_injective (mul_right_cancel₀ (hδ _).ne' h₂)
    have h₄ : (ends (ci e')).idxOf e = (ends (ci e')).idxOf e' := by
      have : idx e = (ends (ci e')).idxOf e := by simp only [idx, h₁]
      rw [← this, h₃]
    exact (List.idxOf_inj ((hmem e _).2 h₁.symm)).1 h₄
  let F : Frame k := Frame.mk (Σ i, Fin (N i)) (fun a ↦ a.1) (fun a ↦ a.2 * δ a.1)
    (fun a ↦ (a.2 + 1) * δ a.1)
    (fun a ↦ by nlinarith [hδ a.1])
    (fun a ↦ by
      have : (1 : ℝ) ≤ N a.1 := Nat.one_le_cast.2 (hN a.1)
      nlinarith [hδ a.1, hNδ a.1])
    (fun x ↦ by
      obtain ⟨a, ⟨n, hn⟩, ha⟩ := existsUnique_arc (hN x.1) x.2
      refine ⟨⟨x.1, a⟩, ⟨n, rfl, hn⟩, ?_⟩
      rintro ⟨i, b⟩ ⟨m, hi, hm⟩
      obtain rfl : x.1 = i := hi
      exact congrArg (Sigma.mk _) (ha b ⟨m, hm⟩))
    (Fin G.arrows) (fun c ↦ (ci (c, false), θ (c, false))) (fun c ↦ (ci (c, true), θ (c, true)))
    (fun c h ↦ by simpa using hinj h)
    (fun c ↦ ⟨⟨ci (c, false), idx (c, false), hidx _⟩, SamePoint.refl _⟩)
    (fun c ↦ ⟨⟨ci (c, true), idx (c, true), hidx _⟩, SamePoint.refl _⟩)
    (fun c c' ↦ ⟨fun h ↦ congrArg Prod.fst (hinj h), fun h ↦ congrArg Prod.fst (hinj h),
      fun h ↦ by simpa using hinj h⟩)
    (fun c ↦ decide (G.sign c = 1)) ∅
  refine ⟨F, ends, θ, fun i ↦ (hends i).symm, fun i ↦ ?_, fun e ↦ hθ e, ?_, ?_⟩
  · refine List.pairwise_iff_getElem.2 fun a b ha hb hab ↦ ?_
    have hθ' : ∀ j (hj : j < (ends i).length), θ (ends i)[j] = j * δ i := fun j hj ↦ by
      have := (hmem _ i).1 (List.getElem_mem hj)
      simp only [θ, idx, ← this, (hnd i).idxOf_getElem]
    rw [hθ' a ha, hθ' b hb]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hab) (hδ i)
  · intro a i j hi hj
    obtain rfl := (hmem _ i).1 hi
    obtain rfl := (hmem _ j).1 hj
    refine ⟨⟨a, SamePoint.refl _, SamePoint.refl _⟩, fun h ↦ ⟨a, SamePoint.refl _, SamePoint.refl _,
      decide_eq_true h⟩, ?_⟩
    rintro ⟨c, hc, -, hp⟩
    obtain rfl : a = c := congrArg Prod.fst (hinj hc)
    exact of_decide_eq_true hp
  · rintro i s j t hs hs' ht ht' ⟨c, hc, hc'⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_samePoint hc (SamePoint.refl _) ⟨hs, hs'⟩ (hθ _))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_samePoint hc' (SamePoint.refl _) ⟨ht, ht'⟩ (hθ _))
    exact ⟨c, (hmem _ _).2 rfl, (hmem _ _).2 rfl, rfl, rfl⟩

end Published2.Links.GaussDiagram
