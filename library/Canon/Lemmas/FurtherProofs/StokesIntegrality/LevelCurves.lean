/-
Level curves of heights as simple closed curves.
-/
import Canon.Lemmas.FurtherProofs.StokesIntegrality.CircleHeights
import Canon.Lemmas.FurtherProofs.StokesIntegrality.JoinedChords

/-!
# Level curves are simple and level

The points of one height of a truncation triangle form a chord, so the level curves of heights are
closed curves without self-intersections.  If the heights come from the lifts of a map to the
circle, then that map does not wind along them.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set
open SpineCalculus SpineCalculus.Peripheral
open scoped unitInterval

namespace FurtherProofs.StokesIntegrality.CornerHeight

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {H : CornerHeight T}

/-- The height of the `j`-th corner of a step. -/
def corner (x : H.LevelStep) (j : Fin 4) : ℝ :=
  H.val x.1.1 (x.1.2.1 0) (x.1.2.1 j)

/-- The height of a step lies between that of the corner that it cuts off and those of the other
two. -/
theorem corner_cases (x : H.LevelStep) :
    corner x 1 < x.1.2.2 ∧ (x.1.2.2 : ℝ) < corner x 2 ∧ (x.1.2.2 : ℝ) < corner x 3 ∨
      (x.1.2.2 : ℝ) < corner x 1 ∧ corner x 2 < x.1.2.2 ∧ corner x 3 < x.1.2.2 := by
  have h1 := x.2 1 (by decide)
  have h2 := x.2 2 (by decide)
  have h3 := x.2 3 (by decide)
  have n1 := H.ne_int x.1.1 (x.1.2.1 0) (x.1.2.1 1) x.1.2.2
  have n2 := H.ne_int x.1.1 (x.1.2.1 0) (x.1.2.1 2) x.1.2.2
  have n3 := H.ne_int x.1.1 (x.1.2.1 0) (x.1.2.1 3) x.1.2.2
  rcases Int.units_eq_one_or (Perm.sign x.1.2.1) with h | h
  · simp [h] at h1 h2 h3
    exact Or.inl ⟨lt_of_le_of_ne h1 n1.symm, h2, h3⟩
  · simp [h] at h1 h2 h3
    exact Or.inr ⟨h1, lt_of_le_of_ne h2 n2.symm, lt_of_le_of_ne h3 n3.symm⟩

/-- The fraction of a side at which a height lies between those of its ends. -/
theorem fraction_mem {h h' k : ℝ} (hk : h < k ∧ k < h' ∨ k < h ∧ h' < k) :
    (k - h) / (h' - h) ∈ Ioo (0 : ℝ) 1 := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · rw [← neg_div_neg_eq]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Where a step enters its triangle. -/
def entry (x : H.LevelStep) : Ioo (0 : ℝ) 1 :=
  ⟨(x.1.2.2 - corner x 1) / (corner x 3 - corner x 1), fraction_mem (by
    rcases corner_cases x with h | h
    · exact Or.inl ⟨h.1, h.2.2⟩
    · exact Or.inr ⟨h.1, h.2.2⟩)⟩

/-- Where a step leaves its triangle. -/
def exit (x : H.LevelStep) : Ioo (0 : ℝ) 1 :=
  ⟨(x.1.2.2 - corner x 1) / (corner x 2 - corner x 1), fraction_mem (by
    rcases corner_cases x with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1⟩)⟩

/-- The points of a step have its height. -/
theorem sum_chordPoint (x : H.LevelStep) (s : I) :
    ∑ c, (if c = x.1.2.1 0 then 0 else 3 * chordPoint x.1.2.1 (entry x) (exit x) s c *
      H.val x.1.1 (x.1.2.1 0) c) = x.1.2.2 := by
  have h3 : corner x 3 - corner x 1 ≠ 0 := by
    rcases corner_cases x with h | h <;> intro h' <;> linarith
  have h2 : corner x 2 - corner x 1 ≠ 0 := by
    rcases corner_cases x with h | h <;> intro h' <;> linarith
  rw [← Equiv.sum_comp x.1.2.1, Fin.sum_univ_four]
  simp only [chordPoint, Function.comp_apply, Equiv.symm_apply_apply, x.1.2.1.injective.eq_iff]
  simp only [entry, exit, if_true]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [Matrix.cons_val]
  change 0 + _ * corner x 1 + _ * corner x 2 + _ * corner x 3 = _
  field_simp
  ring

/-- The next step begins where the step ends. -/
theorem entry_next (hT : T.IsOrientedIdeal) (x : H.LevelStep) : (entry (next hT x) : ℝ) =
    if T.gluingPerm x.1.1 (x.1.2.1 3) (x.1.2.1 1) = (next hT x).1.2.1 1 then (exit x : ℝ)
      else 1 - exit x := by
  have hs := next_side hT x
  have h0 := next_vertex hT x
  have hk := next_height hT x
  have ht : (next hT x).1.1 = (T.neighbourSide x.1.1 (x.1.2.1 3)).1 := congrArg Prod.fst hs
  have h2' : (next hT x).1.2.1 2 = T.gluingPerm x.1.1 (x.1.2.1 3) (x.1.2.1 3) := by
    rw [T.gluingPerm_apply_self]
    exact congrArg Prod.snd hs
  set g := T.gluingPerm x.1.1 (x.1.2.1 3)
  set π := x.1.2.1
  set π' := (next hT x).1.2.1
  have hval : ∀ j, j ≠ 0 → j ≠ 3 → H.val (next hT x).1.1 (π' 0) (g (π j)) =
      corner x j + H.shift x.1.1 (π 0) (π 3) := fun j j0 j3 => by
    rw [ht, h0]
    exact H.glue x.1.1 (π 0) (π 3) (π j) (π.injective.ne (by decide)) (π.injective.ne j3)
      (π.injective.ne j0)
  have hq : ∀ q : Perm (Fin 4), q 0 = 0 → q 3 = 2 → q 1 = 1 ∧ q 2 = 3 ∨ q 1 = 3 ∧ q 2 = 1 := by
    decide
  have h2 : corner x 2 - corner x 1 ≠ 0 := by
    rcases corner_cases x with h | h <;> intro h' <;> linarith
  have e : ∀ i j, ((π.trans g).trans π'.symm) i = j ↔ g (π i) = π' j := fun i j =>
    Equiv.symm_apply_eq π'
  have hc : ∀ i j, g (π i) = π' j → i ≠ 0 → i ≠ 3 →
      corner (next hT x) j = corner x i + H.shift x.1.1 (π 0) (π 3) := fun i j hij i0 i3 => by
    rw [← hval i i0 i3, hij]
    rfl
  simp only [entry, exit, hk, Int.cast_add]
  rcases hq ((π.trans g).trans π'.symm) ((e _ _).2 h0.symm) ((e _ _).2 h2'.symm) with
    ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e] at e1 e2
    rw [if_pos e1, hc 1 1 e1 (by decide) (by decide), hc 2 3 e2 (by decide) (by decide)]
    congr 1 <;> ring
  · rw [e] at e1 e2
    have hne : g (π 1) ≠ π' 1 := fun h => by
      rw [e1] at h
      exact absurd (π'.injective h) (by decide)
    rw [if_neg hne, hc 1 3 e1 (by decide) (by decide), hc 2 1 e2 (by decide) (by decide)]
    rw [eq_sub_iff_add_eq, show corner x 1 + (H.shift x.1.1 (π 0) (π 3) : ℝ) -
      (corner x 2 + H.shift x.1.1 (π 0) (π 3)) = -(corner x 2 - corner x 1) by ring]
    field_simp
    ring

/-- Where the steps of a level curve enter their triangles. -/
def entries (hT : T.IsOrientedIdeal) (x : H.LevelStep) (i : Fin ((loop hT x).n + 1)) :
    Ioo (0 : ℝ) 1 :=
  entry ((next hT)^[(i : ℕ)] x)

/-- Where the steps of a level curve leave their triangles. -/
def exits (hT : T.IsOrientedIdeal) (x : H.LevelStep) (i : Fin ((loop hT x).n + 1)) :
    Ioo (0 : ℝ) 1 :=
  exit ((next hT)^[(i : ℕ)] x)

/-- **Level curves are simple closed curves.** -/
theorem exists_levelCurve (hT : T.IsOrientedIdeal) (x : H.LevelStep) :
    ∃ (P : M) (γ : Path P P), InjOn γ {s | (s : ℝ) < 1} ∧
      ∀ i s, γ (time i s) = chordSpot (loop hT x) (entries hT x) (exits hT x) i s := by
  refine exists_path_of_chords (loop hT x) _ _ (fun i => ?_) fun i j s s' ht hp => ?_
  · have h := iterate_succ hT x i
    have e := entry_next hT ((next hT)^[(i : ℕ)] x)
    rw [← h] at e
    exact e
  · have h0 : ((next hT)^[(i : ℕ)] x).1.2.1 0 = ((next hT)^[(j : ℕ)] x).1.2.1 0 := by
      refine ((chordPoint_apply _ (entries hT x j) (exits hT x j) s' _).1.1 ?_)
      have := (chordPoint_apply ((loop hT x).step i).2 (entries hT x i) (exits hT x i) s _).1.2 rfl
      rw [hp] at this
      exact this
    have hk := sum_chordPoint ((next hT)^[(i : ℕ)] x) s
    have hk' := sum_chordPoint ((next hT)^[(j : ℕ)] x) s'
    have ht' : ((next hT)^[(i : ℕ)] x).1.1 = ((next hT)^[(j : ℕ)] x).1.1 := ht
    have hp' : chordPoint ((next hT)^[(i : ℕ)] x).1.2.1 (entry ((next hT)^[(i : ℕ)] x))
        (exit ((next hT)^[(i : ℕ)] x)) s = chordPoint ((next hT)^[(j : ℕ)] x).1.2.1
          (entry ((next hT)^[(j : ℕ)] x)) (exit ((next hT)^[(j : ℕ)] x)) s' := hp
    rw [hp', h0, ht', hk'] at hk
    have hN : (loop hT x).n + 1 = Function.minimalPeriod (next hT) x :=
      Nat.sub_add_cancel (minimalPeriod_pos hT x)
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (i.2.trans_eq hN) (j.2.trans_eq hN)
      (levelStep_ext ht' h0 (by exact_mod_cast hk.symm)))

/-- **A map to the circle does not wind along the level curves of its heights.** -/
theorem lift_levelCurve_eq (hT : T.IsOrientedIdeal) {ℓ : C(T.truncationSurface, Circle)}
    {G : T.Tet → ∀ a, C(trianglePoints a, ℝ)} (hG : IsTriangleLift ℓ G) (hH : H.Fits G)
    (x : H.LevelStep) {P : M} (γ : Path P P)
    (hγ : ∀ i s, γ (time i s) = chordSpot (loop hT x) (entries hT x) (exits hT x) i s)
    (F : C(I, ℝ)) (hF : ∀ s hs, Circle.exp (F s) = ℓ ⟨γ s, hs⟩) : F 1 = F 0 := by
  refine sub_eq_zero.1 ((sum_lift_chord hT.1 ℓ G hG _ _ γ hγ F hF).trans ?_)
  let g : Fin ((loop hT x).n + 1) → I → ℝ := fun i s =>
    G ((loop hT x).step i).1 (((loop hT x).step i).2 0)
      (chordDot ((loop hT x).step i).2 (entries hT x i) (exits hT x i) s)
  let k : Fin ((loop hT x).n + 1) → ℝ := fun i => ((next hT)^[(i : ℕ)] x).1.2.2
  have hstep : ∀ i, g i 1 - k i * (2 * Real.pi) = g (i + 1) 0 - k (i + 1) * (2 * Real.pi) := by
    intro i
    have hk : k (i + 1) = k i + H.shift ((loop hT x).step i).1 (((loop hT x).step i).2 0)
        (((loop hT x).step i).2 3) := by
      have h := iterate_succ hT x i
      have e := next_height hT ((next hT)^[(i : ℕ)] x)
      rw [← h] at e
      exact (congrArg (Int.cast (R := ℝ)) e).trans (Int.cast_add _ _)
    have hjoin : (entries hT x (i + 1) : ℝ) =
        if T.gluingPerm ((loop hT x).step i).1 (((loop hT x).step i).2 3)
          (((loop hT x).step i).2 1) = ((loop hT x).step (i + 1)).2 1 then (exits hT x i : ℝ)
          else 1 - exits hT x i := by
      have h := iterate_succ hT x i
      have e := entry_next hT ((next hT)^[(i : ℕ)] x)
      rw [← h] at e
      exact e
    have h : g (i + 1) 0 = g i 1 + _ := hH ((loop hT x).step i).1 (((loop hT x).step i).2 0)
      (((loop hT x).step i).2 3)
      (chordDot ((loop hT x).step i).2 (entries hT x i) (exits hT x i) 1)
      ((loop hT x).step (i + 1)).1 (((loop hT x).step (i + 1)).2 0)
      (chordDot ((loop hT x).step (i + 1)).2 (entries hT x (i + 1)) (exits hT x (i + 1)) 0)
      (((loop hT x).step i).2.injective.ne (by decide)) (by simp [chordDot, chordPoint])
      (congrArg Prod.fst ((loop hT x).tet_step_succ i)) ((loop hT x).vertex_step_succ i)
      (chordPoint_zero_eq _ _ _ ((loop hT x).gluingPerm_step_three i).symm
        ((loop hT x).vertex_step_succ i) hjoin)
    rw [hk]
    linear_combination -h
  have hsum := Equiv.sum_comp (Equiv.addRight (1 : Fin ((loop hT x).n + 1)))
    fun i => g i 0 - k i * (2 * Real.pi)
  simp only [Equiv.coe_addRight, ← hstep, Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_sub_distrib]
  linear_combination hsum

end FurtherProofs.StokesIntegrality.CornerHeight

end
