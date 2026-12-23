/-
The chains of the spine attached to tuples of dimensions in a lifted flag.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineChains

/-!
# Cells of flags

A tuple of dimensions in a lifted flag gives a chain of the spine: a node, a path, a signed disc.
These chains commute with the boundaries, and they depend only on the cells of the given
dimensions, that is, they are unchanged by the exchanges of flags at the other dimensions.

* `TuraevViro.GluedTetrahedra.cellChain`: the chain.
* `TuraevViro.GluedTetrahedra.spineMatrix_mulVec_cellChain`: its boundary.
* `TuraevViro.GluedTetrahedra.SameCells`, `cellChain_eq_of_sameCells`: its invariance.
-/

noncomputable section

open Function Equiv
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

/-- The sign of an ordering of the three dimensions, zero on repetitions. -/
def tripleSign (k : Fin 3 → Fin 3) : ℤ :=
  ((k 1 : ℤ) - k 0) * ((k 2 : ℤ) - k 0) * ((k 2 : ℤ) - k 1) / 2

/-- The sign vanishes on orderings that miss a dimension. -/
theorem tripleSign_eq_zero : ∀ (k : Fin 3 → Fin 3) (m : Fin 3), (∀ i, k i ≠ m) →
    tripleSign k = 0 := by
  decide +kernel

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)

/-- The chain of the spine of a tuple of dimensions in a lifted flag. -/
def cellChain : ∀ n, T.LiftedFlag x₀ → (Fin (n + 1) → Fin 3) → T.SpineCell n → LoopRing x₀
  | 0, z, k => flagPoint γ h z (k 0)
  | 1, z, k => flagEdge γ h z (k 0) (k 1)
  | 2, z, k => tripleSign k • flagDisc γ h z
  | _ + 3, _, _ => 0

/-- The paths between the cells of a flag have these ends. -/
theorem spineMatrix_mulVec_flagEdge (z : T.LiftedFlag x₀) (i j : Fin 3) :
    (spineMatrix γ h 0).mulVec (flagEdge γ h z i j) = flagPoint γ h z j - flagPoint γ h z i := by
  have h0 := spineMatrix_mulVec_edgeToTet γ h z
  have h1 := spineMatrix_mulVec_faceToTet γ h z
  have hf : (spineMatrix γ h 0).mulVec (edgeToTet γ h (falseFlag γ z)) =
      flagPoint γ h z 1 - flagPoint γ h z 0 := by
    have h2 := congrArg ((spineMatrix γ h 0).mulVec) (spineMatrix_mulVec_flagDisc γ h z)
    rw [Matrix.mulVec_mulVec, spineMatrix_mul, Matrix.zero_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, h0, h1] at h2
    rw [show spinePoint z.1 z.2.2 - flagPoint γ h z 1 - (spinePoint z.1 z.2.2 - flagPoint γ h z 0) =
      flagPoint γ h z 0 - flagPoint γ h z 1 by abel] at h2
    exact (neg_eq_of_add_eq_zero_right h2.symm).symm.trans (neg_sub _ _)
  have h2 : flagPoint γ h z 2 = spinePoint z.1 z.2.2 := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [flagEdge, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.mulVec_zero, Matrix.mulVec_neg, hf, h0, h1, h2,
      sub_self, neg_sub]

/-- **The chains of a flag commute with the boundaries.** -/
theorem spineMatrix_mulVec_cellChain :
    ∀ n (z : T.LiftedFlag x₀) (k : Fin (n + 2) → Fin 3),
      (spineMatrix γ h n).mulVec (cellChain γ h (n + 1) z k) =
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • cellChain γ h n z (k ∘ i.succAbove)
  | 0, z, k => by
    refine (spineMatrix_mulVec_flagEdge γ h z (k 0) (k 1)).trans ?_
    rw [Fin.sum_univ_two]
    simp [cellChain, sub_eq_add_neg]
  | 1, z, k => by
    rw [Fin.sum_univ_three]
    refine ((Matrix.mulVec_smul _ (tripleSign k) (flagDisc γ h z)).trans
      (congrArg _ (spineMatrix_mulVec_flagDisc γ h z))).trans ?_
    simp only [cellChain, comp_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
      neg_one_smul, show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
      show (0 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
      show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
      show (1 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
      show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
      show (2 : Fin 3).succAbove (1 : Fin 2) = 1 from rfl]
    obtain ⟨a, ha⟩ : ∃ a, k 0 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, k 1 = b := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, k 2 = c := ⟨_, rfl⟩
    simp only [tripleSign, ha, hb, hc]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [flagEdge] <;> abel
  | 2, z, k => by
    rw [show spineMatrix γ h 2 = 0 from rfl, Matrix.zero_mulVec]
    simp only [cellChain, smul_smul, ← Finset.sum_smul]
    rw [show ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * tripleSign (k ∘ i.succAbove) = 0 by
      revert k
      decide +kernel, zero_smul]
  | _ + 3, z, k => by simp [cellChain]

/-- An exchange of flags at a dimension outside `J`, the cells of the dimension `j + 1` being
indexed by `j`. -/
def CellStep (J : Finset (Fin 3)) (z z' : T.LiftedFlag x₀) : Prop :=
  z' = (z.1, z.2.1 * swap 0 1, z.2.2) ∨ (0 ∉ J ∧ z' = (z.1, z.2.1 * swap 1 2, z.2.2)) ∨
    (1 ∉ J ∧ z' = (z.1, z.2.1 * swap 2 3, z.2.2)) ∨
    (2 ∉ J ∧ ∃ f : T.Face, T.side (f, false) = (z.1, z.2.1 3) ∧
      z' = ((T.side (f, true)).1, T.perm f * z.2.1, T.crossingLoop γ f * z.2.2))

/-- Flags joined by exchanges at dimensions outside `J`. -/
def SameCells (J : Finset (Fin 3)) : T.LiftedFlag x₀ → T.LiftedFlag x₀ → Prop :=
  Relation.EqvGen (CellStep γ J)

/-- Flags with wedges at one edge and equal labels have equal chains from the edge. -/
theorem flag_congr {z z' : T.LiftedFlag x₀} (hg : z'.2.2 = z.2.2)
    (hw : flagWedge z'.1 z'.2.1 = flagWedge z.1 z.2.1 ∨
      flagWedge z'.1 z'.2.1 = Wedge.reverse T (flagWedge z.1 z.2.1)) :
    edgeToTet γ h z' = edgeToTet γ h z ∧ edgeLift γ h z' = edgeLift γ h z ∧
      Wedge.edgeClass T (flagWedge z'.1 z'.2.1) = Wedge.edgeClass T (flagWedge z.1 z.2.1) ∧
      place h (flagWedge z'.1 z'.2.1) = place h (flagWedge z.1 z.2.1) ∧
      forwardWedge h (flagWedge z'.1 z'.2.1) = forwardWedge h (flagWedge z.1 z.2.1) := by
  have hl : edgeLift γ h z' = edgeLift γ h z := by
    rcases hw with e | e <;> simp [edgeLift, e, hg, wedgeLabel_reverse]
  have he : Wedge.edgeClass T (flagWedge z'.1 z'.2.1) =
      Wedge.edgeClass T (flagWedge z.1 z.2.1) := by
    rcases hw with e | e <;> simp [e, Wedge.edgeClass_reverse]
  have hp : place h (flagWedge z'.1 z'.2.1) = place h (flagWedge z.1 z.2.1) ∧
      forwardWedge h (flagWedge z'.1 z'.2.1) = forwardWedge h (flagWedge z.1 z.2.1) := by
    rcases hw with e | e <;> rw [e]
    · exact ⟨rfl, rfl⟩
    · exact forwardWedge_reverse h _
  exact ⟨by rw [edgeToTet, edgeToTet, he, hp.1, hl], hl, he, hp⟩

/-- The path from the face of a flag sees only the side and the lift. -/
theorem faceToTet_congr {t : T.Tet} {π π' : Perm (Fin 4)} {g : FundamentalGroup M x₀}
    (hπ : π' 3 = π 3) :
    faceToTet γ ((t, π', g) : T.LiftedFlag x₀) = faceToTet γ (t, π, g) := by
  have e : flagFace ((t, π', g) : T.LiftedFlag x₀) = flagFace (t, π, g) := by
    simp only [flagFace, hπ]
  unfold faceToTet
  rw [e]

/-- Wedges of flags of one tetrahedron with one pair of first two vertices. -/
theorem flagWedge_eq_or {t : T.Tet} {π π' : Perm (Fin 4)}
    (hπ : π' 0 = π 0 ∧ π' 1 = π 1 ∨ π' 0 = π 1 ∧ π' 1 = π 0) :
    flagWedge t π' = flagWedge t π ∨ flagWedge t π' = Wedge.reverse T (flagWedge t π) := by
  obtain ⟨a, b, c⟩ := flagWedge_spec t π
  obtain ⟨a', b', c'⟩ := flagWedge_spec t π'
  exact Wedge.eq_or_reverse (a'.trans a.symm) (by rw [b, c, b', c']; exact hπ)

/-- A flag on the first side of its face is its own partner. -/
theorem falseFlag_of_side_false {z : T.LiftedFlag x₀} {f : T.Face}
    (hf : T.side (f, false) = (z.1, z.2.1 3)) : falseFlag γ z = z := by
  simp [falseFlag, flagFace, ← hf]

/-- The flag across the face of a flag on the first side has it as partner. -/
theorem falseFlag_cross {z : T.LiftedFlag x₀} {f : T.Face}
    (hf : T.side (f, false) = (z.1, z.2.1 3)) :
    falseFlag γ ((T.side (f, true)).1, T.perm f * z.2.1, T.crossingLoop γ f * z.2.2) = z := by
  have h1 : (T.side (f, false)).1 = z.1 := by rw [hf]
  have h3 : T.perm f (z.2.1 3) = (T.side (f, true)).2 := by
    rw [← T.perm_apex f, show (T.side (f, false)).2 = z.2.1 3 by rw [hf]]
  simp [falseFlag, flagFace, Perm.mul_apply, h3, h1, ← Perm.inv_def, ← mul_assoc]

/-- Across a face the edge of a flag is the same lifted edge. -/
theorem edgeLift_cross {z : T.LiftedFlag x₀} {f : T.Face}
    (hf : T.side (f, false) = (z.1, z.2.1 3)) :
    let z' : T.LiftedFlag x₀ :=
      ((T.side (f, true)).1, T.perm f * z.2.1, T.crossingLoop γ f * z.2.2)
    Wedge.edgeClass T (flagWedge z'.1 z'.2.1) = Wedge.edgeClass T (flagWedge z.1 z.2.1) ∧
      edgeLift γ h z' = edgeLift γ h z := by
  obtain ⟨t, π, g⟩ := z
  obtain ⟨a, b, c⟩ := flagWedge_spec t π
  -- the wedge of the flag that leaves through the face
  obtain ⟨u, hu, hu2, hu01⟩ : ∃ u, (u = flagWedge t π ∨ u = Wedge.reverse T (flagWedge t π)) ∧
      u.2.1 2 = π 3 ∧ (u.2.1 0 = π 0 ∧ u.2.1 1 = π 1 ∨ u.2.1 0 = π 1 ∧ u.2.1 1 = π 0) := by
    unfold flagWedge
    split_ifs with hπ
    · exact ⟨_, Or.inr rfl, by simp [Wedge.reverse, Perm.mul_apply, swap_apply_def],
        Or.inr (by simp [Wedge.reverse, Perm.mul_apply, swap_apply_def])⟩
    · exact ⟨_, Or.inl rfl, by simp [Perm.mul_apply],
        Or.inl (by simp [Perm.mul_apply, swap_apply_def])⟩
  have hut : u.1 = t := by
    rcases hu with e | e <;> rw [e]
    · exact a
    · exact a
  have ht : (T.side (f, false)).1 = t := by rw [hf]
  have h3 : (T.side (f, false)).2 = π 3 := by rw [hf]
  have hg : T.gluingPerm u.1 (u.2.1 2) = T.perm f := by
    rw [hut, hu2, ← ht, ← h3, T.gluingPerm_side_false]
  have hl : wedgeLabel γ h u = wedgeLabel γ h (flagWedge t π) := by
    rcases hu with e | e <;> simp [e, wedgeLabel_reverse]
  have he : Wedge.edgeClass T u = Wedge.edgeClass T (flagWedge t π) := by
    rcases hu with e | e <;> simp [e, Wedge.edgeClass_reverse]
  have hn : flagWedge (T.side (f, true)).1 (T.perm f * π) = nextWedge h u ∨
      flagWedge (T.side (f, true)).1 (T.perm f * π) = Wedge.reverse T (nextWedge h u) := by
    obtain ⟨a', b', c'⟩ := flagWedge_spec (T.side (f, true)).1 (T.perm f * π)
    refine Wedge.eq_or_reverse (a'.trans ?_) ?_
    · show _ = (T.neighbourSide u.1 (u.2.1 2)).1
      rw [hut, hu2, ← ht, ← h3, T.neighbourSide_side_false]
    · rw [b', c']
      rcases hu01 with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exact Or.inl (by simp [nextWedge, Perm.mul_apply, swap_apply_def, hg, e0, e1])
      · exact Or.inr (by simp [nextWedge, Perm.mul_apply, swap_apply_def, hg, e0, e1])
  intro z'
  have hedge : Wedge.edgeClass T (flagWedge z'.1 z'.2.1) = Wedge.edgeClass T (flagWedge t π) := by
    rcases hn with e | e <;> simp [z', e, Wedge.edgeClass_reverse, Wedge.edgeClass_nextWedge h, he]
  have hlab : wedgeLabel γ h (flagWedge z'.1 z'.2.1) =
      T.crossingLoop γ f * wedgeLabel γ h (flagWedge t π) := by
    have : wedgeLabel γ h (nextWedge h u) =
        T.crossingLoop γ f * wedgeLabel γ h (flagWedge t π) := by
      rw [wedgeLabel_nextWedge, hl, hut, hu2, ← ht, ← h3, T.sideLoop_side_false]
    rcases hn with e | e <;> simp [z', e, wedgeLabel_reverse, this]
  refine ⟨hedge, ?_⟩
  show (wedgeLabel γ h (flagWedge z'.1 z'.2.1))⁻¹ * z'.2.2 = (wedgeLabel γ h (flagWedge t π))⁻¹ * g
  rw [hlab, show z'.2.2 = T.crossingLoop γ f * g from rfl, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-- Exchanges outside `J` keep the cells and their paths of dimensions in `J`, and the disc. -/
theorem flag_invariant_of_cellStep {J : Finset (Fin 3)} {z z' : T.LiftedFlag x₀}
    (hs : CellStep γ J z z') :
    (∀ i ∈ J, flagPoint γ h z' i = flagPoint γ h z i) ∧
      (∀ i ∈ J, ∀ j ∈ J, flagEdge γ h z' i j = flagEdge γ h z i j) ∧
      ((∀ i, i ∈ J) → flagDisc γ h z' = flagDisc γ h z) := by
  obtain ⟨t, π, g⟩ := z
  have hfalse : ∀ σ : Perm (Fin 4), σ 3 = 3 → falseFlag γ (t, π * σ, g) =
      ((falseFlag γ (t, π, g)).1, (falseFlag γ (t, π, g)).2.1 * σ,
        (falseFlag γ (t, π, g)).2.2) := by
    intro σ hσ
    obtain ⟨f, b, hside⟩ := T.exists_side_eq (t, π 3)
    have hb : T.side.symm (t, π 3) = (f, b) := by rw [← hside, Equiv.symm_apply_apply]
    simp only [falseFlag, flagFace, Perm.mul_apply, hσ, hb]
    cases b <;> simp [mul_assoc]
  rcases hs with rfl | ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, f, hf, rfl⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := flag_congr γ h (z := (t, π, g)) (z' := (t, π * swap 0 1, g))
      rfl (flagWedge_eq_or (by simp [Perm.mul_apply]))
    have c6 : edgeToTet γ h (falseFlag γ (t, π * swap 0 1, g)) =
        edgeToTet γ h (falseFlag γ (t, π, g)) := by
      rw [hfalse _ (by decide)]
      refine (flag_congr γ h (z := falseFlag γ (t, π, g))
        (z' := ((falseFlag γ (t, π, g)).1, (falseFlag γ (t, π, g)).2.1 * swap 0 1,
          (falseFlag γ (t, π, g)).2.2)) rfl (flagWedge_eq_or ?_)).1
      simp [Perm.mul_apply]
    have c7 : faceToTet γ (t, π * swap 0 1, g) = faceToTet γ (t, π, g) :=
      faceToTet_congr γ (by simp [Perm.mul_apply, swap_apply_def])
    have c8 : flagFace ((t, π * swap 0 1, g) : T.LiftedFlag x₀) = flagFace (t, π, g) := by
      simp [flagFace, Perm.mul_apply, swap_apply_def]
    refine ⟨fun i _ => ?_, fun i _ j _ => ?_, fun _ => ?_⟩
    · fin_cases i
      · simp only [flagPoint, Matrix.cons_val_zero, Fin.zero_eta, c2, c3]
      · simp [flagPoint, hfalse _ (show swap (0 : Fin 4) 1 3 = 3 by decide)]
      · rfl
    · simp only [flagEdge, c1, c6, c7]
    · have hc : flagCoeff h ((t, π * swap 0 1, g) : T.LiftedFlag x₀) = flagCoeff h (t, π, g) := by
        simp only [flagCoeff, c8, c4, c5, c3, Perm.mul_apply,
          show swap (0 : Fin 4) 1 3 = 3 by decide]
      simp only [flagDisc, c2, c3, hc]
  · have c7 : faceToTet γ (t, π * swap 1 2, g) = faceToTet γ (t, π, g) :=
      faceToTet_congr γ (by simp [Perm.mul_apply, swap_apply_def])
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun hall => absurd (hall 0) h0⟩
    · fin_cases i
      · exact absurd hi h0
      · simp [flagPoint, hfalse _ (show swap (1 : Fin 4) 2 3 = 3 by decide)]
      · rfl
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd hi h0 | exact absurd hj h0 | simp [flagEdge, c7]
  · obtain ⟨c1, c2, c3, -, -⟩ := flag_congr γ h (z := (t, π, g)) (z' := (t, π * swap 2 3, g))
      rfl (flagWedge_eq_or (by simp [Perm.mul_apply, swap_apply_def]))
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun hall => absurd (hall 1) h1⟩
    · fin_cases i
      · simp only [flagPoint, Matrix.cons_val_zero, Fin.zero_eta, c2, c3]
      · exact absurd hi h1
      · rfl
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd hi h1 | exact absurd hj h1 | simp [flagEdge, c1]
  · obtain ⟨c3, c2⟩ := edgeLift_cross γ h (z := (t, π, g)) hf
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun hall => absurd (hall 2) h2⟩
    · fin_cases i
      · simp only [flagPoint, Matrix.cons_val_zero, Fin.zero_eta, c2, c3]
      · simp [flagPoint, falseFlag_cross γ hf, falseFlag_of_side_false γ hf]
      · exact absurd hi h2
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd hi h2
        | exact absurd hj h2
        | simp [flagEdge, falseFlag_cross γ hf, falseFlag_of_side_false γ hf]

/-- **The chain depends only on the cells of its dimensions.** -/
theorem cellChain_eq_of_sameCells {J : Finset (Fin 3)} {z z' : T.LiftedFlag x₀}
    (hs : SameCells γ J z z') (n : ℕ) (k : Fin (n + 1) → Fin 3) (hk : ∀ i, k i ∈ J) :
    cellChain γ h n z' k = cellChain γ h n z k := by
  induction hs with
  | rel a b hab =>
    obtain ⟨h0, h1, h2⟩ := flag_invariant_of_cellStep γ h hab
    match n with
    | 0 => exact h0 _ (hk 0)
    | 1 => exact h1 _ (hk 0) _ (hk 1)
    | 2 =>
      by_cases hall : ∀ i, i ∈ J
      · simp only [cellChain, h2 hall]
      · obtain ⟨m, hm⟩ := not_forall.1 hall
        have hz := tripleSign_eq_zero k m fun i e => hm (e ▸ hk i)
        simp [cellChain, hz]
    | n + 3 => rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

end TuraevViro.GluedTetrahedra

end
