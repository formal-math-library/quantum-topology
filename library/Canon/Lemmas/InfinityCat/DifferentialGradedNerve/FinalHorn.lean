import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialHorn
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Values

/-!
# Final horns in the differential graded nerve

A final horn prescribes the values of a simplex on every chain except the whole one and the one
that omits the last vertex.  Composition with its last edge carries the second unknown value into
the equation of the first.  If that composition is bijective on homology in non-negative degrees,
as a map between the complexes of morphisms out of the first vertex, both equations can be solved.

## Main definitions and results

* `InfinityCat.DGNerve.IsLiftingEdge`: the condition on the edge.
* `InfinityCat.DGNerve.Horn.exists_final_filler`: the filler.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Composition with `e` is bijective on the homology of the morphisms out of `V` in non-negative
degrees. -/
structure IsLiftingEdge {X₁ X₂ : C} (e : (hom (k := k) X₁ X₂).X 0) (V : C) : Prop where
  /-- Every cycle into the target is homologous to a composite with `e`. -/
  exists_sub_comp_eq (m : ℕ) (y : (hom (k := k) V X₂).X (m : ℤ)) :
    ((hom (k := k) V X₂).d (m : ℤ) ((m : ℤ) - 1)).hom y = 0 →
      ∃ z, ((hom (k := k) V X₁).d (m : ℤ) ((m : ℤ) - 1)).hom z = 0 ∧
        ∃ h, ((hom (k := k) V X₂).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom h =
          y + comp (k := k) 0 (m : ℤ) (m : ℤ) (zero_add _) e z
  /-- A cycle whose composite with `e` is a boundary is one. -/
  exists_d_eq (m : ℕ) (z : (hom (k := k) V X₁).X (m : ℤ))
    (h : (hom (k := k) V X₂).X ((m + 1 : ℕ) : ℤ)) :
    ((hom (k := k) V X₁).d (m : ℤ) ((m : ℤ) - 1)).hom z = 0 →
      ((hom (k := k) V X₂).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom h =
        comp (k := k) 0 (m : ℤ) (m : ℤ) (zero_add _) e z →
      ∃ x, ((hom (k := k) V X₁).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom x = z

/-- The differential of a prescription measures by how much the equations fail on the deletions
and on the pieces. -/
theorem d_rhs {N : ℕ} {X : Fin (N + 1) → C}
    (g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ))
    {m : ℕ} (i j : Fin (N + 1)) (c : Fin (m + 2) → Fin (N + 1)) :
    ((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (rhs g (m + 1) i j c) =
      ∑ t : Fin (m + 2), ((m + 2 - t : ℕ) : ℤ).negOnePow •
        ((((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
            (g (m + 1) i j (c ∘ t.succAbove)) - rhs g m i j (c ∘ t.succAbove)) -
          (((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
              (two g (p := m + 1 - t) (q := t) (by omega) i (c t) j (upperPiece c t)
                (lowerPiece c t)) -
            twoExpansion g (p := m + 1 - t) (q := t) (N := m) (by omega) i (c t) j (upperPiece c t)
              (lowerPiece c t))) := by
  rw [← sub_zero (((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom _),
    ← sum_rhs_sub_twoExpansion_eq_zero g i j c]
  conv_lhs => enter [1, 2]; unfold rhs
  simp only [map_sum, Units.smul_def, map_zsmul, map_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← smul_sub]
  congr 1
  abel

namespace Horn

variable {n : ℕ} (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{max u v}) ⟶ dgNerve k C)

/-- The inner vertices before the last one. -/
def frontVertices (n : ℕ) : Fin n → Fin (n + 3) := innerVertices n ∘ Fin.castSucc

/-- The inner vertices before the last one come before it. -/
theorem frontVertices_lt_penultimate (s : Fin n) :
    frontVertices n s < innerVertices n (Fin.last n) :=
  strictMono_innerVertices n (Fin.castSucc_lt_last s)

/-- The chain from the first vertex up to the last inner one is not covered. -/
theorem not_coveredChain_front :
    ¬ CoveredChain (Fin.last (n + 2)) 0 (innerVertices n (Fin.last n)) (frontVertices n) := by
  rintro ⟨p, hp, hi, hl, hc⟩
  obtain ⟨t, rfl⟩ := exists_innerVertices p hi.symm hp
  induction t using Fin.lastCases with
  | last => exact hl rfl
  | cast t => exact hc t rfl

/-- A chain omitting an inner vertex is covered. -/
theorem coveredChain_delete_inner (t : Fin (n + 1)) :
    CoveredChain (Fin.last (n + 2)) 0 (Fin.last (n + 2)) (innerVertices n ∘ t.succAbove) :=
  ⟨innerVertices n t, (innerVertices_lt_last _ _).ne, (innerVertices_ne_zero _ _).symm,
    (innerVertices_lt_last _ _).ne',
    fun _ h => Fin.succAbove_ne t _ ((strictMono_innerVertices n).injective h)⟩

/-- A piece above an inner vertex is covered. -/
theorem coveredChain_upper_inner (t : Fin (n + 1)) :
    CoveredChain (Fin.last (n + 2)) (innerVertices n t) (Fin.last (n + 2))
      (upperPiece (innerVertices n) t) :=
  ⟨0, Fin.last_pos.ne, innerVertices_ne_zero _ _, Fin.last_pos.ne',
    fun _ => innerVertices_ne_zero _ _⟩

/-- The piece below an inner vertex before the last one is covered. -/
theorem coveredChain_lower_inner {t : Fin (n + 1)} (ht : t ≠ Fin.last n) :
    CoveredChain (Fin.last (n + 2)) 0 (innerVertices n t) (lowerPiece (innerVertices n) t) :=
  ⟨innerVertices n (Fin.last n), (innerVertices_lt_last _ _).ne,
    (innerVertices_ne_zero _ _).symm, fun h => ht ((strictMono_innerVertices n).injective h),
    fun s h => by
      have h' := congrArg Fin.val ((strictMono_innerVertices n).injective h)
      have := s.isLt
      simp only [Fin.val_last] at h'
      have h₁ := Fin.val_ne_of_ne ht
      simp only [Fin.val_last] at h₁
      have := t.isLt
      omega⟩

/-- The deletions and pieces of the chain up to the last inner vertex are covered. -/
theorem coveredChain_front_pieces {m : ℕ} (t : Fin (m + 1)) :
    CoveredChain (Fin.last (m + 3)) 0 (innerVertices (m + 1) (Fin.last (m + 1)))
        (frontVertices (m + 1) ∘ t.succAbove) ∧
      CoveredChain (Fin.last (m + 3)) (frontVertices (m + 1) t)
        (innerVertices (m + 1) (Fin.last (m + 1))) (upperPiece (frontVertices (m + 1)) t) ∧
      CoveredChain (Fin.last (m + 3)) 0 (frontVertices (m + 1) t)
        (lowerPiece (frontVertices (m + 1)) t) :=
  ⟨⟨frontVertices (m + 1) t, (innerVertices_lt_last _ _).ne, (innerVertices_ne_zero _ _).symm,
      (frontVertices_lt_penultimate t).ne', fun _ h => Fin.succAbove_ne t _
        (Fin.castSucc_injective _ ((strictMono_innerVertices _).injective h))⟩,
    ⟨0, Fin.last_pos.ne, innerVertices_ne_zero _ _, innerVertices_ne_zero _ _,
      fun _ => innerVertices_ne_zero _ _⟩,
    ⟨innerVertices (m + 1) (Fin.last (m + 1)), (innerVertices_lt_last _ _).ne,
      (innerVertices_ne_zero _ _).symm, (frontVertices_lt_penultimate t).ne,
      fun _ => (frontVertices_lt_penultimate _).ne⟩⟩

open Classical in
/-- The values of a final filler, given the two unknown ones. -/
def finalValue (x : Value σ n 0 (innerVertices n (Fin.last n)))
    (y : Value σ (n + 1) 0 (Fin.last (n + 2))) (m : ℕ) (i l : Fin (n + 3))
    (c : Fin m → Fin (n + 3)) : Value σ m i l :=
  if h : m = n ∧ i = 0 ∧ l = innerVertices n (Fin.last n) ∧ HEq c (frontVertices n) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl) x
  else if h : m = n + 1 ∧ i = 0 ∧ l = Fin.last (n + 2) ∧ HEq c (innerVertices n) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl) y
  else chainValue σ m i l c

variable (x : Value σ n 0 (innerVertices n (Fin.last n)))
  (y : Value σ (n + 1) 0 (Fin.last (n + 2)))

/-- The final filler has the given value on the chain up to the last inner vertex. -/
theorem finalValue_front :
    finalValue σ x y n 0 (innerVertices n (Fin.last n)) (frontVertices n) = x := by
  rw [finalValue, dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

/-- The final filler has the given value on the whole chain. -/
theorem finalValue_top :
    finalValue σ x y (n + 1) 0 (Fin.last (n + 2)) (innerVertices n) = y := by
  rw [finalValue, dif_neg fun h => absurd h.1 (Nat.succ_ne_self n),
    dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

/-- On a covered chain the final filler has the value of the horn. -/
theorem finalValue_of_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : CoveredChain (Fin.last (n + 2)) i l c) :
    finalValue σ x y m i l c = chainValue σ m i l c := by
  rw [finalValue, dif_neg, dif_neg]
  · rintro ⟨rfl, rfl, rfl, e⟩
    exact not_coveredChain_innerVertices (eq_of_heq e ▸ h)
  · rintro ⟨rfl, rfl, rfl, e⟩
    exact not_coveredChain_front (eq_of_heq e ▸ h)

/-- The final filler satisfies the equation on covered chains. -/
theorem boundaryEq_finalValue_of_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsChain i l c) (hc : CoveredChain (Fin.last (n + 2)) i l c) :
    BoundaryEq (finalValue σ x y) m i l c := by
  have := boundaryEq_chainValue σ h hc
  cases m with
  | zero =>
    simp only [BoundaryEq, finalValue_of_covered σ x y hc]
    exact this
  | succ m =>
    simp only [BoundaryEq, finalValue_of_covered σ x y hc]
    refine Eq.trans this (rhs_congr (fun t => ?_) (fun t => ?_) fun t => ?_)
    · exact (finalValue_of_covered σ x y (hc.delete t)).symm
    · exact (finalValue_of_covered σ x y (hc.upper t)).symm
    · exact (finalValue_of_covered σ x y (hc.lower t)).symm

/-- The last edge of a final horn, as a morphism of degree `0`. -/
def finalEdge :
    (hom (k := k) (vertex σ (innerVertices n (Fin.last n))) (vertex σ (Fin.last (n + 2)))).X 0 :=
  chainValue σ 0 (innerVertices n (Fin.last n)) (Fin.last (n + 2)) Fin.elim0

/-- The composite at the last inner vertex in the prescription of the whole chain. -/
theorem two_inner_last
    (g : ∀ (m : ℕ) (i l : Fin (n + 3)), (Fin m → Fin (n + 3)) → Value σ m i l) :
    two g (p := n - ((Fin.last n : Fin (n + 1)) : ℕ)) (q := ((Fin.last n : Fin (n + 1)) : ℕ))
        (N := n) (by simp) 0 (innerVertices n (Fin.last n)) (Fin.last (n + 2))
        (upperPiece (innerVertices n) (Fin.last n)) (lowerPiece (innerVertices n) (Fin.last n)) =
      comp (k := k) ((0 : ℕ) : ℤ) (n : ℤ) (n : ℤ) (by simp)
        (g 0 (innerVertices n (Fin.last n)) (Fin.last (n + 2)) Fin.elim0)
        (g n 0 (innerVertices n (Fin.last n)) (frontVertices n)) :=
  two_congr (g := g) _ (Nat.zero_add n) (by simp) rfl (u' := Fin.elim0)
    (fun r => absurd r.isLt (by simp))
    (l' := frontVertices n) fun r => congrArg (innerVertices n) (Fin.ext rfl)

/-- The prescription of the whole chain, as a function of the value omitting the last vertex. -/
theorem rhs_finalValue_top :
    rhs (finalValue σ x y) n 0 (Fin.last (n + 2)) (innerVertices n) =
      rhs (chainValue σ) n 0 (Fin.last (n + 2)) (innerVertices n) +
        comp (k := k) 0 (n : ℤ) (n : ℤ) (zero_add _) (finalEdge σ) x := by
  rw [eq_comm, ← sub_eq_zero]
  unfold rhs
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last n)]
  · rw [two_inner_last σ, two_inner_last σ, finalValue_front,
      show chainValue σ n 0 (innerVertices n (Fin.last n)) (frontVertices n) = 0 by
        rw [chainValue, dif_neg fun h => not_coveredChain_front h.2],
      finalValue_of_covered σ x y (coveredChain_delete_inner _), map_zero,
      finalValue_of_covered σ x y (m := 0) (i := innerVertices n (Fin.last n))
        (l := Fin.last (n + 2)) (c := Fin.elim0)
        ⟨0, Fin.last_pos.ne, innerVertices_ne_zero _ _, Fin.last_pos.ne', fun t => t.elim0⟩,
      show (((n + 1 - ((Fin.last n : Fin (n + 1)) : ℕ) : ℕ) : ℤ)).negOnePow = -1 by simp]
    simp only [Units.neg_smul, one_smul]
    unfold finalEdge
    abel_nf
    rw [neg_one_zsmul]
    exact neg_add_cancel _
  · intro t _ ht
    unfold two
    rw [finalValue_of_covered σ x y (coveredChain_delete_inner t),
      finalValue_of_covered σ x y (coveredChain_upper_inner t),
      finalValue_of_covered σ x y (coveredChain_lower_inner ht), sub_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The last edge is a cycle. -/
theorem d_finalEdge :
    ((hom (k := k) (vertex σ (innerVertices n (Fin.last n))) (vertex σ (Fin.last (n + 2)))).d 0
      (-1)).hom (finalEdge σ) = 0 :=
  boundaryEq_chainValue σ (m := 0) ⟨Fin.le_last _, fun s => s.elim0, fun s => s.elim0,
    fun s => s.elim0⟩ ⟨0, Fin.last_pos.ne, innerVertices_ne_zero _ _, Fin.last_pos.ne',
      fun t => t.elim0⟩

/-- The differential of a composite with the last edge. -/
theorem d_comp_finalEdge {q q' : ℤ} (hq : q' + 1 = q)
    (z : (hom (k := k) (vertex σ 0) (vertex σ (innerVertices n (Fin.last n)))).X q) :
    ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (n + 2)))).d q q').hom
        (comp (k := k) 0 q q (zero_add q) (finalEdge σ) z) =
      comp (k := k) 0 q' q' (zero_add q') (finalEdge σ)
        (((hom (k := k) (vertex σ 0) (vertex σ (innerVertices n (Fin.last n)))).d q q').hom z) := by
  rw [EnrichedDGCategory.leibniz (k := k) 0 q q (-1) q' q' (zero_add q) (by norm_num) hq hq,
    d_finalEdge, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]

/-- With the unknown values set to zero, the differential of the prescription of the whole chain
is minus the composite of the last edge with the prescription of the chain before it. -/
theorem d_rhs_chainValue_top {m : ℕ}
    (σ : (Λ[m + 3, Fin.last (m + 3)] : SSet.{max u v}) ⟶ dgNerve k C) :
    ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
        (rhs (chainValue σ) (m + 1) 0 (Fin.last (m + 3)) (innerVertices (m + 1))) =
      -comp (k := k) 0 (m : ℤ) (m : ℤ) (zero_add _) (finalEdge σ)
        (rhs (chainValue σ) m 0 (innerVertices (m + 1) (Fin.last (m + 1)))
          (frontVertices (m + 1))) := by
  have hch : IsChain (0 : Fin (m + 4)) (Fin.last (m + 3)) (innerVertices (m + 1)) :=
    isChain_mid (m + 2)
  rw [d_rhs, Finset.sum_eq_single (Fin.last (m + 1))]
  · rw [show ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d ((m + 1 : ℕ) : ℤ)
        (m : ℤ)).hom (chainValue σ (m + 1) 0 (Fin.last (m + 3))
          (innerVertices (m + 1) ∘ (Fin.last (m + 1)).succAbove)) =
        rhs (chainValue σ) m 0 (Fin.last (m + 3))
          (innerVertices (m + 1) ∘ (Fin.last (m + 1)).succAbove) from
      boundaryEq_chainValue σ (hch.delete _) (coveredChain_delete_inner _),
      sub_self, two_inner_last σ,
      show chainValue σ (m + 1) 0 (innerVertices (m + 1) (Fin.last (m + 1)))
          (frontVertices (m + 1)) = 0 by
        rw [chainValue, dif_neg fun h => not_coveredChain_front h.2],
      map_zero, map_zero, zero_sub, zero_sub, neg_neg,
      show (((m + 2 - ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) : ℕ) : ℤ)).negOnePow = -1 by simp,
      Units.neg_smul, one_smul]
    congr 1
    refine Eq.trans ?_ (twoExpansion_zero_left (g := chainValue σ) (q := m) (N := m)
      (by omega) (i := 0) (v := innerVertices (m + 1) (Fin.last (m + 1))) (j := Fin.last (m + 3))
      Fin.elim0 (frontVertices (m + 1)))
    exact twoExpansion_congr (g := chainValue σ) _ _ (by simp)
      (fun r => absurd r.isLt (by simp)) fun r => congrArg (innerVertices (m + 1)) (Fin.ext rfl)
  · intro t _ ht
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    rw [sub_eq_zero.2 (show ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d
      ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (chainValue σ (m + 1) 0 (Fin.last (m + 3))
        (innerVertices (m + 1) ∘ t.succAbove)) = _ from
      boundaryEq_chainValue σ (hch.delete t) (coveredChain_delete_inner t)), eq_comm, sub_eq_zero]
    exact d_two_eq (g := chainValue σ) _ _ _
      (boundaryEq_chainValue σ (hch.upper t) (coveredChain_upper_inner t))
      (boundaryEq_chainValue σ (hch.lower t) (coveredChain_lower_inner ht))
  · exact fun h => absurd (Finset.mem_univ _) h

variable (he : IsLiftingEdge (finalEdge σ) (vertex σ 0))

include he in
/-- Some pair of values satisfies both remaining equations. -/
theorem exists_finalValue : ∃ (x : Value σ n 0 (innerVertices n (Fin.last n)))
    (y : Value σ (n + 1) 0 (Fin.last (n + 2))),
    BoundaryEq (finalValue σ x y) n 0 (innerVertices n (Fin.last n)) (frontVertices n) ∧
      BoundaryEq (finalValue σ x y) (n + 1) 0 (Fin.last (n + 2)) (innerVertices n) := by
  have hch : IsChain (0 : Fin (n + 3)) (Fin.last (n + 2)) (innerVertices n) := isChain_mid (n + 1)
  cases n with
  | zero =>
    obtain ⟨z, hz, y, hy⟩ := he.exists_sub_comp_eq 0
      (rhs (chainValue σ) 0 0 (Fin.last 2) (innerVertices 0)) (by
        rw [show rhs (chainValue σ) 0 0 (Fin.last 2) (innerVertices 0) =
          ((1 : ℕ) : ℤ).negOnePow • chainValue σ 0 0 (Fin.last 2)
            (innerVertices 0 ∘ Fin.succAbove 0) by
          unfold rhs
          rw [Fin.sum_univ_one]
          congr 1
          rw [sub_eq_self]
          refine Eq.trans (two_inner_last σ (chainValue σ)) ?_
          rw [show chainValue σ 0 0 (innerVertices 0 (Fin.last 0)) (frontVertices 0) = 0 by
            rw [chainValue, dif_neg fun h => not_coveredChain_front h.2], map_zero],
          Units.smul_def, map_zsmul]
        refine (congrArg _ ?_).trans (smul_zero _)
        exact boundaryEq_chainValue σ (hch.delete 0) (coveredChain_delete_inner 0))
    refine ⟨z, y, ?_, ?_⟩
    · simp only [BoundaryEq, finalValue_front]
      exact hz
    · simp only [BoundaryEq, finalValue_top, rhs_finalValue_top]
      exact hy
  | succ m =>
    let a := rhs (chainValue σ) m 0 (innerVertices (m + 1) (Fin.last (m + 1)))
      (frontVertices (m + 1))
    have hfront : IsChain (0 : Fin (m + 4)) (innerVertices (m + 1) (Fin.last (m + 1)))
        (frontVertices (m + 1)) :=
      ⟨Fin.zero_le _, ((strictMono_innerVertices _).comp Fin.strictMono_castSucc).monotone,
        fun _ => Fin.zero_le _, fun s => (frontVertices_lt_penultimate s).le⟩
    have ha : ∀ x y, rhs (finalValue σ x y) m 0 (innerVertices (m + 1) (Fin.last (m + 1)))
        (frontVertices (m + 1)) = a := fun x y => rhs_congr
      (fun t => finalValue_of_covered σ x y (coveredChain_front_pieces t).1)
      (fun t => finalValue_of_covered σ x y (coveredChain_front_pieces t).2.1)
      (fun t => finalValue_of_covered σ x y (coveredChain_front_pieces t).2.2)
    have hda : ((hom (k := k) (vertex σ 0)
        (vertex σ (innerVertices (m + 1) (Fin.last (m + 1))))).d (m : ℤ) ((m : ℤ) - 1)).hom a =
        0 :=
      d_rhs_eq_zero (chainValue σ) _ _ _
        (fun t => boundaryEq_chainValue σ (hfront.delete t) (coveredChain_front_pieces t).1)
        (fun t => boundaryEq_chainValue σ (hfront.upper t) (coveredChain_front_pieces t).2.1)
        (fun t => boundaryEq_chainValue σ (hfront.lower t) (coveredChain_front_pieces t).2.2)
        _ (by omega)
    obtain ⟨x₀, hx₀⟩ := he.exists_d_eq m a
      (-rhs (chainValue σ) (m + 1) 0 (Fin.last (m + 3)) (innerVertices (m + 1))) hda
      (by rw [map_neg, d_rhs_chainValue_top σ, neg_neg])
    obtain ⟨z, hz, y, hy⟩ := he.exists_sub_comp_eq (m + 1)
      (rhs (chainValue σ) (m + 1) 0 (Fin.last (m + 3)) (innerVertices (m + 1)) +
        comp (k := k) 0 ((m + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) (zero_add _) (finalEdge σ) x₀) (by
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, map_add, d_rhs_chainValue_top σ,
        d_comp_finalEdge σ (Nat.cast_succ m).symm, hx₀, neg_add_cancel])
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega] at hz
    refine ⟨x₀ + z, y, ?_, ?_⟩
    · simp only [BoundaryEq, finalValue_front, map_add, hx₀, hz, add_zero, ha]
    · simp only [BoundaryEq, finalValue_top, rhs_finalValue_top]
      rw [hy, map_add]
      abel

/-- A strict chain that misses no vertex but possibly the last is one of two. -/
theorem eq_of_not_covered_final {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsStrictChain i l c) (hc : ¬ CoveredChain (Fin.last (n + 2)) i l c) :
    i = 0 ∧ ((l = Fin.last (n + 2) ∧ m = n + 1 ∧ HEq c (innerVertices n)) ∨
      (l = innerVertices n (Fin.last n) ∧ m = n ∧ HEq c (frontVertices n))) := by
  classical
  have cov : ∀ p, p ≠ Fin.last (n + 2) → p = i ∨ p = l ∨ ∃ t, c t = p := fun p hp => by
    by_contra hh
    simp only [not_or, not_exists] at hh
    exact hc ⟨p, hp, Ne.symm hh.1, Ne.symm hh.2.1, hh.2.2⟩
  obtain rfl : i = 0 := by
    rcases cov 0 Fin.last_pos.ne with e | e | ⟨t, e⟩
    · exact e.symm
    · exact absurd h.lt (e ▸ Fin.not_lt_zero i)
    · exact absurd (h.left_lt t) (e ▸ Fin.not_lt_zero i)
  have hsub : ∀ t, ∃ s, innerVertices n s = c t := fun t =>
    exists_innerVertices _ (h.left_lt t).ne' ((h.lt_right t).trans_le (Fin.le_last l)).ne
  have hsup : ∀ s, innerVertices n s ≠ l → ∃ t, c t = innerVertices n s := fun s hs => by
    rcases cov _ (innerVertices_lt_last n s).ne with e | e | e
    · exact absurd e (innerVertices_ne_zero _ _)
    · exact absurd e hs
    · exact e
  refine ⟨rfl, ?_⟩
  by_cases hl : l = Fin.last (n + 2)
  · left
    have hr : Set.range c = Set.range (innerVertices n) :=
      Set.Subset.antisymm (Set.range_subset_iff.2 hsub) (Set.range_subset_iff.2 fun s =>
        hsup s (hl ▸ (innerVertices_lt_last n s).ne))
    have hm : m = n + 1 := by
      have := congrArg Set.ncard hr
      rwa [Set.ncard_range_of_injective h.strictMono.injective,
        Set.ncard_range_of_injective (strictMono_innerVertices n).injective, Nat.card_fin,
        Nat.card_fin] at this
    subst hm
    exact ⟨hl, rfl, heq_of_eq ((h.strictMono.range_inj (strictMono_innerVertices n)).1 hr)⟩
  · right
    obtain ⟨r, hr⟩ := exists_innerVertices l h.lt.ne' hl
    obtain rfl : r = Fin.last n := by
      by_contra hne
      obtain ⟨t, ht⟩ := hsup (Fin.last n) fun e =>
        hne ((strictMono_innerVertices n).injective (hr.trans e.symm))
      have := h.lt_right t
      rw [ht, ← hr] at this
      exact (this.trans_le ((strictMono_innerVertices n).monotone (Fin.le_last r))).false
    subst hr
    have hmono : StrictMono (frontVertices n) :=
      (strictMono_innerVertices n).comp Fin.strictMono_castSucc
    have hr : Set.range c = Set.range (frontVertices n) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ?_)
        (Set.range_subset_iff.2 fun s => hsup _ (frontVertices_lt_penultimate s).ne)
      obtain ⟨s, hs⟩ := hsub t
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.2 (show s ≠ Fin.last n from fun e =>
        (h.lt_right t).ne (hs.symm.trans (congrArg (innerVertices n) e)))
      exact ⟨s', hs⟩
    have hm : m = n := by
      have := congrArg Set.ncard hr
      rwa [Set.ncard_range_of_injective h.strictMono.injective,
        Set.ncard_range_of_injective hmono.injective, Nat.card_fin, Nat.card_fin] at this
    subst hm
    exact ⟨rfl, rfl, heq_of_eq ((h.strictMono.range_inj hmono).1 hr)⟩

include he in
/-- A final horn whose last edge satisfies the lifting condition has a filler. -/
theorem exists_final_filler : ∃ s : Simplex k C (n + 2),
    ∀ {l : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (hα : Covered (Fin.last (n + 2)) α),
      s.map α = value σ α hα := by
  obtain ⟨x, y, hx, hy⟩ := exists_finalValue σ he
  have heq : ∀ {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}, IsStrictChain i l c →
      BoundaryEq (finalValue σ x y) m i l c := fun {m i l c} h => by
    by_cases hc : CoveredChain (Fin.last (n + 2)) i l c
    · exact boundaryEq_finalValue_of_covered σ x y h.isChain hc
    obtain ⟨rfl, ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩⟩ := eq_of_not_covered_final h hc
    · obtain rfl := eq_of_heq e
      exact hy
    · obtain rfl := eq_of_heq e
      exact hx
  refine ⟨{ obj := vertex σ
            f := fun m i l c _ => finalValue σ x y m i l c
            f_self := fun i c h => ?_
            f_eq_zero := fun m i l c _ hs => ?_
            d_f_zero := fun i l c _ hs => heq hs
            d_f_succ := fun m i l c _ hs => heq hs }, fun α hα => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := exists_ne_ne (Fin.last (n + 2)) i
    rw [finalValue_of_covered σ x y ⟨p, hp, hp'.symm, hp'.symm, fun a => a.elim0⟩,
      chainValue_self σ i c h]
  · rw [finalValue, dif_neg, dif_neg, chainValue_eq_zero σ m i l c hs]
    · rintro ⟨h', rfl, rfl, e⟩
      obtain rfl : m = n := Nat.succ_injective h'
      obtain rfl := eq_of_heq e
      exact hs ⟨Fin.last_pos, strictMono_innerVertices _,
        fun _ => Fin.pos_of_ne_zero (innerVertices_ne_zero _ _),
        fun _ => innerVertices_lt_last _ _⟩
    · rintro ⟨rfl, rfl, rfl, e⟩
      obtain rfl := eq_of_heq e
      exact hs ⟨Fin.pos_of_ne_zero (innerVertices_ne_zero _ _),
        (strictMono_innerVertices _).comp Fin.strictMono_castSucc,
        fun _ => Fin.pos_of_ne_zero (innerVertices_ne_zero _ _), frontVertices_lt_penultimate⟩
  · rw [← Simplex.castObj_eq (value σ α hα) (vertex σ ∘ α) (value_obj σ α hα)]
    refine Simplex.ext_of_f rfl (heq_of_eq ?_)
    funext m a b e h
    exact (finalValue_of_covered σ x y (hα.chain a b e)).trans (chainValue_map σ α hα a b e h)

end Horn

end InfinityCat.DGNerve
