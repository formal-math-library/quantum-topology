import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory

/-!
# Initial horns in the differential graded nerve

An initial horn prescribes the values of a simplex on every chain except the whole one and the one
that omits the first vertex.  If precomposition with its initial edge is surjective and has
acyclic kernel on morphisms into the last vertex, the second value can be chosen so that the
prescribed differential of the whole chain vanishes, and the whole chain then takes the value
zero.

## Main definitions and results

* `InfinityCat.DGNerve.IsExtensionEdge`: the condition on the edge.
* `InfinityCat.DGNerve.Horn.exists_initial_filler`: the filler.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Precomposition with `e` is surjective and has acyclic kernel on morphisms into `V`. -/
structure IsExtensionEdge {X₀ X₁ : C} (e : (hom (k := k) X₀ X₁).X 0) (V : C) : Prop where
  /-- Every morphism out of the source extends along `e`. -/
  exists_comp_eq (q : ℤ) (y : (hom (k := k) X₀ V).X q) :
    ∃ x, comp (k := k) q 0 q (add_zero q) x e = y
  /-- Every cycle that vanishes on the source is the boundary of a morphism that does. -/
  exists_d_eq (q q' q'' : ℤ) (_ : q' + 1 = q) (_ : q'' + 1 = q')
    (z : (hom (k := k) X₁ V).X q') :
    comp (k := k) q' 0 q' (add_zero q') z e = 0 → ((hom (k := k) X₁ V).d q' q'').hom z = 0 →
      ∃ x, comp (k := k) q 0 q (add_zero q) x e = 0 ∧ ((hom (k := k) X₁ V).d q q').hom x = z

/-- The prescribed differential is a cycle once the equations hold on the shorter tuples. -/
theorem d_rhs_eq_zero {N : ℕ} {X : Fin (N + 1) → C}
    (g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ))
    {m : ℕ} (i j : Fin (N + 1)) (c : Fin (m + 1) → Fin (N + 1))
    (hdel : ∀ t : Fin (m + 1), BoundaryEq g m i j (c ∘ t.succAbove))
    (hu : ∀ t : Fin (m + 1), BoundaryEq g (m - t) (c t) j (upperPiece c t))
    (hl : ∀ t : Fin (m + 1), BoundaryEq g (t : ℕ) i (c t) (lowerPiece c t))
    (q : ℤ) (hq : q + 1 = (m : ℤ)) :
    ((hom (k := k) (X i) (X j)).d (m : ℤ) q).hom (rhs g m i j c) = 0 := by
  cases m with
  | zero =>
    obtain rfl : q = -1 := by omega
    have h0 : ((hom (k := k) (X i) (X j)).d ((0 : ℕ) : ℤ) (-1)).hom
        (g 0 i j (c ∘ (0 : Fin 1).succAbove)) = 0 := hdel 0
    unfold rhs
    rw [Fin.sum_univ_one, Units.smul_def, map_zsmul, map_sub, h0,
      Horn.d_two_zero (by simp) (by simp) (by simp) (hu 0) (hl 0), sub_zero, smul_zero]
  | succ m =>
    obtain rfl : q = (m : ℤ) := by omega
    unfold rhs
    simp only [map_sum, Units.smul_def, map_zsmul, map_sub]
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (sum_rhs_sub_d_two_eq_zero g i j c hu hl)
    rw [show ((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
      (g (m + 1) i j (c ∘ t.succAbove)) = rhs g m i j (c ∘ t.succAbove) from hdel t,
      Units.smul_def]

namespace Horn

variable {n : ℕ} (σ : (Λ[n + 2, 0] : SSet.{max u v}) ⟶ dgNerve k C)

/-- The inner vertices after the first one. -/
def restVertices (n : ℕ) : Fin n → Fin (n + 3) := innerVertices n ∘ Fin.succ

/-- The second vertex comes before the rest. -/
theorem innerVertices_zero_lt_rest (s : Fin n) : innerVertices n 0 < restVertices n s :=
  strictMono_innerVertices n (Fin.succ_pos s)

/-- The chain from the second vertex through all the others is not covered. -/
theorem not_coveredChain_rest :
    ¬ CoveredChain (0 : Fin (n + 3)) (innerVertices n 0) (Fin.last (n + 2)) (restVertices n) := by
  rintro ⟨p, hp, hi, hl, hc⟩
  obtain ⟨t, rfl⟩ := exists_innerVertices p hp hl.symm
  induction t using Fin.cases with
  | zero => exact hi rfl
  | succ t => exact hc t rfl

/-- A chain omitting an inner vertex is covered. -/
theorem coveredChain_delete (t : Fin (n + 1)) :
    CoveredChain (0 : Fin (n + 3)) 0 (Fin.last (n + 2)) (innerVertices n ∘ t.succAbove) :=
  ⟨innerVertices n t, innerVertices_ne_zero _ _, (innerVertices_ne_zero _ _).symm,
    (innerVertices_lt_last _ _).ne',
    fun _ h => Fin.succAbove_ne t _ ((strictMono_innerVertices n).injective h)⟩

/-- The piece below an inner vertex of an initial horn is covered. -/
theorem coveredChain_lowerPart (t : Fin (n + 1)) :
    CoveredChain (0 : Fin (n + 3)) 0 (innerVertices n t) (lowerPiece (innerVertices n) t) :=
  ⟨Fin.last (n + 2), Fin.last_pos.ne', Fin.last_pos.ne, (innerVertices_lt_last _ _).ne,
    fun _ => (innerVertices_lt_last _ _).ne⟩

/-- The piece above an inner vertex after the first is covered. -/
theorem coveredChain_upperPart {t : Fin (n + 1)} (ht : t ≠ 0) :
    CoveredChain (0 : Fin (n + 3)) (innerVertices n t) (Fin.last (n + 2))
      (upperPiece (innerVertices n) t) :=
  ⟨innerVertices n 0, innerVertices_ne_zero _ _,
    fun h => ht ((strictMono_innerVertices n).injective h),
    (innerVertices_lt_last _ _).ne',
    fun _ h => absurd ((strictMono_innerVertices n).injective h) (fun e => by
      have e' := congrArg Fin.val e
      simp at e')⟩

/-- The pieces and deletions of the chain omitting the first vertex are covered. -/
theorem coveredChain_rest_pieces {m : ℕ} (t : Fin (m + 1)) :
    CoveredChain (0 : Fin (m + 4)) (innerVertices (m + 1) 0) (Fin.last (m + 3))
        (restVertices (m + 1) ∘ t.succAbove) ∧
      CoveredChain (0 : Fin (m + 4)) (restVertices (m + 1) t) (Fin.last (m + 3))
        (upperPiece (restVertices (m + 1)) t) ∧
      CoveredChain (0 : Fin (m + 4)) (innerVertices (m + 1) 0) (restVertices (m + 1) t)
        (lowerPiece (restVertices (m + 1)) t) :=
  ⟨⟨restVertices (m + 1) t, innerVertices_ne_zero _ _, (innerVertices_zero_lt_rest t).ne,
      (innerVertices_lt_last _ _).ne',
      fun _ h => Fin.succAbove_ne t _
        (Fin.succ_injective _ ((strictMono_innerVertices _).injective h))⟩,
    ⟨innerVertices (m + 1) 0, innerVertices_ne_zero _ _, (innerVertices_zero_lt_rest t).ne',
      (innerVertices_lt_last _ _).ne', fun _ => (innerVertices_zero_lt_rest _).ne'⟩,
    ⟨Fin.last (m + 3), Fin.last_pos.ne', (innerVertices_lt_last _ _).ne,
      (innerVertices_lt_last _ _).ne, fun _ => (innerVertices_lt_last _ _).ne⟩⟩

open Classical in
/-- The values of an initial filler, given the one on the chain omitting the first vertex. -/
def initialValue (x : Value σ n (innerVertices n 0) (Fin.last (n + 2))) (m : ℕ)
    (i l : Fin (n + 3)) (c : Fin m → Fin (n + 3)) : Value σ m i l :=
  if h : m = n ∧ i = innerVertices n 0 ∧ l = Fin.last (n + 2) ∧ HEq c (restVertices n) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl) x
  else chainValue σ m i l c

variable (x : Value σ n (innerVertices n 0) (Fin.last (n + 2)))

/-- The initial filler has the given value on the chain omitting the first vertex. -/
theorem initialValue_rest :
    initialValue σ x n (innerVertices n 0) (Fin.last (n + 2)) (restVertices n) = x := by
  rw [initialValue, dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

/-- On a covered chain the initial filler has the value of the horn. -/
theorem initialValue_of_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : CoveredChain (0 : Fin (n + 3)) i l c) :
    initialValue σ x m i l c = chainValue σ m i l c := by
  rw [initialValue, dif_neg]
  rintro ⟨rfl, rfl, rfl, e⟩
  exact not_coveredChain_rest (eq_of_heq e ▸ h)

/-- The initial filler is zero on the whole chain. -/
theorem initialValue_top :
    initialValue σ x (n + 1) 0 (Fin.last (n + 2)) (innerVertices n) = 0 := by
  rw [initialValue, dif_neg fun h => absurd h.1 (Nat.succ_ne_self n), chainValue,
    dif_neg fun h => not_coveredChain_innerVertices h.2]

/-- The initial filler satisfies the equation on covered chains. -/
theorem boundaryEq_initialValue_of_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsChain i l c) (hc : CoveredChain (0 : Fin (n + 3)) i l c) :
    BoundaryEq (initialValue σ x) m i l c := by
  have := boundaryEq_chainValue σ h hc
  cases m with
  | zero =>
    simp only [BoundaryEq, initialValue_of_covered σ x hc]
    exact this
  | succ m =>
    simp only [BoundaryEq, initialValue_of_covered σ x hc]
    refine Eq.trans this (rhs_congr (fun t => ?_) (fun t => ?_) fun t => ?_)
    · exact (initialValue_of_covered σ x (hc.delete t)).symm
    · exact (initialValue_of_covered σ x (hc.upper t)).symm
    · exact (initialValue_of_covered σ x (hc.lower t)).symm

/-- The initial edge of an initial horn, as a morphism of degree `0`. -/
def initialEdge : (hom (k := k) (vertex σ 0) (vertex σ (innerVertices n 0))).X 0 :=
  chainValue σ 0 0 (innerVertices n 0) Fin.elim0

/-- The composite at the second vertex in the prescription of the whole chain. -/
theorem two_initialValue_zero :
    two (initialValue σ x) (p := n - ((0 : Fin (n + 1)) : ℕ)) (q := ((0 : Fin (n + 1)) : ℕ))
        (N := n) (by simp) 0 (innerVertices n 0) (Fin.last (n + 2))
        (upperPiece (innerVertices n) 0) (lowerPiece (innerVertices n) 0) =
      comp (k := k) (n : ℤ) 0 (n : ℤ) (add_zero _) x (initialEdge σ) := by
  refine (two_congr (g := initialValue σ x) _ (Nat.add_zero n) (by simp) rfl
    (u' := restVertices n) (fun r => congrArg (innerVertices n) (Fin.ext ?_))
    (l' := Fin.elim0) fun r => r.elim0).trans ?_
  · show 0 + 1 + (r : ℕ) = (r : ℕ) + 1
    omega
  · unfold two
    rw [initialValue_rest, initialValue_of_covered σ x (m := 0) (i := 0) (l := innerVertices n 0)
      (c := Fin.elim0) ⟨Fin.last (n + 2), Fin.last_pos.ne', Fin.last_pos.ne,
        (innerVertices_lt_last _ _).ne, fun t => t.elim0⟩]
    rfl

/-- The prescription of the whole chain, as a function of the value omitting the first vertex. -/
theorem rhs_initialValue_top :
    rhs (initialValue σ x) n 0 (Fin.last (n + 2)) (innerVertices n) =
      rhs (chainValue σ) n 0 (Fin.last (n + 2)) (innerVertices n) -
        ((n + 1 : ℕ) : ℤ).negOnePow •
          comp (k := k) (n : ℤ) 0 (n : ℤ) (add_zero _) x (initialEdge σ) := by
  have h₀ : two (chainValue σ) (p := n - ((0 : Fin (n + 1)) : ℕ))
      (q := ((0 : Fin (n + 1)) : ℕ)) (N := n) (by simp) 0 (innerVertices n 0)
      (Fin.last (n + 2)) (upperPiece (innerVertices n) 0) (lowerPiece (innerVertices n) 0) = 0 := by
    refine (two_congr (g := chainValue σ) _ (Nat.add_zero n) (by simp) rfl
      (u' := restVertices n) (fun r => congrArg (innerVertices n) (Fin.ext ?_))
      (l' := Fin.elim0) fun r => r.elim0).trans ?_
    · show 0 + 1 + (r : ℕ) = (r : ℕ) + 1
      omega
    · unfold two
      rw [chainValue, dif_neg fun h => not_coveredChain_rest h.2, map_zero,
        LinearMap.zero_apply]
  rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add']
  unfold rhs
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
  · rw [h₀, two_initialValue_zero σ x, initialValue_of_covered σ x (coveredChain_delete 0),
      ← smul_sub, Fin.val_zero, Nat.sub_zero]
    congr 1
    abel
  · intro t _ ht
    unfold two
    rw [initialValue_of_covered σ x (coveredChain_delete t),
      initialValue_of_covered σ x (coveredChain_upperPart ht),
      initialValue_of_covered σ x (coveredChain_lowerPart t), sub_self]
  · exact fun h => absurd (Finset.mem_univ 0) h

/-- The differential of a composite with the initial edge. -/
theorem d_comp_initialEdge {q q' : ℤ} (hq : q' + 1 = q)
    (z : (hom (k := k) (vertex σ (innerVertices n 0)) (vertex σ (Fin.last (n + 2)))).X q) :
    ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (n + 2)))).d q q').hom
        (comp (k := k) q 0 q (add_zero q) z (initialEdge σ)) =
      comp (k := k) q' 0 q' (add_zero q')
        (((hom (k := k) (vertex σ (innerVertices n 0)) (vertex σ (Fin.last (n + 2)))).d q q').hom z)
        (initialEdge σ) := by
  have he : ((hom (k := k) (vertex σ 0) (vertex σ (innerVertices n 0))).d 0 (-1)).hom
      (initialEdge σ) = 0 :=
    boundaryEq_chainValue σ (m := 0) ⟨Fin.zero_le _, fun s => s.elim0, fun s => s.elim0,
      fun s => s.elim0⟩ ⟨Fin.last (n + 2), Fin.last_pos.ne', Fin.last_pos.ne,
        (innerVertices_lt_last _ _).ne, fun t => t.elim0⟩
  rw [EnrichedDGCategory.leibniz (k := k) q 0 q q' (-1) q' (add_zero q) hq (by norm_num) hq,
    he, map_zero, smul_zero, add_zero]

variable (he : IsExtensionEdge (initialEdge σ) (vertex σ (Fin.last (n + 2))))

include he in
/-- Some value on the chain omitting the first vertex satisfies both remaining equations. -/
theorem exists_initialValue : ∃ x : Value σ n (innerVertices n 0) (Fin.last (n + 2)),
    rhs (initialValue σ x) n 0 (Fin.last (n + 2)) (innerVertices n) = 0 ∧
      BoundaryEq (initialValue σ x) n (innerVertices n 0) (Fin.last (n + 2)) (restVertices n) := by
  obtain ⟨x₀, hx₀⟩ := he.exists_comp_eq (n : ℤ) (((n + 1 : ℕ) : ℤ).negOnePow •
    rhs (chainValue σ) n 0 (Fin.last (n + 2)) (innerVertices n))
  have htop : ∀ x, comp (k := k) (n : ℤ) 0 (n : ℤ) (add_zero _) x (initialEdge σ) =
      comp (k := k) (n : ℤ) 0 (n : ℤ) (add_zero _) x₀ (initialEdge σ) →
      rhs (initialValue σ x) n 0 (Fin.last (n + 2)) (innerVertices n) = 0 := fun x hx => by
    rw [rhs_initialValue_top, hx, hx₀, smul_smul, Int.units_mul_self, one_smul, sub_self]
  have hch : IsChain (0 : Fin (n + 3)) (Fin.last (n + 2)) (innerVertices n) := isChain_mid (n + 1)
  cases n with
  | zero =>
    have hd : ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last 2))).d ((0 : ℕ) : ℤ) (-1)).hom
        (rhs (chainValue σ) 0 0 (Fin.last 2) (innerVertices 0)) = 0 := by
      have h := rhs_initialValue_top σ (0 : Value σ 0 (innerVertices 0 0) (Fin.last 2))
      simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_zero] at h
      rw [← h]
      unfold rhs two
      rw [Fin.sum_univ_one, Units.smul_def, map_zsmul,
        initialValue_of_covered σ _ (coveredChain_delete 0)]
      rw [show upperPiece (innerVertices 0) 0 = restVertices 0 from funext fun r => r.elim0]
      erw [initialValue_rest, map_zero, LinearMap.zero_apply, sub_zero]
      rw [show ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last 2))).d ((0 : ℕ) : ℤ) (-1)).hom
        (chainValue σ 0 0 (Fin.last 2) (innerVertices 0 ∘ Fin.succAbove 0)) = 0 from
        boundaryEq_chainValue σ (hch.delete 0) (coveredChain_delete 0), smul_zero]
    let D := ((hom (k := k) (vertex σ (innerVertices 0 0)) (vertex σ (Fin.last 2))).d
      ((0 : ℕ) : ℤ) (-1)).hom
    have h1 : comp (k := k) (-1) 0 (-1) (add_zero _) (D x₀) (initialEdge σ) = 0 := by
      refine ((d_comp_initialEdge σ (by norm_num) x₀).symm.trans (congrArg _ hx₀)).trans ?_
      rw [Units.smul_def, map_zsmul, hd, smul_zero]
    obtain ⟨w, hw, hdw⟩ := he.exists_d_eq ((0 : ℕ) : ℤ) (-1) (-2) (by norm_num) (by norm_num)
      (-D x₀) (by rw [map_neg, LinearMap.neg_apply, h1, neg_zero])
      (by
        rw [map_neg, neg_eq_zero]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((hom (k := k) (vertex σ (innerVertices 0 0)) (vertex σ (Fin.last 2))).d_comp_d
            ((0 : ℕ) : ℤ) (-1) (-2))) x₀)
    refine ⟨x₀ + w, htop _ (by rw [map_add, LinearMap.add_apply, hw, add_zero]), ?_⟩
    simp only [BoundaryEq, initialValue_rest, map_add, hdw]
    exact add_neg_cancel _
  | succ m =>
    let a := rhs (chainValue σ) m (innerVertices (m + 1) 0) (Fin.last (m + 3))
      (restVertices (m + 1))
    let D := ((hom (k := k) (vertex σ (innerVertices (m + 1) 0)) (vertex σ (Fin.last (m + 3)))).d
      ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
    have hrest : IsChain (innerVertices (m + 1) 0) (Fin.last (m + 3)) (restVertices (m + 1)) :=
      ⟨Fin.le_last _, ((strictMono_innerVertices _).comp Fin.strictMono_succ).monotone,
        fun s => (innerVertices_zero_lt_rest s).le, fun _ => Fin.le_last _⟩
    have ha : ∀ x, rhs (initialValue σ x) m (innerVertices (m + 1) 0) (Fin.last (m + 3))
        (restVertices (m + 1)) = a := fun x => rhs_congr
      (fun t => initialValue_of_covered σ x (coveredChain_rest_pieces t).1)
      (fun t => initialValue_of_covered σ x (coveredChain_rest_pieces t).2.1)
      (fun t => initialValue_of_covered σ x (coveredChain_rest_pieces t).2.2)
    have hda : ((hom (k := k) (vertex σ (innerVertices (m + 1) 0))
        (vertex σ (Fin.last (m + 3)))).d (m : ℤ) ((m : ℤ) - 1)).hom a = 0 :=
      d_rhs_eq_zero (chainValue σ) _ _ _
        (fun t => boundaryEq_chainValue σ (hrest.delete t) (coveredChain_rest_pieces t).1)
        (fun t => boundaryEq_chainValue σ (hrest.upper t) (coveredChain_rest_pieces t).2.1)
        (fun t => boundaryEq_chainValue σ (hrest.lower t) (coveredChain_rest_pieces t).2.2)
        _ (by omega)
    have hae : comp (k := k) (m : ℤ) 0 (m : ℤ) (add_zero _) a (initialEdge σ) =
        comp (k := k) (m : ℤ) 0 (m : ℤ) (add_zero _) (D x₀) (initialEdge σ) := by
      have h0 : ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d ((m + 1 : ℕ) : ℤ)
          (m : ℤ)).hom (rhs (initialValue σ x₀) (m + 1) 0 (Fin.last (m + 3))
            (innerVertices (m + 1))) = 0 := by rw [htop x₀ rfl, map_zero]
      have key := sum_rhs_sub_twoExpansion_eq_zero (initialValue σ x₀) (m := m) (0 : Fin (m + 4))
        (Fin.last (m + 3)) (innerVertices (m + 1))
      unfold rhs at h0
      simp only [map_sum, Units.smul_def, map_zsmul, map_sub] at h0
      simp only [Units.smul_def] at key
      have h := congrArg₂ (· - ·) key h0
      simp only [← Finset.sum_sub_distrib, ← smul_sub, sub_zero] at h
      rw [Finset.sum_eq_single 0] at h
      · rw [← Units.smul_def, smul_eq_zero_iff_eq] at h
        rw [show ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d ((m + 1 : ℕ) : ℤ)
            (m : ℤ)).hom (initialValue σ x₀ (m + 1) 0 (Fin.last (m + 3))
              (innerVertices (m + 1) ∘ Fin.succAbove 0)) =
            rhs (initialValue σ x₀) m 0 (Fin.last (m + 3))
              (innerVertices (m + 1) ∘ Fin.succAbove 0) from
          boundaryEq_initialValue_of_covered σ x₀ (hch.delete 0) (coveredChain_delete 0),
          sub_sub_sub_cancel_left, sub_eq_zero] at h
        erw [two_initialValue_zero σ x₀, d_comp_initialEdge σ (Nat.cast_succ m).symm x₀] at h
        refine Eq.trans ?_ h.symm
        refine Eq.trans ?_ (twoExpansion_zero_right (g := initialValue σ x₀) (p := m) (N := m)
          (by omega) (i := 0) (v := innerVertices (m + 1) 0) (j := Fin.last (m + 3))
          (upperPiece (innerVertices (m + 1)) 0) (lowerPiece (innerVertices (m + 1)) 0)).symm
        rw [show upperPiece (innerVertices (m + 1)) 0 = restVertices (m + 1) from
          funext fun r => congrArg (innerVertices (m + 1)) (Fin.ext (show 0 + 1 + (r : ℕ) = (r : ℕ) + 1 by omega)), ha,
          show lowerPiece (innerVertices (m + 1)) 0 = Fin.elim0 from funext fun r => r.elim0,
          initialValue_of_covered σ x₀ (m := 0) (i := 0) (l := innerVertices (m + 1) 0)
            (c := Fin.elim0) ⟨Fin.last (m + 3), Fin.last_pos.ne', Fin.last_pos.ne,
              (innerVertices_lt_last _ _).ne, fun t => t.elim0⟩]
        rfl
      · intro t _ ht
        refine smul_eq_zero_of_right _ (sub_eq_zero.2 (congrArg₂ (· - ·) ?_ ?_))
        · exact (boundaryEq_initialValue_of_covered σ x₀ (hch.delete t)
            (coveredChain_delete t)).symm
        · exact (d_two_eq (g := initialValue σ x₀) _ _ _
            (boundaryEq_initialValue_of_covered σ x₀ (hch.upper t) (coveredChain_upperPart ht))
            (boundaryEq_initialValue_of_covered σ x₀ (hch.lower t)
              (coveredChain_lowerPart t))).symm
      · exact fun h => absurd (Finset.mem_univ 0) h
    obtain ⟨w, hw, hdw⟩ := he.exists_d_eq ((m + 1 : ℕ) : ℤ) (m : ℤ) ((m : ℤ) - 1) (by omega)
      (by omega) (a - D x₀) (by rw [map_sub, LinearMap.sub_apply, hae, sub_self])
      (by
        rw [map_sub, hda, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((hom (k := k) (vertex σ (innerVertices (m + 1) 0))
            (vertex σ (Fin.last (m + 3)))).d_comp_d ((m + 1 : ℕ) : ℤ) (m : ℤ) ((m : ℤ) - 1))) x₀)
    refine ⟨x₀ + w, htop _ (by rw [map_add, LinearMap.add_apply, hw, add_zero]), ?_⟩
    simp only [BoundaryEq, initialValue_rest, map_add, hdw, ha]
    exact add_sub_cancel _ _

/-- A strict chain that misses no vertex but possibly the first is one of two. -/
theorem eq_of_not_covered_initial {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsStrictChain i l c) (hc : ¬ CoveredChain (0 : Fin (n + 3)) i l c) :
    l = Fin.last (n + 2) ∧ ((i = 0 ∧ m = n + 1 ∧ HEq c (innerVertices n)) ∨
      (i = innerVertices n 0 ∧ m = n ∧ HEq c (restVertices n))) := by
  classical
  have cov : ∀ p, p ≠ 0 → p = i ∨ p = l ∨ ∃ t, c t = p := fun p hp => by
    by_contra hh
    simp only [not_or, not_exists] at hh
    exact hc ⟨p, hp, Ne.symm hh.1, Ne.symm hh.2.1, hh.2.2⟩
  obtain rfl : l = Fin.last (n + 2) := by
    rcases cov (Fin.last (n + 2)) Fin.last_pos.ne' with e | e | ⟨t, e⟩
    · exact absurd h.lt (e ▸ not_lt.2 (Fin.le_last l))
    · exact e.symm
    · exact absurd (h.lt_right t) (e ▸ not_lt.2 (Fin.le_last l))
  refine ⟨rfl, ?_⟩
  have hcases : i = 0 ∨ i = innerVertices n 0 := by
    by_cases hi : i = 0
    · exact .inl hi
    rcases cov (innerVertices n 0) (innerVertices_ne_zero _ _) with e | e | ⟨t, e⟩
    · exact .inr e.symm
    · exact absurd e (innerVertices_lt_last _ _).ne
    · have h1 : (i : ℕ) < 1 := by simpa [e, innerVertices, Fin.lt_def] using h.left_lt t
      exact .inl (Fin.ext (by simpa using h1))
  have hsub : ∀ t, ∃ s, innerVertices n s = c t := fun t =>
    exists_innerVertices _ (Fin.pos_iff_ne_zero.1 ((Fin.zero_le i).trans_lt (h.left_lt t)))
      (h.lt_right t).ne
  rcases hcases with rfl | rfl
  · left
    have hr : Set.range c = Set.range (innerVertices n) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 hsub) (Set.range_subset_iff.2 fun s => ?_)
      rcases cov _ (innerVertices_ne_zero n s) with e | e | e
      · exact absurd e (innerVertices_ne_zero _ _)
      · exact absurd e (innerVertices_lt_last _ _).ne
      · exact e
    have hm : m = n + 1 := by
      have := congrArg Set.ncard hr
      rwa [Set.ncard_range_of_injective h.strictMono.injective,
        Set.ncard_range_of_injective (strictMono_innerVertices n).injective, Nat.card_fin,
        Nat.card_fin] at this
    subst hm
    exact ⟨rfl, rfl, heq_of_eq ((h.strictMono.range_inj (strictMono_innerVertices n)).1 hr)⟩
  · right
    have hmono : StrictMono (restVertices n) :=
      (strictMono_innerVertices n).comp Fin.strictMono_succ
    have hr : Set.range c = Set.range (restVertices n) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ?_)
        (Set.range_subset_iff.2 fun s => ?_)
      · obtain ⟨s, hs⟩ := hsub t
        obtain ⟨s', rfl⟩ := Fin.exists_succ_eq.2 (show s ≠ 0 from fun e =>
          (h.left_lt t).ne ((congrArg (innerVertices n) e).symm.trans hs))
        exact ⟨s', hs⟩
      · rcases cov _ (innerVertices_ne_zero n s.succ) with e | e | e
        · exact absurd e (innerVertices_zero_lt_rest s).ne'
        · exact absurd e (innerVertices_lt_last _ _).ne
        · exact e
    have hm : m = n := by
      have := congrArg Set.ncard hr
      rwa [Set.ncard_range_of_injective h.strictMono.injective,
        Set.ncard_range_of_injective hmono.injective, Nat.card_fin, Nat.card_fin] at this
    subst hm
    exact ⟨rfl, rfl, heq_of_eq ((h.strictMono.range_inj hmono).1 hr)⟩

include he in
/-- An initial horn whose edge satisfies the extension condition has a filler. -/
theorem exists_initial_filler : ∃ y : Simplex k C (n + 2),
    ∀ {l : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (hα : Covered (0 : Fin (n + 3)) α),
      y.map α = value σ α hα := by
  obtain ⟨x, hx, hx'⟩ := exists_initialValue σ he
  have heq : ∀ {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}, IsStrictChain i l c →
      BoundaryEq (initialValue σ x) m i l c := fun {m i l c} h => by
    by_cases hc : CoveredChain (0 : Fin (n + 3)) i l c
    · exact boundaryEq_initialValue_of_covered σ x h.isChain hc
    obtain ⟨rfl, ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩⟩ := eq_of_not_covered_initial h hc
    · obtain rfl := eq_of_heq e
      simp only [BoundaryEq, initialValue_top, map_zero, hx]
    · obtain rfl := eq_of_heq e
      exact hx'
  refine ⟨{ obj := vertex σ
            f := fun m i l c _ => initialValue σ x m i l c
            f_self := fun i c h => ?_
            f_eq_zero := fun m i l c _ hs => ?_
            d_f_zero := fun i l c _ hs => heq hs
            d_f_succ := fun m i l c _ hs => heq hs }, fun α hα => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := exists_ne_ne (0 : Fin (n + 3)) i
    rw [initialValue_of_covered σ x ⟨p, hp, hp'.symm, hp'.symm, fun a => a.elim0⟩,
      chainValue_self σ i c h]
  · rw [initialValue, dif_neg, chainValue_eq_zero σ m i l c hs]
    rintro ⟨rfl, rfl, rfl, e⟩
    obtain rfl := eq_of_heq e
    exact hs ⟨innerVertices_lt_last _ _, (strictMono_innerVertices _).comp Fin.strictMono_succ,
      fun s => innerVertices_zero_lt_rest s, fun _ => innerVertices_lt_last _ _⟩
  · rw [← Simplex.castObj_eq (value σ α hα) (vertex σ ∘ α) (value_obj σ α hα)]
    refine Simplex.ext_of_f rfl (heq_of_eq ?_)
    funext m a b e h
    exact (initialValue_of_covered σ x (hα.chain a b e)).trans (chainValue_map σ α hα a b e h)

end Horn

end InfinityCat.DGNerve
