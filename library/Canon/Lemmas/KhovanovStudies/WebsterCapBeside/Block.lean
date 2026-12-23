/-
The bimodule of a cap with two fundamental ends and red strands beside it.
-/
import Canon.Lemmas.FoamCategories.Webster.DegenerateCup
import Canon.Lemmas.FoamCategories.Webster.FundamentalCup
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Character

/-!
# A cap with red strands beside it

For red strands of weight `1` at `i`, any number of them on either side of a cap, and the block
with the one black strand of the cap below it, the bimodule of the cap is a line in degree `0`,
carried by the position between the two ends: the ideal of the relations is the kernel of the
character of that position.

## Main results

* `KhovanovStudies.WebsterCapBeside.sub_value_smul_one_mem`: every element is a scalar modulo the
  relations.
* `KhovanovStudies.WebsterCapBeside.value_eq_zero_of_mem_span`: the character kills the relations.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterCapBeside

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open StendhalTriple (onePos onePos_step)
open TensorProductAlgebra (idem)

/-- The weights of `l + 2` red strands, all `1`. -/
abbrev allOnes {I : Type u} (l : ℕ) : Fin (l + 2) → I → ℕ := fun _ _ => 1

/-- All of them are positive. -/
theorem one_le_allOnes {I : Type u} (l : ℕ) (i : I) (m : Fin (l + 2)) :
    1 ≤ allOnes (I := I) l m i :=
  le_rfl

variable {I k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- With one black strand the crossings of a red strand are the two at its position. -/
theorem redAt_eq {n : ℕ} (lam : Fin n → I → ℕ) (m : Fin n) :
    (redAt Q lam m : TensorProductAlgebra Q lam ({i} : Multiset I)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.upAt Q lam i m) +
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i m) := by
  rw [redAt]
  refine (finsum_eq_single _ ⟨(onePos lam i (m + 1), onePos lam i m), onePos_step m.isLt⟩
    fun x hx => absurd (Subtype.ext (Prod.ext ?_ ?_)) hx).trans ?_
  · rw [x.1.1.eq_onePos, x.2.pos_eq.1]
  · rw [x.1.2.eq_onePos, x.2.pos_eq.2]
  · rw [StendhalAlgebra.upAt, dif_pos m.isLt, StendhalAlgebra.downAt, dif_pos m.isLt]

/-- Between neighbouring positions they are the crossing towards the left. -/
theorem idem_mul_redAt_mul_idem_left {n : ℕ} (lam : Fin n → I → ℕ) (m : Fin n) :
    idem Q lam (onePos lam i m) * redAt Q lam m * idem Q lam (onePos lam i (m + 1)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.upAt Q lam i m) := by
  show TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i m) * redAt Q lam m *
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i (m + 1)) = _
  rw [redAt_eq, mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    StendhalAlgebra.idemAt_mul_upAt, StendhalAlgebra.upAt_mul_idemAt,
    ← StendhalAlgebra.idemAt_mul_downAt, ← mul_assoc,
    StendhalAlgebra.idemAt_mul_idemAt_of_ne Q lam i m.isLt.le m.isLt
      (Nat.ne_of_lt (Nat.lt_succ_self _)),
    zero_mul, zero_mul, map_zero, add_zero]

/-- Between neighbouring positions they are the crossing towards the right. -/
theorem idem_mul_redAt_mul_idem_right {n : ℕ} (lam : Fin n → I → ℕ) (m : Fin n) :
    idem Q lam (onePos lam i (m + 1)) * redAt Q lam m * idem Q lam (onePos lam i m) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i m) := by
  show TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i (m + 1)) * redAt Q lam m *
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i m) = _
  rw [redAt_eq, mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    StendhalAlgebra.idemAt_mul_downAt, StendhalAlgebra.downAt_mul_idemAt,
    ← StendhalAlgebra.idemAt_mul_upAt, ← mul_assoc,
    StendhalAlgebra.idemAt_mul_idemAt_of_ne Q lam i m.isLt m.isLt.le
      (Nat.ne_of_gt (Nat.lt_succ_self _)),
    zero_mul, zero_mul, map_zero, zero_add]

/-- The reflection exchanges the two crossings at a position. -/
theorem flip_upAt {n : ℕ} (lam : Fin n → I → ℕ) (m : ℕ) :
    TensorProductAlgebra.flip Q lam
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.upAt Q lam i m)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i m) ∧
    TensorProductAlgebra.flip Q lam
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i m)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.upAt Q lam i m) := by
  rw [TensorProductAlgebra.flip_mk, TensorProductAlgebra.flip_mk, StendhalAlgebra.upAt,
    StendhalAlgebra.downAt]
  split_ifs with h
  · rw [StendhalAlgebra.flip_up, StendhalAlgebra.flip_down]
    exact ⟨rfl, rfl⟩
  · simp

/-- A tensor of homogeneous elements has the sum of their degrees. -/
theorem tmul_mem_sumGrading_add {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (P : ℤ → Submodule k A) (R : ℤ → Submodule k B) {p q : ℤ} {a : A} {b : B} (ha : a ∈ P p)
    (hb : b ∈ R q) : a ⊗ₜ[k] b ∈ sumGrading P R (p + q) :=
  Submodule.subset_span ⟨p, q, rfl, a, ha, b, hb, rfl⟩

/-- The scalar of an element of a block without black strands. -/
def noBlackScalar {n : ℕ} (ls : Fin n → I → ℕ) :
    TensorProductAlgebra Q ls (0 : Multiset I) →ₐ[k] k :=
  { TensorProductAlgebra.toBase Q ls with
    commutes' := fun r =>
      (RingEquiv.ofBijective _
        (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).symm_apply_apply
          r }

variable {l : ℕ} (j : Fin (l + 1))

/-- Below the maximum the strand stands where it does in the pair, moved by `j`. -/
theorem insertTriple_eq (x : CapPlace (allOnes (I := I) l) j (0 : Multiset I))
    (s : StendhalTriple (capPair (allOnes (I := I) l) j) ({i} : Multiset I)) :
    (insertTriple x s : StendhalTriple (allOnes l) ({i} : Multiset I)) =
      onePos (allOnes l) i (j + s.pos) := by
  let t : StendhalTriple (allOnes (I := I) l) ({i} : Multiset I) := insertTriple x s
  have hs := s.pos_le
  have key : ∀ r : Fin (l + 2), (t.kappa r : ℕ) = 0 ↔ (r : ℕ) < j + s.pos := fun r => by
    show insertKappa x s r = 0 ↔ _
    have hx : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
    have hk : ∀ m : Fin l, (x.triple.kappa m : ℕ) = 0 := fun m =>
      Nat.lt_one_iff.1 (x.triple.kappa m).isLt
    have hc : Multiset.card ({i} : Multiset I) = 1 := Multiset.card_singleton i
    unfold insertKappa
    split_ifs with h h1
    · simp only [hk]
      exact ⟨fun _ => by omega, fun _ => trivial⟩
    · rw [hx, zero_add, s.kappa_eq_zero_iff]
      show (r : ℕ) - j < s.pos ↔ _
      omega
    · simp only [hk]
      omega
  show t = _
  rw [t.eq_onePos]
  refine congrArg _ ?_
  have hj := j.isLt
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := ((key ⟨t.pos, by omega⟩).2 h)
    rw [t.kappa_eq_zero_iff] at this
    exact lt_irrefl _ this
  · have := (t.kappa_eq_zero_iff ⟨j + s.pos, by have := t.pos_le; omega⟩).2 h
    rw [key] at this
    exact lt_irrefl _ this

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ)

/-- The algebra over which the bimodule is a quotient. -/
abbrev CapAlgebra := TensorProductAlgebra Q (allOnes (I := I) l ∘ gapSkip j) (0 : Multiset I) ⊗[k]
  TensorProductAlgebra Q (allOnes (I := I) l) ((0 : Multiset I) + capContent C [i] (allOnes l) j)

/-- The position between the two ends. -/
abbrev middle : StendhalTriple (allOnes (I := I) l) ({i} : Multiset I) :=
  onePos (allOnes l) i ((j : ℕ) + 1)

/-- The block below the cap inside that algebra. -/
abbrev incl : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) →ₐ[k]
    CapAlgebra Q i j C :=
  (Algebra.TensorProduct.includeRight :
    TensorProductAlgebra Q (allOnes (I := I) l) ((0 : Multiset I) + capContent C [i] (allOnes l) j)
      →ₐ[k] CapAlgebra Q i j C)

omit [Fintype I] [DecidableEq I] in
/-- There is a place of the maximum. -/
theorem nonempty_capPlace : Nonempty (CapPlace (allOnes (I := I) l) j (0 : Multiset I)) :=
  ⟨⟨(⟨⟨Fin.elim0, rfl⟩, ⟨fun _ => 0, monotone_const⟩⟩, 0), fun _ =>
    ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- It is the only one. -/
theorem subsingleton_capPlace :
    Subsingleton (CapPlace (allOnes (I := I) l) j (0 : Multiset I)) := by
  have := StendhalTriple.subsingleton_zero (lam := allOnes (I := I) l ∘ gapSkip j)
  exact ⟨fun x y => Subtype.ext
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := Fin 1) _ _))⟩

omit [Fintype I] [DecidableEq I] in
/-- The strands of the box stand between the ends. -/
theorem capIdem_eq (x : CapPlace (allOnes (I := I) l) j (0 : Multiset I)) :
    (capIdem C Q [i] x : TensorProductAlgebra Q (allOnes l) ({i} : Multiset I)) =
      idem Q (allOnes l) (middle i j) := by
  let lam : Fin 2 → I → ℕ := capPair (allOnes l) j
  let Sub := {s : StendhalTriple lam ({i} : Multiset I) //
    (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 1}
  let s₀ : Sub := ⟨onePos lam i 1,
    (StendhalTriple.onePos_kappa 1 0).trans (if_pos Nat.one_pos),
    (StendhalTriple.onePos_kappa 1 1).trans (if_neg (lt_irrefl 1))⟩
  have hpos : ∀ s : Sub, s.1.pos = 1 := fun s => by
    have h0 := (s.1.kappa_eq_zero_iff 0).1 s.2.1
    have h1 : ¬(1 : ℕ) < s.1.pos := fun h =>
      absurd ((s.1.kappa_eq_zero_iff 1).2 h) (by rw [s.2.2]; exact one_ne_zero)
    omega
  have : Subsingleton Sub := ⟨fun s t => Subtype.ext (by
    rw [s.1.eq_onePos, t.1.eq_onePos, hpos, hpos])⟩
  refine (finsum_eq_single _ s₀ fun s hs => absurd (Subsingleton.elim s s₀) hs).trans ?_
  show idem Q (allOnes l) (insertTriple x s₀.1) = _
  rw [insertTriple_eq i j x s₀.1, hpos]
  rfl

variable [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- A generator with values in it is killed. -/
theorem incl_flip_mem (x : CapPlace (allOnes (I := I) l) j (0 : Multiset I))
    (a : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I))
    (h : IsCapRelation C Q D [i] (lamPlus := allOnes l) (j := j) (capTensor C Q [i] 1 x a))
    {d : ℤ} (hd : TensorProductAlgebra.flip Q (allOnes l) (idem Q (allOnes l) (middle i j) * a) ∈
      grading C Q D (allOnes l) ({i} : Multiset I) d) :
    incl Q i j C (TensorProductAlgebra.flip Q (allOnes l) (idem Q (allOnes l) (middle i j) * a)) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  have he : capTensor C Q [i] 1 x a =
      incl Q i j C (TensorProductAlgebra.flip Q (allOnes l)
        (idem Q (allOnes l) (middle i j) * a)) := by
    show (1 * idem Q _ x.triple) ⊗ₜ[k] TensorProductAlgebra.flip Q (allOnes (I := I) l)
      ((show TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) from
        capIdem C Q [i] x) * a) = _
    rw [TensorProductAlgebra.idem_eq_one_zero, mul_one]
    exact congrArg (fun e : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) =>
      incl Q i j C (TensorProductAlgebra.flip Q (allOnes l) (e * a))) (capIdem_eq Q i j C x)
  rw [he] at h
  have hz : incl Q i j C (TensorProductAlgebra.flip Q (allOnes l)
      (idem Q (allOnes l) (middle i j) * a)) ∈
        capGrading C Q D [i] (allOnes l) j (0 : Multiset I) d := by
    have h0 := tmul_mem_sumGrading_add (grading C Q D (allOnes (I := I) l ∘ gapSkip j)
      (0 : Multiset I))
      (grading C Q D (allOnes l) ((0 : Multiset I) + capContent C [i] (allOnes l) j))
      (q := d) (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)) hd
    exact (congrArg (fun e => _ ∈ capGrading C Q D [i] (allOnes l) j (0 : Multiset I) e)
      (zero_add d)).mp h0
  exact Submodule.subset_span ⟨_, h, d, (GradedModule.component_of_mem _ hz).symm⟩

omit [Fintype I] in
/-- The crossing out of the middle towards the right is killed: it is violated in the box. -/
theorem incl_downAt_mem :
    incl Q i j C (TensorProductAlgebra.mk Q (allOnes l)
        (StendhalAlgebra.downAt Q (allOnes l) i ((j : ℕ) + 1))) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  obtain ⟨x⟩ := nonempty_capPlace (I := I) j
  let lam : Fin 2 → I → ℕ := capPair (allOnes l) j
  have h1 : 1 < 2 := Nat.one_lt_two
  let m : Fin (l + 2) := ⟨(j : ℕ) + 1, by omega⟩
  let v : FreeAlgebra k (StendhalAlgebra.Gen lam ({i} : Multiset I)) :=
    FreeAlgebra.ι k (.inr (.inr (.inr (.inl
      ⟨(⟨1, h1⟩, onePos lam i 2, onePos lam i 1), onePos_step h1⟩))))
  let a : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) :=
    insertDiagram (Q := Q) x v
  have hins : a = TensorProductAlgebra.mk Q (allOnes l)
      (StendhalAlgebra.upAt Q (allOnes l) i ((j : ℕ) + 1)) := by
    have hgen : insertDiagram (Q := Q) x v =
        idem Q (allOnes l) (insertTriple x (onePos lam i 1)) * redAt Q (allOnes l) m *
          idem Q (allOnes l) (insertTriple x (onePos lam i 2)) := FreeAlgebra.lift_ι_apply _ _
    refine Eq.trans hgen ?_
    show idem Q (allOnes l) (insertTriple x (onePos lam i 1)) * redAt Q (allOnes l) m *
      idem Q (allOnes l) (insertTriple x (onePos lam i 2)) = _
    rw [insertTriple_eq i j x (onePos lam i 1), insertTriple_eq i j x (onePos lam i 2),
      StendhalTriple.pos_onePos h1.le, StendhalTriple.pos_onePos le_rfl]
    exact idem_mul_redAt_mul_idem_left Q i (allOnes l) m
  have hflip : TensorProductAlgebra.flip Q lam
      (TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam v)) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i 1) := by
    rw [← (flip_upAt Q i lam 1).1, StendhalAlgebra.upAt, dif_pos h1]
    rfl
  have hrel := IsCapRelation.box (C := C) (Q := Q) (D := D) (w := [i]) (lamPlus := allOnes l)
    (j := j) x v (by
      refine (congrArg (· ∈ _) hflip).mpr ?_
      refine Submodule.subset_span (Or.inr ⟨onePos lam i 2, ?_, _, _,
        Submodule.mem_map_of_mem
          (StendhalAlgebra.downAt_mem_grading Q lam i (form C D) (symmetrizer C D) h1), ?_⟩)
      · exact lt_of_eq_of_lt ((StendhalTriple.onePos_kappa 2 1).trans (if_pos Nat.one_lt_two))
          Nat.one_pos
      refine Eq.trans ?_ (congrArg (fun e : TensorProductAlgebra Q lam ({i} : Multiset I) =>
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i 2) *
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i 1) * e)
        (boxIdem_singleton C i Q _).symm)
      show _ = _ * _ * TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i 1)
      rw [← map_mul, ← map_mul, StendhalAlgebra.idemAt_mul_downAt,
        StendhalAlgebra.downAt_mul_idemAt])
  have heq : TensorProductAlgebra.flip Q (allOnes l) (idem Q (allOnes l) (middle i j) *
      a) = TensorProductAlgebra.mk Q (allOnes l)
        (StendhalAlgebra.downAt Q (allOnes l) i ((j : ℕ) + 1)) := by
    rw [hins]
    show TensorProductAlgebra.flip Q _ (TensorProductAlgebra.mk Q _
      (StendhalAlgebra.idemAt Q (allOnes l) i ((j : ℕ) + 1)) * TensorProductAlgebra.mk Q _ _) = _
    rw [← map_mul, StendhalAlgebra.idemAt_mul_upAt, (flip_upAt Q i _ _).1]
  rw [← heq]
  exact incl_flip_mem Q i j C D x a hrel ((congrArg (· ∈ _) heq).mpr <| Submodule.mem_map_of_mem
    (StendhalAlgebra.downAt_mem_grading Q _ i _ _ m.isLt))

omit [Fintype I] in
/-- The crossing out of the middle towards the left is killed: the leftmost position of the pair
is violated. -/
theorem incl_upAt_mem :
    incl Q i j C (TensorProductAlgebra.mk Q (allOnes l)
        (StendhalAlgebra.upAt Q (allOnes l) i (j : ℕ))) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  obtain ⟨x⟩ := nonempty_capPlace (I := I) j
  let lam : Fin 2 → I → ℕ := capPair (allOnes l) j
  have h0 : 0 < 2 := Nat.two_pos
  let m : Fin (l + 2) := ⟨j, by omega⟩
  let v : FreeAlgebra k (StendhalAlgebra.Gen lam ({i} : Multiset I)) :=
    FreeAlgebra.ι k (.inr (.inr (.inr (.inr
      ⟨(⟨0, h0⟩, onePos lam i 1, onePos lam i 0), onePos_step h0⟩))))
  let a : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) :=
    insertDiagram (Q := Q) x v
  have hins : a = TensorProductAlgebra.mk Q (allOnes l)
      (StendhalAlgebra.downAt Q (allOnes l) i (j : ℕ)) := by
    have hgen : insertDiagram (Q := Q) x v =
        idem Q (allOnes l) (insertTriple x (onePos lam i 1)) * redAt Q (allOnes l) m *
          idem Q (allOnes l) (insertTriple x (onePos lam i 0)) := FreeAlgebra.lift_ι_apply _ _
    refine Eq.trans hgen ?_
    show idem Q (allOnes l) (insertTriple x (onePos lam i 1)) * redAt Q (allOnes l) m *
      idem Q (allOnes l) (insertTriple x (onePos lam i 0)) = _
    rw [insertTriple_eq i j x (onePos lam i 1), insertTriple_eq i j x (onePos lam i 0),
      StendhalTriple.pos_onePos (by omega : 1 ≤ 2), StendhalTriple.pos_onePos (Nat.zero_le _)]
    exact idem_mul_redAt_mul_idem_right Q i (allOnes l) m
  have hzero : TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam v) = 0 := by
    show TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam (onePos_step h0)) = 0
    rw [← StendhalAlgebra.down_mul_idem, map_mul,
      show TensorProductAlgebra.mk Q lam (StendhalAlgebra.idem Q lam (onePos lam i 0)) = 0 from
        TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
          ((StendhalTriple.onePos_isViolated_iff (Nat.zero_le _)).2 rfl), mul_zero]
  have hrel := IsCapRelation.box (C := C) (Q := Q) (D := D) (w := [i]) (lamPlus := allOnes l)
    (j := j) x v ((congrArg (· ∈ _)
      ((congrArg (TensorProductAlgebra.flip Q lam) hzero).trans (map_zero _))).mpr
        (Submodule.zero_mem _))
  have heq : TensorProductAlgebra.flip Q (allOnes l) (idem Q (allOnes l) (middle i j) *
      a) = TensorProductAlgebra.mk Q (allOnes l)
        (StendhalAlgebra.upAt Q (allOnes l) i (j : ℕ)) := by
    rw [hins]
    show TensorProductAlgebra.flip Q _ (TensorProductAlgebra.mk Q _
      (StendhalAlgebra.idemAt Q (allOnes l) i ((j : ℕ) + 1)) * TensorProductAlgebra.mk Q _ _) = _
    rw [← map_mul, StendhalAlgebra.idemAt_mul_downAt, (flip_upAt Q i _ _).2]
  rw [← heq]
  exact incl_flip_mem Q i j C D x a hrel ((congrArg (· ∈ _) heq).mpr <| Submodule.mem_map_of_mem
    (StendhalAlgebra.upAt_mem_grading Q _ i _ _ m.isLt))

omit [Fintype I] in
/-- The generator lies at the middle. -/
theorem one_sub_incl_middle_mem :
    1 - incl Q i j C (idem Q (allOnes l) (middle i j)) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  obtain ⟨x⟩ := nonempty_capPlace (I := I) j
  have hsub := subsingleton_capPlace (I := I) j
  have hG : (∑ᶠ y : CapPlace (allOnes (I := I) l) j (0 : Multiset I),
      capTensor C Q [i] 1 y 1 : CapAlgebra Q i j C) =
      incl Q i j C (idem Q (allOnes l) (middle i j)) := by
    refine (finsum_eq_single _ x fun y hy => absurd (Subsingleton.elim y x) hy).trans ?_
    rw [capTensor, TensorProductAlgebra.idem_eq_one_zero, one_mul, mul_one]
    refine congrArg _ ((congrArg _ (capIdem_eq Q i j C x)).trans ?_)
    exact TensorProductAlgebra.flip_idem Q _ _
  have hz : (1 : CapAlgebra Q i j C) - incl Q i j C (idem Q (allOnes l) (middle i j)) ∈
      capGrading C Q D [i] (allOnes l) j (0 : Multiset I) 0 :=
    Submodule.sub_mem _ SetLike.GradedOne.one_mem
      (tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
        (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q _ _ _ _)))
  exact Submodule.subset_span ⟨_, hG ▸ IsCapRelation.unit, 0,
    (GradedModule.component_of_mem _ hz).symm⟩

/-- The character of the middle position. -/
abbrev character : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) →ₐ[k] k :=
  positionCharacter Q (allOnes l) i (one_le_allOnes l i) (p := (j : ℕ) + 1) (by omega)
    (Nat.succ_ne_zero _)

omit [Fintype I] in
/-- What starts away from the middle is killed. -/
theorem incl_mem_of_mul_middle {y : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I)}
    (hy : y * idem Q (allOnes l) (middle i j) = 0) :
    incl Q i j C y ∈ Submodule.span (CapAlgebra Q i j C)
      (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  have h := Submodule.smul_mem _ (incl Q i j C y) (one_sub_incl_middle_mem Q i j C D)
  replace h : incl Q i j C y * (1 - incl Q i j C (idem Q (allOnes l) (middle i j))) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := h
  rw [mul_sub, mul_one] at h
  rwa [← map_mul, hy, map_zero, sub_zero] at h

omit [Fintype I] in
/-- Every element of the block below is a scalar modulo the relations. -/
theorem incl_sub_smul_one_mem
    (y : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I)) :
    incl Q i j C y - character Q i j y • (1 : CapAlgebra Q i j C) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  let T := CapAlgebra Q i j C
  let S : Submodule T T := Submodule.span T (capKilled C Q D [i] (allOnes l) j 0 : Set T)
  let lam := allOnes (I := I) l
  let f := incl Q i j C
  let χ := character Q i j
  let φ := f.comp (TensorProductAlgebra.mk Q lam)
  let G : Subalgebra k (StendhalAlgebra Q lam ({i} : Multiset I)) :=
    { carrier := {y | φ y - χ (TensorProductAlgebra.mk Q lam y) • (1 : T) ∈ S}
      one_mem' := by simp
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        show φ (a + b) - χ (TensorProductAlgebra.mk Q lam (a + b)) • (1 : T) ∈ S
        rw [map_add, map_add, map_add, add_smul, add_sub_add_comm]
        exact S.add_mem ha hb
      mul_mem' := fun {a b} ha hb => by
        show φ (a * b) - χ (TensorProductAlgebra.mk Q lam (a * b)) • (1 : T) ∈ S
        have h2 := S.add_mem (S.smul_mem (φ a) hb)
          (S.smul_of_tower_mem (χ (TensorProductAlgebra.mk Q lam b)) ha)
        rw [smul_eq_mul, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul,
          sub_add_sub_cancel, mul_comm (χ _)] at h2
        rw [map_mul, map_mul, map_mul]
        exact h2
      algebraMap_mem' := fun r => by
        show φ (algebraMap k _ r) - χ (TensorProductAlgebra.mk Q lam (algebraMap k _ r)) •
          (1 : T) ∈ S
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
        simp [Algebra.algebraMap_eq_smul_one] }
  have hj := j.isLt
  have hkill : ∀ (y : StendhalAlgebra Q lam ({i} : Multiset I)),
      χ (TensorProductAlgebra.mk Q lam y) = 0 → f (TensorProductAlgebra.mk Q lam y) ∈ S →
        y ∈ G := fun y h0 hS => by
    show _ - χ _ • (1 : T) ∈ S
    rw [h0, zero_smul, sub_zero]
    exact hS
  have haway : ∀ (y : StendhalAlgebra Q lam ({i} : Multiset I)) (q : ℕ), q ≤ l + 2 →
      q ≠ (j : ℕ) + 1 → y * StendhalAlgebra.idemAt Q lam i q = y →
        f (TensorProductAlgebra.mk Q lam y) ∈ S := fun y q hq hne hy => by
    refine incl_mem_of_mul_middle Q i j C D ?_
    show TensorProductAlgebra.mk Q lam y *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i ((j : ℕ) + 1)) = 0
    rw [← map_mul, ← hy, mul_assoc,
      StendhalAlgebra.idemAt_mul_idemAt_of_ne Q lam i hq (by omega) hne, mul_zero, map_zero]
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam y
  refine StendhalAlgebra.mem_of_generators Q lam G (fun s => ?_) (fun b s => ?_)
    (fun a _ _ => (KLRAlgebra.not_fin_singleton i a).elim) (fun m s t h => ?_)
    (fun m s t h => ?_) y
  · have hχ := positionCharacter_idem Q lam i (one_le_allOnes l i)
      (p := (j : ℕ) + 1) (by omega) (Nat.succ_ne_zero _) s
    show f (TensorProductAlgebra.mk Q lam _) - χ (idem Q lam s) • (1 : T) ∈ S
    rw [show χ (idem Q lam s) = _ from hχ]
    by_cases hs : s.pos = (j : ℕ) + 1
    · rw [if_pos hs, one_smul, StendhalAlgebra.idem_eq_idemAt, hs, ← neg_sub]
      exact S.neg_mem (one_sub_incl_middle_mem Q i j C D)
    · rw [if_neg hs, zero_smul, sub_zero, StendhalAlgebra.idem_eq_idemAt]
      exact haway _ _ s.pos_le hs (StendhalAlgebra.idemAt_mul_idemAt Q lam i _)
  · refine hkill _ (positionCharacter_dot Q lam i _ _ _ b s) ?_
    rw [StendhalAlgebra.dot_eq_dotAt]
    by_cases hs : s.pos = (j : ℕ) + 1
    · have h := StendhalAlgebra.upAt_mul_downAt Q lam i (p := (j : ℕ) + 1) (by omega)
      rw [pow_one, StendhalAlgebra.dotAt_mul_idemAt] at h
      rw [hs, ← h, map_mul]
      have hm := S.smul_mem (f (TensorProductAlgebra.mk Q lam
        (StendhalAlgebra.upAt Q lam i ((j : ℕ) + 1)))) (incl_downAt_mem Q i j C D)
      rw [map_mul]
      exact hm
    · exact haway _ _ s.pos_le hs (StendhalAlgebra.dotAt_mul_idemAt Q lam i _)
  · refine hkill _ (positionCharacter_upDown Q lam i _ _ _ h).1 ?_
    rw [StendhalAlgebra.up_eq_upAt]
    by_cases hs : (m : ℕ) = j
    · rw [hs]
      exact incl_upAt_mem Q i j C D
    · exact haway _ _ m.isLt (by omega) (StendhalAlgebra.upAt_mul_idemAt Q lam i _)
  · refine hkill _ (positionCharacter_upDown Q lam i _ _ _ h).2 ?_
    rw [StendhalAlgebra.down_eq_downAt]
    by_cases hs : (m : ℕ) = j + 1
    · rw [hs]
      exact incl_downAt_mem Q i j C D
    · exact haway _ _ m.isLt.le hs (StendhalAlgebra.downAt_mul_idemAt Q lam i _)

/-- Both factors read by their characters. -/
def value : CapAlgebra Q i j C →ₐ[k] k :=
  Algebra.TensorProduct.lift (noBlackScalar Q _) (character Q i j) fun _ _ => Commute.all _ _

omit [Fintype I] in
/-- **Every element is a scalar modulo the relations.** -/
theorem sub_value_smul_one_mem (z : CapAlgebra Q i j C) :
    z - value Q i j C z • (1 : CapAlgebra Q i j C) ∈
      Submodule.span (CapAlgebra Q i j C)
        (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, zero_smul, sub_zero]
    exact zero_mem _
  | tmul a b =>
    obtain ⟨c, rfl⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q
      (allOnes (I := I) l ∘ gapSkip j)).2 a
    have hv : value Q i j C (algebraMap k _ c ⊗ₜ[k] b) = c * character Q i j b := by
      refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [AlgHom.commutes]
      rfl
    rw [hv, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', mul_smul, ← smul_sub,
      Algebra.smul_def]
    exact Submodule.smul_mem _ (algebraMap k (CapAlgebra Q i j C) c)
      (incl_sub_smul_one_mem Q i j C D b)
  | add a b ha hb =>
    rw [map_add, add_smul, add_sub_add_comm]
    exact add_mem ha hb

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The character gives a diagram below the maximum the value of that of the pair. -/
theorem character_insertDiagram [Fact (IsParameterPolynomials C Q)]
    (x : CapPlace (allOnes (I := I) l) j (0 : Multiset I))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (allOnes (I := I) l) j) ({i} : Multiset I))) :
    character Q i j (insertDiagram (Q := Q) x v) =
      fundamentalCharacter C D i Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v) :
        TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) := by
  let lam := allOnes (I := I) l
  let χ := character Q i j
  refine DFunLike.congr_fun (?_ : χ.comp (insertDiagram (Q := Q) x) =
    (fundamentalCharacter C D i Q).comp ((TensorProductAlgebra.mk Q fundamentalEnds).comp
      (StendhalAlgebra.mk Q fundamentalEnds))) v
  refine FreeAlgebra.hom_ext (funext fun g => ?_)
  obtain ⟨hd, hr⟩ := middleCharacter_gen (C := C) (Q := Q) (D := D) (i := i)
    (lam := fundamentalEnds) rfl le_rfl rfl
  have hdot : ∀ b, χ (dotAt Q lam b) = 0 := fun b => by
    rw [dotAt]
    split_ifs with hb
    · exact finsum_induction (fun z => χ z = 0) (map_zero χ)
        (fun {a b} ha hb => by rw [map_add, ha, hb, add_zero])
        fun s => positionCharacter_dot Q lam i _ _ _ _ s
    · exact map_zero χ
  have hred : ∀ m, χ (redAt Q lam m) = 0 := fun m =>
    finsum_induction (fun z => χ z = 0) (map_zero χ)
      (fun {a b} ha hb => by rw [map_add, ha, hb, add_zero]) fun s => by
        rw [map_add, (positionCharacter_upDown Q lam i _ _ _ s.2).1,
          (positionCharacter_upDown Q lam i _ _ _ s.2).2, add_zero]
  show χ (FreeAlgebra.lift k (insertGen x) (FreeAlgebra.ι k g)) = _
  refine (congrArg χ (FreeAlgebra.lift_ι_apply _ _)).trans ?_
  rcases g with s | ⟨b, s⟩ | ⟨y, hy⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show χ (idem Q lam (insertTriple x s)) = fundamentalCharacter C D i Q
      (idem Q fundamentalEnds (s : StendhalTriple fundamentalEnds ({i} : Multiset I)))
    have hs := s.pos_le
    refine ((congrArg (fun t => χ (idem Q lam t)) (insertTriple_eq i j x s)).trans
      (positionCharacter_idem Q lam i _ _ _ _)).trans ?_
    refine (if_congr (Iff.of_eq (congrArg (· = (j : ℕ) + 1) (StendhalTriple.pos_onePos
      ((Nat.add_le_add_left hs _).trans (Nat.add_le_add_right j.is_le 2))))) rfl rfl).trans ?_
    by_cases h : s.pos = 1
    · refine (if_pos (congrArg ((j : ℕ) + ·) h)).trans ?_
      refine Eq.symm ?_
      rw [(StendhalTriple.eq_onePos (lam := fundamentalEnds) s)]
      exact (congrArg (fun q => fundamentalCharacter C D i Q
        (idem Q fundamentalEnds (onePos fundamentalEnds i q))) h).trans
          (middleCharacter_idem_one _ _)
    · refine (if_neg fun e => h (Nat.add_left_cancel e)).trans ?_
      exact (middleCharacter_idem _ _ fun e => h (by
        rw [← StendhalTriple.pos_onePos (lam := fundamentalEnds (I := I)) (i := i)
          (by omega : 1 ≤ 2)]
        exact congrArg StendhalTriple.pos e)).symm
  · refine Eq.trans ?_ (hd b s).symm
    exact (map_mul χ _ _).trans (mul_eq_zero_of_left (hdot _) _)
  · exact y.1.elim0
  · refine Eq.trans ?_ (hr h).1.symm
    exact (map_mul χ _ _).trans
      (mul_eq_zero_of_left ((map_mul χ _ _).trans (mul_eq_zero_of_right _ (hred _))) _)
  · refine Eq.trans ?_ (hr h).2.symm
    exact (map_mul χ _ _).trans
      (mul_eq_zero_of_left ((map_mul χ _ _).trans (mul_eq_zero_of_right _ (hred _))) _)

omit [Fintype I] in
/-- The relations of the box of the pair are killed by its character. -/
theorem fundamentalCharacter_eq_zero
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (fundamentalEnds (I := I)) (0 : Fin 1))
      (capContent C [i] fundamentalEnds (0 : Fin 1))))
    (hv : TensorProductAlgebra.flip Q (capPair fundamentalEnds (0 : Fin 1))
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
      Submodule.span (Block C Q [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
          (fundamentalEnds (Fin.succ (0 : Fin 1))))
        (killed C Q D [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
            (fundamentalEnds (Fin.succ (0 : Fin 1))) :
          Set (Block C Q [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
            (fundamentalEnds (Fin.succ (0 : Fin 1)))))) :
    fundamentalCharacter C D i Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v) :
        TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) = 0 := by
  obtain ⟨t⟩ : Nonempty (StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
  let x : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I) :=
    ⟨(t, 0), fun m => m.elim0⟩
  have h := (Algebra.TensorProduct.lift_tmul _ _ _ _ _).symm.trans
    (fundamentalValue_eq_zero C D i Q (IsCapRelation.box x v hv))
  rw [TensorProductAlgebra.idem_eq_one_zero, mul_one, map_one, one_mul] at h
  rw [← fundamentalCharacter_insertDiagram C D i Q x v]
  refine Eq.trans ?_ ((fundamentalCharacter_flip C D i Q _).symm.trans h)
  refine Eq.symm ((map_mul _ _ _).trans ?_)
  rw [capIdem_fundamental C i Q x]
  exact (congrArg (· * _) (middleCharacter_idem_one _ _)).trans (one_mul _)

omit [Fintype I] in
/-- The character kills the relations. -/
theorem value_eq_zero {z : CapAlgebra Q i j C}
    (h : IsCapRelation C Q D [i] (lamPlus := allOnes l) (j := j) z) : value Q i j C z = 0 := by
  have hsub := subsingleton_capPlace (I := I) j
  have hone : ∀ (x : CapPlace (allOnes (I := I) l) j (0 : Multiset I))
      (a : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I)),
      value Q i j C (capTensor C Q [i] 1 x a) = character Q i j a := by
    intro x a
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [TensorProductAlgebra.idem_eq_one_zero, mul_one, map_one, one_mul]
    refine (positionCharacter_flip Q _ i _ _ _ _).trans ((map_mul _ _ _).trans ?_)
    rw [capIdem_eq Q i j C x,
      show character Q i j (idem Q (allOnes l) (middle i j)) = 1 from
        (positionCharacter_idem Q _ i _ _ _ _).trans
          (if_pos (StendhalTriple.pos_onePos (by have := j.isLt; omega))), one_mul]
  cases h with
  | unit =>
    obtain ⟨x⟩ := nonempty_capPlace (I := I) j
    rw [finsum_eq_single _ x fun y hy => absurd (Subsingleton.elim y x) hy, map_sub, map_one]
    exact sub_eq_zero.2 (((hone x 1).trans (map_one _)).symm)
  | box x v hv =>
    exact (hone x _).trans ((character_insertDiagram Q i j C D x v).trans
      (fundamentalCharacter_eq_zero Q i C D v hv))
  | dot x b => exact b.elim0
  | cross x y b h hy hpos hb => exact b.elim0
  | up x y m h hpos => exact (StendhalTriple.not_step_zero h).elim
  | down x y m h hpos => exact (StendhalTriple.not_step_zero h).elim
  | fromLeft x y b => exact b.elim0
  | fromRight x y b => exact b.elim0

omit [Fintype I] [DecidableEq I] in
/-- The character is zero in degrees other than `0`. -/
theorem value_of_mem_capGrading {d : ℤ} (hd : d ≠ 0) {z : CapAlgebra Q i j C}
    (hz : z ∈ capGrading C Q D [i] (allOnes l) j (0 : Multiset I) d) : value Q i j C z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, q, hpq, a, ha, b, hb, rfl⟩ := hz
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    by_cases hp : p = 0
    · exact mul_eq_zero_of_right _
        (positionCharacter_of_mem_grading Q _ i _ _ _ (C := C) (D := D) (d := q) (by omega) hb)
    · refine mul_eq_zero_of_left ?_ _
      have h0 : a = 0 := by
        by_contra hne
        exact hp (DirectSum.degree_eq_of_mem_mem (grading C Q D (allOnes (I := I) l ∘ gapSkip j)
          (0 : Multiset I)) ha
          (TensorProductAlgebra.mem_grading_zero_zero (form C D) (symmetrizer C D) Q _ a) hne)
      rw [h0, map_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

omit [Fintype I] in
/-- **The character kills the ideal of the relations.** -/
theorem value_eq_zero_of_mem_span {z : CapAlgebra Q i j C}
    (hz : z ∈ Submodule.span (CapAlgebra Q i j C)
      (capKilled C Q D [i] (allOnes l) j 0 : Set (CapAlgebra Q i j C))) :
    value Q i j C z = 0 := by
  classical
  let M := GradedModuleCatB.regular (capGrading C Q D [i] (allOnes l) j (0 : Multiset I))
  let ψ : M.carrier →+ k := (value Q i j C).toLinearMap.toAddMonoidHom
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, d, rfl⟩ := hz
    by_cases hd : d = 0
    swap
    · exact value_of_mem_capGrading Q i j C D hd (GradedModule.component_mem M.isInternal d y)
    subst hd
    obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal y
    have h0 : ψ (∑ m ∈ insert 0 s, GradedModule.component M.isInternal m y) = 0 := by
      refine Eq.trans (congrArg ψ ?_) (value_eq_zero Q i j C D hy)
      conv_rhs => rw [← hs]
      by_cases h : (0 : ℤ) ∈ s
      · rw [Finset.insert_eq_of_mem h]
      · rw [Finset.sum_insert h, add_eq_right]
        conv_lhs => rw [← hs]
        rw [map_sum]
        exact Finset.sum_eq_zero fun m hm => GradedModule.component_of_mem_ne M.isInternal
          (GradedModule.component_mem M.isInternal m y) fun e => h (e ▸ hm)
    rw [map_sum] at h0
    exact (Finset.sum_eq_single_of_mem
      (f := fun m => ψ (GradedModule.component M.isInternal m y)) (0 : ℤ)
      (Finset.mem_insert_self 0 s) fun m _ hm => value_of_mem_capGrading Q i j C D hm
        (GradedModule.component_mem M.isInternal m y)).symm.trans h0
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => exact (map_mul _ r a).trans (mul_eq_zero_of_right _ ha)

end KhovanovStudies.WebsterCapBeside

end
