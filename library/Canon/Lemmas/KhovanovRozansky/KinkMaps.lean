import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.KhovanovRozansky.KinkCoordinates

/-!
# The maps of a first Reidemeister move

On the matching of a circle with the diagram of the unknot with one kink: the inclusion of the arc
inside in the oriented resolution of the crossing, the projection along the image of `χ₁` and the
retraction of `χ₁`, each tensored with the identity of the arc outside.

## Main definitions

* `KhovanovRozansky.KinkMove.moveMap`, `KhovanovRozansky.KinkMove.moveInverse`,
  `KhovanovRozansky.KinkMove.moveHomotopy`: these three maps.
-/

noncomputable section

namespace KhovanovRozansky.KinkMove

open MatrixFactorization

variable (n : ℕ)

/-- The sum of `f` over the parts of a choice on the circle. -/
theorem sum_circleIndex {M : Type*} [AddCommMonoid M]
    (f : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → M) (e x : Fin 2) :
    ∑ r, f (circleMarks.kind r) (circleIndex n e x r) =
      f (.inr (.inl ())) e + f (.inr (.inl ())) x :=
  sum_circle _

/-- The sum of `f` over the parts of a choice on the kink. -/
theorem sum_kinkIndex {M : Type*} [AddCommMonoid M]
    (f : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → M) (y : Bool × (Fin 2 ⊕ Fin 2)) (e : Fin 2) :
    ∑ r, f (kinkMarks.kind r) (kinkIndex n y e r) = f (.inl false) y + f (.inr (.inl ())) e :=
  sum_kink _

/-- A chain lies in given degrees when its coefficient at each choice vanishes unless the choice
has the parity and the cohomological degree, and is homogeneous of the remaining degree. -/
theorem hasTridegree_iff {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (ε : ZMod 2)
    (i j : ℤ) (v : m.Chain n) :
    m.HasTridegree n ε i j v ↔ ∀ γ,
      (v γ ≠ 0 → ∑ r, LinkMarking.genParity n (m.kind r) (γ r) = ε ∧
        ∑ r, LinkMarking.genHeight n (m.kind r) (γ r) = i) ∧
      HasDegree (v γ) (j - ∑ r, LinkMarking.genDeg n (m.kind r) (γ r)) := by
  have hw : ∀ a : m.MarkVar →₀ ℕ,
      Finsupp.weight (fun _ => (2 : ℤ)) a = 2 * ((a.degree : ℕ) : ℤ) := fun a => by
    simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, nsmul_eq_mul,
      Nat.cast_sum, Finset.mul_sum, mul_comm]
  constructor
  · intro h γ
    obtain ⟨h₁, h₂, h₃⟩ := m.degrees_indexEquiv n γ
    refine ⟨fun hv => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.2 hv
      obtain ⟨g₁, g₂, -⟩ := h γ a ha
      exact ⟨h₁.symm.trans g₁, h₂.symm.trans g₂⟩
    · obtain ⟨-, -, g₃⟩ := h γ a (MvPolynomial.mem_support_iff.2 ha)
      rw [hw, ← h₃]
      exact eq_sub_of_add_eq' g₃
  · intro h γ a ha
    obtain ⟨h₁, h₂, h₃⟩ := m.degrees_indexEquiv n γ
    obtain ⟨g, g₃⟩ := h γ
    obtain ⟨g₁, g₂⟩ := g (MvPolynomial.support_nonempty.1 ⟨a, ha⟩)
    refine ⟨h₁.trans g₁, h₂.trans g₂, ?_⟩
    have := g₃ (MvPolynomial.mem_support_iff.1 ha)
    rw [hw, ← h₃] at this
    exact eq_sub_iff_add_eq'.1 this

/-- In parities one and one make none. -/
theorem two_zmod : (1 : ZMod 2) + 1 = 0 ∧ (2 : ZMod 2) = 0 :=
  ⟨rfl, rfl⟩

/-- The parity of a basis element of the crossing. -/
abbrev gradeY (y : Fin 2 ⊕ Fin 2) : ZMod 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1) y

/-- The cohomological degree of a resolution of the crossing. -/
abbrev heightB (b : Bool) : ℤ :=
  bif b then -1 else 0

/-- The degrees of a choice on the kink. -/
theorem degrees_kinkIndex (b : Bool) (y : Fin 2 ⊕ Fin 2) (e : Fin 2) :
    ∑ r, LinkMarking.genParity n (kinkMarks.kind r) (kinkIndex n (b, y) e r) =
        gradeY y + ((e : ℕ) : ZMod 2) ∧
      ∑ r, LinkMarking.genHeight n (kinkMarks.kind r) (kinkIndex n (b, y) e r) = heightB b ∧
      ∑ r, LinkMarking.genDeg n (kinkMarks.kind r) (kinkIndex n (b, y) e r) =
        (bif b then Curl.degOne n n y else Curl.degZero n (n - 1) y) +
          ((e : ℕ) : ℤ) * (1 - n) := by
  refine ⟨sum_kinkIndex n (LinkMarking.genParity n) _ _,
    (sum_kinkIndex n (LinkMarking.genHeight n) _ _).trans ?_,
    (sum_kinkIndex n (LinkMarking.genDeg n) _ _).trans ?_⟩
  · cases b <;> simp [LinkMarking.genHeight, crossingHeight]
  · cases b <;> fin_cases e <;>
      simp [LinkMarking.genDeg, factorGenDeg, Curl.degZero, Curl.degOne] <;> ring

/-- The degrees of a choice on the circle. -/
theorem degrees_circleIndex (e x : Fin 2) :
    ∑ r, LinkMarking.genParity n (circleMarks.kind r) (circleIndex n e x r) =
        ((e : ℕ) : ZMod 2) + ((x : ℕ) : ZMod 2) ∧
      ∑ r, LinkMarking.genHeight n (circleMarks.kind r) (circleIndex n e x r) = 0 ∧
      ∑ r, LinkMarking.genDeg n (circleMarks.kind r) (circleIndex n e x r) =
        (((e : ℕ) : ℤ) + ((x : ℕ) : ℤ)) * (1 - n) := by
  refine ⟨sum_circleIndex n (LinkMarking.genParity n) _ _,
    (sum_circleIndex n (LinkMarking.genHeight n) _ _).trans (add_zero 0),
    (sum_circleIndex n (LinkMarking.genDeg n) _ _).trans ?_⟩
  fin_cases e <;> fin_cases x <;> simp [LinkMarking.genDeg] <;> ring

/-- Degrees in the ring of the boundary. -/
theorem hasDegree_circleRing_iff (p : MvPolynomial circleMarks.MarkVar ℚ) (k : ℤ) :
    HasDegree (circleRing p) k ↔ HasDegree p k := by
  refine ⟨fun h => ?_, fun h => h.rename _⟩
  have := h.rename fun r : Fin 2 => circleMark r.rev
  simpa [circleRing, MvPolynomial.rename_rename, Function.comp_def, circleMarkNumber_eq,
    show (fun x : circleMarks.MarkVar => circleMark (circleMarkNumber x)) = id from
      funext fun x => by obtain ⟨i, rfl⟩ := circle_mark x; rw [circleMarkNumber_eq]; rfl] using this

/-- A chain of the circle in given degrees, by its coordinates. -/
theorem circle_hasTridegree_iff (ε : ZMod 2) (i j : ℤ) (v : circleMarks.Chain n) :
    circleMarks.HasTridegree n ε i j v ↔ ∀ e x,
      (circleCoord n e v x ≠ 0 → ((e : ℕ) : ZMod 2) + ((x : ℕ) : ZMod 2) = ε ∧ 0 = i) ∧
      HasDegree (circleCoord n e v x) (j - (((e : ℕ) : ℤ) + ((x : ℕ) : ℤ)) * (1 - n)) := by
  rw [hasTridegree_iff]
  constructor
  · intro h e x
    obtain ⟨h₁, h₂, h₃⟩ := degrees_circleIndex n e x
    rw [circleCoord_apply, hasDegree_circleRing_iff, EmbeddingLike.map_ne_zero_iff, ← h₁, ← h₃]
    exact ⟨fun hv => ⟨((h _).1 hv).1, h₂.symm.trans ((h _).1 hv).2⟩, (h _).2⟩
  · intro h γ
    obtain ⟨⟨e, x⟩, rfl⟩ := (circleIndexEquiv n).symm.surjective γ
    obtain ⟨h₁, h₂, h₃⟩ := degrees_circleIndex n e x
    have := h e x
    rw [circleCoord_apply, hasDegree_circleRing_iff, EmbeddingLike.map_ne_zero_iff, ← h₁, ← h₃]
      at this
    exact ⟨fun hv => ⟨(this.1 hv).1, h₂.trans (this.1 hv).2⟩, this.2⟩

/-- A chain of the kink in given degrees, by its coordinates. -/
theorem kink_hasTridegree_iff (ε : ZMod 2) (i j : ℤ) (v : kinkMarks.Chain n) :
    kinkMarks.HasTridegree n ε i j v ↔ ∀ b e y,
      (kinkCoord n b e v y ≠ 0 → gradeY y + ((e : ℕ) : ZMod 2) = ε ∧ heightB b = i) ∧
      HasDegree (kinkCoord n b e v y)
        (j - ((bif b then Curl.degOne n n y else Curl.degZero n (n - 1) y) +
          ((e : ℕ) : ℤ) * (1 - n))) := by
  rw [hasTridegree_iff, (kinkIndexEquiv n).forall_congr_left]
  constructor
  · intro h b e y
    obtain ⟨h₁, h₂, h₃⟩ := degrees_kinkIndex n b y e
    have := h ((b, y), e)
    rw [← h₁, ← h₂, ← h₃]
    exact this
  · rintro h ⟨⟨b, y⟩, e⟩
    obtain ⟨h₁, h₂, h₃⟩ := degrees_kinkIndex n b y e
    have := h b e y
    rw [← h₁, ← h₂, ← h₃] at this
    exact this

/-- The differential of the complex of the kink in coordinates. -/
theorem kinkCoord_edgeDifferential (v : kinkMarks.Chain n) (b : Bool) (e : Fin 2) :
    kinkCoord n b e (kinkMarks.edgeDifferential n v) =
      bif b then 0 else (loop n).chiOne (kinkCoord n true e v) := by
  funext y
  have := changeOne_apply n kinkMarks (kinkMarks.edgeDifferential n)
    (kinkMarks.eEntry n) _ ?_ (kinkMarks.edgeDifferential_single n) v (kinkIndex n (b, y) e)
  · rw [kinkCoord_apply, this, sum_kink]
    simp only [(before_kink _).1, (before_kink _).2, LinkMarking.genFinset, LinkMarking.eEntry]
    change (Int.negOnePow 0 : ℤ) •
      (∑ h : Bool × (Fin 2 ⊕ Fin 2),
        (if h.1 = true ∧ b = false then chiBlocks n h.1 loopMark (boundary 1) (boundary 0) loopMark
          y h.2 else 0) * v (Function.update (kinkIndex n (b, y) e) (.inl crossing) h)) +
      _ • (∑ h : Fin 2, (0 : MvPolynomial kinkMarks.MarkVar ℚ) *
          v (Function.update (kinkIndex n (b, y) e) (.inr (.inl kinkArc)) h)) = _
    simp only [zero_mul, Finset.sum_const_zero, smul_zero, add_zero,
      fun z => (update_kinkIndex n (b, y) z e 0).1]
    rw [Int.negOnePow_zero, Units.val_one, one_smul, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> rcases y with y | y <;> fin_cases y <;>
      simp [kinkCoord_apply, chiBlocks, chiOneMatrices, Curl.LoopData.chiOne, Curl.vec,
        Curl.loopData, Fintype.sum_sum_type]
    all_goals ring
  · intro r γ h
    refine congrArg (fun a => (Int.negOnePow a : ℤ)) (Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hs
    · rw [Function.update_of_ne fun e => (e ▸ hs).false]
    · rfl

/-- The differential of the complex of the circle vanishes. -/
theorem circle_edgeDifferential (v : circleMarks.Chain n) :
    circleMarks.edgeDifferential n v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      LinkMarking.edgeDifferential_single, Finset.sum_eq_zero, smul_zero]
    intro r _
    obtain ⟨i, rfl⟩ := circle_position r
    simp [LinkMarking.eEntry]

/-! ### The map of the move, its inverse and the homotopy -/

/-- The sign of passing `e` of the arc outside over `x`. -/
def swapSign (e : Fin 2) (a : ZMod 2) : ℤ :=
  paritySign (((e : ℕ) : ZMod 2) * a)

/-- A swap done twice is none. -/
theorem swapSign_mul_self (e : Fin 2) (a : ZMod 2) : swapSign e a * swapSign e a = 1 := by
  rw [swapSign]; simp only [paritySign]; split_ifs <;> rfl

/-- The inclusion of the arc inside in the oriented resolution of the crossing, tensored with the
identity of the arc outside. -/
def moveMap : circleMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n :=
  ofKinkCoord n ∘ₗ
    { toFun := fun v b e => bif b then 0 else
        (loop n).negIncl fun x => swapSign e ((x : ℕ) : ZMod 2) • circleCoord n e v x
      map_add' := fun v w => by
        funext b e
        cases b
        · rw [Pi.add_apply, Pi.add_apply, cond_false, cond_false, cond_false,
            ← Curl.LoopData.negIncl_add]
          exact congrArg _ (funext fun x => by simp [smul_add])
        · exact (add_zero 0).symm
      map_smul' := fun c v => by
        funext b e
        cases b
        · simp only [Pi.smul_apply, cond_false, RingHom.id_apply]
          funext y
          rcases y with y | y <;> fin_cases y <;>
            simp [Curl.LoopData.negIncl, Curl.loopData, MvPolynomial.smul_eq_C_mul] <;> ring
        · exact (smul_zero c).symm }

/-- The projection of the oriented resolution of the crossing on the arc inside along the image
of `χ₁`, tensored with the identity of the arc outside. -/
def moveInverse : kinkMarks.Chain n →ₗ[ℚ] circleMarks.Chain n :=
  ofCircleCoord n ∘ₗ
    { toFun := fun v e x => swapSign e ((x : ℕ) : ZMod 2) •
        (loop n).negProj (kinkCoord n false e v) x
      map_add' := fun v w => funext fun e => funext fun x => by
        simp [Curl.LoopData.negProj_add, smul_add]
      map_smul' := fun c v => funext fun e => funext fun x => by
        have h : c • kinkCoord n false e v =
            (loop n).incl (MvPolynomial.C c) • kinkCoord n false e v := funext fun y => by
          simp [Curl.loopData, MvPolynomial.smul_eq_C_mul]
        simp only [map_smul, h, Curl.LoopData.negProj_smul, Pi.smul_apply, RingHom.id_apply,
          MvPolynomial.smul_eq_C_mul, smul_eq_mul]
        rw [mul_smul_comm] }

/-- The homotopy: minus the retraction of `χ₁`, tensored with the identity of the arc outside. -/
def moveHomotopy : kinkMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n :=
  ofKinkCoord n ∘ₗ
    { toFun := fun v b e => bif b then -(loop n).negRetr (kinkCoord n false e v) else 0
      map_add' := fun v w => by
        funext b e
        cases b
        · exact (add_zero 0).symm
        · simp [Curl.LoopData.negRetr_add]; abel
      map_smul' := fun c v => by
        funext b e
        cases b
        · exact (smul_zero c).symm
        · have h : ∀ z : Fin 2 ⊕ Fin 2 → MvPolynomial kinkMarks.MarkVar ℚ,
              c • z = (loop n).incl (MvPolynomial.C c) • z := fun z => funext fun y => by
            simp [Curl.loopData, MvPolynomial.smul_eq_C_mul]
          simp only [Pi.smul_apply, cond_true, RingHom.id_apply, map_smul, h,
            Curl.LoopData.negRetr_smul, smul_neg] }

/-- The coordinates of the map of the move. -/
theorem kinkCoord_moveMap (v : circleMarks.Chain n) (b : Bool) (e : Fin 2) :
    kinkCoord n b e (moveMap n v) = bif b then 0 else
      (loop n).negIncl fun x => swapSign e ((x : ℕ) : ZMod 2) • circleCoord n e v x := by
  rw [moveMap, LinearMap.comp_apply, kinkCoord_ofKinkCoord]
  rfl

/-- The coordinates of the inverse. -/
theorem circleCoord_moveInverse (v : kinkMarks.Chain n) (e x : Fin 2) :
    circleCoord n e (moveInverse n v) x =
      swapSign e ((x : ℕ) : ZMod 2) • (loop n).negProj (kinkCoord n false e v) x :=
  congrFun (circleCoord_ofCircleCoord n _ e) x

/-- The coordinates of the homotopy. -/
theorem kinkCoord_moveHomotopy (v : kinkMarks.Chain n) (b : Bool) (e : Fin 2) :
    kinkCoord n b e (moveHomotopy n v) =
      bif b then -(loop n).negRetr (kinkCoord n false e v) else 0 := by
  rw [moveHomotopy, LinearMap.comp_apply, kinkCoord_ofKinkCoord]
  rfl

/-! ### Linearity over the outside -/

/-- An exchange in the arc outside of the circle, in coordinates. -/
theorem circleCoord_replaceGen (a b e : Fin 2) (v : circleMarks.Chain n) :
    circleCoord n e (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b v) =
      if e = b then circleCoord n a v else 0 := by
  funext x
  rw [circleCoord_apply, LinkMarking.replaceGen_apply]
  simp only [LinkMarking.passSign, (before_circle _).1]
  by_cases h : e = b
  · rw [if_pos h, if_pos (show circleIndex n e x (.inr (.inl (circleArc 0))) = b from h),
      (update_circleIndex n e x a).1, mul_zero, mul_zero, circleCoord_apply]
    simp [paritySign]
  · rw [if_neg h, if_neg (show ¬ circleIndex n e x (.inr (.inl (circleArc 0))) = b from h),
      map_zero, Pi.zero_apply]

/-- An exchange in the arc outside of the kink, in coordinates. -/
theorem kinkCoord_replaceGen (a b e : Fin 2) (c : Bool) (v : kinkMarks.Chain n) :
    kinkCoord n c e (kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b v) = fun y =>
      if e = b then paritySign ((((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2)) * gradeY y) •
        kinkCoord n c a v y else 0 := by
  funext y
  rw [kinkCoord_apply, LinkMarking.replaceGen_apply]
  simp only [LinkMarking.passSign, (before_kink _).2]
  by_cases h : e = b
  · rw [if_pos h, if_pos (show kinkIndex n (c, y) e (.inr (.inl kinkArc)) = b from h),
      (update_kinkIndex n (c, y) (c, y) e a).2, kinkCoord_apply]
    change (paritySign ((((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2)) * gradeY y) *
      ((((0 : ℤ) - 0) * _).negOnePow : ℤ)) • _ = _
    rw [sub_zero, zero_mul, Int.negOnePow_zero, Units.val_one, mul_one]
  · rw [if_neg h, if_neg (show ¬ kinkIndex n (c, y) e (.inr (.inl kinkArc)) = b from h)]

/-- A variable on the chains of the circle, in coordinates. -/
theorem circleCoord_X_smul (r e x : Fin 2) (v : circleMarks.Chain n) :
    circleCoord n e ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) x =
      MvPolynomial.X r.rev * circleCoord n e v x := by
  rw [circleCoord_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, circleRing_X, circleCoord_apply]

/-- A polynomial on the chains of the kink, in coordinates. -/
theorem kinkCoord_smul (q : MvPolynomial kinkMarks.MarkVar ℚ) (b : Bool) (e : Fin 2)
    (v : kinkMarks.Chain n) : kinkCoord n b e (q • v) = q • kinkCoord n b e v :=
  funext fun _ => rfl

/-- Matched marks. -/
theorem mem_marks {x : circleMarks.MarkVar} {x' : kinkMarks.MarkVar} (h : x' ∈ marks x) :
    ∃ r, x = circleMark r ∧ x' = outerMark r := by
  obtain ⟨r, rfl⟩ := circle_mark x
  exact ⟨r, rfl, (Option.some.inj h).symm.trans (congrArg outerMark (circleMarkNumber_eq r))⟩

/-- Matched factors. -/
theorem mem_positions {r : circleMarks.Position} {r' : kinkMarks.Position}
    (h : r' ∈ positions r) : r = .inr (.inl (circleArc 0)) ∧ r' = .inr (.inl kinkArc) := by
  obtain ⟨i, rfl⟩ := circle_position r
  by_cases hi : i = 0
  · subst hi
    exact ⟨rfl, (Option.some.inj ((PEquiv.single_apply _ _).symm.trans h)).symm⟩
  · have hne : (Sum.inr (Sum.inl (circleArc i)) : circleMarks.Position) ≠
        .inr (.inl (circleArc 0)) :=
      fun e => hi (Fin.cast_injective _ (Sum.inl_injective (Sum.inr_injective e)))
    exact absurd h (by simp [positions, PEquiv.single_apply_of_ne hne.symm])

/-- The inclusion of the boundary ring sends the variable of a boundary mark to that mark. -/
theorem incl_X_rev (r : Fin 2) :
    (loop n).incl (MvPolynomial.X r.rev) = MvPolynomial.X (outerMark r) := by
  simp [Curl.loopData, boundary]

/-- A map of the chains of the circle to those of the kink is linear over the outside when it
commutes with the two variables and with the exchanges in the arc outside. -/
theorem isOutsideLinear_of {p : ZMod 2} {h : ℤ} {f : circleMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n}
    (hX : ∀ r v, f ((MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • f v)
    (hR : ∀ (a b : Fin 2) v, f (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b v) =
      paritySign (p * (((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2))) •
        kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b (f v)) :
    matching.IsOutsideLinear n p h f := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr he a b v => ?_⟩
  · obtain ⟨r, rfl, rfl⟩ := mem_marks hx
    exact hX r v
  · obtain ⟨rfl, rfl⟩ := mem_positions hr
    refine (hR a b v).trans (congrArg (fun z : ℤ => z • _) ?_)
    change _ = _ * ((h * (0 - 0)).negOnePow : ℤ)
    rw [sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, mul_one]
    rfl

/-- The same for maps in the other direction. -/
theorem isOutsideLinear_symm_of {p : ZMod 2} {h : ℤ}
    {f : kinkMarks.Chain n →ₗ[ℚ] circleMarks.Chain n}
    (hX : ∀ r v, f ((MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (circleMark r) : MvPolynomial circleMarks.MarkVar ℚ) • f v)
    (hR : ∀ (a b : Fin 2) v, f (kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b v) =
      paritySign (p * (((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2))) •
        circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b (f v)) :
    matching.symm.IsOutsideLinear n p h f := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr he a b v => ?_⟩
  · obtain ⟨r, rfl, rfl⟩ := mem_marks (marks.mem_iff_mem.1 hx)
    exact hX r v
  · obtain ⟨rfl, rfl⟩ := mem_positions (positions.mem_iff_mem.1 hr)
    refine (hR a b v).trans (congrArg (fun z : ℤ => z • _) ?_)
    change _ = _ * ((h * (0 - 0)).negOnePow : ℤ)
    rw [sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, mul_one]
    rfl

/-- The same for maps of the chains of the kink to themselves. -/
theorem isOutsideLinear_source_of {p : ZMod 2} {h : ℤ}
    {f : kinkMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n}
    (hX : ∀ r v, f ((MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • v) =
      (MvPolynomial.X (outerMark r) : MvPolynomial kinkMarks.MarkVar ℚ) • f v)
    (hR : ∀ (a b : Fin 2) v, f (kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b v) =
      paritySign (p * (((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2))) •
        kinkMarks.replaceGen n (.inr (.inl kinkArc)) a b (f v)) :
    matching.symm.source.IsOutsideLinear n p h f := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr he a b v => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := (PEquiv.mem_trans _ _ _ _).1 hx
    obtain ⟨r, rfl, rfl⟩ := mem_marks (marks.mem_iff_mem.1 hw)
    obtain ⟨r', hr', rfl⟩ := mem_marks (show x' ∈ marks (circleMark r) from hw')
    obtain rfl : r = r' := by
      have := congrArg circleMarkNumber hr'
      rwa [circleMarkNumber_eq, circleMarkNumber_eq] at this
    exact hX r v
  · obtain ⟨w, hw, hw'⟩ := (PEquiv.mem_trans _ _ _ _).1 hr
    obtain ⟨rfl, rfl⟩ := mem_positions (positions.mem_iff_mem.1 hw)
    obtain ⟨-, rfl⟩ := mem_positions (show r' ∈ positions _ from hw')
    refine (hR a b v).trans (congrArg (fun z : ℤ => z • _) ?_)
    change _ = _ * ((h * (0 - 0)).negOnePow : ℤ)
    rw [sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, mul_one]
    rfl

/-- The map of the move is linear over the outside. -/
theorem isOutsideLinear_moveMap : matching.IsOutsideLinear n 1 0 (moveMap n) := by
  refine isOutsideLinear_of n (fun r v => kink_ext n fun c e => funext fun y => ?_)
    (fun a b v => kink_ext n fun c e => funext fun y => ?_)
  · rw [kinkCoord_smul, kinkCoord_moveMap, kinkCoord_moveMap, Pi.smul_apply, smul_eq_mul]
    cases c
    · rcases y with y | y <;> fin_cases y <;>
        simp [Curl.LoopData.negIncl, circleCoord_X_smul, ← incl_X_rev n r] <;> ring
    · simp
  · rw [map_zsmul, Pi.smul_apply, kinkCoord_replaceGen, kinkCoord_moveMap, kinkCoord_moveMap,
      show (fun x : Fin 2 => swapSign e ((x : ℕ) : ZMod 2) • circleCoord n e
          (circleMarks.replaceGen n (.inr (.inl (circleArc 0))) a b v) x) =
        fun x : Fin 2 => swapSign e ((x : ℕ) : ZMod 2) •
          if e = b then circleCoord n a v x else 0 from funext fun x => by
        rw [circleCoord_replaceGen]; split_ifs <;> rfl]
    cases c
    · rcases y with y | y <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases e <;>
        simp [Curl.LoopData.negIncl, swapSign, paritySign, gradeY, two_zmod]
    · simp

/-- The inverse is linear over the outside. -/
theorem isOutsideLinear_moveInverse : matching.symm.IsOutsideLinear n 1 0 (moveInverse n) := by
  refine isOutsideLinear_symm_of n (fun r v => circle_ext n fun e => funext fun x => ?_)
    (fun a b v => circle_ext n fun e => funext fun x => ?_)
  · rw [circleCoord_X_smul, circleCoord_moveInverse, circleCoord_moveInverse, kinkCoord_smul,
      ← incl_X_rev n r, Curl.LoopData.negProj_smul, Pi.smul_apply]
    exact (mul_smul_comm (swapSign e ((x : ℕ) : ZMod 2)) (MvPolynomial.X r.rev : MvPolynomial
      (Fin 2) ℚ) _).symm
  · rw [map_zsmul, Pi.smul_apply, circleCoord_replaceGen, circleCoord_moveInverse,
      kinkCoord_replaceGen]
    fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases e <;>
      simp [Curl.LoopData.negProj, circleCoord_moveInverse, swapSign, paritySign, gradeY,
        two_zmod] <;> ring

/-- The homotopy is linear over the outside. -/
theorem isOutsideLinear_moveHomotopy :
    matching.symm.source.IsOutsideLinear n 0 1 (moveHomotopy n) := by
  refine isOutsideLinear_source_of n (fun r v => kink_ext n fun c e => ?_)
    (fun a b v => kink_ext n fun c e => funext fun y => ?_)
  · rw [kinkCoord_smul, kinkCoord_moveHomotopy, kinkCoord_moveHomotopy, kinkCoord_smul]
    cases c
    · exact (smul_zero _).symm
    · rw [cond_true, cond_true, ← incl_X_rev n r, Curl.LoopData.negRetr_smul, smul_neg]
  · rw [zero_mul, show paritySign 0 = 1 from rfl, one_smul, kinkCoord_replaceGen,
      kinkCoord_moveHomotopy, kinkCoord_moveHomotopy, kinkCoord_replaceGen]
    cases c
    · simp
    · rcases y with y | y <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases e <;>
        simp [Curl.LoopData.negRetr, paritySign, gradeY, two_zmod] <;> ring

/-! ### The differentials -/

/-- The map of the move anticommutes with the factorizations. -/
theorem factorDifferential_moveMap (v : circleMarks.Chain n) :
    kinkMarks.factorDifferential n (moveMap n v) =
      paritySign 1 • moveMap n (circleMarks.factorDifferential n v) := by
  refine kink_ext n fun c e => funext fun y => ?_
  rw [kinkCoord_factorDifferential, map_zsmul, Pi.smul_apply, kinkCoord_moveMap]
  cases c
  · simp only [kinkCoord_moveMap, cond_false, circleCoord_factorDifferential]
    rw [Curl.LoopData.dZero_negIncl]
    rcases y with y | y <;> fin_cases y <;> fin_cases e <;>
      simp [Curl.LoopData.negIncl, Curl.LoopData.dArc, innerDifferential, outerEntry, swapSign,
        paritySign, Fin.sum_univ_two] <;> ring
  · rcases y with y | y <;> fin_cases y <;> simp [kinkCoord_moveMap, Curl.LoopData.dOne]

/-- The inverse anticommutes with the factorizations. -/
theorem factorDifferential_moveInverse (v : kinkMarks.Chain n) :
    circleMarks.factorDifferential n (moveInverse n v) =
      paritySign 1 • moveInverse n (kinkMarks.factorDifferential n v) := by
  refine circle_ext n fun e => funext fun x => ?_
  rw [circleCoord_factorDifferential, map_zsmul, Pi.smul_apply, circleCoord_moveInverse,
    kinkCoord_factorDifferential]
  have hd := fun x => congrFun ((loop n).negProj_dZero rfl (kinkCoord n false e v)) x
  have hd0 := hd 0
  have hd1 := hd 1
  fin_cases e <;> fin_cases x <;>
    simp [Curl.LoopData.negProj, Curl.LoopData.dArc, innerDifferential, outerEntry, swapSign,
      paritySign, Fin.sum_univ_two, circleCoord_moveInverse, Curl.LoopData.eval_incl] at hd0 hd1 ⊢ <;>
    first
      | linear_combination hd0
      | linear_combination hd1
      | linear_combination -hd0
      | linear_combination -hd1

/-- The homotopy commutes with the factorizations. -/
theorem factorDifferential_moveHomotopy (v : kinkMarks.Chain n) :
    kinkMarks.factorDifferential n (moveHomotopy n v) =
      moveHomotopy n (kinkMarks.factorDifferential n v) := by
  refine kink_ext n fun c e => funext fun y => ?_
  rw [kinkCoord_moveHomotopy n (kinkMarks.factorDifferential n v), kinkCoord_factorDifferential,
    kinkCoord_factorDifferential]
  dsimp only
  cases c
  · rcases y with y | y <;> fin_cases y <;> simp [kinkCoord_moveHomotopy, Curl.LoopData.dZero]
  · let z := fun h => kinkCoord n false h v
    let w := fun h (u : Fin 2 ⊕ Fin 2) => paritySign (gradeY u) • z h u
    have hw : ∀ h u, (loop n).negRetr (w h) u = paritySign (gradeY u) • (loop n).negRetr (z h) u := by
      intro h u
      rcases u with u | u <;> fin_cases u <;>
        simp [Curl.LoopData.negRetr, w, z, gradeY, paritySign] <;> ring
    have hsum : (fun u => (loop n).dZero (z e) u + paritySign (gradeY u) •
          ∑ h, (loop n).incl (outerEntry n e h) * z h u) =
        (loop n).dZero (z e) + ((loop n).incl (outerEntry n e 0) • w 0 +
          (loop n).incl (outerEntry n e 1) • w 1) := by
      funext u
      simp only [Fin.sum_univ_two, smul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w,
        mul_smul_comm]
    have hneg : ∀ x, (loop n).dOne (-x) y = -(loop n).dOne x y := fun x => by
      rcases y with y | y <;> fin_cases y <;> simp [Curl.LoopData.dOne] <;> ring
    simp only [cond_false, cond_true, kinkCoord_moveHomotopy]
    change _ = (-(loop n).negRetr fun u => (loop n).dZero (z e) u + paritySign (gradeY u) •
      ∑ h, (loop n).incl (outerEntry n e h) * z h u) y
    rw [hsum, (loop n).negRetr_add, (loop n).negRetr_add, (loop n).negRetr_smul,
      (loop n).negRetr_smul, (loop n).negRetr_dZero rfl, hneg]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, Fin.sum_univ_two,
      mul_neg, smul_add, smul_neg, mul_smul_comm, z]
    abel

end KhovanovRozansky.KinkMove
