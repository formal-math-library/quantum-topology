import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.KhovanovRozansky.FactorCoordinates
import Canon.Lemmas.KhovanovRozansky.ReplaceGen
import Canon.Lemmas.KhovanovRozansky.Moves.CurlMaps

/-!
# The diagrams of a first Reidemeister move, in coordinates

The circle with two marks and the diagram of the unknot with one kink, marked once on the loop of
the kink and at both ends of the rest.  In both the arc from the first mark of the boundary to the
second is outside the disc of the move; inside are the other arc of the circle and the crossing
with the loop.  The chains, the differentials and the gradings of both diagrams are written by
vectors of polynomials.

## Main definitions

* `KhovanovRozansky.KinkMove.matching`: the matching of the move.
* `KhovanovRozansky.KinkMove.circleCoord`, `KhovanovRozansky.KinkMove.kinkCoord`: the coordinates
  of the chains.
-/

noncomputable section

namespace KhovanovRozansky.KinkMove

/-- A circle without crossings. -/
abbrev circle : Σ P : Diagram.PD, P.Orientation :=
  ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 1⟩,
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩⟩

/-- A circle with a kink. -/
abbrev kink : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 1 (fun d => (0, ![1, 0, 3, 2] d.2)) (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => true)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 0 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩⟩

/-- The crossing of the kink. -/
abbrev crossing : kink.1.Crossing := (⟨0, by decide⟩ : Fin 1)

/-- The circle with two marks. -/
def circleMarks : LinkMarking circle :=
  { Marking.minimal (TangleB.PD.ofLinkCode circle.1) with loopMarks := fun _ => 2 }

/-- The kink with one mark on its loop and two on the rest. -/
def kinkMarks : LinkMarking kink where
  marks := Sum.elim (fun x => if x.2 = 2 ∨ x.2 = 3 then 2 else 1) fun _ => 0
  marks_edge := by decide +kernel
  marks_pos := by decide +kernel
  loopMarks l := l.elim0

/-- The two marks on the circle. -/
def circleMark (r : Fin 2) : circleMarks.MarkVar := .inr (.inr ⟨(0 : Fin 1), r⟩)

/-- The two marks at the ends of the arc of the kink outside. -/
def outerMark (r : Fin 2) : kinkMarks.MarkVar :=
  kinkMarks.arcMark _ ⟨.inl (crossing, 3), by decide +kernel⟩ r

/-- The mark on the loop of the kink. -/
def loopMark : kinkMarks.MarkVar :=
  kinkMarks.arcMark _ ⟨.inl (crossing, 0), by decide +kernel⟩ (0 : Fin 1)

/-- The marks at the two ends of the piece inside, the incoming one first. -/
def boundary (r : Fin 2) : kinkMarks.MarkVar :=
  outerMark r.rev

/-- The arc outside, and the arc inside, of the circle. -/
def circleArc (r : Fin 2) : Fin circleMarks.linkArcs.length :=
  Fin.cast (by decide +kernel) r

/-- The arc of the kink, all of it outside. -/
def kinkArc : Fin kinkMarks.linkArcs.length :=
  ⟨0, by decide +kernel⟩

/-- The circle has its two arcs as tensor factors. -/
theorem circle_position : ∀ r : circleMarks.Position, ∃ i, r = .inr (.inl (circleArc i)) := by
  rintro (c | a | q)
  · exact c.elim0
  · exact ⟨Fin.cast (by decide +kernel) a, rfl⟩
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- The kink has its crossing and one arc as tensor factors. -/
theorem kink_position : ∀ r : kinkMarks.Position,
    r = .inl crossing ∨ r = .inr (.inl kinkArc) := by
  rintro (c | a | q)
  · exact .inl (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _))
  · exact .inr (congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext (by
      have h : kinkMarks.linkArcs.length = 1 := by decide +kernel
      have := a.isLt
      simp only [kinkArc]
      omega)))
  · exact q.elim0

/-- A sum over the factors of the circle. -/
theorem sum_circle {M : Type*} [AddCommMonoid M] (F : circleMarks.Position → M) :
    ∑ r, F r = F (.inr (.inl (circleArc 0))) + F (.inr (.inl (circleArc 1))) := by
  refine (Fintype.sum_bijective (fun i : Fin 2 => (Sum.inr (Sum.inl (circleArc i)) :
      circleMarks.Position)) ⟨fun i j h => ?_, fun r => ?_⟩ (fun i => F _) F fun i => rfl).symm.trans
    (Fin.sum_univ_two _)
  · exact Fin.cast_injective _ (Sum.inl_injective (Sum.inr_injective h))
  · obtain ⟨i, rfl⟩ := circle_position r
    exact ⟨i, rfl⟩

/-- A sum over the factors of the kink. -/
theorem sum_kink {M : Type*} [AddCommMonoid M] (F : kinkMarks.Position → M) :
    ∑ r, F r = F (.inl crossing) + F (.inr (.inl kinkArc)) :=
  (Fintype.sum_eq_add _ _ Sum.inl_ne_inr fun r hr =>
    ((kink_position r).elim hr.1 hr.2).elim)

/-- The arcs of both diagrams. -/
theorem linkArcs_get :
    circleMarks.linkArcs.get (circleArc 0) = (circleMark 0, circleMark 1) ∧
      circleMarks.linkArcs.get (circleArc 1) = (circleMark 1, circleMark 0) ∧
      kinkMarks.linkArcs.get kinkArc = (outerMark 0, outerMark 1) :=
  ⟨rfl, rfl, rfl⟩

/-- The marks at the crossing. -/
theorem crossingMarks_kink :
    complex.crossingMarks _ (linkOrientation kink.1 kink.2) kinkMarks crossing =
      (loopMark, boundary 1, boundary 0, loopMark) :=
  rfl

/-- The marks of the circle are its two. -/
theorem circle_mark (x : circleMarks.MarkVar) : ∃ r, x = circleMark r := by
  rcases x with p | e | ⟨l, r⟩
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨r, rfl⟩

/-- The marks of the kink are those of the boundary and that on the loop. -/
theorem kink_mark : ∀ x : kinkMarks.MarkVar,
    x ∈ Set.range boundary ∨ x = loopMark := by
  rintro (p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩)
  · exact isEmptyElim p
  · obtain ⟨c, j⟩ := d
    obtain rfl : c = crossing := Subsingleton.elim (α := Fin 1) _ _
    have hj : j = 0 ∨ j = 3 := by
      revert hd; revert j; decide +kernel
    rcases hj with rfl | rfl
    · obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact .inr rfl
    · exact .inl ⟨Fin.rev r, congrArg outerMark (Fin.rev_rev r)⟩
  · exact isEmptyElim p
  · exact l.elim0

/-- The number of a mark on the circle. -/
def circleMarkNumber : circleMarks.MarkVar → Fin 2
  | .inr (.inr ⟨_, r⟩) => ⟨(r : ℕ) % 2, Nat.mod_lt _ two_pos⟩
  | _ => 0

/-- The number of a mark on the rest of the kink, none for the mark of the loop. -/
def outerMarkNumber : kinkMarks.MarkVar → Option (Fin 2)
  | .inr (.inl ⟨⟨.inl d, _⟩, r⟩) =>
    if d.2 = 3 then some ⟨(r : ℕ) % 2, Nat.mod_lt _ two_pos⟩ else none
  | _ => none

/-- The number of each outer mark is its own, and the mark of the loop has none. -/
theorem outerMarkNumber_eq : (∀ r, outerMarkNumber (outerMark r) = some r) ∧
    outerMarkNumber loopMark = none :=
  ⟨fun r => by fin_cases r <;> rfl, rfl⟩

/-- The number of each mark on the circle is its own. -/
theorem circleMarkNumber_eq (r : Fin 2) : circleMarkNumber (circleMark r) = r := by
  fin_cases r <;> rfl

/-- The boundary marks differ. -/
theorem boundary_injective : Function.Injective boundary := fun i j h => by
  have := congrArg outerMarkNumber h
  simp only [boundary, outerMarkNumber_eq.1, Option.some.injEq] at this
  exact Fin.rev_injective this

/-- Only the mark of the loop is inside. -/
theorem notMem_range_boundary (x : kinkMarks.MarkVar) :
    x ∉ Set.range boundary ↔ x = loopMark := by
  refine ⟨fun h => (kink_mark x).resolve_left h, fun h ⟨i, hi⟩ => ?_⟩
  have := congrArg outerMarkNumber (hi.trans h)
  simp [boundary, outerMarkNumber_eq] at this

/-- The marks outside and on the boundary, matched. -/
def marks : circleMarks.MarkVar ≃. kinkMarks.MarkVar where
  toFun x := some (outerMark (circleMarkNumber x))
  invFun x := (outerMarkNumber x).map circleMark
  inv a b := by
    obtain ⟨i, rfl⟩ := circle_mark a
    rcases kink_mark b with ⟨j, rfl⟩ | rfl
    · simp only [boundary, circleMarkNumber_eq, outerMarkNumber_eq.1, Option.map_some,
        Option.some.injEq]
      constructor
      · intro h
        have := congrArg circleMarkNumber h
        simp only [circleMarkNumber_eq] at this
        rw [this]
      · intro h
        have := congrArg outerMarkNumber h
        simp only [outerMarkNumber_eq.1, Option.some.injEq] at this
        rw [← this]
    · simp only [outerMarkNumber_eq.2, Option.map_none, circleMarkNumber_eq]
      refine ⟨fun h => by simp at h, fun h => ?_⟩
      have := congrArg outerMarkNumber (Option.some.inj h)
      simp [outerMarkNumber_eq] at this

/-- The arc outside, matched. -/
def positions : circleMarks.Position ≃. kinkMarks.Position :=
  PEquiv.single (.inr (.inl (circleArc 0))) (.inr (.inl kinkArc))

/-- The matching of the move that makes the kink. -/
abbrev matching : DiscMatching circle kink :=
  ⟨circleMarks, kinkMarks, positions, marks⟩

/-! ### Coordinates -/

/-- The coordinate ring of the two boundary marks of the circle, the incoming one first. -/
def circleRing : MvPolynomial circleMarks.MarkVar ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.renameEquiv ℚ
    { toFun := fun x => (circleMarkNumber x).rev
      invFun := fun r => circleMark r.rev
      left_inv := fun x => by
        obtain ⟨i, rfl⟩ := circle_mark x
        simp [circleMarkNumber_eq]
      right_inv := fun r => by simp [circleMarkNumber_eq] }

/-- The first mark of the circle is the outgoing one. -/
theorem circleRing_X (r : Fin 2) :
    circleRing (MvPolynomial.X (circleMark r)) = MvPolynomial.X r.rev := by
  simp [circleRing, circleMarkNumber_eq]

variable (n : ℕ)

/-- The isomorphism of rings keeps the polynomial of an arc. -/
theorem circleRing_arcPoly (p q : MvPolynomial circleMarks.MarkVar ℚ) :
    circleRing (arcPoly n p q) = arcPoly n (circleRing p) (circleRing q) := by
  simp [arcPoly]

/-- A choice on the circle: in the arc outside, then in the arc inside. -/
def circleIndex (e x : Fin 2) : circleMarks.Index n
  | .inl c => c.elim0
  | .inr (.inl a) => if (a : ℕ) = 0 then e else x
  | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- A choice on the kink: at the crossing, then in the arc outside. -/
def kinkIndex (y : Bool × (Fin 2 ⊕ Fin 2)) (e : Fin 2) : kinkMarks.Index n
  | .inl _ => y
  | .inr (.inl _) => e
  | .inr (.inr q) => q.elim0

/-- The choices on the circle are pairs. -/
def circleIndexEquiv : circleMarks.Index n ≃ Fin 2 × Fin 2 where
  toFun γ := (γ (.inr (.inl (circleArc 0))), γ (.inr (.inl (circleArc 1))))
  invFun p := circleIndex n p.1 p.2
  left_inv γ := funext fun r => by
    obtain ⟨i, rfl⟩ := circle_position r
    fin_cases i <;> rfl
  right_inv p := rfl

/-- The choices on the kink are pairs. -/
def kinkIndexEquiv : kinkMarks.Index n ≃ (Bool × (Fin 2 ⊕ Fin 2)) × Fin 2 where
  toFun γ := (γ (.inl crossing), γ (.inr (.inl kinkArc)))
  invFun p := kinkIndex n p.1 p.2
  left_inv γ := funext fun r => by
    rcases kink_position r with rfl | rfl <;> rfl
  right_inv p := rfl

/-- The coordinates of a chain of the circle with `e` in the arc outside, over the ring of the
boundary. -/
def circleCoord (e : Fin 2) : circleMarks.Chain n →ₗ[ℚ] Fin 2 → MvPolynomial (Fin 2) ℚ where
  toFun v x := circleRing (v (circleIndex n e x))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp

/-- The coordinates of a chain of the kink with the resolution `b` at the crossing and `e` in the
arc outside. -/
def kinkCoord (b : Bool) (e : Fin 2) :
    kinkMarks.Chain n →ₗ[ℚ] Fin 2 ⊕ Fin 2 → MvPolynomial kinkMarks.MarkVar ℚ where
  toFun v y := v (kinkIndex n (b, y) e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A coordinate is the coefficient of a choice. -/
theorem circleCoord_apply (e x : Fin 2) (v : circleMarks.Chain n) :
    circleCoord n e v x = circleRing (v (circleIndex n e x)) :=
  rfl

/-- A coordinate is the coefficient of a choice. -/
theorem kinkCoord_apply (b : Bool) (e : Fin 2) (y : Fin 2 ⊕ Fin 2) (v : kinkMarks.Chain n) :
    kinkCoord n b e v y = v (kinkIndex n (b, y) e) :=
  rfl

/-- The chain of the circle with given coordinates. -/
def ofCircleCoord : (Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ) →ₗ[ℚ] circleMarks.Chain n where
  toFun z := Finsupp.onFinset
    (Finset.univ.map (circleIndexEquiv n).symm.toEmbedding)
    (fun γ => circleRing.symm (z (circleIndexEquiv n γ).1 (circleIndexEquiv n γ).2))
    fun γ _ => Finset.mem_map.2 ⟨circleIndexEquiv n γ, Finset.mem_univ _, by simp⟩
  map_add' z w := Finsupp.ext fun γ => by simp
  map_smul' c z := Finsupp.ext fun γ => by simp

/-- The chain of the kink with given coordinates. -/
def ofKinkCoord : (Bool → Fin 2 → Fin 2 ⊕ Fin 2 → MvPolynomial kinkMarks.MarkVar ℚ) →ₗ[ℚ]
    kinkMarks.Chain n where
  toFun z := Finsupp.onFinset
    (Finset.univ.map (kinkIndexEquiv n).symm.toEmbedding)
    (fun γ => z (kinkIndexEquiv n γ).1.1 (kinkIndexEquiv n γ).2 (kinkIndexEquiv n γ).1.2)
    fun γ _ => Finset.mem_map.2 ⟨kinkIndexEquiv n γ, Finset.mem_univ _, by simp⟩
  map_add' z w := Finsupp.ext fun γ => by simp
  map_smul' c z := Finsupp.ext fun γ => by simp

/-- The chain with given coordinates has these. -/
@[simp]
theorem circleCoord_ofCircleCoord (z : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ) (e : Fin 2) :
    circleCoord n e (ofCircleCoord n z) = z e :=
  funext fun _ => circleRing.apply_symm_apply _

/-- The chain with given coordinates has these. -/
@[simp]
theorem kinkCoord_ofKinkCoord
    (z : Bool → Fin 2 → Fin 2 ⊕ Fin 2 → MvPolynomial kinkMarks.MarkVar ℚ) (b : Bool) (e : Fin 2) :
    kinkCoord n b e (ofKinkCoord n z) = z b e :=
  rfl

/-- A chain of the circle is told by its coordinates. -/
theorem circle_ext {v w : circleMarks.Chain n}
    (h : ∀ e, circleCoord n e v = circleCoord n e w) : v = w := Finsupp.ext fun γ => by
  have := circleRing.injective (congrFun (h (circleIndexEquiv n γ).1) (circleIndexEquiv n γ).2)
  rwa [show circleIndex n (circleIndexEquiv n γ).1 (circleIndexEquiv n γ).2 = γ from
    (circleIndexEquiv n).symm_apply_apply γ] at this

/-- A chain of the kink is told by its coordinates. -/
theorem kink_ext {v w : kinkMarks.Chain n}
    (h : ∀ b e, kinkCoord n b e v = kinkCoord n b e w) : v = w := Finsupp.ext fun γ => by
  have := congrFun (h (kinkIndexEquiv n γ).1.1 (kinkIndexEquiv n γ).2) (kinkIndexEquiv n γ).1.2
  rwa [show (v : kinkMarks.Chain n) γ = kinkCoord n _ _ v _ from
    congrArg v ((kinkIndexEquiv n).symm_apply_apply γ).symm,
    show (w : kinkMarks.Chain n) γ = kinkCoord n _ _ w _ from
    congrArg w ((kinkIndexEquiv n).symm_apply_apply γ).symm]

/-! ### Differentials -/

/-- The division with remainder by the difference of the loop mark and the incoming mark. -/
abbrev loop : Curl.LoopData (MvPolynomial kinkMarks.MarkVar ℚ) (MvPolynomial (Fin 2) ℚ) :=
  Curl.loopData n boundary_injective notMem_range_boundary (MvPolynomial.X 0)

/-- The matrix of the arc outside over the ring of the boundary. -/
def outerEntry : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
  !![0, MvPolynomial.X 0 - MvPolynomial.X 1;
    arcPoly n (MvPolynomial.X 0) (MvPolynomial.X 1), 0]

/-- The differential of the arc inside, over the ring of the boundary. -/
def innerDifferential (z : Fin 2 → MvPolynomial (Fin 2) ℚ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  -(loop n).dArc z

open Classical in
/-- The coefficient of a choice in the image of a chain under a map that changes one choice at a
time, by matrices of the factors and signs that a change in that factor keeps. -/
theorem changeOne_apply {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (T : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n)
    (A : ∀ r : m.Position, FactorGen n (m.kind r) → FactorGen n (m.kind r) →
      MvPolynomial m.MarkVar ℚ)
    (σ : m.Position → m.Index n → ℤ) (hσ : ∀ r γ h, σ r (Function.update γ r h) = σ r γ)
    (hT : ∀ γ, T (Finsupp.single γ 1) = ∑ r, σ r γ • ∑ h ∈ LinkMarking.genFinset n (m.kind r),
      Finsupp.single (Function.update γ r h) (A r h (γ r)))
    (v : m.Chain n) (γ : m.Index n) :
    T v γ = ∑ r, σ r γ • ∑ h ∈ LinkMarking.genFinset n (m.kind r),
      A r (γ r) h * v (Function.update γ r h) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finsupp.add_apply, hv, hw, mul_add, Finset.sum_add_distrib, smul_add]
  | single δ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hT, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, mul_smul_comm, Finset.mul_sum]
    by_cases hag : ∀ r', r' ≠ r → γ r' = δ r'
    · have h₁ : δ = Function.update γ r (δ r) :=
        (Function.update_eq_iff.2 ⟨rfl, hag⟩).symm
      have h₂ : γ = Function.update δ r (γ r) :=
        (Function.update_eq_iff.2 ⟨rfl, fun r' hr => (hag r' hr).symm⟩).symm
      rw [Finset.sum_eq_single (γ r), Finset.sum_eq_single (δ r), ← h₂, ← h₁]
      · rw [Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, mul_comm p]
        congr 1
        rw [h₁, hσ]
      · intro h _ hh
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, mul_zero]
        intro e
        exact hh (by rw [← congrFun e r, Function.update_self])
      · exact fun h => absurd (LinkMarking.mem_genFinset n _) h
      · intro h _ hh
        rw [Finsupp.single_eq_of_ne, mul_zero]
        intro e
        exact hh (by rw [congrFun e r, Function.update_self])
      · exact fun h => absurd (LinkMarking.mem_genFinset n _) h
    · obtain ⟨r', hr', hne⟩ : ∃ r', r' ≠ r ∧ γ r' ≠ δ r' := by push Not at hag; exact hag
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero, smul_zero]
      · intro h _
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, mul_zero]
        intro e
        exact hne (by rw [← congrFun e r', Function.update_of_ne hr'])
      · intro h _
        rw [Finsupp.single_eq_of_ne, mul_zero]
        intro e
        exact hne (by rw [congrFun e r', Function.update_of_ne hr'])

/-- The factors of the circle before a given one. -/
theorem before_circle {M : Type*} [AddCommMonoid M] (F : circleMarks.Position → M) :
    (∑ s, if circleMarks.positionEquiv s < circleMarks.positionEquiv (.inr (.inl (circleArc 0)))
        then F s else 0) = 0 ∧
      (∑ s, if circleMarks.positionEquiv s < circleMarks.positionEquiv (.inr (.inl (circleArc 1)))
        then F s else 0) = F (.inr (.inl (circleArc 0))) := by
  have h : ∀ i j : Fin 2, circleMarks.positionEquiv (.inr (.inl (circleArc i))) <
      circleMarks.positionEquiv (.inr (.inl (circleArc j))) ↔ i < j := by decide +kernel
  rw [sum_circle, sum_circle]
  simp [h]

/-- The factors of the kink before a given one. -/
theorem before_kink {M : Type*} [AddCommMonoid M] (F : kinkMarks.Position → M) :
    (∑ s, if kinkMarks.positionEquiv s < kinkMarks.positionEquiv (.inl crossing)
        then F s else 0) = 0 ∧
      (∑ s, if kinkMarks.positionEquiv s < kinkMarks.positionEquiv (.inr (.inl kinkArc))
        then F s else 0) = F (.inl crossing) := by
  have h₁ : ¬ kinkMarks.positionEquiv (.inr (.inl kinkArc)) <
      kinkMarks.positionEquiv (.inl crossing) := by decide +kernel
  have h₂ : kinkMarks.positionEquiv (.inl crossing) <
      kinkMarks.positionEquiv (.inr (.inl kinkArc)) := by decide +kernel
  rw [sum_kink, sum_kink]
  simp only [lt_irrefl, h₁, h₂, if_true, if_false, add_zero, and_self]

/-- Changing a factor of the circle changes that part of a choice. -/
theorem update_circleIndex (e x h : Fin 2) :
    Function.update (circleIndex n e x) (.inr (.inl (circleArc 0))) h = circleIndex n h x ∧
      Function.update (circleIndex n e x) (.inr (.inl (circleArc 1))) h = circleIndex n e h := by
  constructor <;> funext r <;> obtain ⟨i, rfl⟩ := circle_position r <;> fin_cases i <;> rfl

/-- Changing a factor of the kink changes that part of a choice. -/
theorem update_kinkIndex (y z : Bool × (Fin 2 ⊕ Fin 2)) (e h : Fin 2) :
    Function.update (kinkIndex n y e) (.inl crossing) z = kinkIndex n z e ∧
      Function.update (kinkIndex n y e) (.inr (.inl kinkArc)) h = kinkIndex n y h := by
  constructor <;> funext r <;> rcases kink_position r with rfl | rfl <;> rfl

/-- The differential of the factorizations of the circle in coordinates. -/
theorem circleCoord_factorDifferential (v : circleMarks.Chain n) (e : Fin 2) :
    circleCoord n e (circleMarks.factorDifferential n v) =
      (∑ h, outerEntry n e h • circleCoord n h v) +
        MatrixFactorization.paritySign ((e : ℕ) : ZMod 2) • innerDifferential n (circleCoord n e v) := by
  funext x
  have := changeOne_apply n circleMarks (circleMarks.factorDifferential n)
    (circleMarks.dEntry n) _ ?_ (circleMarks.factorDifferential_single n) v (circleIndex n e x)
  · rw [circleCoord_apply]
    rw [this, sum_circle]
    simp only [(before_circle _).1, (before_circle _).2, LinkMarking.genFinset,
      (update_circleIndex n _ _ _).1, (update_circleIndex n _ _ _).2, LinkMarking.dEntry,
      linkArcs_get.1, linkArcs_get.2.1]
    change circleRing (MatrixFactorization.paritySign 0 •
      (∑ h : Fin 2, !![0, MvPolynomial.X (circleMark 1) - MvPolynomial.X (circleMark 0);
        arcPoly n (MvPolynomial.X (circleMark 1)) (MvPolynomial.X (circleMark 0)), 0] e h *
          v (circleIndex n h x)) +
      MatrixFactorization.paritySign ((e : ℕ) : ZMod 2) •
      (∑ h : Fin 2, !![0, MvPolynomial.X (circleMark 0) - MvPolynomial.X (circleMark 1);
        arcPoly n (MvPolynomial.X (circleMark 0)) (MvPolynomial.X (circleMark 1)), 0] x h *
          v (circleIndex n e h))) = _
    fin_cases e <;> fin_cases x <;>
      simp [circleCoord_apply, outerEntry, innerDifferential, Curl.LoopData.dArc, Curl.loopData,
        circleRing_arcPoly, circleRing_X, MatrixFactorization.paritySign, Fin.sum_univ_two]
  · intro r γ h
    refine congrArg MatrixFactorization.paritySign (Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hs
    · rw [Function.update_of_ne fun e => (e ▸ hs).false]
    · rfl

/-- The differential of the factorizations of the kink in coordinates. -/
theorem kinkCoord_factorDifferential (v : kinkMarks.Chain n) (b : Bool) (e : Fin 2) :
    kinkCoord n b e (kinkMarks.factorDifferential n v) = fun y =>
      (bif b then (loop n).dOne (kinkCoord n b e v) y else (loop n).dZero (kinkCoord n b e v) y) +
        MatrixFactorization.paritySign (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) y) •
          ∑ h, (loop n).incl (outerEntry n e h) * kinkCoord n b h v y := by
  funext y
  have := changeOne_apply n kinkMarks (kinkMarks.factorDifferential n)
    (kinkMarks.dEntry n) _ ?_ (kinkMarks.factorDifferential_single n) v (kinkIndex n (b, y) e)
  · rw [kinkCoord_apply]
    rw [this, sum_kink]
    simp only [(before_kink _).1, (before_kink _).2, LinkMarking.genFinset,
      LinkMarking.dEntry, linkArcs_get.2.2]
    change MatrixFactorization.paritySign 0 •
      (∑ h : Bool × (Fin 2 ⊕ Fin 2),
        (if b = h.1 then resolutionBlocks n h.1 loopMark (boundary 1) (boundary 0) loopMark y h.2
          else 0) * v (Function.update (kinkIndex n (b, y) e) (.inl crossing) h)) +
      MatrixFactorization.paritySign (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) y) •
      (∑ h : Fin 2, !![0, MvPolynomial.X (boundary 0) - MvPolynomial.X (boundary 1);
        arcPoly n (MvPolynomial.X (boundary 0)) (MvPolynomial.X (boundary 1)), 0] e h *
          v (Function.update (kinkIndex n (b, y) e) (.inr (.inl kinkArc)) h)) = _
    have u : ∀ (z : Bool × (Fin 2 ⊕ Fin 2)) (h : Fin 2),
        Function.update (kinkIndex n (b, y) e) (.inl crossing) z = kinkIndex n z e ∧
          Function.update (kinkIndex n (b, y) e) (.inr (.inl kinkArc)) h = kinkIndex n (b, y) h :=
      fun z h => update_kinkIndex n _ z e h
    simp only [fun z => (u z 0).1, fun h => (u (b, y) h).2]
    rw [show MatrixFactorization.paritySign 0 = 1 from rfl, one_smul, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hinc : ∀ h, (loop n).incl (outerEntry n e h) =
        !![0, MvPolynomial.X (boundary 0) - MvPolynomial.X (boundary 1);
          arcPoly n (MvPolynomial.X (boundary 0)) (MvPolynomial.X (boundary 1)),
          (0 : MvPolynomial kinkMarks.MarkVar ℚ)] e h := fun h => by
      fin_cases e <;> fin_cases h <;> simp [outerEntry, Curl.loopData, map_arcPoly]
    simp only [hinc]
    cases b <;> rcases y with y | y <;> fin_cases y <;>
      simp [kinkCoord_apply, resolutionBlocks, resolutionZeroMatrices, resolutionOneMatrices,
        Curl.LoopData.dZero, Curl.LoopData.dOne, Curl.vec, Curl.loopData, map_arcPoly,
        Fintype.sum_sum_type] <;> first | ring1 | (ring_nf; simp)
  · intro r γ h
    refine congrArg MatrixFactorization.paritySign (Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hs
    · rw [Function.update_of_ne fun e => (e ▸ hs).false]
    · rfl

end KhovanovRozansky.KinkMove
