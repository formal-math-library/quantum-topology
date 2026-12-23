/-
The cube of one quantum degree in the point model, and families of it cut out by small circles.
-/
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Canon.Lemmas.Khovanov.Odd.CubeComplex
import Canon.Lemmas.Khovanov.Odd.PointModel
import Mathlib.Tactic.Linarith

/-!
# Cancellations at small circles in the odd cube

For a cube of circles with a system of edge signs that makes every face anticommute, the pieces
of one quantum degree form a cube of submodules (`KhovanovOdd.circleCube`).  At a state with a
chosen point the *small part* is the kernel of the contraction with the indicator of the circle
of that point: the chains in which this circle is labelled by the unit.  A family is given by a
level at every state: nothing (`0`), the small part (`1`) or everything (`2`).

An edge that merges the small circle maps the small part bijectively onto the target, and an edge
that splits it off maps the source bijectively onto the target modulo the small part.  So a change
of levels that follows these two patterns along one crossing is relatively acyclic
(`KhovanovOdd.relAcyclic_levelPart`): this is the cancellation step of all three Reidemeister
moves.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB Function
open CliffordAlgebra (contractLeft)

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- A contraction lowers the exterior degree by one and kills degree zero. -/
theorem contractLeft_mem_exteriorPower_sub_one (φ : Module.Dual R (X → R)) {d : ℕ}
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ ⋀[R]^d (X → R)) :
    contractLeft φ ω ∈ ⋀[R]^(d - 1) (X → R) ∧ (d = 0 → contractLeft φ ω = 0) := by
  cases d with
  | zero =>
    rw [exteriorPower, pow_zero, Submodule.mem_one] at hω
    obtain ⟨r, rfl⟩ := hω
    rw [CliffordAlgebra.contractLeft_algebraMap]
    exact ⟨zero_mem _, fun _ => rfl⟩
  | succ d =>
    exact ⟨ExteriorAlgebra.contractLeft_mem_exteriorPower φ hω,
      fun h => absurd h (Nat.succ_ne_zero d)⟩

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

variable (R) in
/-- The small part at a point `w`: the elements killed by the contraction with the indicator of
the circle of `w`. -/
def smallPart (f : X → A) (w : X) : Submodule R (ExteriorAlgebra R (X → R)) :=
  LinearMap.ker (contractLeft (Q := (0 : QuadraticForm R (X → R))) (circleIndicator R f (f w)))

/-- Membership in the small part. -/
theorem mem_smallPart {f : X → A} {w : X} {ω : ExteriorAlgebra R (X → R)} :
    ω ∈ smallPart R f w ↔ contractLeft (circleIndicator R f (f w)) ω = 0 :=
  Iff.rfl

/-- The indicator of a circle depends only on which points lie on it. -/
theorem circleIndicator_congr {f : X → A} {g : X → B} {a : A} {b : B}
    (h : ∀ x, f x = a ↔ g x = b) : circleIndicator R f a = circleIndicator R g b := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
  simp [circleIndicator, Pi.single_apply, eq_comm (a := a), eq_comm (a := b), h x]

/-- Multiplication by the difference of two points off the small circle keeps the small part. -/
theorem ι_mul_mem_smallPart {f : X → A} {w p q : X} (hp : f p ≠ f w) (hq : f q ≠ f w)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ smallPart R f w) :
    ι R (pointDiff R p q) * ω ∈ smallPart R f w := by
  rw [mem_smallPart] at hω ⊢
  rw [contractLeft_ι_mul', hω, mul_zero, sub_zero, circleIndicator_pointDiff, if_neg hp,
    if_neg hq, sub_zero, zero_smul]

section Pairing

variable [Fintype A] [Fintype B] {fine : X → A} {coarse : X → B} {p q w : X}

/-- The difference of the marked points, signed so that the indicator of the circle of `w` takes
the value `1` on it. -/
theorem exists_unit_indicator (h : CubeCommutes.Refines fine coarse p q)
    (hw : fine w = fine p ∨ fine w = fine q) :
    ∃ p' q', CubeCommutes.Refines fine coarse p' q' ∧ fine w = fine p' ∧
      (∀ ω : ExteriorAlgebra R (X → R),
        ι R (pointDiff R p q) * ω = ι R (pointDiff R p' q') * ω ∨
          ι R (pointDiff R p q) * ω = -(ι R (pointDiff R p' q') * ω)) := by
  rcases hw with hw | hw
  · exact ⟨p, q, h, hw, fun ω => Or.inl rfl⟩
  · refine ⟨q, p, ⟨h.1.symm, h.2.1.symm, fun u v => (h.2.2 u v).trans ?_⟩, hw, fun ω => Or.inr ?_⟩
    · tauto
    · rw [← neg_pointDiff R q p, map_neg, neg_mul]

variable {n j : ℤ} (hcard : Fintype.card A = Fintype.card B + 1)

include hcard

/-- **A merge of the small circle is bijective on the small part.** -/
theorem smallPart_merge (h : CubeCommutes.Refines fine coarse p q)
    (hw : fine w = fine p ∨ fine w = fine q) :
    (∀ y ∈ pointPiece R coarse (n + 1) j,
      ∃ x ∈ pointPiece R fine n j ⊓ smallPart R fine w, ι R (pointDiff R p q) * x = y) ∧
    ∀ x ∈ pointPiece R fine n j ⊓ smallPart R fine w,
      ι R (pointDiff R p q) * x = 0 → x = 0 := by
  obtain ⟨p', q', h', hwp, hz⟩ := exists_unit_indicator (R := R) h hw
  have h1 : circleIndicator R fine (fine w) (pointDiff R p' q') = 1 := by
    rw [hwp]
    exact Refines.circleIndicator_apply h'
  constructor
  · intro y hy
    by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card B + (n + 1) = j
    · obtain ⟨d, hd⟩ := hd
      rw [pointPiece_eq _ hd, Submodule.mem_inf] at hy
      obtain ⟨hy1, hy2⟩ := hy
      have hy0 := ((Refines.mem_pointSpace_coarse h').1 hy1).2
      have hyz := mul_contractLeft_of_mul_eq_zero h1 hy0
      cases d with
      | zero =>
        refine ⟨0, zero_mem _, ?_⟩
        rw [← hyz, (contractLeft_mem_exteriorPower_sub_one _ hy2).2 rfl, mul_zero, mul_zero]
      | succ e =>
        set u := contractLeft (circleIndicator R fine (fine w)) y with hu
        have humem : u ∈ pointPiece R fine n j ⊓ smallPart R fine w := by
          refine ⟨?_, CliffordAlgebra.contractLeft_contractLeft _ _⟩
          rw [pointPiece_eq _ (d := e) (by push_cast at hd; omega)]
          exact ⟨contractLeft_mem_pointSpace fine _ (Refines.pointSpace_le h' hy1),
            (contractLeft_mem_exteriorPower_sub_one _ hy2).1⟩
        rcases hz u with e' | e'
        · exact ⟨u, humem, e'.trans hyz⟩
        · exact ⟨-u, neg_mem humem, by rw [mul_neg, e', neg_neg, hyz]⟩
    · push Not at hd
      rw [pointPiece_eq_bot _ hd, Submodule.mem_bot] at hy
      exact ⟨0, zero_mem _, by rw [mul_zero, hy]⟩
  · rintro x ⟨-, hx⟩ hzx
    have hzx' : ι R (pointDiff R p' q') * x = 0 := by
      rcases hz x with e | e
      · rw [← e, hzx]
      · rw [← neg_eq_zero, ← e, hzx]
    have := mul_contractLeft_of_mul_eq_zero h1 hzx'
    rw [mem_smallPart.1 hx, mul_zero] at this
    exact this.symm

/-- **A split of the small circle is bijective modulo the small part.** -/
theorem smallPart_split (h : CubeCommutes.Refines fine coarse p q)
    (hw : fine w = fine p ∨ fine w = fine q) :
    (∀ y ∈ pointPiece R fine (n + 1) j,
      ∃ x ∈ pointPiece R coarse n j, y - x ∈ pointPiece R fine (n + 1) j ⊓ smallPart R fine w) ∧
    ∀ x ∈ pointPiece R coarse n j, x ∈ smallPart R fine w → x = 0 := by
  obtain ⟨p', q', h', hwp, -⟩ := exists_unit_indicator (R := R) h hw
  have h1 : circleIndicator R fine (fine w) (pointDiff R p' q') = 1 := by
    rw [hwp]
    exact Refines.circleIndicator_apply h'
  constructor
  · intro y hy
    set u := ι R (pointDiff R p' q') * contractLeft (circleIndicator R fine (fine w)) y with hu
    have hsmall : y - u ∈ smallPart R fine w := by
      rw [mem_smallPart, map_sub, hu, contractLeft_ι_mul', h1, one_smul,
        CliffordAlgebra.contractLeft_contractLeft, mul_zero, sub_zero, sub_self]
    by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + (n + 1) = j
    · obtain ⟨d, hd⟩ := hd
      rw [pointPiece_eq _ hd] at hy ⊢
      have huc : u ∈ pointPiece R coarse n j := by
        rw [pointPiece_eq _ (d := d) (by omega)]
        refine ⟨Refines.ι_mul_mem h' (contractLeft_mem_pointSpace fine _ hy.1), ?_⟩
        cases d with
        | zero =>
          rw [hu, (contractLeft_mem_exteriorPower_sub_one _ hy.2).2 rfl, mul_zero]
          exact zero_mem _
        | succ e =>
          exact ι_mul_mem_exteriorPower _ (contractLeft_mem_exteriorPower_sub_one _ hy.2).1
      refine ⟨u, huc, sub_mem hy ?_, hsmall⟩
      rw [pointPiece_eq _ (d := d) (by omega)] at huc
      exact ⟨Refines.pointSpace_le h' huc.1, huc.2⟩
    · push Not at hd
      rw [pointPiece_eq_bot _ hd, Submodule.mem_bot] at hy
      exact ⟨0, zero_mem _, by rw [hy, sub_zero]; exact zero_mem _⟩
  · intro x hx hxs
    have hx1 : x ∈ pointSpace R coarse := (Submodule.mem_inf.1 hx).1
    have := mul_contractLeft_of_mul_eq_zero h1 ((Refines.mem_pointSpace_coarse h').1 hx1).2
    rw [mem_smallPart.1 hxs, mul_zero] at this
    exact this.symm

end Pairing

section Cube

variable {ι' : Type*} [DecidableEq ι'] [Fintype ι'] {Circ : (ι' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] {circ : ∀ s, X → Circ s} {p q : ι' → X}
  {ε : (ι' → Bool) → ι' → ℤˣ}

variable (R) in
/-- The signs `ε` make every face of the cube of circles anticommute on the point spaces. -/
def IsOddSign (circ : ∀ s, X → Circ s) (p q : ι' → X) (ε : (ι' → Bool) → ι' → ℤˣ) : Prop :=
  ∀ v a b, a ≠ b → v a = false → v b = false → ∀ ω ∈ pointSpace R (circ v),
    ((ε v a * ε (update v a true) b : ℤˣ) : ℤ) •
        pointEdge R circ p q (update v a true) b (pointEdge R circ p q v a ω) +
      ((ε v b * ε (update v b true) a : ℤˣ) : ℤ) •
        pointEdge R circ p q (update v b true) a (pointEdge R circ p q v b ω) = 0

/-- **The cube of one quantum degree**: at a state the piece of the point space of degree `j` at
the height of the state, on an edge the signed edge map. -/
noncomputable def circleCube (hP : IsPointCube circ p q) (hsurj : ∀ s, Surjective (circ s))
    (hε : IsOddSign R circ p q ε) (j : ℤ) :
    ModCube R (ExteriorAlgebra R (X → R)) ι' where
  obj v := pointPiece R (circ v) (ModCube.weight v) j
  edge v c := ((ε v c : ℤˣ) : ℤ) • pointEdge R circ p q v c
  edge_mem v c hc x hx := by
    rw [LinearMap.smul_apply, ModCube.weight_update hc]
    exact zsmul_mem (hP.pointEdge_mem_pointPiece hsurj hc hx) _
  anticomm v a b hab ha hb x hx := by
    have h := hε v a b hab ha hb x (Submodule.mem_inf.1 hx).1
    simpa only [LinearMap.smul_apply, map_zsmul, smul_smul, ← Units.val_mul] using h

variable (R) in
/-- The submodule of a level at a state: zero, the small part at `w`, or the whole piece. -/
def levelPart (circ : ∀ s, X → Circ s) (w : (ι' → Bool) → X) (j : ℤ)
    (L : (ι' → Bool) → Fin 3) (v : ι' → Bool) : Submodule R (ExteriorAlgebra R (X → R)) :=
  if L v = 0 then ⊥
  else if L v = 1 then pointPiece R (circ v) (ModCube.weight v) j ⊓ smallPart R (circ v) (w v)
  else pointPiece R (circ v) (ModCube.weight v) j

/-- A level is contained in the piece of its state. -/
theorem levelPart_le (w : (ι' → Bool) → X) (j : ℤ) (L : (ι' → Bool) → Fin 3) (v : ι' → Bool) :
    levelPart R circ w j L v ≤ pointPiece R (circ v) (ModCube.weight v) j := by
  unfold levelPart
  split_ifs
  · exact bot_le
  · exact inf_le_left
  · exact le_rfl

/-- The edge from a level lands in the level of its target: the target has everything, or both
have the small part of one circle that avoids the crossing. -/
def LevelsClosed (circ : ∀ s, X → Circ s) (p q : ι' → X) (w : (ι' → Bool) → X)
    (L : (ι' → Bool) → Fin 3) : Prop :=
  ∀ v c, v c = false → L v = 0 ∨ L (update v c true) = 2 ∨
    L v = 1 ∧ L (update v c true) = 1 ∧ circ v (p c) ≠ circ v (w v) ∧
      circ v (q c) ≠ circ v (w v) ∧
      ∀ x, circ v x = circ v (w v) ↔
        circ (update v c true) x = circ (update v c true) (w (update v c true))

/-- Closed levels are kept by the edges. -/
theorem LevelsClosed.isStable {w : (ι' → Bool) → X} {L : (ι' → Bool) → Fin 3}
    (h : LevelsClosed circ p q w L) (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε) (j : ℤ) :
    (circleCube hP hsurj hε j).IsStable (levelPart R circ w j L) := by
  intro v c hc x hx
  rcases h v c hc with h0 | h2 | ⟨h1, h1', hp, hq, hW⟩
  · rw [levelPart, if_pos h0, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · rw [levelPart, if_neg (by rw [h2]; decide), if_neg (by rw [h2]; decide)]
    exact (circleCube hP hsurj hε j).edge_mem v c hc x (levelPart_le w j L v hx)
  · rw [levelPart, if_neg (by rw [h1]; decide), if_pos h1, Submodule.mem_inf] at hx
    rw [levelPart, if_neg (by rw [h1']; decide), if_pos h1', Submodule.mem_inf]
    refine ⟨(circleCube hP hsurj hε j).edge_mem v c hc x hx.1, ?_⟩
    have hs : smallPart R (circ (update v c true)) (w (update v c true)) =
        smallPart R (circ v) (w v) := by
      rw [smallPart, smallPart, circleIndicator_congr fun y => (hW y).symm]
    rw [hs]
    show ((ε v c : ℤˣ) : ℤ) • pointEdge R circ p q v c x ∈ smallPart R (circ v) (w v)
    refine zsmul_mem ?_ _
    by_cases he : circ v (p c) = circ v (q c)
    · rw [pointEdge_of_eq he]
      exact hx.2
    · rw [pointEdge_of_ne he]
      exact ι_mul_mem_smallPart hp hq hx.2

/-- Two levels differ along the crossing `c` by one of the two cancelling patterns: the small
circle merged (small part against everything) or split off (everything against everything
modulo the small part). -/
def LevelsPaired (circ : ∀ s, X → Circ s) (p q : ι' → X) (w : (ι' → Bool) → X)
    (L L' : (ι' → Bool) → Fin 3) (c : ι') : Prop :=
  ∀ v, v c = false →
    (L v = L' v ∧ L (update v c true) = L' (update v c true)) ∨
    (L v = 1 ∧ L' v = 0 ∧ L (update v c true) = 2 ∧ L' (update v c true) = 0 ∧
      circ v (p c) ≠ circ v (q c) ∧
      (circ v (w v) = circ v (p c) ∨ circ v (w v) = circ v (q c))) ∨
    (L v = 2 ∧ L' v = 0 ∧ L (update v c true) = 2 ∧ L' (update v c true) = 1 ∧
      circ v (p c) = circ v (q c) ∧
      (circ (update v c true) (w (update v c true)) = circ (update v c true) (p c) ∨
        circ (update v c true) (w (update v c true)) = circ (update v c true) (q c)))

/-- **A cancellation step.**  Closed levels `L`, `L'` that differ by the cancelling patterns along
one crossing give a relatively acyclic pair of families. -/
theorem relAcyclic_levelPart {w : (ι' → Bool) → X} {L L' : (ι' → Bool) → Fin 3}
    (hP : IsPointCube circ p q) (hsurj : ∀ s, Surjective (circ s))
    (hε : IsOddSign R circ p q ε) (j : ℤ) (hL : LevelsClosed circ p q w L)
    (hL' : LevelsClosed circ p q w L') (c : ι') (h : LevelsPaired circ p q w L L' c) :
    (circleCube hP hsurj hε j).RelAcyclic (levelPart R circ w j L) (levelPart R circ w j L') := by
  have hedge : ∀ v x, (circleCube hP hsurj hε j).edge v c x =
      ((ε v c : ℤˣ) : ℤ) • pointEdge R circ p q v c x := fun _ _ => rfl
  have hunit : ∀ (v : ι' → Bool) (x : ExteriorAlgebra R (X → R)),
      ((ε v c : ℤˣ) : ℤ) • ((ε v c : ℤˣ) : ℤ) • x = x := fun v x => by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  refine ModCube.relAcyclic_of_pairing (levelPart_le w j L) (hL.isStable hP hsurj hε j)
    (hL'.isStable hP hsurj hε j) c (fun v hv y hy => ?_) (fun v hv x hx hex => ?_)
  · rcases h v hv with ⟨-, e⟩ | ⟨h1, -, h2, h3, hne, hw⟩ | ⟨h1, -, h2, h3, heq, hw⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, sub_zero]
      unfold levelPart at hy ⊢
      rwa [← e]
    · rw [levelPart, if_neg (by rw [h2]; decide), if_neg (by rw [h2]; decide),
        ModCube.weight_update hv] at hy
      have hR := (hP v c hv).merge hne
      have hcard : Fintype.card (Circ v) = Fintype.card (Circ (update v c true)) + 1 := by
        rcases hP.card_update hsurj hv with ⟨-, e⟩ | ⟨e, -⟩
        · omega
        · exact absurd e hne
      obtain ⟨x, hx, e⟩ := (smallPart_merge hcard hR hw).1 y hy
      refine ⟨((ε v c : ℤˣ) : ℤ) • x, ?_, ?_⟩
      · rw [levelPart, if_neg (by rw [h1]; decide), if_pos h1]
        exact zsmul_mem hx _
      · rw [levelPart, if_pos h3, Submodule.mem_bot, hedge, map_zsmul, hunit,
          pointEdge_of_ne hne, e, sub_self]
    · rw [levelPart, if_neg (by rw [h2]; decide), if_neg (by rw [h2]; decide),
        ModCube.weight_update hv] at hy
      have hR := (hP v c hv).split heq
      have hcard : Fintype.card (Circ (update v c true)) = Fintype.card (Circ v) + 1 := by
        rcases hP.card_update hsurj hv with ⟨e, -⟩ | ⟨-, e⟩
        · exact absurd heq e
        · omega
      obtain ⟨x, hx, e⟩ := (smallPart_split hcard hR hw).1 y hy
      refine ⟨((ε v c : ℤˣ) : ℤ) • x, ?_, ?_⟩
      · rw [levelPart, if_neg (by rw [h1]; decide), if_neg (by rw [h1]; decide)]
        exact zsmul_mem hx _
      · rw [levelPart, if_neg (by rw [h3]; decide), if_pos h3, ModCube.weight_update hv, hedge,
          map_zsmul, hunit, pointEdge_of_eq heq]
        exact e
  · rw [hedge] at hex
    rcases h v hv with ⟨e, -⟩ | ⟨h1, h1', -, h3, hne, hw⟩ | ⟨h1, h1', -, h3, heq, hw⟩
    · unfold levelPart at hx ⊢
      rwa [← e]
    · rw [levelPart, if_neg (by rw [h1]; decide), if_pos h1] at hx
      rw [levelPart, if_pos h3, Submodule.mem_bot] at hex
      have he := congrArg (fun u => ((ε v c : ℤˣ) : ℤ) • u) hex
      simp only [hunit, smul_zero, pointEdge_of_ne hne] at he
      have hcard : Fintype.card (Circ v) = Fintype.card (Circ (update v c true)) + 1 := by
        rcases hP.card_update hsurj hv with ⟨-, e⟩ | ⟨e, -⟩
        · omega
        · exact absurd e hne
      rw [levelPart, if_pos h1', Submodule.mem_bot]
      exact (smallPart_merge hcard ((hP v c hv).merge hne) hw).2 x hx he
    · rw [levelPart, if_neg (by rw [h1]; decide), if_neg (by rw [h1]; decide)] at hx
      rw [levelPart, if_neg (by rw [h3]; decide), if_pos h3, Submodule.mem_inf] at hex
      have he := zsmul_mem hex.2 ((ε v c : ℤˣ) : ℤ)
      rw [hunit, pointEdge_of_eq heq] at he
      have hcard : Fintype.card (Circ (update v c true)) = Fintype.card (Circ v) + 1 := by
        rcases hP.card_update hsurj hv with ⟨e, -⟩ | ⟨-, e⟩
        · exact absurd heq e
        · omega
      rw [levelPart, if_pos h1', Submodule.mem_bot]
      exact (smallPart_split (n := ModCube.weight v) (j := j) hcard ((hP v c hv).split heq) hw).2
        x hx he

end Cube

end KhovanovOdd
