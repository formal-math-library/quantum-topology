import Canon.Lemmas.FurtherProofs.HaydenSundberg.Gluing.FaceTable
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Gluing.Proofs.CellMeasure
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Gluing.Proofs.CriticalAngles
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Gluing.Proofs.SineFraction
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate

/-!
# Hyperbolicity of a table of tetrahedra from approximate angles

A table of tetrahedra comes with whole numbers: dihedral angles with the exact sums, and lengths
of the edges whose products are nearly proportional to the sines of the angles.  The kernel checks
them, and then exact angles and lengths lie nearby: the space of the table is a hyperbolic manifold
of finite volume, with any number of cusps.

Where the sources solve the gluing equations for complex shapes by Newton's method, the angles
here maximise the volume, so no completeness equations are needed.

## Main definitions

* `FurtherProofs.HaydenSundberg.AngleCertificate`: the numbers.
* `FurtherProofs.HaydenSundberg.AngleCertificate.IsValid`: the tests.

## Main results

* `FurtherProofs.HaydenSundberg.AngleCertificate.exists_hasHyperbolicVolume`
-/

noncomputable section

open Finset Canon Canon.GluedTetrahedra TuraevViro SpineCalculus
open VolumeConjecture.Expansion.TableKernel (force force_eq)
open scoped Real

namespace FurtherProofs.HaydenSundberg

/-- The numbers at one tetrahedron. -/
structure AngleData where
  /-- The angle at the edges `01` and `23`. -/
  angle₀ : ℕ
  /-- The angle at the edges `02` and `13`. -/
  angle₁ : ℕ
  /-- The angle at the edges `03` and `12`. -/
  angle₂ : ℕ
  /-- The length at the edge `01`. -/
  length₀₁ : ℕ
  /-- The length at the edge `02`. -/
  length₀₂ : ℕ
  /-- The length at the edge `03`. -/
  length₀₃ : ℕ
  /-- The length at the edge `12`. -/
  length₁₂ : ℕ
  /-- The length at the edge `13`. -/
  length₁₃ : ℕ
  /-- The length at the edge `23`. -/
  length₂₃ : ℕ
  /-- The product of the lengths at two opposite edges with a right angle. -/
  scale : ℕ
  /-- The number of faces to cross on the way to the first tetrahedron. -/
  depth : ℕ
deriving Inhabited

namespace AngleData

/-- The three angles. -/
def angle (X : AngleData) : Fin 3 → ℕ
  | 0 => X.angle₀
  | 1 => X.angle₁
  | 2 => X.angle₂

/-- The angle at the edge of two vertices. -/
def edgeAngle (X : AngleData) : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => X.angle₀
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => X.angle₁
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 => X.angle₂
  | _, _ => 0

/-- The length of the edge of two vertices. -/
def length (X : AngleData) : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 => X.length₀₁
  | 0, 2 | 2, 0 => X.length₀₂
  | 0, 3 | 3, 0 => X.length₀₃
  | 1, 2 | 2, 1 => X.length₁₂
  | 1, 3 | 3, 1 => X.length₁₃
  | 2, 3 | 3, 2 => X.length₂₃
  | _, _ => 0

/-- The product of the lengths at a pair of opposite edges. -/
def product (X : AngleData) : Fin 3 → ℕ
  | 0 => X.length₀₁ * X.length₂₃
  | 1 => X.length₀₂ * X.length₁₃
  | 2 => X.length₀₃ * X.length₁₂

end AngleData

/-- Approximate angles and lengths for a table of tetrahedra. -/
structure AngleCertificate where
  /-- The numbers at the tetrahedra. -/
  cells : List AngleData
  /-- The angle `π`. -/
  halfTurn : ℕ
  /-- Half of a lower bound for the angles. -/
  radius : ℕ
  /-- The inverse of the relative error of the products of lengths. -/
  precision : ℕ

namespace AngleCertificate

variable (C : AngleCertificate) (T : Table)

/-- The numbers at a tetrahedron. -/
def cell (i : ℕ) : AngleData := C.cells.getD i default

/-- A map of four vertices has an odd number of inversions. -/
def isOdd (f : Fin 4 → Fin 4) : Bool :=
  (decide (f 1 < f 0)).xor ((decide (f 2 < f 0)).xor ((decide (f 3 < f 0)).xor
    ((decide (f 2 < f 1)).xor ((decide (f 3 < f 1)).xor (decide (f 3 < f 2))))))

/-- The test of a table: faces are glued in pairs by odd maps, and all vertices are ideal. -/
def faceTest : Bool :=
  decide (0 < T.length ∧ ∀ (i : Fin T.length) (a : Fin 4), target T i a < T.length ∧
    target T (target T i a) (across T i a a) = i ∧
    (∀ b, across T (target T i a) (across T i a a) (across T i a b) = b) ∧
    ¬(target T i a = i ∧ across T i a a = a) ∧ isOdd (across T i a) = true ∧
    isIdeal T i a = true)

/-- The test that every tetrahedron is joined to the first. -/
def depthTest : Bool :=
  decide (∀ i : Fin T.length, (i : ℕ) = 0 ∨
    ∃ a, (C.cell (target T i a)).depth < (C.cell i).depth)

/-- The test that glued edges have equal lengths, none of them zero. -/
def lengthTest : Bool :=
  decide (∀ (i : Fin T.length) (b b' : Fin 4), b ≠ b' → 0 < (C.cell i).length b b' ∧
    ∀ a, a ≠ b → a ≠ b' →
      (C.cell (target T i a)).length (across T i a b) (across T i a b') = (C.cell i).length b b')

/-- The test of the angles of the tetrahedra and of the precision. -/
def angleTest : Bool :=
  decide (0 < C.radius ∧ 2 ≤ C.precision ∧
    4 * T.length * C.halfTurn ^ 2 ≤ C.precision * C.radius ^ 2 ∧
    ∀ i : Fin T.length, ∑ j, (C.cell i).angle j = C.halfTurn ∧ 0 < (C.cell i).scale ∧
      ∀ j, 2 * C.radius ≤ (C.cell i).angle j ∧
        2 * C.precision * (C.cell i).scale ≤ 10 ^ 15 * (C.cell i).product j)

/-- The test that the products of lengths are nearly proportional to the sines. -/
def sineTest : Bool :=
  (List.range T.length).all fun i => [(0 : Fin 3), 1, 2].all fun j =>
    force (C.cell i).scale fun D => force ((C.cell i).product j) fun L =>
      sineFraction ((C.cell i).angle j) C.halfTurn fun u v =>
        Nat.ble (2 * C.precision * (u * D)) ((2 * C.precision + 1) * (L * v)) &&
          Nat.ble ((2 * C.precision - 1) * (L * v)) (2 * C.precision * (u * D))

/-- The code of the next tetrahedron round an edge, with its vertices in order. -/
def nextCode (s : ℕ) : ℕ :=
  entry (target T (s / 256) (permOf s 2))
    fun k => across T (s / 256) (permOf s 2) (permOf s (Equiv.swap 2 3 k))

/-- The walk round an edge from `s₀` comes back with angles of one full turn. -/
def turns (s₀ : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, s, a =>
    force (a + (C.cell (s / 256)).edgeAngle (permOf s 0) (permOf s 1)) fun a' =>
      force (nextCode T s) fun s' =>
        bif Nat.beq s' s₀ then Nat.beq a' (2 * C.halfTurn) else turns s₀ k s' a'

/-- The codes of even orders of the vertices that begin with the six edges. -/
def edgeCodes : List ℕ :=
  [encode ![0, 1, 2, 3], encode ![0, 2, 3, 1], encode ![0, 3, 1, 2], encode ![1, 2, 0, 3],
    encode ![1, 3, 2, 0], encode ![2, 3, 0, 1]]

/-- The test that the angles make one full turn at every edge. -/
def turnTest : Bool :=
  (List.range T.length).all fun i => edgeCodes.all fun c =>
    force (i * 256 + c) fun s => C.turns T s (12 * T.length) s 0

/-- The numbers pass all tests. -/
structure IsValid : Prop where
  /-- The table. -/
  face : faceTest T = true
  /-- The tetrahedra are joined. -/
  depth : C.depthTest T = true
  /-- The lengths. -/
  length : C.lengthTest T = true
  /-- The angles. -/
  angle : C.angleTest T = true
  /-- The sines. -/
  sine : C.sineTest T = true
  /-- The full turns. -/
  turn : C.turnTest T = true

/-- A permutation with an odd number of inversions is odd. -/
theorem sign_eq_of_isOdd : ∀ p : Equiv.Perm (Fin 4), isOdd p = true → Equiv.Perm.sign p = -1 := by
  decide +kernel

/-! ### The triangulation of a table -/

variable {C T}

/-- The table of faces of a tested table. -/
def facesOf (h : faceTest T = true) : FaceTable T.length :=
  have h := (of_decide_eq_true h).2
  { neighbour := fun i a => ⟨target T i a, (h i a).1⟩
    perm := fun i a =>
      { toFun := across T i a
        invFun := across T (target T i a) (across T i a a)
        left_inv := (h i a).2.2.1
        right_inv := fun c => by
          have h' := (h ⟨_, (h i a).1⟩ (across T i a a)).2.2.1 c
          simp only at h'
          rwa [(h i a).2.1, (h i a).2.2.1] at h' }
    neighbour_neighbour := fun i a => Fin.ext (h i a).2.1
    perm_neighbour := fun _ _ => Equiv.ext fun _ => rfl
    ne_self := fun i a e => (h i a).2.2.2.1 ⟨congrArg Fin.val e.1, e.2⟩ }

/-- The triangulation of a tested table is oriented. -/
theorem isOrientedIdeal (h : faceTest T = true) : (facesOf h).triangulation.IsOrientedIdeal :=
  (facesOf h).isOrientedIdeal_triangulation fun i a =>
    sign_eq_of_isOdd _ ((of_decide_eq_true h).2 i a).2.2.2.2.1

/-- The tetrahedra of a tested table are connected. -/
theorem eqvGen_neighbourSide (h : faceTest T = true) (hd : C.depthTest T = true)
    (t t' : Fin T.length) : Relation.EqvGen
      (fun t t' => ∃ a, ((facesOf h).triangulation.neighbourSide t a).1 = t') t t' := by
  have h0 : 0 < T.length := (of_decide_eq_true h).1
  have hd := of_decide_eq_true hd
  have key : ∀ (k : ℕ) (t : Fin T.length), (C.cell t).depth ≤ k → Relation.EqvGen
      (fun t t' => ∃ a, ((facesOf h).triangulation.neighbourSide t a).1 = t') t ⟨0, h0⟩ := by
    intro k
    induction k with
    | zero =>
      intro t ht
      rcases hd t with e | ⟨a, ha⟩
      · exact Fin.ext (a := t) (b := ⟨0, h0⟩) e ▸ .refl _
      · omega
    | succ k ih =>
      intro t ht
      rcases hd t with e | ⟨a, ha⟩
      · exact Fin.ext (a := t) (b := ⟨0, h0⟩) e ▸ .refl _
      · refine .trans _ _ _ (.rel _ _ ⟨a, rfl⟩) (ih _ ?_)
        rw [(facesOf h).neighbourSide_triangulation]
        exact Nat.le_of_lt_succ (ha.trans_le ht)
  exact (key _ t le_rfl).trans _ _ _ ((key _ t' le_rfl).symm _ _)

/-! ### Full turns -/

/-- The map of corners of an entry. -/
theorem permOf_entry (u : ℕ) (f : Fin 4 → Fin 4) : permOf (entry u f) = f := by
  funext k
  ext
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  fin_cases k <;> simp [permOf, entry, encode] <;> omega

/-- The tetrahedron of an entry. -/
theorem entry_div (u : ℕ) (f : Fin 4 → Fin 4) : entry u f / 256 = u := by
  have := encode_lt f
  rw [entry]
  omega

/-- The angle at the first edge of an order of the vertices. -/
theorem edgeAngle_eq (X : AngleData) (τ : Equiv.Perm (Fin 4)) :
    X.edgeAngle (τ 0) (τ 1) = X.angle (leadingEdge τ).parameterIndex := by
  have key : ∀ τ : Equiv.Perm (Fin 4), (τ 0, τ 1, (leadingEdge τ).parameterIndex) ∈
      [((0 : Fin 4), (1 : Fin 4), (0 : Fin 3)), (1, 0, 0), (2, 3, 0), (3, 2, 0), (0, 2, 1),
        (2, 0, 1), (1, 3, 1), (3, 1, 1), (0, 3, 2), (3, 0, 2), (1, 2, 2), (2, 1, 2)] := by
    decide +kernel
  have h := key τ
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2.1, h.2.2] <;> rfl

variable (h : faceTest T = true)

/-- The code of a wedge. -/
def wedgeCode (w : (facesOf h).triangulation.Wedge) : ℕ :=
  entry (Fin.val (n := T.length) w.1) w.2.1

/-- Wedges are found from their codes. -/
theorem wedgeCode_injective : Function.Injective (wedgeCode h) := fun w w' e => by
  refine Prod.ext (Fin.ext (a := (w.1 : Fin T.length)) (b := w'.1) ?_)
    (Subtype.ext (Equiv.ext (congrFun ?_)))
  · have := congrArg (· / 256) e
    simpa only [wedgeCode, entry_div] using this
  · have := congrArg permOf e
    simpa only [wedgeCode, permOf_entry] using this

/-- The code of the next wedge. -/
theorem nextCode_wedgeCode (w : (facesOf h).triangulation.Wedge) :
    nextCode T (wedgeCode h w) =
      wedgeCode h (GluedTetrahedra.nextWedge (isOrientedIdeal h) w) := by
  rw [nextCode, wedgeCode, entry_div, permOf_entry]
  exact congrArg₂ entry
    (congrArg (fun x : Fin T.length × Fin 4 => x.1.val)
      ((facesOf h).neighbourSide_triangulation w.1 (w.2.1 2))).symm
    (funext fun k => (congrArg (fun σ : Equiv.Perm (Fin 4) => σ (w.2.1 (Equiv.swap 2 3 k)))
      ((facesOf h).gluingPerm_triangulation w.1 (w.2.1 2))).symm)

/-- The angle at the edge of a wedge. -/
def wedgeAngle (C : AngleCertificate) (w : (facesOf h).triangulation.Wedge) : ℕ :=
  (C.cell (Fin.val (n := T.length) w.1)).angle (wedgeType w)

/-- A walk that comes back with angles of one full turn goes once round the cycle of a wedge. -/
theorem sum_of_turns (w : (facesOf h).triangulation.Wedge) (k : ℕ) : ∀ m,
    (∀ i, 0 < i → i ≤ m → (GluedTetrahedra.nextWedgePerm (isOrientedIdeal h))^[i] w ≠ w) →
    C.turns T (wedgeCode h w) k
      (wedgeCode h ((GluedTetrahedra.nextWedgePerm (isOrientedIdeal h))^[m] w))
      (∑ i ∈ range m,
        wedgeAngle h C ((GluedTetrahedra.nextWedgePerm (isOrientedIdeal h))^[i] w)) = true →
    ∑ i ∈ range (wedgePeriod (isOrientedIdeal h) w),
      wedgeAngle h C ((GluedTetrahedra.nextWedgePerm (isOrientedIdeal h) ^ i) w) =
        2 * C.halfTurn := by
  set f := GluedTetrahedra.nextWedgePerm (isOrientedIdeal h) with hf
  induction k with
  | zero => exact fun m _ ht => absurd ht Bool.false_ne_true
  | succ k ih =>
    intro m hm ht
    rw [turns, force_eq, force_eq, nextCode_wedgeCode, ← show f (f^[m] w) =
      GluedTetrahedra.nextWedge (isOrientedIdeal h) (f^[m] w) from rfl,
      ← Function.iterate_succ_apply' f m w] at ht
    have hang : (C.cell (wedgeCode h (f^[m] w) / 256)).edgeAngle
        (permOf (wedgeCode h (f^[m] w)) 0) (permOf (wedgeCode h (f^[m] w)) 1) =
        wedgeAngle h C (f^[m] w) := by
      rw [wedgeCode, entry_div, permOf_entry, edgeAngle_eq]
      rfl
    rw [hang, ← sum_range_succ] at ht
    by_cases hb : f^[m + 1] w = w
    · rw [hb, Nat.beq_refl, cond_true] at ht
      have hp : wedgePeriod (isOrientedIdeal h) w = m + 1 := by
        refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos m) hb) ?_
        by_contra hlt
        refine hm _ (wedgePeriod_pos (isOrientedIdeal h) w) (by omega) ?_
        exact Function.iterate_minimalPeriod
      rw [hp]
      simpa only [Equiv.Perm.coe_pow] using Nat.eq_of_beq_eq_true ht
    · have hne : Nat.beq (wedgeCode h (f^[m + 1] w)) (wedgeCode h w) = false := by
        rw [Bool.eq_false_iff]
        exact fun e => hb (wedgeCode_injective h (Nat.eq_of_beq_eq_true e))
      rw [hne, cond_false] at ht
      refine ih (m + 1) (fun i hi him => ?_) ht
      rcases Nat.lt_or_ge m i with hlt | hle
      · rwa [show i = m + 1 by omega]
      · exact hm i hi hle

/-- The angles make one full turn at every edge. -/
theorem sum_edgeCount (ht : C.turnTest T = true) (e : (facesOf h).triangulation.Edge) :
    ∑ t, ∑ j, (facesOf h).triangulation.edgeCount e t j *
      (C.cell (Fin.val (n := T.length) t)).angle j = 2 * C.halfTurn := by
  obtain ⟨t, d⟩ := e
  obtain ⟨τ, hτ, hc, rfl⟩ : ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧
      encode τ ∈ edgeCodes ∧ leadingEdge τ = d := by
    revert d
    decide +kernel
  set w : (facesOf h).triangulation.Wedge := (t, ⟨τ, hτ⟩)
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 ht _
    (List.mem_range.2 (Fin.isLt (n := T.length) t))) _ hc
  rw [force_eq] at h1
  have h2 := sum_of_turns h w _ 0 (fun i hi hi' => absurd hi (by omega)) h1
  rw [← sum_wedgeCycle] at h2
  have h3 := sum_cycle_eq (isOrientedIdeal h)
    (fun t j => (C.cell (Fin.val (n := T.length) t)).angle j) w
  simp only [Nat.cast_id] at h3
  exact h3.symm.trans h2

/-! ### Lengths and sines -/

/-- The length at an edge of a tetrahedron. -/
def _root_.FurtherProofs.HaydenSundberg.AngleData.edgeLength (X : AngleData) (d : TetEdge) : ℕ :=
  if 0 ∈ d.1 then if 1 ∈ d.1 then X.length₀₁ else if 2 ∈ d.1 then X.length₀₂ else X.length₀₃
  else if 1 ∈ d.1 then if 2 ∈ d.1 then X.length₁₂ else X.length₁₃ else X.length₂₃

/-- The length at the edge of two vertices. -/
theorem edgeLength_eq (X : AngleData) {d : TetEdge} {a b : Fin 4} (hab : a ≠ b)
    (hd : d.1 = {a, b}) : X.edgeLength d = X.length a b := by
  rw [AngleData.edgeLength, hd]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl

/-- The lengths of two opposite edges. -/
theorem edgeLength_mul (X : AngleData) (j : Fin 3) :
    X.edgeLength (edgePair j).1 * X.edgeLength (edgePair j).2 = X.product j := by
  fin_cases j <;> rfl

/-- The logarithms of the lengths of the edges of the triangulation. -/
def logLength (hl : C.lengthTest T = true) : (facesOf h).triangulation.Edge → ℝ :=
  Quot.lift (fun x => Real.log ((C.cell (Fin.val (n := T.length) x.1)).edgeLength x.2)) (by
    rintro ⟨t, d⟩ ⟨t', d'⟩ ⟨⟨⟨i, a⟩, hf⟩, ht, ha, ht', hd⟩
    obtain ⟨b, b', hb, hbb⟩ := card_eq_two.1 d.2
    obtain rfl : t = i := ht
    obtain rfl : t' = (facesOf h).neighbour t a := ht'
    replace ha : a ∉ d.1 := ha
    replace hd : d'.1 = {across T (Fin.val (n := T.length) t) a b,
        across T (Fin.val (n := T.length) t) a b'} := by
      refine hd.trans ?_
      rw [hbb, image_insert, image_singleton]
      rfl
    simp only [hbb, mem_insert, mem_singleton, not_or] at ha
    have hne := ((facesOf h).perm t a).injective.ne hb
    refine congrArg (fun k : ℕ => Real.log k) ?_
    have hglue := (of_decide_eq_true hl t b b' hb).2 a ha.1 ha.2
    exact (edgeLength_eq _ hb hbb).trans (hglue.symm.trans (edgeLength_eq _ hne hd).symm))

/-- A number near one has a small logarithm. -/
theorem abs_log_le {x : ℝ} {K : ℕ} (hK : 2 ≤ K) (h : |x - 1| ≤ 1 / K) : |Real.log x| ≤ 2 / K := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) / K ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hK'
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hx : 1 / 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  rw [show (2 : ℝ) / K = 2 * (1 / K) by ring, abs_le]
  constructor
  · have h3 := Real.one_sub_inv_le_log_of_pos hx0
    have h4 : x⁻¹ - 1 ≤ 2 * (1 / K) := by
      rw [inv_eq_one_div, div_sub_one hx0.ne', div_le_iff₀ hx0]
      nlinarith [one_div_pos.2 hK0]
    linarith
  · linarith [Real.log_le_sub_one_of_pos hx0, one_div_pos.2 hK0]

/-- The sines of the angles are nearly proportional to the products of lengths. -/
theorem abs_log_sine_le (ha : C.angleTest T = true) (hs : C.sineTest T = true) (t : Fin T.length)
    (j : Fin 3) (hpos : 0 < Real.sin (π * ((C.cell t).angle j / C.halfTurn)))
    (hL : 0 < (C.cell t).product j) :
    |Real.log (2 * Real.sin (π * ((C.cell t).angle j / C.halfTurn))) -
      (Real.log 2 - Real.log (C.cell t).scale + Real.log ((C.cell t).product j))| ≤
      2 / C.precision := by
  obtain ⟨hR, hK, -, ha⟩ := of_decide_eq_true ha
  obtain ⟨hsum, hD, hj⟩ := ha t
  have hs' := List.all_eq_true.1 (List.all_eq_true.1 hs t (List.mem_range.2 t.isLt)) j
    (by fin_cases j <;> simp)
  rw [force_eq, force_eq] at hs'
  have hle : (C.cell t).angle j ≤ C.halfTurn :=
    hsum ▸ single_le_sum (f := (C.cell t).angle) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hN : 0 < C.halfTurn := by have := (hj j).1; omega
  obtain ⟨u, v, he, hv, hsin⟩ := exists_sineFraction_eq (fun u v =>
    Nat.ble (2 * C.precision * (u * (C.cell t).scale))
        ((2 * C.precision + 1) * ((C.cell t).product j * v)) &&
      Nat.ble ((2 * C.precision - 1) * ((C.cell t).product j * v))
        (2 * C.precision * (u * (C.cell t).scale))) hN hle
  rw [he, Bool.and_eq_true] at hs'
  have h1 := Nat.le_of_ble_eq_true hs'.1
  have h2 := Nat.le_of_ble_eq_true hs'.2
  have h3 := (hj j).2
  generalize Real.sin (π * ((C.cell t).angle j / C.halfTurn)) = S at hpos hsin ⊢
  generalize (C.cell t).scale = D at hD h1 h2 h3 ⊢
  generalize (C.cell t).product j = L at hL h1 h2 h3 ⊢
  generalize C.precision = K at hK h1 h2 h3 ⊢
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [show Real.log (2 * S) - (Real.log 2 - Real.log D + Real.log L) = Real.log (S * D / L) by
    rw [Real.log_mul two_ne_zero hpos.ne', Real.log_div (mul_pos hpos hD').ne' hL'.ne',
      Real.log_mul hpos.ne' hD'.ne']
    ring]
  refine abs_log_le hK ?_
  have h1' : 2 * (K : ℝ) * (u * D) ≤ (2 * K + 1) * (L * v) := by exact_mod_cast h1
  have h2' : (2 * (K : ℝ) - 1) * (L * v) ≤ 2 * K * (u * D) := by
    have h := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.cast_sub (show 1 ≤ 2 * K by omega)] at h
    exact h
  have h3' : 2 * (K : ℝ) * D ≤ 10 ^ 15 * L := by exact_mod_cast h3
  have hu : |(u : ℝ) / v * D - L| ≤ L / (2 * K) := by
    rw [abs_le]
    constructor <;> rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 2 * K * v by positivity)] <;>
      field_simp <;> linarith
  have hS : |(S - u / v) * D| ≤ L / (2 * K) := by
    rw [abs_mul, abs_of_pos hD']
    refine (mul_le_mul_of_nonneg_right hsin hD'.le).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [show S * D / L - 1 = ((S - u / v) * D + (u / v * D - L)) / L by field_simp; ring, abs_div,
    abs_of_pos hL', div_le_iff₀ hL']
  refine (abs_add_le _ _).trans ((add_le_add hS hu).trans_eq ?_)
  field_simp
  norm_num

/-- **Hyperbolicity from approximate angles.** The space of a table with a certificate is a
hyperbolic manifold of finite volume. -/
theorem exists_hasHyperbolicVolume (hV : C.IsValid T) :
    ∃ v, HasHyperbolicVolume (GluedTetrahedra.Space T) v := by
  obtain ⟨hR, hK, hNR, hang⟩ := of_decide_eq_true hV.angle
  have hn : 0 < T.length := (of_decide_eq_true hV.face).1
  have hle : ∀ (t : Fin T.length) j, (C.cell t).angle j ≤ C.halfTurn := fun t j =>
    (hang t).1 ▸ single_le_sum (f := (C.cell t).angle) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hN : 0 < C.halfTurn := by
    have h := ((hang ⟨0, hn⟩).2.2 0).1.trans (hle ⟨0, hn⟩ 0)
    omega
  have hN' : (0 : ℝ) < C.halfTurn := by exact_mod_cast hN
  have hR' : (0 : ℝ) < C.radius := by exact_mod_cast hR
  have hK' : (0 : ℝ) < C.precision := by exact_mod_cast two_pos.trans_le hK
  have hpos : 0 < π * (C.radius / C.halfTurn) := by positivity
  let a : Fin T.length → Fin 3 → ℝ := fun t j => π * ((C.cell t).angle j / C.halfTurn)
  have ha : ∀ t j, 2 * (π * (C.radius / C.halfTurn)) ≤ a t j := fun t j => by
    have h : (2 * C.radius : ℝ) ≤ (C.cell t).angle j := by exact_mod_cast ((hang t).2.2 j).1
    rw [show 2 * (π * ((C.radius : ℝ) / C.halfTurn)) = π * (2 * C.radius / C.halfTurn) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hN'.le) Real.pi_pos.le
  have hsum : ∀ t, ∑ j, a t j = π := fun t => by
    rw [← mul_sum, ← sum_div, ← Nat.cast_sum, (hang t).1, div_self hN'.ne', mul_one]
  have hedge : ∀ e, ∑ t, ∑ j, ((facesOf hV.face).triangulation.edgeCount e t j : ℝ) * a t j =
      2 * π := fun e => by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_edgeCount hV.face hV.turn e)
    push_cast at h
    calc _ = π / C.halfTurn * ∑ t, ∑ j, ((facesOf hV.face).triangulation.edgeCount e t j : ℝ) *
          ((C.cell (Fin.val (n := T.length) t)).angle j : ℝ) := by
          simp only [mul_sum]
          exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by
            show _ * (π * (_ / _)) = _
            ring
      _ = 2 * π := by
          rw [h]
          field_simp
  have hε : ∀ t j, |Real.log (2 * Real.sin (a t j)) -
      ((Real.log 2 - Real.log (C.cell t).scale) + ∑ e, logLength hV.face hV.length e *
        (facesOf hV.face).triangulation.edgeCount e t j)| ≤ 2 / C.precision := fun t j => by
    have hne : ∀ d : TetEdge, (C.cell t).edgeLength d ≠ 0 := fun d => by
      obtain ⟨b, b', hb, hd⟩ := card_eq_two.1 d.2
      rw [edgeLength_eq _ hb hd]
      exact (of_decide_eq_true hV.length t b b' hb).1.ne'
    have hlog : ∑ e, logLength hV.face hV.length e *
        (facesOf hV.face).triangulation.edgeCount e t j = Real.log ((C.cell t).product j) := by
      refine (sum_mul_edgeCount (logLength hV.face hV.length) t j).trans
        ((sum_parameterIndex _ j).trans ?_)
      rw [← edgeLength_mul, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 (hne _)) (Nat.cast_ne_zero.2 (hne _))]
      rfl
    rw [hlog]
    refine abs_log_sine_le hV.angle hV.sine t j (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) ?_
    · linarith [ha t j]
    · exact lt_pi_of_sum_eq (fun j => by linarith [ha t j]) (hsum t) j
    · rw [← edgeLength_mul]
      exact Nat.mul_pos (Nat.pos_of_ne_zero (hne _)) (Nat.pos_of_ne_zero (hne _))
  have hsmall : 18 * T.length * (2 / C.precision) < (π * (C.radius / C.halfTurn)) ^ 2 := by
    have h : 4 * (T.length : ℝ) * C.halfTurn ^ 2 ≤ C.precision * C.radius ^ 2 := by
      exact_mod_cast hNR
    have h1 : 4 * (T.length : ℝ) / C.precision ≤ (C.radius / C.halfTurn) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hK' (by positivity), mul_comm _ (C.precision : ℝ)]
      exact h
    have h2 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
    calc 18 * (T.length : ℝ) * (2 / C.precision) = 9 * (4 * T.length / C.precision) := by ring
      _ ≤ 9 * (C.radius / C.halfTurn) ^ 2 := by linarith
      _ < π ^ 2 * (C.radius / C.halfTurn) ^ 2 := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  obtain ⟨z, g, c, hf, hg⟩ := exists_isGauge_of_nearly_critical (isOrientedIdeal hV.face)
    (eqvGen_neighbourSide hV.face hV.depth) hpos ha hsum hedge hε
    (by rwa [show Fintype.card (facesOf hV.face).triangulation.Tet = T.length from
      Fintype.card_fin _])
  let D : IdealGluing (Fin T.length) := idealGluing (facesOf hV.face).triangulation z g c
  have hD : D.IsMatched := hf.isMatched_idealGluing g
  have : Nonempty (Fin T.length) := ⟨⟨0, hn⟩⟩
  obtain ⟨e⟩ := IdealGluing.nonempty_homeomorph_space (T := T) D rfl
    (fun i a => (congrArg (fun x : Fin T.length × Fin 4 => x.1.val)
      ((facesOf hV.face).neighbourSide_triangulation i a)).symm)
    (fun i a b => (congrArg (fun σ : Equiv.Perm (Fin 4) => σ b)
      ((facesOf hV.face).gluingPerm_triangulation i a)).symm)
    fun i a => ((of_decide_eq_true hV.face).2 i a).2.2.2.2.2
  exact ⟨_, (IdealGluing.hasHyperbolicVolume hD hg (fun _ => ENNReal.toReal_nonneg) fun i =>
    (ENNReal.ofReal_toReal (hyperbolicMeasure_cell_ne_top (hD.independent i))).symm).congr
      e.symm⟩

end AngleCertificate

end FurtherProofs.HaydenSundberg

end
