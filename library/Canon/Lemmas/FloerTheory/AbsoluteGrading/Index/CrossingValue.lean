/-
The value of a tuple of angles on two systems of circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.SelfIncidence
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.FieldTurns

/-!
# The value at a tuple of crossings

The data are a push along a field, a time, and a quartic section with its signed zeros.  For two
tethered systems and angles of one tuple the interior value is the pairing of the two positions,
plus the difference of the shifts of the tethers, plus a quarter of the turns of the field.  With
`d/2` less the turns at the points it is the crossing value, which changes sign with the systems.
The index of a triangle is a combination of the interior values at its vertices.

## Main definitions

* `FloerTheory.AbsoluteGrading.IndexData`: the data.
* `FloerTheory.AbsoluteGrading.IsIndexData`, `FloerTheory.AbsoluteGrading.IsSystemData`: what is asked
  of them globally and at one system.
* `FloerTheory.AbsoluteGrading.interiorValue`, `FloerTheory.AbsoluteGrading.crossingValue`: the values.

## Main results

* `FloerTheory.AbsoluteGrading.windings_eq_interiorValue`: the two windings of a triangle.
* `FloerTheory.AbsoluteGrading.crossingValue_swap`: the exchange of the systems.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*}

/-- A push of a surface, a time, the field of the push, and a quartic section with a finite set of
zeros and their signs. -/
structure IndexData (S : Type*) where
  /-- The push. -/
  push : ℝ → S → S
  /-- The time. -/
  time : ℝ
  /-- The field. -/
  field : S → ℂ
  /-- The quartic section. -/
  sect : S → ℂ
  /-- Its zeros. -/
  zeros : Finset S
  /-- Their signs. -/
  sign : S → ℤ

variable [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The push is one along the field, the time is not zero, the section is continuous with exactly
the given zeros, all simple and of the given signs, and `z` is one of the points of `W`. -/
structure IsIndexData (I : IndexData S) (W : Set S) (z : S) : Prop where
  /-- The push. -/
  push : IsPush I.push I.field
  /-- The field is continuous. -/
  field : IsContinuousField I.field
  /-- The time. -/
  ne_zero : I.time ≠ 0
  /-- The section is continuous. -/
  sect : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent I.sect φ) φ.source
  /-- The zeros. -/
  zero_iff : ∀ p, I.sect p = 0 ↔ p ∈ I.zeros
  /-- The zeros are simple, with the given signs. -/
  sign : ∀ q ∈ I.zeros, (I.sign q = 1 ∨ I.sign q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => quarticComponent I.sect (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < I.sign q * L.det
  /-- The basepoint is among the points. -/
  basepoint_mem : z ∈ W

/-- The field points to the left of the circles of the system, the section has no zero on them,
`z` is off them, and for the time the system is pushed apart from itself and the points of `W`
from it. -/
structure IsSystemData (I : IndexData S) (W : Set S) (z : S) (g : Fin d → Circle → S) : Prop where
  /-- The circles. -/
  family : IsCurveFamily g
  /-- The side of the field. -/
  pointsTo : PointsTo g (fun _ => 1) I.field
  /-- The section on the circles. -/
  sect_ne_zero : ∀ k t, I.sect (g k t) ≠ 0
  /-- The basepoint. -/
  basepoint_notMem : z ∉ ⋃ k, range (g k)
  /-- The system against itself. -/
  self : PushApart I.push (⋃ k, range (g k)) (⋃ k, range (g k)) I.time
  /-- The points against the system. -/
  points : PushApart I.push W (⋃ k, range (g k)) I.time

variable {I : IndexData S} {W : Set S} {z : S} {g g' a b c : Fin d → Circle → S}

/-- The field is nowhere tangent to the circles. -/
theorem IsSystemData.im_ne_zero (h : IsSystemData I W z g) (k : Fin d) (t : Circle) :
    (conj (velocity (g k) t) * I.field (g k t)).im ≠ 0 := by
  have := h.pointsTo k t
  simp only [one_mul] at this
  exact this.ne'

/-- The field has no zero on the circles. -/
theorem IsSystemData.field_ne_zero (h : IsSystemData I W z g) (k : Fin d) (t : Circle) :
    I.field (g k t) ≠ 0 :=
  h.pointsTo.ne_zero k t

/-- Three systems have a small time. -/
theorem isSmallTime_of_systems (hI : IsIndexData I W z) (hA : IsSystemData I W z a)
    (hB : IsSystemData I W z b) (hC : IsSystemData I W z c) :
    IsSmallTime I.push a b c W I.time :=
  ⟨hI.ne_zero, hA.self, hB.self, hC.self, fun t t' ht ht' hts h0 p hp q hq => by
    rcases hq with hq | hq | hq
    exacts [hA.points t t' ht ht' hts h0 p hp q hq, hB.points t t' ht ht' hts h0 p hp q hq,
      hC.points t t' ht ht' hts h0 p hp q hq]⟩

/-- The zeros of the section are off three systems. -/
theorem zeros_off_systems (hI : IsIndexData I W z) (hA : IsSystemData I W z a)
    (hB : IsSystemData I W z b) (hC : IsSystemData I W z c) :
    ∀ q ∈ I.zeros, q ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) := by
  rintro q hq (h | h | h) <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
  exacts [hA.sect_ne_zero k t ((hI.zero_iff _).2 hq), hB.sect_ne_zero k t ((hI.zero_iff _).2 hq),
    hC.sect_ne_zero k t ((hI.zero_iff _).2 hq)]

variable [RiemannSurface S] [Nonempty S]

/-- The pairing of the positions, the difference of the shifts and a quarter of the turns. -/
def interiorValue (I : IndexData S) (τ τ' : Tether S d) (g g' : Fin d → Circle → S)
    (θ θ' : Fin d → ℝ) : ℚ :=
  pairing I.push I.time (position τ g θ) (position τ' g' θ') +
    (tetherShift I.push I.time τ' g' θ' - tetherShift I.push I.time τ g θ) +
    (fieldTurns I.field I.sect g g' τ.base τ'.base θ θ' : ℚ) / 4

/-- The interior value, plus `d / 2`, less the turns at the points. -/
def crossingValue (I : IndexData S) (τ τ' : Tether S d) (g g' : Fin d → Circle → S)
    (θ θ' : Fin d → ℝ) : ℚ :=
  interiorValue I τ τ' g g' θ θ' + (d : ℚ) / 2 -
    ((∑ k, Index.turnTerm g g' I.field (g k (Circle.exp (θ k))) : ℤ) : ℚ)

/-- A tuple against itself on one system has interior value zero. -/
theorem interiorValue_self (hI : IsIndexData I W z) (hg : IsSystemData I W z g) {τ : Tether S d}
    (hτ : IsTether I.push I.time W g z τ) {θ : Fin d → ℝ}
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) : interiorValue I τ τ g g θ θ = 0 := by
  simp [interiorValue, fieldTurns,
    pairing_self hI.push hI.ne_zero (hτ.isPushable_position hg.family.continuous hg.points hθ)]

/-- **Exchanging the systems changes the sign** of the crossing value. -/
theorem crossingValue_swap (hI : IsIndexData I W z) (hA : IsSystemData I W z g)
    (hB : IsSystemData I W z g') (hab : Crosses g g') {τ τ' : Tether S d}
    (hτ : IsTether I.push I.time W g z τ) (hτ' : IsTether I.push I.time W g' z τ')
    {θ θ' : Fin d → ℝ} (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W)
    (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    crossingValue I τ' τ g' g θ' θ = -crossingValue I τ τ' g g' θ θ' := by
  have e₁ := fieldTurns_mul (base := τ.base) (base' := τ'.base) hA.family hB.family hI.field hI.sect
    hA.field_ne_zero hA.sect_ne_zero hB.field_ne_zero hB.sect_ne_zero hm
  have e₂ := fieldTurns_mul (base := τ'.base) (base' := τ.base) hB.family hA.family hI.field hI.sect
    hB.field_ne_zero hB.sect_ne_zero hA.field_ne_zero hA.sect_ne_zero hm.symm
  have e : fieldTurns I.field I.sect g' g τ'.base τ.base θ' θ =
      -fieldTurns I.field I.sect g g' τ.base τ'.base θ θ' :=
    Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero
      (by push_cast; linear_combination e₁ + e₂))
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 hm
  -- at each crossing exactly one of the two orders turns
  have hturn : ∀ k, Index.turnTerm g g' I.field (g k (Circle.exp (θ k))) +
      Index.turnTerm g' g I.field (g k (Circle.exp (θ k))) = 1 := by
    intro k
    have hb : g' (σ.symm k) (Circle.exp (θ' (σ.symm k))) = g k (Circle.exp (θ k)) := by
      simpa using congrFun hσ (σ.symm k)
    set t := Circle.exp (θ k)
    set t' := Circle.exp (θ' (σ.symm k))
    rw [Index.turnTerm_eq hA.family hB.family _ rfl hb,
      Index.turnTerm_eq hB.family hA.family _ hb rfl]
    have hx := hab k (σ.symm k) t t' hb.symm
    have h₁ := hA.pointsTo k t
    have h₂ := hB.pointsTo (σ.symm k) t'
    rw [hb] at h₂
    simp only [one_mul] at h₁ h₂
    set A := velocity (g k) t
    set B := velocity (g' (σ.symm k)) t'
    set P := I.field (g k t)
    have hflip : ∀ X Y : ℂ, (conj X * Y).im = -(conj Y * X).im := fun X Y => by
      simp [Complex.mul_im]; ring
    rw [hflip P A, hflip P B, hflip B A]
    rcases hx.lt_or_gt with h | h
    · rw [if_pos (by nlinarith [mul_pos h₁ h₂]), if_neg (by nlinarith [mul_pos h₁ h₂])]
      ring
    · rw [if_neg (by nlinarith [mul_pos h₁ h₂]), if_pos (by nlinarith [mul_pos h₁ h₂])]
      ring
  have hsum : ∑ k, Index.turnTerm g' g I.field (g' k (Circle.exp (θ' k))) =
      ∑ k, Index.turnTerm g' g I.field (g k (Circle.exp (θ k))) :=
    sum_eq_of_mk_eq _ hm.symm
  have htot := congrArg (Int.cast : ℤ → ℚ) (Finset.sum_congr rfl fun k _ => hturn k :
    ∑ k, (Index.turnTerm g g' I.field (g k (Circle.exp (θ k))) +
      Index.turnTerm g' g I.field (g k (Circle.exp (θ k)))) = ∑ _k : Fin d, (1 : ℤ))
  simp only [crossingValue, interiorValue, e, hsum,
    pairing_swap hI.push hI.ne_zero (hτ'.isPushable_position hB.family.continuous hB.points hθ')
      (hτ.isPushable_position hA.family.continuous hA.points hθ)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htot
  push_cast at htot ⊢
  simp only [nsmul_eq_mul, mul_one, Int.cast_natCast] at htot
  linarith

variable {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The two windings of a triangle** are twice `d` times the multiplicity at the basepoint, the
interior values at the vertices, less the pairing of the differences at the incoming vertices,
and a quarter of the signed multiplicities at the zeros; the differences at the three vertices
pair to zero with cycles. -/
theorem windings_eq_interiorValue (hI : IsIndexData I W z) (hA : IsSystemData I W z a)
    (hB : IsSystemData I W z b) (hC : IsSystemData I W z c) {τa τb τc : Tether S d}
    (hτa : IsTether I.push I.time W a z τa) (hτb : IsTether I.push I.time W b z τb)
    (hτc : IsTether I.push I.time W c z τc)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) (hvW : ∀ p ∈ points v, p ∈ W)
    {va vc vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift c u (π / 2) π vc) (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w))
    {FR FH : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ e => selfIncidence I.field φ.1 (diskExtension u e)) FR) {sH : Chart S → ℂ → ℂ}
    (hH : ∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) e ∧ sH φ e ≠ 0)
    (hHg : ∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      e ∈ pointsIn (diskExtension u) ψ → sH φ e = sH ψ e *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u e))
    (hFH : ∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      FH e = sH φ e * fieldProd I.field φ.1 (diskExtension u e))
    {nR nH : ℤ} (hnR : HasWinding FR nR) (hnH : HasWinding FH nH)
    {ax av cv cy bY bx : Fin d → ℝ} (hax : ax = fun k => va k (-(π / 2)))
    (hav : av = fun k => va k (π / 2)) (hcv : cv = fun k => vc k (π / 2))
    (hcy : cy = fun k => vc k π) (hbY : bY = fun k => vb k π)
    (hbx : bx = fun k => vb k (3 * π / 2)) :
    ((nR + nH : ℤ) : ℚ) = 2 * d * n z + interiorValue I τa τb a b ax bx +
        interiorValue I τb τc b c bY cy - interiorValue I τa τc a c av cv -
        pairing I.push I.time (position τa a ax - position τb b bx)
          (position τb b bY - position τc c cy) +
        ((∑ q ∈ I.zeros, I.sign q * n q : ℤ) : ℚ) / 4 ∧
      ∀ Q : Chain S, IsPushable I.push I.time W Q → (∀ f, chainBoundary f Q = 0) →
        pairing I.push I.time ((position τa a ax - position τb b bx) +
          (position τb b bY - position τc c cy) - (position τa a av - position τc c cv)) Q = 0 := by
  have hs := isSmallTime_of_systems hI hA hB hC
  have hZ := zeros_off_systems hI hA hB hC
  obtain ⟨e₁, e₂⟩ := selfIncidence_eq_positions hI.push hA.family hB.family hC.family
    hA.field_ne_zero hB.field_ne_zero hC.field_ne_zero hu hs hxW hyW hvW hI.basepoint_mem
    (by
      rintro (h | h | h)
      exacts [hA.basepoint_notMem h, hB.basepoint_notMem h, hC.basepoint_notMem h])
    hτa hτb hτc hva hvc hvb hn hFR hnR hax hav hcv hcy hbY hbx
  refine ⟨?_, e₂⟩
  have eH := congrArg (Int.cast : ℤ → ℚ) (four_mul_winding_eq_turns hA.family hB.family hC.family
    hI.field hA.field_ne_zero hB.field_ne_zero hC.field_ne_zero hI.sect hI.zero_iff hI.sign hZ hu
    hva hvc hvb (fun q hq => hn q (fun k t e => hZ q hq (Or.inl (mem_iUnion.2 ⟨k, t, e⟩)))
      (fun k t e => hZ q hq (Or.inr (Or.inl (mem_iUnion.2 ⟨k, t, e⟩))))
      fun k t e => hZ q hq (Or.inr (Or.inr (mem_iUnion.2 ⟨k, t, e⟩))))
    hH hHg hFH hnH τa.base τb.base τc.base)
  rw [← hax, ← hav, ← hcv, ← hcy, ← hbY, ← hbx] at eH
  simp only [interiorValue]
  push_cast at eH ⊢
  linarith

end FloerTheory.AbsoluteGrading
