/-
The random lines of the pieces on a plane of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Frame
import Canon.Lemmas.Jacobi.Strands.Sweep.Generic
import Canon.Lemmas.Jacobi.Strands.Sweep.Plane

/-!
# The pieces as random lines

On a plane of feet `p + α v + β w` a piece and slopes of its edges give a line of configurations,
so a line in the plane of pairs of parameters, with the density of the levels of `β`.  The field of
the pieces of bounded degree is flat where the feet are distinct if the end values of the pieces
are the sums over the crossings.

## Main definitions

* `Jacobi.Strands.planeField`: the field.
* `Jacobi.Strands.distinctRegion`: the parameters with distinct feet.
* `Jacobi.Strands.CrossingIdentity`: the identity that makes the field flat.

## Main results

* `Jacobi.Strands.ae_sum_jumps_eq`
* `Jacobi.Strands.isFlat_planeField`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ}

/-- The pieces of bounded degree. -/
abbrev BoundedPiece (n D : ℕ) : Type := {P : Piece n // P.degree ≤ D}

instance (n D : ℕ) : Fintype (BoundedPiece n D) := (finite_piece_degree D).fintype

variable (p v w : Feet n) (D : ℕ)

/-- The line system of a piece on a plane of feet. -/
abbrev pieceSystem (P : Piece n) : LineSystem (HalfEdge (Fin P.t) (Fin (P.s + 1))) :=
  planeSystem p v w P.col P.graph P.graph.edgeTails

/-- The density of a piece where the affine function `γ` vanishes on its line. -/
abbrev pieceCrossDensity (P : Piece n) (γ : PlaneCoord P.t (P.s + 1) →ᵃ[ℝ] ℝ)
    (u : Coord P.t (P.s + 1)) : ℝ :=
  crossDensity p v w P.col P.graph P.graph.edgeTails (indexOrder P.col) γ u

/-- The rate of the second parameter on the line of a piece. -/
abbrev pieceRate (P : Piece n) (u : Coord P.t (P.s + 1)) : ℝ :=
  levelRate p v w P.col P.graph P.graph.edgeTails u

/-- The index of a half of a jump by a number. -/
def jumpIndex (P : Piece n) :
    Constraint P.t P.col × Bool ≃ Fin (Fintype.card (Constraint P.t P.col × Bool)) :=
  Fintype.equivFin _

/-- The pieces of bounded degree as random lines. -/
def planeField : Sweep.Field (BoundedPiece n D) (fun P => Coord P.1.t (P.1.s + 1))
    (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)) where
  value P := P.1.value
  deg P := P.1.degree
  deg_pos P := P.1.degree_pos
  density P t u := pieceCrossDensity p v w P.1 (levelMap t) u
  line P u := ((pieceSystem p v w P.1).crossing (levelMap 0) u (Sum.inr 0),
    (pieceSystem p v w P.1).direction u (Sum.inr 0) / pieceRate p v w P.1 u)
  jumps P := Fintype.card (Constraint P.1.t P.1.col × Bool)
  time P u j := levelTime p v w P.1.col P.1.graph P.1.graph.edgeTails u ((jumpIndex P.1).symm j)
  size P u j := levelSize p v w P.1.col P.1.graph P.1.graph.edgeTails (indexOrder P.1.col) u
    ((jumpIndex P.1).symm j)

/-- The parameters with distinct feet. -/
def distinctRegion : Set (ℝ × ℝ) := {q | FeetDistinct p v w ![q.1, q.2]}

/-- The end values of the pieces of one degree are minus the products of the pairs at their
crossings. -/
def CrossingIdentity : Prop :=
  ∀ d ≤ D, ∀ (φ : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)
      (ψ : ℝ × ℝ → ℝ), Measurable ψ → (∀ q ∉ distinctRegion p v w, ψ q = 0) →
      (∃ C, ∀ q, |ψ q| ≤ C) →
      -∑ i ∈ Finset.univ.filter (fun i : BoundedPiece n D => i.1.degree = d),
          φ i.1.value * endValue p v w i.1.col i.1.graph i.1.graph.edgeTails (indexOrder i.1.col)
            (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) =
        ∑ i : BoundedPiece n D,
          ∑ k ∈ Finset.univ.filter (fun k : BoundedPiece n D => i.1.degree + k.1.degree = d),
            φ (i.1.value * k.1.value) *
              ∫ u, ∫ u', Real.sign (((planeField p v w D).line i u).2 -
                  ((planeField p v w D).line k u').2) *
                ((planeField p v w D).density i
                    ((planeField p v w D).crossTime ((planeField p v w D).line i u) k u') u *
                  (planeField p v w D).density k
                    ((planeField p v w D).crossTime ((planeField p v w D).line i u) k u') u') *
                ψ ((planeField p v w D).point i
                  ((planeField p v w D).crossTime ((planeField p v w D).line i u) k u') u)

variable {p v w D}

theorem mem_distinctRegion_iff {t s : ℕ} (x : PlaneCoord t s) :
    (x (Sum.inr 0), x (Sum.inr 1)) ∈ distinctRegion p v w ↔
      FeetDistinct p v w (planeParameter x) := by
  have : (![x (Sum.inr 0), x (Sum.inr 1)] : Fin 2 → ℝ) = planeParameter x := by
    funext i
    fin_cases i <;> rfl
  simp [distinctRegion, this]

/-- The crossing of a level where it is not defined. -/
theorem crossing_levelMap_of_rate_eq_zero {t s : ℕ} (col : Fin s → Fin n)
    (G : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
    {u : HalfEdge (Fin t) (Fin s) → ℝ} (hr : levelRate p v w col G T u = 0) (τ : ℝ) :
    (planeSystem p v w col G T).crossing (levelMap τ) u = 0 := by
  have h : (((planeSystem p v w col G T).bordered (levelMap τ)).matrix
      (LineSystem.extendSlopes u))⁻¹ = 0 := by
    refine Matrix.nonsing_inv_apply_not_isUnit _ fun h => ?_
    rw [levelRate_eq_det p v w col G T τ] at hr
    exact h.ne_zero hr
  rw [LineSystem.crossing, SlopeSystem.solve, h, Matrix.zero_mulVec]

theorem param_planeField (P : BoundedPiece n D) (τ : ℝ) (u : Coord P.1.t (P.1.s + 1)) :
    (planeField p v w D).param P τ u =
      (pieceSystem p v w P.1).crossing (levelMap τ) u (Sum.inr 0) := by
  by_cases hr : pieceRate p v w P.1 u = 0
  · simp [Sweep.Field.param, Sweep.lineAt, planeField, hr,
      crossing_levelMap_of_rate_eq_zero _ _ _ hr]
  · have e := congrFun (crossing_levelMap hr τ) (Sum.inr 0)
    simp [Sweep.Field.param, Sweep.lineAt, planeField, e, mul_comm]
    ring

/-- The point of a jump. -/
theorem param_levelTime {P : BoundedPiece n D} {u : Coord P.1.t (P.1.s + 1)}
    {k : Constraint P.1.t P.1.col × Bool} (hr : pieceRate p v w P.1 u ≠ 0)
    (hk : constraintRate p v w P.1.col P.1.graph P.1.graph.edgeTails u k.1 ≠ 0) :
    (planeField p v w D).param P
        (levelTime p v w P.1.col P.1.graph P.1.graph.edgeTails u k) u =
      (pieceSystem p v w P.1).crossing
        (planeConstraint p v w P.1.col P.1.graph k.1) u (Sum.inr 0) := by
  rw [param_planeField, levelTime, crossing_eq_crossing_levelMap hr]
  rwa [← LineSystem.linear_direction]

theorem levelSize_eq_zero_of_rate {P : Piece n} {u : Coord P.t (P.s + 1)}
    (hr : pieceRate p v w P u = 0) (k : Constraint P.t P.col × Bool) :
    levelSize p v w P.col P.graph P.graph.edgeTails (indexOrder P.col) u k = 0 := by
  simp [levelSize, show levelRate p v w P.col P.graph P.graph.edgeTails u = 0 from hr]

theorem linked_piece (P : Piece n) (a b : Fin P.t ⊕ Fin (P.s + 1)) : P.graph.Linked a b :=
  (P.connected a).trans (Diagram.Linked.symm (P.connected b))

/-- **A line on one level carries no jump**, for almost all slopes. -/
theorem ae_endTerm_eq_zero (hgen : ∀ a b, v a = v b → w a = w b) (P : Piece n) :
    ∀ᵐ u : Coord P.t (P.s + 1), pieceRate p v w P u = 0 → ∀ ψ c,
      endTerm p v w P.col P.graph P.graph.edgeTails (indexOrder P.col) ψ c u = 0 := by
  by_cases hR : ∀ S', ¬IsRigid P.col P.graph S'
  · filter_upwards [ae_direction_eq_zero p v w P.col P.graph
      (Invariance.isEdgeDirection_edgeTails P.graph) hgen (linked_piece P) hR] with u hu hr ψ c
    rw [endTerm, if_pos]
    rw [constraintRate, hu hr, map_zero]
  · push Not at hR
    obtain ⟨S, hS⟩ := hR
    exact ae_of_all _ fun u _ ψ c => endTerm_eq_zero_of_isRigid p v w P.col P.graph _ ψ hS c u

/-- **The jumps are minus the end density**, for almost all slopes. -/
theorem ae_sum_jumps_eq (hgen : ∀ a b, v a = v b → w a = w b) (P : BoundedPiece n D)
    (ψ : ℝ × ℝ → ℝ) :
    ∀ᵐ u, ∑ j, (planeField p v w D).size P u j *
        ψ ((planeField p v w D).point P ((planeField p v w D).time P u j) u) =
      -endDensity p v w P.1.col P.1.graph P.1.graph.edgeTails (indexOrder P.1.col)
        (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) u := by
  filter_upwards [ae_endTerm_eq_zero (p := p) hgen P.1] with u hu
  by_cases hr : pieceRate p v w P.1 u = 0
  · rw [Finset.sum_eq_zero fun j _ => by
      rw [show (planeField p v w D).size P u j = 0 from levelSize_eq_zero_of_rate hr _, zero_mul]]
    simp [endDensity, hu hr]
  · rw [← sum_levelSize p v w P.1.col P.1.graph P.1.graph.edgeTails (indexOrder P.1.col) ψ hr]
    refine Fintype.sum_equiv (jumpIndex P.1).symm _ _ fun j => ?_
    by_cases hk : constraintRate p v w P.1.col P.1.graph P.1.graph.edgeTails u
        ((jumpIndex P.1).symm j).1 = 0
    · have h0 : levelSize p v w P.1.col P.1.graph P.1.graph.edgeTails (indexOrder P.1.col) u
          ((jumpIndex P.1).symm j) = 0 := if_pos hk
      simp [planeField, h0]
    · have e := param_levelTime (D := D) (P := P) hr hk
      exact congrArg (fun z => (planeField p v w D).size P u j *
        ψ (z, (planeField p v w D).time P u j)) e

theorem abs_crossDensity_le {t s : ℕ} (col : Fin s → Fin n) (G : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) (Φ : (LegPair col → SignType) → ℝ)
    (γ : PlaneCoord t s →ᵃ[ℝ] ℝ) (u : HalfEdge (Fin t) (Fin s) → ℝ) :
    |crossDensity p v w col G T Φ γ u| ≤ slopeProduct G T u * ∑ ρ, |Φ ρ| := by
  rw [crossDensity, abs_neg, abs_mul, abs_mul, abs_of_nonneg (slopeProduct_nonneg G T u)]
  refine mul_le_mul ?_ (abs_orientedWeight_le col T Φ _) (abs_nonneg _)
    (slopeProduct_nonneg G T u)
  refine mul_le_of_le_one_right (slopeProduct_nonneg G T u) ?_
  rcases Real.sign_apply_eq ((planeSystem p v w col G T).borderedMatrix γ u).det with h | h | h <;>
    simp [h]

theorem abs_levelSize_le {t s : ℕ} (col : Fin s → Fin n) (G : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) (Φ : (LegPair col → SignType) → ℝ)
    (u : HalfEdge (Fin t) (Fin s) → ℝ) (k : Constraint t col × Bool) :
    |levelSize p v w col G T Φ u k| ≤ slopeProduct G T u * ∑ ρ, |Φ ρ| := by
  have h0 : (0 : ℝ) ≤ slopeProduct G T u * ∑ ρ, |Φ ρ| :=
    mul_nonneg (slopeProduct_nonneg G T u) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [levelSize]
  split_ifs
  · rwa [abs_zero]
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (slopeProduct_nonneg G T u)
  · rw [abs_neg, abs_mul, abs_of_nonneg (slopeProduct_nonneg G T u)]
    refine mul_le_of_le_one_right (slopeProduct_nonneg G T u) ?_
    rcases Real.sign_apply_eq (levelRate p v w col G T u) with h | h | h <;> simp [h]
  · rw [halfJump, abs_mul, abs_inv, Nat.abs_cast]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Nat.cast_inv_le_one _)).trans ?_
    cases k.2 <;> simp [abs_orientedWeight_le]

theorem measurable_sign_type : @Measurable ℝ SignType _ ⊤ SignType.sign := by
  let _ : MeasurableSpace SignType := ⊤
  have e : (fun r : ℝ => SignType.sign r) =
      fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
    funext r
    rw [sign_apply]
  rw [show (⇑SignType.sign : ℝ → SignType) = fun r => SignType.sign r from rfl, e]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem measurable_levelSize {t s : ℕ} (col : Fin s → Fin n) (G : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) (Φ : (LegPair col → SignType) → ℝ)
    (k : Constraint t col × Bool) :
    Measurable fun u => levelSize p v w col G T Φ u k := by
  let _ : MeasurableSpace SignType := ⊤
  have hS : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hr : Measurable fun u => levelRate p v w col G T u := by
    simp only [levelRate_eq_det p v w col G T 0]
    exact (planeSystem p v w col G T).measurable_det _
  have ha : ∀ c, Measurable fun u => crossingValue p v w col G T k.1 u c :=
    measurable_crossingValue p v w col G T k.1
  have hb : ∀ c, Measurable fun u =>
      constraintRate p v w col G T u c / levelRate p v w col G T u := fun c =>
    (measurable_constraintRate p v w col G T c).div hr
  have hside : ∀ σ, Measurable fun u => sideSigns (crossingValue p v w col G T k.1 u)
      (fun c => constraintRate p v w col G T u c / levelRate p v w col G T u) σ := fun σ =>
    measurable_pi_lambda _ fun c => by
      unfold sideSigns
      exact Measurable.ite (ha c (measurableSet_singleton 0))
        ((measurable_from_top (f := fun z : SignType => σ * z)).comp
          (measurable_sign_type.comp (hb c))) (measurable_sign_type.comp (ha c))
  have hW : Measurable (orientedWeight col T Φ) := measurable_of_countable _
  refine Measurable.ite (measurable_constraintRate p v w col G T k.1 (measurableSet_singleton 0))
    measurable_const ((((continuous_slopeProduct G T).measurable.mul (hS.comp hr)).neg).mul ?_)
  simp only [halfJump]
  refine Measurable.mul ?_ ?_
  · have e : (fun u => (tightCount (crossingValue p v w col G T k.1 u)
        (fun c => constraintRate p v w col G T u c / levelRate p v w col G T u) : ℝ)) =
        fun u => ∑ c, if crossingValue p v w col G T k.1 u c = 0 ∧
          constraintRate p v w col G T u c / levelRate p v w col G T u ≠ 0 then (1 : ℝ) else 0 := by
      funext u
      simp [tightCount, Finset.sum_boole]
    refine Measurable.inv ?_
    rw [e]
    exact Finset.measurable_sum _ fun c _ => Measurable.ite
      ((ha c (measurableSet_singleton 0)).inter (hb c (measurableSet_singleton 0)).compl)
      measurable_const measurable_const
  · cases k.2
    · exact (hW.comp (hside (-1))).neg
    · exact hW.comp (hside 1)

theorem measurable_crossDensity_level {t s : ℕ} (col : Fin s → Fin n)
    (G : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
    (Φ : (LegPair col → SignType) → ℝ) :
    Measurable fun q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) =>
      crossDensity p v w col G T Φ (levelMap q.1) q.2 := by
  let _ : MeasurableSpace SignType := ⊤
  have hS : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  set L := planeSystem p v w col G T
  have hr : Measurable fun u => levelRate p v w col G T u := by
    simp only [levelRate_eq_det p v w col G T 0]
    exact L.measurable_det _
  have ha : ∀ c, Measurable fun u =>
      planeConstraint p v w col G c (L.crossing (levelMap 0) u) := fun c =>
    (SlopeSystem.continuous_affine _).measurable.comp (L.measurable_crossing _)
  have hb : ∀ c, Measurable fun u =>
      constraintRate p v w col G T u c / levelRate p v w col G T u := fun c =>
    (measurable_constraintRate p v w col G T c).div hr
  have e : (fun q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) =>
      crossDensity p v w col G T Φ (levelMap q.1) q.2) = fun q =>
      -(slopeProduct G T q.2 * Real.sign (levelRate p v w col G T q.2) *
        orientedWeight col T Φ fun c => SignType.sign
          (atTime (fun c => planeConstraint p v w col G c (L.crossing (levelMap 0) q.2))
            (fun c => constraintRate p v w col G T q.2 c / levelRate p v w col G T q.2) q.1 c)) := by
    funext q
    rw [crossDensity, ← levelRate_eq_det]
    by_cases h : levelRate p v w col G T q.2 = 0
    · simp [h]
    · rw [show (fun c => SignType.sign (planeConstraint p v w col G c
        ((planeSystem p v w col G T).crossing (levelMap q.1) q.2))) = _ from
        funext fun c => congrArg _ (planeConstraint_crossing_levelMap h q.1 c)]
  rw [e]
  refine ((((continuous_slopeProduct G T).measurable.comp measurable_snd).mul
    (hS.comp (hr.comp measurable_snd))).mul
      ((measurable_of_countable (orientedWeight col T Φ)).comp
      (measurable_pi_lambda _ fun c => measurable_sign_type.comp ?_))).neg
  exact ((ha c).comp measurable_snd).add (measurable_fst.mul ((hb c).comp measurable_snd))

theorem levelMap_eq_lineForm {t s : ℕ} (τ : ℝ) :
    levelMap (t := t) (s := s) τ = lineForm (0, τ) (1, 0) := by
  ext x
  simp [levelMap_apply, lineForm_apply]

/-- The level of a piece is the segment at this level. -/
theorem pieceDensity_level (P : Piece n) (τ : ℝ) (u : Coord P.t (P.s + 1)) :
    pieceDensity (p + τ • w) v P u = pieceCrossDensity p v w P (levelMap τ) u := by
  have e1 : feetAt p v w (0, τ) = p + τ • w := by simp [feetAt]
  have e2 : feetVelocity v w (1, 0) = v := by simp [feetVelocity]
  have h := pieceDensity_line p v w (0, τ) (1, 0) (by simp) P u
  rwa [e1, e2, ← levelMap_eq_lineForm] at h

/-- The parameter of a piece at a level. -/
theorem pieceParameter_level {P : BoundedPiece n D} (τ : ℝ) {u : Coord P.1.t (P.1.s + 1)}
    (hu : (planeField p v w D).density P τ u ≠ 0) :
    pieceParameter (p + τ • w) v P.1 u = (planeField p v w D).param P τ u := by
  have e1 : feetAt p v w (0, τ) = p + τ • w := by simp [feetAt]
  have e2 : feetVelocity v w (1, 0) = v := by simp [feetVelocity]
  have hdet : ((pieceSystem p v w P.1).borderedMatrix (levelMap τ) u).det ≠ 0 := fun h => hu (by
    simp [planeField, crossDensity, h])
  rw [levelMap_eq_lineForm] at hdet
  have h := (pieceParameter_line p v w (0, τ) (1, 0) (by simp) P.1 hdet).1
  rw [e1, e2, ← levelMap_eq_lineForm] at h
  rw [param_planeField, h]
  simp

theorem measurable_planeField_line (P : BoundedPiece n D) :
    Measurable ((planeField p v w D).line P) :=
  ((measurable_pi_apply _).comp ((pieceSystem p v w P.1).measurable_crossing _)).prodMk
      (Measurable.div (by
          simpa [planeCoordinate] using
            (pieceSystem p v w P.1).measurable_linear_direction (c := planeCoordinate (Sum.inr 0)))
        (by
          change Measurable fun u => (pieceSystem p v w P.1).direction u (Sum.inr 1)
          simpa [planeCoordinate] using
            (pieceSystem p v w P.1).measurable_linear_direction (c := planeCoordinate (Sum.inr 1))))

/-- **The pieces are flat where the feet are distinct**, given the identity for the end values. -/
theorem isFlat_planeField (hgen : ∀ a b, v a = v b → w a = w b)
    (hC : CrossingIdentity p v w D) :
    (planeField p v w D).IsFlat (distinctRegion p v w) D where
  measurable_density P := measurable_crossDensity_level P.1.col P.1.graph _ _
  measurable_line P := measurable_planeField_line P
  measurable_time P j := (measurable_pi_apply (Sum.inr 1)).comp
    ((pieceSystem p v w P.1).measurable_crossing
      (planeConstraint p v w P.1.col P.1.graph ((jumpIndex P.1).symm j).1))
  measurable_size P j := measurable_levelSize P.1.col P.1.graph _ _ _
  bound P := ⟨fun u => slopeProduct P.1.graph P.1.graph.edgeTails u *
      ∑ ρ, |indexOrder P.1.col ρ|,
    (integrable_prod_hemisphereDensity P.1.graph.pair_pair
      (Invariance.isEdgeDirection_edgeTails P.1.graph)).mul_const _,
    fun u => ⟨fun τ => abs_crossDensity_le _ _ _ _ _ u, fun j => abs_levelSize_le _ _ _ _ u _⟩⟩
  level P τ c := by
    filter_upwards [(isDensityFamily_piece (p + τ • w) v).level P.1 c] with u hu he
    by_contra hne
    have h : pieceDensity (p + τ • w) v P.1 u = 0 :=
      hu (by rw [pieceParameter_level τ hne, he])
    rw [pieceDensity_level] at h
    exact hne h
  jump_line P a b c hab := by
    filter_upwards [ae_crossing_off_line p v w P.1.col P.1.graph (indexOrder P.1.col)
      (Invariance.isEdgeDirection_edgeTails P.1.graph) (a := a) (b := b) (c₀ := c) hab]
      with u hu j hj hU
    set k := (jumpIndex P.1).symm j
    have hr : pieceRate p v w P.1 u ≠ 0 := fun h => hj (levelSize_eq_zero_of_rate h _)
    have hk : constraintRate p v w P.1.col P.1.graph P.1.graph.edgeTails u k.1 ≠ 0 :=
      fun h => hj (if_pos h)
    have e := param_levelTime (D := D) (P := P) hr hk
    have hU' : FeetDistinct p v w (planeParameter ((pieceSystem p v w P.1).crossing
        (planeConstraint p v w P.1.col P.1.graph k.1) u)) := by
      rw [← mem_distinctRegion_iff, ← e]
      exact hU
    have := hu k hj hU'
    rwa [← e] at this
  step P := ae_of_all _ fun u => by
    obtain ⟨c, hc⟩ := stepOn_crossDensity p v w P.1.col P.1.graph P.1.graph.edgeTails
      (indexOrder P.1.col) u
    refine ⟨c, fun τ hτ => (hc τ fun k hk => ?_).trans (congrArg (c + ·) ?_)⟩
    · simpa [planeField] using hτ.2 (jumpIndex P.1 k) (by simpa [planeField] using hk)
    · exact (Fintype.sum_equiv (jumpIndex P.1) _ _ fun k => by simp [planeField])
  curvature d hd φ ψ hψ hU hbdd := by
    refine Eq.trans ?_ (hC d hd φ ψ hψ hU hbdd)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [endValue, ← mul_neg, ← integral_neg]
    exact congrArg (φ P.1.value * ·) (integral_congr_ae (ae_sum_jumps_eq hgen P ψ))

end Jacobi.Strands

end
