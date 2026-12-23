import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Advance
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Representation

/-!
# The oriented model with turns

The weights of the oriented diagrams are multiplied by `z` to the number of periods by which their
curves advance. On the orientations of a positive flux these matrices multiply as the diagrams do;
the turn by one point acts at the lowest weight as `z`.

## Main definitions

* `FurtherNotions.turnedMatrix`: the matrix of a diagram.
* `FurtherNotions.turnedMap`: its operator.
-/

namespace FurtherNotions

open AnnularTL AnnularTL.Winding AnnularTL.Oriented

variable {n p q t : ℕ} {r : ℝ} {z : ℂˣ}

/-- The orientations of flux `t` of a circle with `n` points. -/
abbrev Flux (t n : ℕ) : Type :=
  {f : Fin n → Bool // charge f = t}

/-- The matrix of a diagram on the orientations of flux `t`: its weights, times `z` to the number of
periods by which the oriented curves advance. -/
noncomputable def turnedMatrix (r : ℝ) (z : ℂˣ) (t : ℕ) (D : Diagram n p) :
    Matrix (Flux t p) (Flux t n) ℂ :=
  Matrix.of fun g f => (op r D g.1 f.1 : ℂ) * ((z ^ advance D f.1 g.1 : ℂˣ) : ℂ)

/-- The weights are not negative. -/
theorem op_nonneg (hr : 0 < r) (D : Diagram n p) (g : Fin p → Bool) (f : Fin n → Bool) :
    0 ≤ op r D g f := by
  simp only [op, Matrix.of_apply]
  split_ifs <;> positivity

/-- The curves of a diagram with nonzero weight can be oriented. -/
theorem consistent_of_op_ne_zero {D : Diagram n p} {g : Fin p → Bool} {f : Fin n → Bool}
    (h : op r D g f ≠ 0) : Consistent D f g := by
  by_contra hc
  simp [op, hc] at h

/-- A diagram that carries a flux has no closed curve around the hole. -/
theorem loops_eq_zero_of_op_ne_zero {D : Diagram n p} {g : Fin p → Bool} {f : Fin n → Bool}
    (h : op r D g f ≠ 0) (hf : charge f ≠ 0) : D.loops = 0 := by
  by_contra hl
  have hleft : ∀ x, ¬ (D.arc (Sum.inl x)).isRight := fun x hx => hl (D.loops_eq_zero x hx)
  refine hf ?_
  have hc := consistent_of_op_ne_zero h
  choose! e he using fun i : Fin n =>
    Sum.isLeft_iff.1 (show (wind D (Sum.inl i)).1.isLeft by
      have := hleft (0, i)
      rw [show (Sum.inl ((0 : ℤ), i) : Boundary n p) = lift 0 (Sum.inl i) from rfl,
        arc_lift] at this
      rcases h' : (wind D (Sum.inl i)).1 with j | j
      · rfl
      · rw [h'] at this
        exact absurd rfl this)
  refine Finset.sum_involution (fun i _ => e i) (fun i _ => ?_) (fun i _ _ hi => ?_)
    (fun _ _ => Finset.mem_univ _) fun i _ => ?_
  · have := inward_wind hc (Sum.inl i)
    rw [he] at this
    simp only [inward, lift, Sum.map_inl, Sum.elim_inl] at this
    rw [this]
    cases f i <;> rfl
  · exact Set.notMem_empty _ (((isPartial_wind D).fixed (Sum.inl i)).1 (by rw [he, hi]))
  · have := congrArg Prod.fst ((isPartial_wind D).symm (Sum.inl i))
    rw [he, he] at this
    exact Sum.inl_injective this

/-- The matrices multiply. -/
theorem turnedMatrix_mul (hr : 0 < r) (ht : 0 < t) (E : Diagram p q) (D : Diagram n p) :
    turnedMatrix r z t E * turnedMatrix r z t D =
      (loopValue r : ℂ) ^ E.circles D • turnedMatrix r z t (E.comp D) := by
  ext g f
  have h := congrFun (congrFun (op_mul_op hr E D) g.1) f.1
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [turnedMatrix, Matrix.of_apply]
  have key : ∀ F : Fin p → Bool,
      (op r E g.1 F : ℂ) * ((z ^ advance E F g.1 : ℂˣ) : ℂ) *
          ((op r D F f.1 : ℂ) * ((z ^ advance D f.1 F : ℂˣ) : ℂ)) =
        ((op r E g.1 F * op r D F f.1 : ℝ) : ℂ) * ((z ^ advance (E.comp D) f.1 g.1 : ℂˣ) : ℂ) := by
    intro F
    by_cases hE : op r E g.1 F = 0
    · simp [hE]
    by_cases hD : op r D F f.1 = 0
    · simp [hD]
    have hED : op r (E.comp D) g.1 f.1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun F _ =>
        mul_nonneg (op_nonneg hr E g.1 F) (op_nonneg hr D F f.1)).1 h F (Finset.mem_univ _)
      exact mul_ne_zero hE hD this
    have hl := loops_eq_zero_of_op_ne_zero hED (by rw [f.2]; exact_mod_cast ht.ne')
    have he : Gluing.essentialCircles E D = 0 := by
      have : D.loops + E.loops + Gluing.essentialCircles E D = 0 := hl
      omega
    rw [advance_comp (consistent_of_op_ne_zero hD) (consistent_of_op_ne_zero hE) he, zpow_add]
    push_cast
    ring
  have hsum : ∑ F : Flux t p, (op r E g.1 F.1 : ℂ) * ((z ^ advance E F.1 g.1 : ℂˣ) : ℂ) *
      ((op r D F.1 f.1 : ℂ) * ((z ^ advance D f.1 F.1 : ℂˣ) : ℂ)) =
      ∑ F : Fin p → Bool, ((op r E g.1 F * op r D F f.1 : ℝ) : ℂ) *
        ((z ^ advance (E.comp D) f.1 g.1 : ℂˣ) : ℂ) := by
    rw [Finset.sum_congr rfl fun (F : Flux t p) _ => key F.1]
    refine (Finset.sum_subtype (Finset.univ.filter fun F => charge F = t) (by simp)
      fun F => ((op r E g.1 F * op r D F f.1 : ℝ) : ℂ) *
        ((z ^ advance (E.comp D) f.1 g.1 : ℂˣ) : ℂ)).symm.trans ?_
    refine Finset.sum_filter_of_ne fun F _ hF => ?_
    have hne : op r D F f.1 ≠ 0 := fun h0 => hF (by simp [h0])
    exact (charge_eq_of_op_ne_zero hne).trans f.2
  rw [hsum, ← Finset.sum_mul, ← Complex.ofReal_sum, h]
  push_cast
  ring

/-- The radial diagram has the unit matrix. -/
theorem turnedMatrix_id : turnedMatrix r z t (Diagram.id n) = 1 := by
  ext g f
  simp [turnedMatrix, op_id, advance_id, Matrix.one_apply, Subtype.ext_iff,
    apply_ite Complex.ofReal]

/-- For `‖z‖ = 1` reflection gives the adjoint matrix. -/
theorem turnedMatrix_adjoint (hz : ‖(z : ℂ)‖ = 1) (D : Diagram n p) :
    turnedMatrix r z t D.adjoint = (turnedMatrix r z t D).conjTranspose := by
  ext f g
  have hinv : (starRingEnd ℂ) (z : ℂ) = (z : ℂ)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  simp only [turnedMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, op_adjoint,
    Matrix.transpose_apply, advance_adjoint, star_mul', RCLike.star_def, Complex.conj_ofReal]
  refine congrArg (_ * ·) ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, hinv, inv_zpow']

/-- The operator of a diagram on the combinations of orientations of flux `t`. -/
noncomputable def turnedMap (r : ℝ) (z : ℂˣ) (t : ℕ) (D : Diagram n p) :
    EuclideanSpace ℂ (Flux t n) →L[ℂ] EuclideanSpace ℂ (Flux t p) :=
  (Matrix.toEuclideanLin (turnedMatrix r z t D)).toContinuousLinearMap

/-- The radial diagram acts as the identity. -/
theorem turnedMap_id : turnedMap r z t (Diagram.id n) = ContinuousLinearMap.id ℂ _ := by
  ext v : 1
  show Matrix.toEuclideanLin _ v = v
  rw [turnedMatrix_id, Matrix.toLpLin_apply, Matrix.one_mulVec]

/-- The operators multiply. -/
theorem turnedMap_comp (hr : 0 < r) (ht : 0 < t) (E : Diagram p q) (D : Diagram n p) :
    (turnedMap r z t E).comp (turnedMap r z t D) =
      (loopValue r : ℂ) ^ E.circles D • turnedMap r z t (E.comp D) := by
  ext v : 1
  show Matrix.toEuclideanLin (turnedMatrix r z t E)
      (Matrix.toEuclideanLin (turnedMatrix r z t D) v) =
    ((loopValue r : ℂ) ^ E.circles D) • Matrix.toEuclideanLin (turnedMatrix r z t (E.comp D)) v
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, turnedMatrix_mul hr ht]
  rw [Matrix.smul_mulVec]
  rfl

/-- For `‖z‖ = 1` the reflected diagram acts as the adjoint. -/
theorem inner_turnedMap (hz : ‖(z : ℂ)‖ = 1) (D : Diagram n p) (v : EuclideanSpace ℂ (Flux t n))
    (w : EuclideanSpace ℂ (Flux t p)) :
    inner ℂ (turnedMap r z t D v) w = inner ℂ v (turnedMap r z t D.adjoint w) := by
  show inner ℂ (Matrix.toEuclideanLin _ v) w = inner ℂ v (Matrix.toEuclideanLin _ w)
  rw [turnedMatrix_adjoint hz, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- At `t` points there is one orientation of flux `t`: every curve crosses away from the hole. -/
theorem flux_eq_true (f : Flux t t) : f.1 = fun _ => true := by
  funext i
  have h := f.2
  rw [charge_eq] at h
  by_contra hi
  have : 0 < (Finset.univ.filter fun x => f.1 x = false).card :=
    Finset.card_pos.2 ⟨i, by simpa using hi⟩
  omega

/-- There is an orientation of flux `t` at `t` points. -/
instance instUniqueFlux : Unique (Flux t t) where
  default := ⟨fun _ => true, by simp [charge]⟩
  uniq f := Subtype.ext (flux_eq_true f)

/-- With fewer than `t` points there is no orientation of flux `t`. -/
theorem flux_isEmpty (h : n < t) : IsEmpty (Flux t n) :=
  ⟨fun f => by have := f.2; rw [charge_eq] at this; omega⟩

/-- At the lowest weight the turn by one point acts as `z`. -/
theorem turnedMatrix_rotation_one (ht : 0 < t) :
    turnedMatrix r z t (Diagram.rotation t 1) = (z : ℂ) • 1 := by
  ext g f
  have hg := flux_eq_true g
  have hf := flux_eq_true f
  obtain rfl : g = f := Subsingleton.elim g f
  simp only [turnedMatrix, Matrix.of_apply, hg, Matrix.smul_apply, Matrix.one_apply_eq,
    advance_rotation_one ht, op_rotation_apply]
  simp [Function.comp_def]

/-- At the lowest weight the turn by one point acts as `z`. -/
theorem turnedMap_rotation_one (ht : 0 < t) (v : EuclideanSpace ℂ (Flux t t)) :
    turnedMap r z t (Diagram.rotation t 1) v = (z : ℂ) • v := by
  show Matrix.toEuclideanLin _ v = _
  rw [turnedMatrix_rotation_one ht, map_smul, LinearMap.smul_apply, Matrix.toLpLin_apply,
    Matrix.one_mulVec]

/-- At the lowest weight the turn by two points acts as `z ^ 2`. -/
theorem turnedMap_rotation_two (hr : 0 < r) (ht : 0 < t) (v : EuclideanSpace ℂ (Flux t t)) :
    turnedMap r z t (Diagram.rotation t 2) v = ((z : ℂ) ^ 2) • v := by
  have h := congr($(turnedMap_comp (z := z) hr ht (Diagram.rotation t 1) (Diagram.rotation t 1)) v)
  rw [(Diagram.rotation_comp_rotation 1 1).1, (Diagram.rotation_comp_rotation 1 1).2, pow_zero,
    one_smul, ContinuousLinearMap.comp_apply, turnedMap_rotation_one ht, turnedMap_rotation_one ht,
    smul_smul, ← sq] at h
  exact h.symm

end FurtherNotions
