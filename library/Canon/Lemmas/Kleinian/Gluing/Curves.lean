/-
The curves of gluing data, their lengths and their collars, in varying charts.
-/
import Canon.Lemmas.Kleinian.Gluing.JoinAlgebra
import Canon.Lemmas.Kleinian.Gluing.ShortCurves
import Canon.Lemmas.Kleinian.Gluing.SmallDisplacement
import Canon.Lemmas.Teichmuller.Moebius

/-!
# Curves and their lengths

A curve of gluing data is a disc with a loxodromic element of its stabiliser, up to powers and
conjugation in the stabiliser.  At each parameter the stabilisers act on the hyperbolic plane, a
loxodromic element as a translation along an axis.  The length of a curve is the infimum of the
translation lengths of the elements that give it; a point is near a curve when one of them moves
it little.  If the surfaces have bounded area there are boundedly many short curves, and near a
point of such a curve some element that gives it is both short and moves the point little.

## Main definitions

* `Kleinian.Gluing.GluingData.Curve`: the curves, with the relation `Curve.Joined`.
* `Kleinian.Gluing.CurveModel`: the stabilisers acting on the plane at each parameter.
* `Kleinian.Gluing.CurveModel.length`, `Kleinian.Gluing.CurveModel.Near`: length and nearness.

## Main results

* `Kleinian.Gluing.GluingData.Curve.not_transGen_joined`: no chain of joined curves closes up.
* `Kleinian.Gluing.CurveModel.length_le`: lengths at two parameters.
* `Kleinian.Gluing.CurveModel.exists_short_curves`: boundedly many short curves.
* `Kleinian.Gluing.CurveModel.exists_member_of_near`: a short element that moves a near point
  little.
-/

open Hyperbolic MeasureTheory Metric Set UpperHalfPlane
open scoped ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

variable {I J : Type*}

namespace GluingData

variable (𝒢 : GluingData I J)

/-- A disc with a loxodromic element of its stabiliser. -/
abbrev CurveElement :=
  {p : J × (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) //
    IsLoxodromic p.2 ∧ p.2 ∈ 𝒢.stab p.1}

/-- Giving one curve, as a setoid. -/
def curveSetoid : Setoid 𝒢.CurveElement where
  r p q := 𝒢.SameCurve p.1 q.1
  iseqv := ⟨fun p => sameCurve_refl p.1, SameCurve.symm, SameCurve.trans⟩

/-- The curves of gluing data. -/
def Curve :=
  Quotient 𝒢.curveSetoid

variable {𝒢}

/-- The curve given by an element. -/
def CurveElement.curve (p : 𝒢.CurveElement) : 𝒢.Curve :=
  Quotient.mk _ p

/-- Two elements give one curve exactly when they are related by `SameCurve`. -/
theorem CurveElement.curve_eq_iff {p q : 𝒢.CurveElement} :
    p.curve = q.curve ↔ 𝒢.SameCurve p.1 q.1 :=
  Quotient.eq (r := 𝒢.curveSetoid)

/-- Every curve is given by an element. -/
theorem Curve.exists_curve_eq (c : 𝒢.Curve) : ∃ p : 𝒢.CurveElement, p.curve = c :=
  Quotient.exists_rep c

/-- Curves are joined when elements that give them are linked. -/
def Curve.Joined (c c' : 𝒢.Curve) : Prop :=
  ∃ p q : 𝒢.CurveElement, p.curve = c ∧ q.curve = c' ∧ 𝒢.Linked p.1 q.1

/-- **No chain of joined curves closes up.** -/
theorem Curve.not_transGen_joined (hA : 𝒢.IsAtoroidal) (c : 𝒢.Curve) :
    ¬ Relation.TransGen Curve.Joined c c := by
  choose rep hrep using fun c : 𝒢.Curve => c.exists_curve_eq
  intro h
  refine GluingData.not_transGen_joined hA (rep c).1 (h.lift (fun c => (rep c).1) ?_)
  rintro a b ⟨p, q, hp, hq, hl⟩
  exact ⟨p.1, q.1, CurveElement.curve_eq_iff.1 ((hrep a).trans hp.symm), hl,
    CurveElement.curve_eq_iff.1 (hq.trans (hrep b).symm)⟩

end GluingData

/-! ### Translation lengths in the plane -/

/-- The infimal displacement of a map of the plane. -/
def infDisplacement (f : ℍ → ℍ) : ℝ :=
  ⨅ z, dist z (f z)

/-- Infimal displacements are non-negative. -/
theorem infDisplacement_nonneg (f : ℍ → ℍ) : 0 ≤ infDisplacement f :=
  Real.iInf_nonneg fun _ => dist_nonneg

/-- The infimal displacement is at most each displacement. -/
theorem infDisplacement_le (f : ℍ → ℍ) (z : ℍ) : infDisplacement f ≤ dist z (f z) :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩ z

/-- A conjugate by an isometry has the same infimal displacement. -/
theorem infDisplacement_conj {f f' : ℍ → ℍ} (e : ℍ ≃ᵢ ℍ) (h : ∀ w, f' (e w) = e (f w)) :
    infDisplacement f' = infDisplacement f := by
  have hw : ∀ w, dist (e w) (f' (e w)) = dist w (f w) := fun w => by rw [h, e.dist_eq]
  refine le_antisymm (le_ciInf fun w => (infDisplacement_le f' (e w)).trans_eq (hw w))
    (le_ciInf fun w => ?_)
  obtain ⟨v, rfl⟩ := e.surjective w
  exact (infDisplacement_le f v).trans_eq (hw v).symm

/-- A dilation moves every point at least the modulus of its logarithm. -/
theorem abs_log_le_dist_smul (a : {x : ℝ // 0 < x}) (z : ℍ) :
    |Real.log a| ≤ dist z (a • z) := by
  refine le_trans ?_ (dist_log_im_le z (a • z))
  rw [Real.dist_eq, pos_real_im, Real.log_mul a.2.ne' z.im_ne_zero, sub_add_cancel_right, abs_neg]

/-- The displacement along the axis is that modulus. -/
theorem dist_I_smul (a : {x : ℝ // 0 < x}) :
    dist UpperHalfPlane.I (a • UpperHalfPlane.I) = |Real.log a| := by
  rw [dist_of_re_eq (by simp), Real.dist_eq, pos_real_im, I_im, mul_one, Real.log_one, zero_sub,
    abs_neg]

/-- The infimal displacement of a map conjugate to a dilation. -/
theorem infDisplacement_of_dilation {f : ℍ → ℍ} {P : SL(2, ℝ)} {a : {x : ℝ // 0 < x}}
    (h : ∀ w, f w = P • a • P⁻¹ • w) : infDisplacement f = |Real.log a| := by
  refine le_antisymm ?_ (le_ciInf fun w => ?_)
  · refine (infDisplacement_le f (P • UpperHalfPlane.I)).trans_eq ?_
    rw [h, inv_smul_smul, dist_smul, dist_I_smul]
  · rw [h, ← dist_smul P⁻¹, inv_smul_smul]
    exact abs_log_le_dist_smul a _

/-- The matrix of a dilation. -/
theorem coe_dilationMatrix_smul {a : {x : ℝ // 0 < x}} (z : ℍ) :
    slDilation (√(a : ℝ)) (Real.sqrt_ne_zero'.2 a.2) • z = a • z := by
  refine UpperHalfPlane.ext ?_
  rw [coe_slDilation_smul, UpperHalfPlane.coe_pos_real_smul, Real.sq_sqrt a.2.le, Complex.real_smul]

/-- A matrix whose action commutes with a non-trivial dilation acts as a dilation. -/
theorem exists_forall_smul_eq_of_commute {M : SL(2, ℝ)} {a : {x : ℝ // 0 < x}} (ha : (a : ℝ) ≠ 1)
    (h : ∀ w : ℍ, M • a • w = a • M • w) :
    ∃ b : {x : ℝ // 0 < x}, ∀ w : ℍ, M • w = b • w := by
  set t := √(a : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 a.2
  have ht1 : t ^ 2 ≠ 1 := by rw [Real.sq_sqrt a.2.le]; exact ha
  set D := slDilation t ht.ne'
  have hD : ∀ w : ℍ, D • w = a • w := fun w => coe_dilationMatrix_smul w
  have hfix : ∀ z : ℍ, ((D * M)⁻¹ * (M * D)) • z = z := fun z => by
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hD, hD, h]
  have key : M * D = D * M ∨ M * D = -(D * M) := by
    rcases Teichmuller.sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I
      (Filter.Eventually.of_forall hfix) with h' | h'
    · exact Or.inl (inv_mul_eq_one.1 h').symm
    · refine Or.inr ?_
      rw [← mul_inv_cancel_left (D * M) (M * D), h']
      exact mul_neg_one _
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have e00 : D 0 0 = t := by simp [D, slDilation]
  have e01 : D 0 1 = 0 := by simp [D, slDilation]
  have e10 : D 1 0 = 0 := by simp [D, slDilation]
  have e11 : D 1 1 = t⁻¹ := by simp [D, slDilation]
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  rcases key with hk | hk
  · have h01 := congrArg (fun N : SL(2, ℝ) => N 0 1) hk
    have h10 := congrArg (fun N : SL(2, ℝ) => N 1 0) hk
    simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11] at h01 h10
    have hne : t⁻¹ ≠ t := fun he => ht1 (by rw [sq]; nth_rw 2 [← he]; exact htt)
    have hb : M 0 1 = 0 := by
      rw [mul_comm t] at h01
      exact by_contra fun hb => hne (mul_left_cancel₀ hb h01)
    have hc : M 1 0 = 0 := by
      rw [mul_comm t⁻¹] at h10
      exact by_contra fun hc => hne (mul_left_cancel₀ hc h10).symm
    rw [hb, zero_mul, sub_zero] at hdet
    have hp : M 0 0 ≠ 0 := fun hp => by rw [hp, zero_mul] at hdet; exact zero_ne_one hdet
    have hM : M = slDilation (M 0 0) hp := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [slDilation, hb, hc]
      exact eq_inv_of_mul_eq_one_right hdet
    refine ⟨⟨M 0 0 ^ 2, by positivity⟩, fun w => UpperHalfPlane.ext ?_⟩
    conv_lhs => rw [hM]
    rw [coe_slDilation_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  · have h00 := congrArg (fun N : SL(2, ℝ) => N 0 0) hk
    have h01 := congrArg (fun N : SL(2, ℝ) => N 0 1) hk
    simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11] at h00 h01
    have hp : M 0 0 = 0 := by nlinarith
    have hsum : M 0 1 * (t⁻¹ + t) = 0 := by linarith
    have hb : M 0 1 = 0 :=
      (mul_eq_zero.1 hsum).resolve_right (add_pos (inv_pos.2 ht) ht).ne'
    rw [hp, hb, zero_mul, zero_mul, sub_zero] at hdet
    exact absurd hdet zero_ne_one

/-- A shorter dilation along one axis moves a point less. -/
theorem dist_smul_le_dist_smul {a b : {x : ℝ // 0 < x}} (h : |Real.log a| ≤ |Real.log b|)
    (z : ℍ) : dist z (a • z) ≤ dist z (b • z) := by
  have hs : ∀ c : {x : ℝ // 0 < x},
      Real.sinh (|Real.log c| / 2) = |(c : ℝ) - 1| / (2 * √c) := fun c => by
    have h := sinh_half_dist_smul c UpperHalfPlane.I
    rw [dist_I_smul, coe_I, Complex.norm_I, I_im, div_one, mul_one] at h
    exact h
  have h' : Real.sinh (dist z (a • z) / 2) ≤ Real.sinh (dist z (b • z) / 2) := by
    rw [sinh_half_dist_smul, sinh_half_dist_smul, ← hs, ← hs]
    exact mul_le_mul_of_nonneg_right (Real.sinh_le_sinh.2 (by linarith))
      (by have := z.im_pos; positivity)
  linarith [Real.sinh_le_sinh.1 h']

/-- A matrix whose displacement is bounded below by a positive number is not parabolic. -/
theorem trace_sq_ne_four_of_le_dist {g : SL(2, ℝ)} {c : ℝ} (hc : 0 < c)
    (h : ∀ z : ℍ, c ≤ dist z (g • z)) : (g 0 0 + g 1 1) ^ 2 ≠ 4 := by
  intro htr
  obtain ⟨M, hM⟩ := exists_conj_apply_one_zero_eq_zero htr
  set N := M⁻¹ * g * M with hN
  have htr' : (N 0 0 + N 1 1) ^ 2 = 4 := by
    have e : N 0 0 + N 1 1 = g 0 0 + g 1 1 := by
      have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        have h' := M.det_coe; rwa [Matrix.det_fin_two] at h'
      simp only [N, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (g 0 0 + g 1 1) * hd
    rwa [e]
  have hs : 0 < Real.sinh (c / 2) := Real.sinh_pos_iff.2 (half_pos hc)
  let z : ℍ := ⟨⟨0, (|N 0 1| + 1) / Real.sinh (c / 2)⟩, by positivity⟩
  have h1 := Real.sinh_le_sinh.2 (div_le_div_of_nonneg_right (h (M • z)) zero_le_two)
  have hd : dist (M • z) (g • M • z) = dist z (N • z) := by
    rw [hN, mul_smul, mul_smul, ← dist_smul M z, smul_inv_smul]
  rw [hd, sinh_half_dist_smul_of_eq_zero hM (apply_eq_of_trace_sq hM htr').1] at h1
  have hz : z.im = (|N 0 1| + 1) / Real.sinh (c / 2) := rfl
  rw [le_div_iff₀ (by have := z.im_pos; positivity), hz] at h1
  field_simp at h1
  nlinarith [abs_nonneg (N 0 1)]

/-! ### The model -/

/-- The stabilisers of the discs acting on the plane at each parameter, with lifts to matrices of
subgroups of them. -/
structure CurveModel (𝒢 : GluingData I J) (X : Type*) where
  /-- The actions. -/
  act : X → (j : J) → 𝒢.stab j → ℍ → ℍ
  /-- The subgroups. -/
  sub : (j : J) → Subgroup (𝒢.stab j)
  /-- The lifts. -/
  lift : X → (j : J) → sub j →* SL(2, ℝ)

namespace CurveModel

variable {𝒢 : GluingData I J} {X : Type*} (Φ : CurveModel 𝒢 X)

/-- The actions are by isometries, loxodromic elements being dilations about some axis, and the
subgroups are torsion-free of finite index and act as discrete groups of matrices with fundamental
domains of area at most `A`. -/
structure IsValid (A : ℝ≥0∞) : Prop where
  /-- The actions are by isometries. -/
  isometry : ∀ x j g, Isometry (Φ.act x j g)
  /-- The unit acts trivially. -/
  act_one : ∀ x j w, Φ.act x j 1 w = w
  /-- Products act by compositions. -/
  act_mul : ∀ x j g h w, Φ.act x j (g * h) w = Φ.act x j g (Φ.act x j h w)
  /-- Loxodromic elements act as dilations about an axis. -/
  exists_dilation : ∀ x j (g : 𝒢.stab j),
    IsLoxodromic (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) →
      ∃ (P : SL(2, ℝ)) (a : {x : ℝ // 0 < x}), (a : ℝ) ≠ 1 ∧
        ∀ w, Φ.act x j g w = P • a • P⁻¹ • w
  /-- Elements that preserve the orientation act as matrices. -/
  exists_matrix : ∀ x j (g : 𝒢.stab j),
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ orientationPreserving →
      ∃ M : SL(2, ℝ), ∀ w, Φ.act x j g w = M • w
  /-- The subgroups have finite index. -/
  finiteIndex : ∀ j, (Φ.sub j).FiniteIndex
  /-- The subgroups preserve the orientation and have no torsion. -/
  good : ∀ j, ∀ g ∈ Φ.sub j,
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ orientationPreserving ∧
      (IsOfFinOrder g → g = 1)
  /-- The lifts act as the subgroups. -/
  lift_smul : ∀ x j (g : Φ.sub j) w, Φ.lift x j g • w = Φ.act x j g w
  /-- The lifts are injective. -/
  lift_injective : ∀ x j, Function.Injective (Φ.lift x j)
  /-- The lifted groups are discrete. -/
  discrete : ∀ x j, DiscreteTopology (Φ.lift x j).range
  /-- The surfaces have area at most `A`. -/
  area : ∀ x j, ∃ F, IsFundamentalDomain (Φ.lift x j).range F (volume : Measure ℍ) ∧ volume F ≤ A

/-- The translation length of an element at a parameter. -/
def elementLength (x : X) (p : 𝒢.CurveElement) : ℝ :=
  infDisplacement (Φ.act x p.1.1 ⟨p.1.2, p.2.2⟩)

/-- The length of a curve. -/
def length (x : X) (c : 𝒢.Curve) : ℝ :=
  ⨅ p : {p : 𝒢.CurveElement // p.curve = c}, Φ.elementLength x p

/-- A point of the plane of a disc is near a curve if an element giving it moves it at most `R`. -/
def Near (x : X) (R : ℝ) (q : J × ℍ) (c : 𝒢.Curve) : Prop :=
  ∃ (y : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (hy : IsLoxodromic y)
    (hs : y ∈ 𝒢.stab q.1), GluingData.CurveElement.curve ⟨(q.1, y), hy, hs⟩ = c ∧
      dist q.2 (Φ.act x q.1 ⟨y, hs⟩ q.2) ≤ R

/-- The length of a curve is at most that of each element giving it. -/
theorem length_le_elementLength (x : X) (p : 𝒢.CurveElement) :
    Φ.length x p.curve ≤ Φ.elementLength x p :=
  ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact infDisplacement_nonneg _⟩
    (⟨p, rfl⟩ : {q : 𝒢.CurveElement // q.curve = p.curve})

/-- A bound on the length of a curve below all the elements giving it. -/
theorem le_length {x : X} {c : 𝒢.Curve} {r : ℝ}
    (h : ∀ p : 𝒢.CurveElement, p.curve = c → r ≤ Φ.elementLength x p) : r ≤ Φ.length x c := by
  have : Nonempty {p : 𝒢.CurveElement // p.curve = c} :=
    let ⟨p, hp⟩ := c.exists_curve_eq; ⟨⟨p, hp⟩⟩
  exact le_ciInf fun p => h p.1 p.2

/-- A short curve is given by a short element. -/
theorem exists_elementLength_lt {x : X} {c : 𝒢.Curve} {r : ℝ} (h : Φ.length x c < r) :
    ∃ p : 𝒢.CurveElement, p.curve = c ∧ Φ.elementLength x p < r := by
  by_contra hno
  push Not at hno
  exact not_le.2 h (Φ.le_length hno)

/-- **Lengths at two parameters**: a factor that bounds the distortion of the elements bounds that
of the curves. -/
theorem length_le {x y : X} {E : ℝ} (hE : 0 < E)
    (h : ∀ p : 𝒢.CurveElement, Φ.elementLength y p ≤ E * Φ.elementLength x p) (c : 𝒢.Curve) :
    Φ.length y c ≤ E * Φ.length x c := by
  rw [← div_le_iff₀' hE]
  refine Φ.le_length fun p hp => ?_
  rw [div_le_iff₀' hE]
  exact (hp ▸ Φ.length_le_elementLength y p).trans (h p)

variable {Φ} {A : ℝ≥0∞}

/-- Conjugate elements have one translation length. -/
theorem IsValid.infDisplacement_conj (hΦ : Φ.IsValid A) (x : X) (j : J) (c g : 𝒢.stab j) :
    infDisplacement (Φ.act x j (c * g * c⁻¹)) = infDisplacement (Φ.act x j g) := by
  let e : ℍ ≃ᵢ ℍ :=
    { toFun := Φ.act x j c
      invFun := Φ.act x j c⁻¹
      left_inv := fun w => by rw [← hΦ.act_mul, inv_mul_cancel, hΦ.act_one]
      right_inv := fun w => by rw [← hΦ.act_mul, mul_inv_cancel, hΦ.act_one]
      isometry_toFun := hΦ.isometry x j c }
  refine Gluing.infDisplacement_conj e fun w => ?_
  show Φ.act x j (c * g * c⁻¹) (Φ.act x j c w) = Φ.act x j c (Φ.act x j g w)
  rw [← hΦ.act_mul, inv_mul_cancel_right, hΦ.act_mul]

/-- A power moves a point at most the exponent times as far. -/
theorem IsValid.dist_pow_le (hΦ : Φ.IsValid A) (x : X) (j : J) (g : 𝒢.stab j) (w : ℍ) (n : ℕ) :
    dist w (Φ.act x j (g ^ n) w) ≤ n * dist w (Φ.act x j g w) := by
  induction n with
  | zero => simp [hΦ.act_one]
  | succ n ih =>
    rw [pow_succ', hΦ.act_mul, Nat.cast_succ, add_mul, one_mul]
    have h := dist_triangle w (Φ.act x j g w) (Φ.act x j g (Φ.act x j (g ^ n) w))
    rw [(hΦ.isometry x j g).dist_eq] at h
    linarith

/-- **Boundedly many short curves.**  With a universal threshold for torsion-free groups there is,
on surfaces of bounded area, a threshold below which at most `N` curves have their lengths. -/
theorem exists_short_curves [Finite J] (hA : A ≠ ∞) (Φ : CurveModel 𝒢 X) (hv : 𝒢.IsValid)
    (hΦ : Φ.IsValid A) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ x, ∃ S : Finset 𝒢.Curve,
      S.card ≤ N ∧ ∀ c, Φ.length x c < ε → c ∈ S := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨ε₀, hε₀, hclasses⟩ := exists_short_classes
  obtain ⟨N, hN⟩ := hclasses A hA
  set m : ℕ := 1 + ∑ j, (Φ.sub j).index
  have hm0 : (0 : ℝ) < m := by positivity
  refine ⟨ε₀ / m, div_pos hε₀ hm0, Fintype.card J * N, fun x => ?_⟩
  -- the representatives on each disc
  have hdata : ∀ j, ∃ T : Finset SL(2, ℝ), T.card ≤ N ∧ (∀ s ∈ T, s ∈ (Φ.lift x j).range ∧ s ≠ 1) ∧
      ∀ g ∈ (Φ.lift x j).range, g ≠ 1 → (g 0 0 + g 1 1) ^ 2 ≠ 4 →
        (∃ z : ℍ, dist z (g • z) < ε₀) →
        ∃ s ∈ T, ∃ h ∈ (Φ.lift x j).range, Commute (h * g * h⁻¹) s := fun j => by
    have := hΦ.discrete x j
    obtain ⟨F, hF, hFA⟩ := hΦ.area x j
    refine hN _ ?_ F hF hFA
    rintro _ ⟨g, rfl⟩ k hk hpow
    rw [← map_pow] at hpow
    have h1 : g ^ k = 1 := hΦ.lift_injective x j (hpow.trans (map_one _).symm)
    have h2 := (hΦ.good j g g.2).2
      (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by simpa using congrArg Subtype.val h1⟩)
    rw [show g = 1 from Subtype.ext h2, map_one]
  choose T hT hTmem hTrep using hdata
  have key : ∀ c, Φ.length x c < ε₀ / m → ∃ t : (j : J) × T j, ∃ (σ : Φ.sub t.1)
      (hσ : IsLoxodromic ((σ : 𝒢.stab t.1) : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)),
      Φ.lift x t.1 σ = t.2 ∧ GluingData.CurveElement.curve ⟨(t.1, _), hσ, σ.1.2⟩ = c := by
    intro c hc
    obtain ⟨⟨⟨j, y⟩, hy, hys⟩, hpc, hlen⟩ := Φ.exists_elementLength_lt hc
    obtain ⟨z, hz⟩ : ∃ z : ℍ, dist z (Φ.act x j ⟨y, hys⟩ z) < ε₀ / m := exists_lt_of_ciInf_lt hlen
    have := hΦ.finiteIndex j
    obtain ⟨n, hn0, hnle, hnmem⟩ :=
      (Φ.sub j).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero ⟨y, hys⟩
    let g : Φ.sub j := ⟨⟨y, hys⟩ ^ n, hnmem⟩
    have hgl : IsLoxodromic (y ^ n) := by
      simpa using hy.zpow (n := (n : ℤ)) (Int.natCast_ne_zero.2 hn0.ne')
    obtain ⟨P, a, ha, hdil⟩ := hΦ.exists_dilation x j g hgl
    have hlow : ∀ w : ℍ, |Real.log a| ≤ dist w (Φ.lift x j g • w) := fun w => by
      rw [hΦ.lift_smul, hdil, ← dist_smul P⁻¹, inv_smul_smul]
      exact abs_log_le_dist_smul a _
    have hpos : 0 < |Real.log (a : ℝ)| :=
      abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one a.2 ha)
    have hg1 : Φ.lift x j g ≠ 1 := fun h => by
      have := hlow UpperHalfPlane.I
      rw [h, one_smul, dist_self] at this
      linarith
    obtain ⟨s, hs, _, ⟨h', rfl⟩, hcomm⟩ := hTrep j _ ⟨g, rfl⟩ hg1
      (trace_sq_ne_four_of_le_dist hpos hlow) ⟨z, by
        rw [hΦ.lift_smul]
        refine lt_of_le_of_lt (hΦ.dist_pow_le x j _ z n) ?_
        have hnm : (n : ℝ) ≤ m := by
          exact_mod_cast hnle.trans ((Finset.single_le_sum (fun i _ => Nat.zero_le _)
            (Finset.mem_univ j) (f := fun i => (Φ.sub i).index)).trans (Nat.le_add_left _ _))
        rw [lt_div_iff₀ hm0] at hz
        calc (n : ℝ) * dist z (Φ.act x j ⟨y, hys⟩ z) ≤ m * dist z (Φ.act x j ⟨y, hys⟩ z) := by
              gcongr
          _ < ε₀ := by linarith⟩
    obtain ⟨⟨σ, hσ⟩, hs1⟩ := hTmem j s hs
    rw [← hσ] at hcomm
    have hc' : Commute (h' * g * h'⁻¹) σ := hΦ.lift_injective x j (by
      simpa only [map_mul, map_inv] using hcomm.eq)
    -- the cyclic centraliser
    let Γ := (Φ.sub j).map (𝒢.stab j).subtype
    have hΓle : Γ ≤ 𝒢.G (𝒢.piece j) := (Subgroup.map_subtype_le _).trans inf_le_left
    have hgood : ∀ u ∈ Γ, u ∈ orientationPreserving ∧ (IsOfFinOrder u → u = 1) := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨(hΦ.good j u hu).1, fun h => ?_⟩
      rw [Subgroup.coe_subtype, Submonoid.isOfFinOrder_coe] at h
      simp [(hΦ.good j u hu).2 h]
    set r : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
      (((h' * g * h'⁻¹ : Φ.sub j) : 𝒢.stab j) : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace) with hr
    have hrl : IsLoxodromic r := by
      let H := sphereHomeomorph (((h' : 𝒢.stab j) : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace))
      refine hgl.of_semiconj (hgood r ⟨_, (h' * g * h'⁻¹).2, rfl⟩).1 H fun w => ?_
      show sphereMap _ (sphereMap (y ^ n) w) = sphereMap r (sphereMap _ w)
      rw [← sphereMap_mul, ← sphereMap_mul]
      simp [hr, g, mul_assoc]
    obtain ⟨u, -, hu, -, hgen⟩ := hrl.exists_generator_commute
      (DiscreteTopology.of_subset (hv.discrete (𝒢.piece j)) (Subgroup.comap_mono hΓle)) hgood
      ⟨_, (h' * g * h'⁻¹).2, rfl⟩
    obtain ⟨a', ha'⟩ := hgen r ⟨_, (h' * g * h'⁻¹).2, rfl⟩ (Commute.refl r)
    obtain ⟨b', hb'⟩ := hgen ((σ : 𝒢.stab j) : Hyperbolic.UpperHalfSpace ≃ᵢ
      Hyperbolic.UpperHalfSpace) ⟨_, σ.2, rfl⟩ ((hc'.symm.map (Φ.sub j).subtype).map
        (𝒢.stab j).subtype)
    have ha0 : a' ≠ 0 := fun h0 => hrl.zpow_ne_one one_ne_zero (by simp [ha', h0])
    have hb0 : b' ≠ 0 := fun h0 => hs1 (by
      rw [← hσ, show σ = 1 from Subtype.ext (Subtype.ext (by simp [hb', h0])), map_one])
    have hσl : IsLoxodromic ((σ : 𝒢.stab j) : Hyperbolic.UpperHalfSpace ≃ᵢ
        Hyperbolic.UpperHalfSpace) := hb' ▸ hu.zpow hb0
    refine ⟨⟨j, s, hs⟩, σ, hσl, hσ, ?_⟩
    rw [← hpc, GluingData.CurveElement.curve_eq_iff]
    refine ⟨rfl, _, (h' : 𝒢.stab j).2, a', n * b', ha0,
      mul_ne_zero (Int.natCast_ne_zero.2 hn0.ne') hb0, ?_⟩
    show ((σ : 𝒢.stab j) : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ^ a' = _
    rw [hb', ← zpow_mul, mul_comm b' a', zpow_mul, ← ha', hr]
    simp only [g, Subgroup.coe_mul, Subgroup.coe_inv, SubmonoidClass.coe_pow]
    rw [conj_zpow, ← zpow_natCast y n, ← zpow_mul]
  set short := {c | Φ.length x c < ε₀ / m}
  choose f σ hσ hσlift hσc using fun c : short => key c c.2
  have hinj : Function.Injective f := by
    intro c c' he
    refine Subtype.ext ((hσc c).symm.trans (Eq.trans ?_ (hσc c')))
    have hl := hσlift c
    have hl' := hσlift c'
    generalize hσ c = pc, hσ c' = pc'
    revert hl hl' pc pc'
    generalize σ c = sc, σ c' = sc'
    revert sc sc'
    rw [he]
    intro sc sc' hl hl' pc pc'
    obtain rfl : sc = sc' := hΦ.lift_injective x _ (hl.trans hl'.symm)
    rfl
  have := Fintype.ofInjective f hinj
  refine ⟨short.toFinset, ?_, fun c hc => Set.mem_toFinset.2 hc⟩
  rw [Set.toFinset_card]
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  rw [Fintype.card_sigma]
  calc ∑ j, Fintype.card (T j) = ∑ j, (T j).card := Finset.sum_congr rfl fun j _ => Fintype.card_coe _
    _ ≤ ∑ _j : J, N := Finset.sum_le_sum fun j _ => hT j
    _ = Fintype.card J * N := by simp

/-- **A short element near a point.**  If an element giving a curve moves a point a bounded
distance then, for each element giving the curve, another one on the disc of the point has a
non-zero power in common with the first, moves the point no farther, is no longer and acts as a
dilation about an axis. -/
theorem exists_member_of_near (hΦ : Φ.IsValid A) {x : X} {R : ℝ} {j : J} {τ : ℍ}
    {p : 𝒢.CurveElement} {y₁ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {hy₁ : IsLoxodromic y₁} {hs₁ : y₁ ∈ 𝒢.stab j}
    (hc₁ : GluingData.CurveElement.curve ⟨(j, y₁), hy₁, hs₁⟩ = p.curve)
    (hd₁ : dist τ (Φ.act x j ⟨y₁, hs₁⟩ τ) ≤ R) :
    ∃ (y : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (hy : IsLoxodromic y)
      (hs : y ∈ 𝒢.stab j) (P : SL(2, ℝ)) (a : {x : ℝ // 0 < x}),
      GluingData.CurveElement.curve ⟨(j, y), hy, hs⟩ = p.curve ∧
        (∃ b b' : ℤ, b ≠ 0 ∧ b' ≠ 0 ∧ y₁ ^ b = y ^ b') ∧ (a : ℝ) ≠ 1 ∧
        |Real.log a| ≤ Φ.elementLength x p ∧
        (∀ w, Φ.act x j ⟨y, hs⟩ w = P • a • P⁻¹ • w) ∧
        dist τ (Φ.act x j ⟨y, hs⟩ τ) ≤ R := by
  obtain ⟨⟨i, y⟩, hy, hys⟩ := p
  obtain ⟨hji, c, hc, b, a, hb, ha, hpow⟩ := GluingData.CurveElement.curve_eq_iff.1 hc₁
  dsimp only at hji hc hpow hy hys hs₁ hd₁
  subst hji
  obtain ⟨P, a₁, ha₁, hdil₁⟩ := hΦ.exists_dilation x j ⟨y₁, hs₁⟩ hy₁
  by_cases hle : |Real.log (a₁ : ℝ)| ≤ Φ.elementLength x ⟨(j, y), hy, hys⟩
  · exact ⟨y₁, hy₁, hs₁, P, a₁, hc₁, ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩, ha₁, hle, hdil₁, hd₁⟩
  -- the conjugate along the axis of the near element
  set y₀ := c * y * c⁻¹ with hy₀
  have hy₀l : IsLoxodromic y₀ := by
    refine IsLoxodromic.of_zpow (n := a) ?_ (by rw [conj_zpow, ← hpow]; exact hy₁.zpow hb)
    show c * y * c⁻¹ ∈ orientationPreserving
    obtain ⟨B, hB⟩ := hy.mem_orientationPreserving
    rw [← hB]
    obtain ⟨C, rfl | rfl⟩ := Hyperbolic.exists_moebius_eq_or_eq_mul_reflection c
    · exact ⟨C * B * C⁻¹, by rw [map_mul, map_mul, map_inv]⟩
    · refine ⟨C * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) B * C⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, ← reflection_mul_moebius_mul_reflection, mul_inv_rev,
        inv_eq_of_mul_eq_one_right Hyperbolic.reflection_mul_reflection]
      simp only [mul_assoc]
  have hy₀s : y₀ ∈ 𝒢.stab j := mul_mem (mul_mem hc hys) (inv_mem hc)
  have hcomm : Commute y₁ y₀ := by
    refine hy₀l.commute_of_commute_zpow hy₁.mem_orientationPreserving ha ?_
    rw [hy₀, conj_zpow, ← hpow]
    exact Commute.self_zpow y₁ b
  obtain ⟨M, hM⟩ := hΦ.exists_matrix x j ⟨y₀, hy₀s⟩ hy₀l.mem_orientationPreserving
  have hMP : ∀ w : ℍ, (P⁻¹ * M * P) • a₁ • w = a₁ • (P⁻¹ * M * P) • w := fun w => by
    have e := congrArg (fun g => Φ.act x j g (P • w))
      (show (⟨y₀, hy₀s⟩ : 𝒢.stab j) * ⟨y₁, hs₁⟩ = ⟨y₁, hs₁⟩ * ⟨y₀, hy₀s⟩ from
        Subtype.ext hcomm.symm.eq)
    simp only [hΦ.act_mul, hdil₁, hM, inv_smul_smul] at e
    rw [mul_smul, mul_smul, mul_smul, mul_smul, e, inv_smul_smul]
  obtain ⟨a₀, ha₀⟩ := exists_forall_smul_eq_of_commute ha₁ hMP
  have hdil₀ : ∀ w, Φ.act x j ⟨y₀, hy₀s⟩ w = P • a₀ • P⁻¹ • w := fun w => by
    rw [hM, ← ha₀, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
  have hlen : |Real.log (a₀ : ℝ)| = Φ.elementLength x ⟨(j, y), hy, hys⟩ := by
    rw [← infDisplacement_of_dilation hdil₀,
      show (⟨y₀, hy₀s⟩ : 𝒢.stab j) = ⟨c, hc⟩ * ⟨y, hys⟩ * ⟨c, hc⟩⁻¹ from rfl,
      hΦ.infDisplacement_conj]
    rfl
  have ha₀1 : (a₀ : ℝ) ≠ 1 := fun h => by
    obtain ⟨Q, a', ha', hd'⟩ := hΦ.exists_dilation x j ⟨y₀, hy₀s⟩ hy₀l
    have h1 := (infDisplacement_of_dilation hdil₀).symm.trans (infDisplacement_of_dilation hd')
    rw [h, Real.log_one, abs_zero] at h1
    exact abs_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one a'.2 ha') h1.symm
  refine ⟨y₀, hy₀l, hy₀s, P, a₀, ?_, ⟨b, a, hb, ha, by rw [hy₀, conj_zpow]; exact hpow⟩, ha₀1,
    hlen.le, hdil₀, le_trans ?_ hd₁⟩
  · refine GluingData.CurveElement.curve_eq_iff.2 ⟨rfl, c, hc, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
    simp [hy₀]
  · rw [hdil₀, hdil₁, ← dist_smul P⁻¹, inv_smul_smul, ← dist_smul P⁻¹ τ (P • _), inv_smul_smul]
    exact dist_smul_le_dist_smul (hlen.le.trans (not_le.1 hle).le) _

end CurveModel

end Kleinian.Gluing
