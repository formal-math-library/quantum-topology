import Canon.Clasper.SingularLink
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.ImmersionDeformation

/-!
# Singular links with arcs

The singular links `Canon.SingularProperLink` of the proofs have circles of period `1` and arcs that
are maps of the line, of which only the values on `[0, 1]` count.  The official ones,
`Clasper.SingularLink`, are maps on one parameter space with circles of period `2π`.  Here
`IsSame γ S` says that an official singular link and one of the proofs run through the same points.

## Main definitions and results

* `param`: a point of the official parameter space as a parameter of the proofs.
* `Agree C circle arc`: a system of curves in both forms.
* `IsSame γ S`: the official singular link `γ` is the singular link `S` of the proofs.
* `IsSame.doublePoints_eq`: the double points agree.
* `exists_isSame_right`: every official singular link is one of the proofs.
* `exists_isSame_left_iff`: the singular links of the proofs that are official ones.
* `exists_isSame_left`: in a manifold with smooth boundary these are all.
-/

open Set Filter Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.SingularProperLink

/-- The period is not zero. -/
private theorem two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

variable {a c : ℕ}

/-- A point of the official parameter space as a parameter of the proofs: the period `2π` of the
circles is rescaled to `1`. -/
def param : CurveParam a c → Canon.ComponentParam c a :=
  Sum.elim (fun p => (Sum.inr p.1, (p.2 : ℝ))) fun p => (Sum.inl p.1, (2 * Real.pi)⁻¹ * p.2)

/-- The parameter belongs to its component. -/
theorem isValid_param (x : CurveParam a c) : (param x).IsValid := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  exacts [t.2, trivial]

/-- Every parameter that belongs to its component comes from the official parameter space. -/
theorem exists_param_eq {p : Canon.ComponentParam c a} (hp : p.IsValid) : ∃ x, param x = p := by
  rcases p with ⟨j | i, t⟩
  · exact ⟨Sum.inr (j, 2 * Real.pi * t), Prod.ext rfl (inv_mul_cancel_left₀ two_pi_ne_zero t)⟩
  · exact ⟨Sum.inl (i, ⟨t, hp⟩), rfl⟩

/-- The parameters name the same point in the proofs exactly when they do so officially. -/
theorem isSame_param_iff {x y : CurveParam a c} : (param x).IsSame (param y) ↔ SameParam x y := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩ <;> rcases y with ⟨i', t'⟩ | ⟨j', s'⟩
  · simp [param, Canon.ComponentParam.IsSame, SameParam, Subtype.ext_iff, eq_comm]
  · simp [param, Canon.ComponentParam.IsSame, SameParam]
  · simp [param, Canon.ComponentParam.IsSame, SameParam]
  · simp only [param, Canon.ComponentParam.IsSame, SameParam, Sum.elim_inr, Sum.elim_inl,
      Sum.inl.injEq, Sum.liftRel_inr_inr]
    refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
    · field_simp at hk
      push_cast
      linarith
    · field_simp
      push_cast
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Fin a × Bool → M}

/-- The official system `C` of curves is the system of circles and arcs in the form of the proofs:
the circles agree when the period `2π` is rescaled to `1`, and the arcs agree on `[0, 1]`. -/
structure Agree (C : CurveParam a c → M) (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) :
    Prop where
  /-- The circles agree. -/
  circle : ∀ j t, circle j t = C (Sum.inr (j, 2 * Real.pi * t))
  /-- The arcs agree on the interval. -/
  arc : ∀ i (t : Icc (0 : ℝ) 1), arc i t = C (Sum.inl (i, t))

omit [TopologicalSpace M] in
/-- Every system of circles and arcs in the form of the proofs is an official one. -/
theorem agree_param (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) :
    Agree (fun x => (param x).point circle arc) circle arc :=
  ⟨fun j t => congrArg (circle j) (inv_mul_cancel_left₀ two_pi_ne_zero t).symm, fun _ _ => rfl⟩

namespace Agree

variable {C : CurveParam a c → M} {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}

omit [TopologicalSpace M] in
/-- The points with corresponding parameters agree. -/
theorem point_param (h : Agree C circle arc) (x : CurveParam a c) :
    (param x).point circle arc = C x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact h.arc i t
  · exact (h.circle j _).trans (congrArg (fun s => C (Sum.inr (j, s)))
      (mul_inv_cancel_left₀ two_pi_ne_zero s))

/-- The velocities agree, up to the factor `2π` on the circles. -/
theorem velocity_param (h : Agree C circle arc)
    (hC : ∀ j, ContMDiff 𝓘(ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s))) (x : CurveParam a c) :
    (param x).velocity J circle arc =
      (Sum.elim (fun _ => 1) (fun _ => 2 * Real.pi) x : ℝ) • velocity J C x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · rw [Sum.elim_inl, one_smul]
    have h1 := mfderivWithin_comp_projIcc_one (I := J) (f := fun s => C (Sum.inl (i, s))) (w := t)
    rw [mfderivWithin_congr (f := arc i)
      (fun s hs => by simpa [projIcc_of_mem _ hs] using (h.arc i ⟨s, hs⟩).symm)
      (by simpa using (h.arc i t).symm)] at h1
    exact h1
  · have e : circle j = (fun s => C (Sum.inr (j, s))) ∘ fun t => 2 * Real.pi * t :=
      funext (h.circle j)
    have h1 := Canon.curveVelocity_comp (I := J) (γ := fun s => C (Sum.inr (j, s)))
      (h := fun t => 2 * Real.pi * t) (t := (2 * Real.pi)⁻¹ * s)
      ((hC j).mdifferentiableAt (by simp)) (by fun_prop)
    rw [← e, deriv_const_mul_field, deriv_id'', mul_one,
      mul_inv_cancel_left₀ two_pi_ne_zero] at h1
    exact h1

/-- The factor between the velocities is not zero. -/
private theorem factor_ne_zero (x : CurveParam a c) :
    (Sum.elim (fun _ => 1) (fun _ => 2 * Real.pi) x : ℝ) ≠ 0 := by
  rcases x with x | x
  exacts [one_ne_zero, two_pi_ne_zero]

/-- The velocity vanishes nowhere in the proofs exactly when it does so officially. -/
theorem velocity_param_eq_zero_iff (h : Agree C circle arc)
    (hC : ∀ j, ContMDiff 𝓘(ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s))) (x : CurveParam a c) :
    (param x).velocity J circle arc = 0 ↔ velocity J C x = 0 := by
  rw [h.velocity_param hC, smul_eq_zero_iff_right (factor_ne_zero x)]

/-- Two velocities are linearly independent in the proofs exactly when they are so officially. -/
theorem linearIndependent_velocity_param_iff (h : Agree C circle arc)
    (hC : ∀ j, ContMDiff 𝓘(ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s))) (x y : CurveParam a c) :
    LinearIndependent ℝ ![(param x).velocity J circle arc, (param y).velocity J circle arc] ↔
      LinearIndependent ℝ ![velocity J C x, velocity J C y] := by
  rw [h.velocity_param hC, h.velocity_param hC]
  exact LinearIndependent.pair_smul_smul_iff (factor_ne_zero x).isUnit (factor_ne_zero y).isUnit

omit [TopologicalSpace M] in
/-- The points that are passed twice agree. -/
theorem exists_param_iff (h : Agree C circle arc) (z : M) :
    (∃ p q : Canon.ComponentParam c a, p.IsValid ∧ q.IsValid ∧ ¬p.IsSame q ∧
      p.point circle arc = z ∧ q.point circle arc = z) ↔
      ∃ x y, ¬SameParam x y ∧ C x = z ∧ C y = z := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hx, hy⟩
    obtain ⟨p, rfl⟩ := exists_param_eq hp
    obtain ⟨q, rfl⟩ := exists_param_eq hq
    rw [h.point_param] at hx hy
    exact ⟨p, q, fun e => hpq (isSame_param_iff.2 e), hx, hy⟩
  · rintro ⟨p, q, hpq, hx, hy⟩
    exact ⟨param p, param q, isValid_param p, isValid_param q,
      fun e => hpq (isSame_param_iff.1 e), (h.point_param p).trans hx, (h.point_param q).trans hy⟩

end Agree

/-- The official singular link `γ` and the singular link `S` of the proofs are the same: the circles
agree when the period `2π` is rescaled to `1`, and the arcs agree on `[0, 1]`. -/
def IsSame (γ : SingularLink J M P c) (S : Canon.SingularProperLink J M c a) : Prop :=
  Agree γ.curves S.circle S.arc

/-- **The double points agree.**  A singular link of the proofs that is an official singular link
has the same double points. -/
theorem IsSame.doublePoints_eq {γ : SingularLink J M P c} {S : Canon.SingularProperLink J M c a}
    (h : IsSame γ S) : S.doublePoints = γ.doublePoints := by
  ext x
  rw [γ.mem_doublePoints, ← h.exists_param_iff, Canon.SingularProperLink.doublePoints,
    Set.Finite.mem_toFinset]
  rfl

/-- The conditions of the proofs for an official system of curves that is properly immersed. -/
theorem Agree.isProperImmersionFamily [IsManifold J ∞ M] {C : CurveParam a c → M}
    {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} (h : Agree C circle arc)
    (hs : ∀ x y, SameParam x y → C x = C y)
    (ha : ∀ i, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => C (Sum.inl (i, t)))
    (hC : ∀ j, ContMDiff 𝓘(ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s)))
    (hv : ∀ x, velocity J C x ≠ 0) (hp : IsProper J C) :
    Canon.IsProperImmersionFamily J circle arc := by
  have hvel : ∀ i, ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ) = velocity J C (Sum.inl (i, ⟨t, ht⟩)) :=
    fun i t ht => (h.velocity_param hC (Sum.inl (i, ⟨t, ht⟩))).trans (one_smul _ _)
  refine ⟨fun j => ?_, fun j t => ?_, fun j t h0 => ?_, fun j t => ?_, fun i => ?_,
    fun i t ht => ?_, fun i t ht => ?_, fun i t ht hT => ?_⟩
  · rw [funext (h.circle j)]
    exact (hC j).comp (contDiff_const.mul contDiff_id).contMDiff
  · rw [h.circle, h.circle]
    refine hs _ _ (Sum.LiftRel.inr ⟨rfl, 1, ?_⟩)
    push_cast
    ring
  · exact hv (Sum.inr (j, 2 * Real.pi * t)) ((h.velocity_param_eq_zero_iff hC _).1
      ((congrArg (Canon.curveVelocity J (circle j)) (inv_mul_cancel_left₀ two_pi_ne_zero t)).trans
        h0))
  · rw [h.circle]
    exact hp.2.2 j _
  · refine ((ha i).comp_contMDiffOn contMDiffOn_projIcc).congr fun t ht => ?_
    rw [Function.comp_apply, projIcc_of_mem _ ht]
    exact h.arc i ⟨t, ht⟩
  · rw [hvel i t ht]
    exact hv _
  · rw [h.arc i ⟨t, ht⟩]
    exact hp.1 i ⟨t, ht⟩
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨f, hf, hf0, hne⟩ := hp.2.1 i ⟨t, hI⟩ ht
    refine hne (eq_zero_of_apply_one_Icc_eq_zero _ _ ?_)
    rw [hvel i t hI, h.arc i ⟨t, hI⟩] at hT
    rw [show (fun s => f (C (Sum.inl (i, s)))) = f ∘ fun s => C (Sum.inl (i, s)) from rfl,
      mfderiv_comp _ (hf.mdifferentiableAt (by simp)) ((ha i).mdifferentiableAt (by simp))]
    exact mfderiv_apply_eq_zero_of_isTangentToBoundary ((hp.1 i ⟨t, hI⟩).2 ht) hf hf0 hT

/-- An official singular link meets the boundary in the points of the pattern only, each of which
it passes at the end of an arc. -/
theorem exists_eq_of_mem_boundary (γ : SingularLink J M P c) {x : CurveParam a c}
    (hx : γ.curves x ∈ J.boundary M) :
    ∃ (i : Fin a) (b : Bool), x = Sum.inl (i, if b then 1 else 0) ∧ γ.curves x = P (i, b) := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · rcases (γ.isProper.1 i t).1 hx with h | h
    · obtain rfl : t = 0 := Subtype.ext h
      exact ⟨i, false, rfl, γ.arc_zero i⟩
    · obtain rfl : t = 1 := Subtype.ext h
      exact ⟨i, true, rfl, γ.arc_one i⟩
  · exact absurd hx ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (γ.isProper.2.2 j s))

/-- Every official singular link is a singular link of the proofs. -/
theorem exists_isSame_right (γ : SingularLink J M P c) :
    ∃ S : Canon.SingularProperLink J M c a, IsSame γ S := by
  have := γ.isManifold
  have h : Agree γ.curves (fun j t => γ.curves (Sum.inr (j, 2 * Real.pi * t)))
      fun i t => γ.curves (Sum.inl (i, projIcc 0 1 zero_le_one t)) :=
    ⟨fun _ _ => rfl, fun i t => by simp⟩
  refine ⟨⟨_, _, h.isProperImmersionFamily γ.curves_eq_of_sameParam γ.arc_contMDiff
    γ.circle_contMDiff γ.velocity_ne_zero γ.isProper, fun p q r hp hq hr e e' => ?_,
    fun p q hp hq e hpq => ?_, fun p q hp hq e hpq => ?_, ?_⟩, h⟩
  · obtain ⟨p, rfl⟩ := exists_param_eq hp
    obtain ⟨q, rfl⟩ := exists_param_eq hq
    obtain ⟨r, rfl⟩ := exists_param_eq hr
    rw [h.point_param, h.point_param] at e e'
    simp only [isSame_param_iff]
    have := γ.sameParam_of_eq p q r e (e.symm.trans e')
    tauto
  · obtain ⟨p, rfl⟩ := exists_param_eq hp
    obtain ⟨q, rfl⟩ := exists_param_eq hq
    rw [h.point_param, h.point_param] at e
    rw [h.point_param, J.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    obtain ⟨i, b, rfl, hP⟩ := exists_eq_of_mem_boundary γ hb
    obtain ⟨i', b', rfl, hP'⟩ := exists_eq_of_mem_boundary γ (e ▸ hb)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (γ.pattern_injective (hP.symm.trans (e.trans hP')))
    exact hpq (isSame_param_iff.2 (Sum.LiftRel.inl rfl))
  · obtain ⟨p, rfl⟩ := exists_param_eq hp
    obtain ⟨q, rfl⟩ := exists_param_eq hq
    rw [h.point_param, h.point_param] at e
    exact (h.linearIndependent_velocity_param_iff γ.circle_contMDiff p q).2
      (γ.linearIndependent_velocity p q (fun e => hpq (isSame_param_iff.2 e)) e)
  · refine γ.doublePoints.finite_toSet.subset fun x hx => ?_
    exact (γ.mem_doublePoints x).2 ((h.exists_param_iff x).1 hx)

/-- **The singular links of the proofs that are official ones** are those for which at each end of
an arc some smooth function that vanishes on the boundary has a non-zero derivative along the
arc. -/
theorem exists_isSame_left_iff [IsManifold J ∞ M] [T2Space M]
    (S : Canon.SingularProperLink J M c a) :
    (∃ (P : Fin a × Bool → M) (γ : SingularLink J M P c), IsSame γ S) ↔
      ∀ (i : Fin a) (t : Icc (0 : ℝ) 1), ((t : ℝ) = 0 ∨ (t : ℝ) = 1) →
        ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ J.boundary M, f x = 0) ∧
          mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => f (S.arc i s)) t ≠ 0 := by
  refine ⟨fun ⟨P, γ, h⟩ i t ht => ?_, fun hf => ?_⟩
  · obtain ⟨f, hf, hf0, hne⟩ := γ.isProper.2.1 i t ht
    rw [show (fun s => f (γ.curves (Sum.inl (i, s)))) = fun s : Icc (0 : ℝ) 1 => f (S.arc i s) from
      funext fun s => congrArg f (h.arc i s).symm] at hne
    exact ⟨f, hf, hf0, hne⟩
  obtain ⟨hcs, hcp, hcv, hci, has, hav, hab, -⟩ := S.isProperImmersionFamily
  have h := agree_param S.circle S.arc
  have hcirc : ∀ j, ContMDiff 𝓘(ℝ) J ∞ fun s : ℝ => S.circle j ((2 * Real.pi)⁻¹ * s) :=
    fun j => (hcs j).comp (contDiff_const.mul contDiff_id).contMDiff
  have harc : ∀ i, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => S.arc i t :=
    fun i => (has i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
  refine ⟨fun e => S.arc e.1 (if e.2 then 1 else 0),
    { curves := fun x => (param x).point S.circle S.arc
      doublePoints := S.doublePoints
      curves_eq_of_sameParam := fun x y e => ?_
      arc_contMDiff := harc
      circle_contMDiff := hcirc
      velocity_ne_zero := fun x h0 => ?_
      isProper := ⟨fun i t => hab i t t.2, hf, fun j s => hci j _⟩
      arc_zero := fun i => rfl
      arc_one := fun i => rfl
      pattern_injective := fun e e' he => ?_
      mem_doublePoints := fun x => ?_
      sameParam_of_eq := fun x y z e e' => ?_
      linearIndependent_velocity := fun x y hxy e => ?_ }, h⟩
  · exact (isSame_param_iff.2 e).point_eq hcp
  · rw [← h.velocity_param_eq_zero_iff hcirc] at h0
    rcases x with ⟨i, t⟩ | ⟨j, s⟩
    exacts [hav i t t.2 h0, hcv j _ h0]
  · obtain ⟨i, b⟩ := e
    obtain ⟨i', b'⟩ := e'
    have hI : ∀ b : Bool, (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    by_contra hne
    refine (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.interior_of_double
      (Sum.inr i, if b then 1 else 0) (Sum.inr i', if b' then 1 else 0) (hI b) (hI b') he
      fun ⟨hi, hb⟩ => hne ?_) ((hab i _ (hI b)).2 (by cases b <;> simp))
    obtain rfl := Sum.inr_injective hi
    cases b <;> cases b' <;> simp_all
  · rw [Canon.SingularProperLink.doublePoints, Set.Finite.mem_toFinset]
    exact h.exists_param_iff x
  · have := S.eq_or_eq _ _ _ (isValid_param x) (isValid_param y) (isValid_param z) e (e.trans e')
    simp only [isSame_param_iff] at this
    tauto
  · exact (h.linearIndependent_velocity_param_iff hcirc x y).1
      (S.transverse _ _ (isValid_param x) (isValid_param y) e fun e' => hxy (isSame_param_iff.1 e'))

section HalfSpace

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N]

/-- Points of the boundary have first coordinate `0`. -/
private theorem extChartAt_zero_of_mem_boundary [IsManifold (𝓡∂ n) ∞ N] {x y : N}
    (hy : y ∈ (𝓡∂ n).boundary N) (hs : y ∈ (extChartAt (𝓡∂ n) x).source) :
    extChartAt (𝓡∂ n) x y 0 = 0 := by
  have hi : extChartAt (𝓡∂ n) x y ∉ interior (range (𝓡∂ n)) := fun h =>
    ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint y).1 hy
      ((Canon.Skein.isInteriorPoint_iff_extChartAt hs).2 h)
  have hr : extChartAt (𝓡∂ n) x y ∈ range (𝓡∂ n) := mem_range_self _
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  exact le_antisymm (not_lt.1 hi) hr

/-- A vector at a boundary point whose first coordinate is `0` is tangent to the boundary. -/
private theorem isTangentToBoundary_of_apply_zero {x : N} (hx : (𝓡∂ n).IsBoundaryPoint x)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) : Canon.IsTangentToBoundary (𝓡∂ n) x v := by
  have h0 : extChartAt (𝓡∂ n) x x ∈ frontier (range (𝓡∂ n)) := hx
  rw [Canon.IsTangentToBoundary]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h0 ⊢
  generalize extChartAt (𝓡∂ n) x x = z at h0 ⊢
  rw [← add_sub_cancel_left z v]
  refine mem_tangentConeAt_of_segment_subset ?_
  rw [segment_eq_image']
  rintro _ ⟨t, -, rfl⟩
  simp [hv, show z 0 = 0 from h0.symm]

/-- In a manifold with smooth boundary some smooth function vanishes on the boundary and changes at
the first order in a given direction that is not tangent to it. -/
private theorem exists_boundaryFunction [IsManifold (𝓡∂ n) ∞ N] [T2Space N] {x : N}
    (hx : (𝓡∂ n).IsBoundaryPoint x) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ¬Canon.IsTangentToBoundary (𝓡∂ n) x v) :
    ∃ f : N → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ f ∧ (∀ y ∈ (𝓡∂ n).boundary N, f y = 0) ∧
      (mfderiv (𝓡∂ n) 𝓘(ℝ) f x v : ℝ) ≠ 0 := by
  set κ := extChartAt (𝓡∂ n) x
  obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction (𝓡∂ n) x) := inferInstance
  refine ⟨fun y => φ y • κ y 0, φ.contMDiff_smul ?_, fun y hy => ?_, ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := 𝓡∂ n) (x := x))
  · by_cases hs : y ∈ κ.source
    · exact smul_eq_zero_of_right _ (extChartAt_zero_of_mem_boundary hy hs)
    · have h0 : φ y = 0 := by
        by_contra h
        exact hs (by
          rw [extChartAt_source]
          exact φ.support_subset_source h)
      simp [h0]
  · have e : (fun y => φ y • κ y 0) =ᶠ[𝓝 x]
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ) ∘ κ := by
      filter_upwards [φ.eventuallyEq_one] with y hy
      simp [hy]
    rw [e.mfderiv_eq, mfderiv_comp _ (ContinuousLinearMap.mdifferentiableAt _)
      (mdifferentiableAt_extChartAt (mem_chart_source _ x)), mfderiv_extChartAt_self,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact fun h0 => hv (isTangentToBoundary_of_apply_zero hx h0)

/-- In a manifold with smooth boundary every singular link of the proofs is an official one. -/
theorem exists_isSame_left [IsManifold (𝓡∂ n) ∞ N] [T2Space N]
    (S : Canon.SingularProperLink (𝓡∂ n) N c a) :
    ∃ (P : Fin a × Bool → N) (γ : SingularLink (𝓡∂ n) N P c), IsSame γ S := by
  refine (exists_isSame_left_iff S).2 fun i t ht => ?_
  obtain ⟨hcs, -, -, -, has, -, hab, hat⟩ := S.isProperImmersionFamily
  have harc : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ fun t : Icc (0 : ℝ) 1 => S.arc i t :=
    (has i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
  have hv : ¬Canon.IsTangentToBoundary (𝓡∂ n) (S.arc i t)
      (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t : Icc (0 : ℝ) 1 => S.arc i t) t 1) := by
    rw [← one_smul ℝ (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t : Icc (0 : ℝ) 1 => S.arc i t) t 1)]
    exact ((agree_param S.circle S.arc).velocity_param (fun j => (hcs j).comp
      (contDiff_const.mul contDiff_id).contMDiff) (Sum.inl (i, t))).symm ▸ hat i t ht
  obtain ⟨f, hf, hf0, hne⟩ := exists_boundaryFunction ((hab i t t.2).2 ht) hv
  refine ⟨f, hf, hf0, fun h0 => hne ?_⟩
  have e := mfderiv_comp t (hf.mdifferentiableAt (by simp)) (harc.mdifferentiableAt (by simp))
  exact congrArg (fun A => A 1) (e.symm.trans h0)

end HalfSpace

end Published2.Links.SingularProperLink
