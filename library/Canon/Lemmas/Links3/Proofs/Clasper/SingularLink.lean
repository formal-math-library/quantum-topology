import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Links3.Proofs.Clasper.ArcLink

/-!
# Singular links with arcs: the proofs and the official notion agree

A singular link is given in the proofs by circles of period one and arcs on `[0, 1]`,
`Canon.SingularProperLink`, and officially by one map on the disjoint union of intervals and
circles, `Clasper.SingularLink`. In a manifold with smooth boundary the same curves are singular
links on both sides, with the same double points.

## Main results

* `Published3.Links.SameCurves.isProperImmersionFamily_iff`: the conditions on proper immersions.
* `Published3.Links.exists_singularLink_iff`: the conditions on singular links.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Clasper (CurveParam SameParam velocity)
open Canon (ComponentParam)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}

/-- The parameter of the proofs that names the same point of a circle or an arc as an official
one. -/
def componentParam : CurveParam a c → ComponentParam c a
  | Sum.inl (i, t) => (Sum.inr i, t)
  | Sum.inr (j, s) => (Sum.inl j, (2 * Real.pi)⁻¹ * s)

/-- The parameters of the proofs that come from official ones are valid. -/
theorem isValid_componentParam (x : CurveParam a c) : (componentParam x).IsValid := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact t.2
  · trivial

/-- Every valid parameter of the proofs comes from an official one. -/
theorem exists_componentParam_eq {p : ComponentParam c a} (hp : p.IsValid) :
    ∃ x : CurveParam a c, componentParam x = p := by
  obtain ⟨j | i, t⟩ := p
  · exact ⟨Sum.inr (j, 2 * Real.pi * t), Prod.ext rfl (inv_mul_cancel_left₀ (by positivity) t)⟩
  · exact ⟨Sum.inl (i, ⟨t, hp⟩), rfl⟩

/-- Official parameters stand for one point exactly when those of the proofs do. -/
theorem isSame_componentParam {x y : CurveParam a c} :
    (componentParam x).IsSame (componentParam y) ↔ SameParam x y := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rcases x with ⟨i, t⟩ | ⟨j, s⟩ <;> rcases y with ⟨i', t'⟩ | ⟨j', s'⟩
  · rw [Clasper.sameParam_inl_inl, Prod.mk.injEq]
    simp [componentParam, ComponentParam.IsSame, Subtype.ext_iff, eq_comm]
  · exact iff_of_false (fun h => by simpa [componentParam] using h.1) Clasper.not_sameParam_inl_inr
  · exact iff_of_false (fun h => by simpa [componentParam] using h.1) Clasper.not_sameParam_inr_inl
  · rw [Clasper.sameParam_inr_inr]
    simp only [componentParam, ComponentParam.IsSame, Sum.inl.injEq, Sum.elim_inl]
    refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
    · field_simp at hk
      push_cast
      linarith
    · field_simp
      push_cast
      linarith

namespace SameCurves

variable {C : CurveParam a c → M} {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}

omit [TopologicalSpace M] in
/-- The same curves have the same points at corresponding parameters. -/
theorem point_eq (h : SameCurves C circle arc) (x : CurveParam a c) :
    (componentParam x).point circle arc = C x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact h.2 i t
  · exact (h.1 j _).trans
      (congrArg (fun r => C (Sum.inr (j, r))) (mul_inv_cancel_left₀ (by positivity) s))

/-- Arcs that are the same curves have the same velocities. -/
theorem arc_velocity (h : SameCurves C circle arc) (i : Fin a) (t : Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ) : E) = velocity J C (Sum.inl (i, t)) := by
  have e := mfderivWithin_comp_projIcc_one (I := J)
    (f := fun s : Icc (0 : ℝ) 1 => C (Sum.inl (i, s))) (w := t)
  rw [mfderivWithin_congr (f := arc i)
    (fun s hs => by simp [projIcc_of_mem _ hs, ← h.2 i ⟨s, hs⟩]) (by simp [h.2])] at e
  exact e

/-- Circles that are the same curves have velocities that differ by the factor `2π`. -/
theorem circle_velocity (h : SameCurves C circle arc) {j : Fin c}
    (hC : ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s))) (t : ℝ) :
    (Canon.curveVelocity J (circle j) t : E) =
      (2 * Real.pi) • velocity J C (Sum.inr (j, 2 * Real.pi * t)) := by
  have e := Canon.curveVelocity_comp (I := J) (γ := fun s : ℝ => C (Sum.inr (j, s)))
    (h := fun t => 2 * Real.pi * t) (t := t) (hC.mdifferentiableAt (by simp)) (by fun_prop)
  rw [show circle j = (fun s : ℝ => C (Sum.inr (j, s))) ∘ fun t => 2 * Real.pi * t from
    funext (h.1 j), e, deriv_const_mul_field, deriv_id'', mul_one]
  rfl

/-- Velocities at corresponding parameters are positive multiples of each other. -/
theorem exists_velocity_eq (h : SameCurves C circle arc)
    (hC : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s))) (x : CurveParam a c) :
    ∃ r > (0 : ℝ), (componentParam x).velocity J circle arc = r • velocity J C x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact ⟨1, one_pos, (h.arc_velocity i t).trans (one_smul ℝ _).symm⟩
  · exact ⟨2 * Real.pi, by positivity, (h.circle_velocity (hC j) _).trans
      (congrArg (fun r => (2 * Real.pi) • velocity J C (Sum.inr (j, r)))
        (mul_inv_cancel_left₀ (by positivity) s))⟩

/-- **Proper immersions.** In a manifold with smooth boundary the conditions of the proofs on
circles and arcs are the official ones on a curve system: it is well defined on the circles, smooth
and immersed, and it sits properly in the manifold. -/
theorem isProperImmersionFamily_iff [IsManifold J ∞ M] (hJ : HasBoundaryFunctions J M)
    (h : SameCurves C circle arc) :
    Canon.IsProperImmersionFamily J circle arc ↔ (∀ x y, SameParam x y → C x = C y) ∧
      (∀ i : Fin a, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => C (Sum.inl (i, t))) ∧
      (∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s))) ∧
      (∀ x, velocity J C x ≠ 0) ∧ Clasper.IsProper J C := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hC : ∀ j, (fun s : ℝ => C (Sum.inr (j, s))) = circle j ∘ fun s => (2 * Real.pi)⁻¹ * s :=
    fun j => funext fun s => (h.point_eq (Sum.inr (j, s))).symm
  constructor
  · intro hS
    have harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => C (Sum.inl (i, t)) :=
      fun i => by
        rw [show (fun t : Icc (0 : ℝ) 1 => C (Sum.inl (i, t))) = arc i ∘ Subtype.val from
          funext fun t => (h.2 i t).symm]
        exact (hS.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
    have hcirc : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => C (Sum.inr (j, s)) := fun j => by
      rw [hC]
      exact (hS.circle_smooth j).comp (contDiff_const.mul contDiff_id).contMDiff
    refine ⟨fun x y hxy => ?_, harc, hcirc, fun x h0 => ?_, fun i t => ?_, fun i t ht => ?_,
      fun j s => ?_⟩
    · rw [← h.point_eq, ← h.point_eq]
      exact (isSame_componentParam.2 hxy).point_eq hS.circle_periodic
    · obtain ⟨r, -, hr⟩ := h.exists_velocity_eq hcirc x
      rw [h0, smul_zero] at hr
      rcases x with ⟨i, t⟩ | ⟨j, s⟩
      · exact hS.arc_velocity i t t.2 hr
      · exact hS.circle_velocity j _ hr
    · rw [← h.2 i t]
      exact hS.arc_boundary i t t.2
    · refine hJ.exists_mfderiv_arc_ne_zero (harc i) ?_ ?_
      · rw [← h.2 i t]
        exact (hS.arc_boundary i t t.2).2 ht
      · have := hS.arc_transverse i t (by simpa using ht)
        rw [h.arc_velocity i t, h.2 i t] at this
        exact this
    · rw [← h.point_eq]
      exact hS.circle_interior j _
  · rintro ⟨hwell, harc, hcirc, hvel, hprop⟩
    refine ⟨fun j => ?_, fun j t => ?_, fun j t => ?_, fun j t => ?_, fun i => ?_,
      fun i t ht => ?_, fun i t ht => ?_, fun i t ht hT => ?_⟩
    · rw [show circle j = (fun s : ℝ => C (Sum.inr (j, s))) ∘ fun t => 2 * Real.pi * t from
        funext (h.1 j)]
      exact (hcirc j).comp (contDiff_const.mul contDiff_id).contMDiff
    · rw [h.1, h.1]
      exact hwell _ _ (Clasper.sameParam_inr_inr.2 ⟨rfl, 1, by push_cast; ring⟩)
    · rw [h.circle_velocity (hcirc j)]
      exact smul_ne_zero hπ (hvel _)
    · rw [h.1]
      exact hprop.2.2 j _
    · refine ((harc i).comp_contMDiffOn contMDiffOn_projIcc).congr fun t ht => ?_
      simp [projIcc_of_mem _ ht, ← h.2 i ⟨t, ht⟩]
    · rw [h.arc_velocity i ⟨t, ht⟩]
      exact hvel _
    · rw [h.2 i ⟨t, ht⟩]
      exact hprop.1 i ⟨t, ht⟩
    · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      rw [h.arc_velocity i ⟨t, hI⟩, h.2 i ⟨t, hI⟩] at hT
      obtain ⟨f, hf, hf0, hne⟩ := hprop.2.1 i ⟨t, hI⟩ ht
      refine hne (Clasper.mfderiv_Icc_eq_zero_of_apply_one ?_)
      rw [show (fun s : Icc (0 : ℝ) 1 => f (C (Sum.inl (i, s)))) =
          f ∘ fun s : Icc (0 : ℝ) 1 => C (Sum.inl (i, s)) from rfl,
        mfderiv_comp _ (hf.mdifferentiableAt (by simp)) ((harc i).mdifferentiableAt (by simp))]
      exact Clasper.mfderiv_apply_eq_zero_of_isTangentToBoundary ((hprop.1 i ⟨t, hI⟩).2 ht) hf hf0
        hT

end SameCurves

/-- **Singular links.** In a manifold with smooth boundary a curve system is an official singular
link with the double points `D`, of the pattern `P` of its ends, exactly when the same circles and
arcs are a singular link of the proofs with the double points `D`. -/
theorem exists_singularLink_iff [IsManifold J ∞ M] [T2Space M] (hJ : HasBoundaryFunctions J M)
    {C : CurveParam a c → M} {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (h : SameCurves C circle arc) {P : Fin a × Bool → M}
    (hP : ∀ i, C (Sum.inl (i, 0)) = P (i, false) ∧ C (Sum.inl (i, 1)) = P (i, true))
    (D : Finset M) :
    (∃ S : Clasper.SingularLink J M P c, S.curves = C ∧ S.doublePoints = D) ↔
      ∃ S : Canon.SingularProperLink J M c a,
        S.circle = circle ∧ S.arc = arc ∧ S.doublePoints = D := by
  have hdouble : ∀ x : M, (∃ p q : ComponentParam c a, p.IsValid ∧ q.IsValid ∧ ¬p.IsSame q ∧
      p.point circle arc = x ∧ q.point circle arc = x) ↔
        ∃ p q, ¬SameParam p q ∧ C p = x ∧ C q = x := fun x => by
    constructor
    · rintro ⟨p, q, hp, hq, hne, rfl, e⟩
      obtain ⟨p, rfl⟩ := exists_componentParam_eq hp
      obtain ⟨q, rfl⟩ := exists_componentParam_eq hq
      rw [h.point_eq, h.point_eq] at e
      exact ⟨p, q, mt isSame_componentParam.2 hne, (h.point_eq p).symm,
        e.trans (h.point_eq p).symm⟩
    · rintro ⟨p, q, hne, rfl, e⟩
      exact ⟨_, _, isValid_componentParam p, isValid_componentParam q,
        mt isSame_componentParam.1 hne, h.point_eq p, (h.point_eq q).trans e⟩
  have hend : ∀ b b' : Bool, (if b then (1 : Icc (0 : ℝ) 1) else 0) = (if b' then 1 else 0) →
      b = b' := by
    rintro (_ | _) (_ | _) hb <;> simp at hb ⊢
  constructor
  · rintro ⟨S, rfl, rfl⟩
    have himm := (h.isProperImmersionFamily_iff hJ).2 ⟨S.curves_eq_of_sameParam, S.arc_contMDiff,
      S.circle_contMDiff, S.velocity_ne_zero, S.isProper⟩
    have hmem := fun x => (hdouble x).trans (S.mem_doublePoints x).symm
    refine ⟨⟨circle, arc, himm, fun p q r hp hq hr e e' => ?_, fun p q hp hq e hne => ?_,
      fun p q hp hq e hne => ?_, S.doublePoints.finite_toSet.subset fun x hx => (hmem x).1 hx⟩,
      rfl, rfl, ?_⟩
    · obtain ⟨p, rfl⟩ := exists_componentParam_eq hp
      obtain ⟨q, rfl⟩ := exists_componentParam_eq hq
      obtain ⟨r, rfl⟩ := exists_componentParam_eq hr
      rw [h.point_eq, h.point_eq] at e e'
      simp only [isSame_componentParam]
      rcases S.sameParam_of_eq q p r e.symm e' with h' | h' | h'
      exacts [Or.inl h'.symm, Or.inr (Or.inl h'), Or.inr (Or.inr h')]
    · exact S.doublePoint_mem_interior ((hmem _).1 ⟨p, q, hp, hq, hne, rfl, e.symm⟩)
    · obtain ⟨p, rfl⟩ := exists_componentParam_eq hp
      obtain ⟨q, rfl⟩ := exists_componentParam_eq hq
      rw [h.point_eq, h.point_eq] at e
      obtain ⟨r, hr, er⟩ := h.exists_velocity_eq S.circle_contMDiff p
      obtain ⟨s, hs, es⟩ := h.exists_velocity_eq S.circle_contMDiff q
      rw [er, es, LinearIndependent.pair_smul_smul_iff hr.ne'.isUnit hs.ne'.isUnit]
      exact S.linearIndependent_velocity p q (mt isSame_componentParam.2 hne) e
    · ext x
      exact ((Set.Finite.mem_toFinset _).trans (hmem x))
  · rintro ⟨S, rfl, rfl, rfl⟩
    obtain ⟨hwell, harc, hcirc, hvel, hprop⟩ :=
      (h.isProperImmersionFamily_iff hJ).1 S.isProperImmersionFamily
    refine ⟨⟨C, S.doublePoints, hwell, harc, hcirc, hvel, hprop, fun i => (hP i).1,
      fun i => (hP i).2, fun e e' he => ?_, fun x => (Set.Finite.mem_toFinset _).trans (hdouble x),
      fun x y z e e' => ?_, fun x y hne e => ?_⟩, rfl, rfl⟩
    · set x : Fin a × Bool → CurveParam a c := fun e => Sum.inl (e.1, if e.2 then 1 else 0) with hx
      have hCx : ∀ e, C (x e) = P e := by
        rintro ⟨i, b⟩
        cases b
        exacts [(hP i).1, (hP i).2]
      have hsame : SameParam (x e) (x e') := by
        by_contra hne
        have hint := S.interior_of_double _ _ (isValid_componentParam (x e))
          (isValid_componentParam (x e')) (by rw [h.point_eq, h.point_eq, hCx, hCx, he])
          (mt isSame_componentParam.1 hne)
        rw [h.point_eq] at hint
        refine (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint ((hprop.1 e.1 _).2 ?_)
        cases e.2 <;> simp
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Clasper.sameParam_inl_inl.1 hsame)
      exact Prod.ext h₁ (hend _ _ h₂)
    · rw [← h.point_eq, ← h.point_eq] at e e'
      have := S.eq_or_eq _ _ _ (isValid_componentParam y) (isValid_componentParam x)
        (isValid_componentParam z) e.symm e'
      simp only [isSame_componentParam] at this
      rcases this with h' | h' | h'
      exacts [Or.inl h'.symm, Or.inr (Or.inl h'), Or.inr (Or.inr h')]
    · rw [← h.point_eq, ← h.point_eq] at e
      have hli := S.transverse _ _ (isValid_componentParam x) (isValid_componentParam y) e
        (mt isSame_componentParam.1 hne)
      obtain ⟨r, hr, er⟩ := h.exists_velocity_eq hcirc x
      obtain ⟨s, hs, es⟩ := h.exists_velocity_eq hcirc y
      rwa [er, es, LinearIndependent.pair_smul_smul_iff hr.ne'.isUnit hs.ne'.isUnit] at hli

end Published3.Links
