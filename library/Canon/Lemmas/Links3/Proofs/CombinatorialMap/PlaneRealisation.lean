/-
Plane realisations of codes are the generic plane drawings of their combinatorial maps.
-/
import Canon.Lemmas.Links3.CombinatorialMap.CyclicAngle
import Canon.Lemmas.Links3.Proofs.Knot.CodeBoundary
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlaneRealisation
import Canon.Published3.CombinatorialMap.PlaneDrawing

/-!
# Plane realisations of codes

The code of an unoriented diagram is a combinatorial map, `Published3.Links.codeMap`: its darts are
the slots of the crossings, turned counterclockwise.  A plane realisation of the code in the proofs
is a plane drawing of this map that is a generic immersion, in the official sense: the points of the
crossings and the arcs between them are the same.

## Main results

* `Published3.Links.exists_planeRealisation_iff`
-/

open Set Canon
open scoped unitInterval Pointwise

noncomputable section

namespace Published3.Links

/-- The determinant of two vectors of the plane by the angle between them. -/
theorem complexDet_eq (u v : ℂ) :
    complexDet u v = ‖u‖ * ‖v‖ * ((v.arg : Real.Angle) - u.arg).sin := by
  rw [complexDet, ← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_sin_arg u,
    ← Complex.norm_mul_cos_arg v, ← Complex.norm_mul_sin_arg v, ← Real.Angle.coe_sub,
    Real.Angle.sin_coe, Real.sin_sub]
  ring

/-- A vector to the left of another one is reached by a counterclockwise turn of less than half
a turn. -/
theorem exists_arg_eq_add {u v : ℂ} (h : 0 < complexDet u v) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi ∧ (v.arg : Real.Angle) = u.arg + (α : ℝ) := by
  have h1 : 0 < Real.sin ((v.arg : Real.Angle) - u.arg).toReal := by
    rw [Real.Angle.sin_toReal]
    rw [complexDet_eq] at h
    exact pos_of_mul_pos_right h (by positivity)
  refine ⟨_, ?_, ?_, by rw [Real.Angle.coe_toReal, add_sub_cancel]⟩
  · by_contra! h0
    exact h1.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (Real.Angle.neg_pi_lt_toReal _).le)
  · exact (Real.Angle.toReal_le_pi _).lt_of_ne fun e => h1.ne' (e ▸ Real.sin_pi)

/-- A vector lies to the left of another one if its direction comes, counterclockwise, before the
opposite direction. -/
theorem complexDet_pos {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : sbtw (u.arg : Real.Angle) v.arg (u.arg + Real.pi)) : 0 < complexDet u v := by
  have hp := Real.pi_pos
  obtain ⟨α, hα, h1, h2⟩ : ∃ α : ℝ, (v.arg : Real.Angle) = u.arg + (α : ℝ) ∧ -Real.pi < α ∧
      α ≤ Real.pi := ⟨((v.arg : Real.Angle) - u.arg).toReal,
    by rw [Real.Angle.coe_toReal, add_sub_cancel], Real.Angle.neg_pi_lt_toReal _,
    Real.Angle.toReal_le_pi _⟩
  rw [complexDet_eq, hα, add_sub_cancel_left, Real.Angle.sin_coe]
  rw [hα] at h
  refine mul_pos (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv)) ?_
  rcases h2.lt_or_eq with h2 | h2
  · refine Real.sin_pos_of_pos_of_lt_pi (lt_of_not_ge fun h0 => ?_) h2
    rcases h0.lt_or_eq with h0 | h0
    · have h3 := sbtw_add_angle (u.arg : Real.Angle) hp (β := α + 2 * Real.pi) (by linarith)
        (by linarith)
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero] at h3
      exact h.not_sbtw h3.cyclic_left
    · rw [h0, Real.Angle.coe_zero, add_zero] at h
      exact sbtw_irrefl_left h
  · rw [h2] at h
    exact (sbtw_irrefl_right h).elim

/-- The arcs of a plane realisation form a plane drawing whose curves are a generic immersion. -/
theorem exists_planeDrawing {D : UnorientedDiagram} (R : D.PlaneRealisation) :
    ∃ P : CombinatorialMap.PlaneDrawing (codeMap D), P.IsGenericImmersion ∧ P.point = R.point ∧
      ∀ x t, P.arc x t = R.arc x t := by
  let a : ∀ x : Fin D.numCrossings × Fin 4, Path (R.point x.1) (R.point (D.edge x).1) := fun x =>
    { toFun t := R.arc x t
      continuous_toFun := (R.contDiff x).continuous.comp continuous_subtype_val
      source' := R.arc_zero x
      target' := R.arc_one x }
  have ha x : EqOn (a x).extend (R.arc x) I := fun t ht => (a x).extend_apply ht
  have hd x (t : ℝ) (ht : t ∈ I) : derivWithin (a x).extend I t = deriv (R.arc x) t :=
    (derivWithin_congr (ha x) (ha x ht)).trans ((R.hasDerivAt_arc x t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht))
  have h0 x : initialDirection (a x) = (deriv (R.arc x) 0).arg := by
    rw [initialDirection, hd x 0 ⟨le_rfl, zero_le_one⟩]
  have h2 (c : Fin D.numCrossings) (s : Fin 4) :
      initialDirection (a (c, s + 2)) = initialDirection (a (c, s)) + Real.pi := by
    obtain ⟨r, hr, h⟩ := R.opposite c s
    rw [h0, h0, h, Complex.arg_neg_coe_angle (smul_ne_zero hr.ne' (R.deriv_ne_zero _ _)),
      Complex.real_smul, Complex.arg_real_mul _ hr]
  have h3 (c : Fin D.numCrossings) (s s' : Fin 4) (h : s' ≠ s) (h' : s' ≠ s + 1) :
      sbtw (initialDirection (a (c, s))) (initialDirection (a (c, s + 1)))
        (initialDirection (a (c, s'))) := by
    obtain ⟨α, hα, hα', h1⟩ := exists_arg_eq_add (R.det_pos c s)
    rw [← h0, ← h0] at h1
    obtain rfl | rfl : s' = s + 2 ∨ s' = s + 1 + 2 := by
      clear * - h h'
      revert s s'
      decide
    · rw [h2, h1]
      exact sbtw_add_angle _ hα hα' (by linarith)
    · rw [h2, h1, add_assoc, ← Real.Angle.coe_add]
      exact sbtw_add_angle _ hα (by linarith [Real.pi_pos]) (by linarith)
  refine ⟨{
    point := R.point
    arc := a
    point_injective := R.point_injective
    arc_flip x t := R.arc_edge x t
    eq_or_eq_flip x y s t hs hs' h := ?_
    contDiffOn x := (R.contDiff x).contDiffOn.congr (ha x)
    derivWithin_ne_zero x t ht := hd x t ht ▸ R.deriv_ne_zero x t
    eq_of_initialDirection_eq := ?_
    sbtw_rot := ?_ }, fun x => ?_, rfl, fun _ _ => rfl⟩
  · rcases R.meet x y s t ⟨s.2.1.lt_of_ne fun e => hs (Subtype.ext e.symm),
      s.2.2.lt_of_ne fun e => hs' (Subtype.ext e)⟩ t.2 h with ⟨h1, h4⟩ | ⟨h1, h4⟩
    exacts [Or.inl ⟨h1, Subtype.ext h4⟩, Or.inr ⟨h1, Subtype.ext h4⟩]
  · rintro ⟨c, s⟩ ⟨c', s'⟩ (rfl : c' = c)
      (h : initialDirection (a (c', s')) = initialDirection (a (c', s)))
    by_contra hne
    have hs : s' ≠ s := fun e => hne (Prod.ext rfl e)
    by_cases h' : s' = s + 1
    · subst h'
      have := h3 c' s (s + 2) (by clear * -; revert s; decide) (by clear * -; revert s; decide)
      rw [← h] at this
      exact sbtw_irrefl_left this
    · have := h3 c' s s' hs h'
      rw [h] at this
      exact sbtw_irrefl_left_right this
  · rintro ⟨c, s⟩ ⟨c', s'⟩ (rfl : c' = c) h h'
    exact h3 c' s s' (fun e => h (Prod.ext rfl e)) fun e => h' (Prod.ext rfl e)
  · rw [show (codeMap D).rot ((codeMap D).rot x) = (x.1, x.2 + 2) from
      Prod.ext rfl (add_assoc x.2 1 1)]
    exact h2 x.1 x.2

/-- A continuously differentiable arc on `[0, 1]` extends to the real line, with constant velocity
before `0` and after `1`. -/
theorem exists_extension {γ : ℝ → ℂ} (h : ContDiffOn ℝ 1 γ I) :
    ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ EqOn f γ I ∧
      ∀ t, deriv f t = derivWithin γ I (projIcc 0 1 zero_le_one t) := by
  set g : ℝ → ℂ := fun t => derivWithin γ I (projIcc 0 1 zero_le_one t)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.1
    (h.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).comp continuous_projIcc
  have hf t : HasDerivAt (fun t => γ 0 + ∫ u in (0 : ℝ)..t, g u) (g t) t :=
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hf' := fun t => (hf t).deriv
  refine ⟨_, contDiff_one_iff_deriv.2 ⟨fun t => (hf t).differentiableAt, ?_⟩, ?_, hf'⟩
  · rwa [funext hf']
  · refine eq_of_derivWithin_eq (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
      (h.differentiableOn one_ne_zero) (fun t ht => ?_) (by simp)
    rw [(hf t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1, ht.2.le⟩)]
    exact congrArg (fun s : I => derivWithin γ I s) (projIcc_of_mem zero_le_one ⟨ht.1, ht.2.le⟩)

/-- The arcs of a plane drawing whose curves are a generic immersion form a plane realisation. -/
theorem exists_planeRealisation {D : UnorientedDiagram}
    (P : CombinatorialMap.PlaneDrawing (codeMap D)) (hP : P.IsGenericImmersion) :
    ∃ R : D.PlaneRealisation, R.point = P.point ∧ ∀ x (t : I), R.arc x t = P.arc x t := by
  choose f hf hf' hd using fun x => exists_extension (P.contDiffOn x)
  have h0 x (t : I) : f x t = P.arc x t := (hf' x t.2).trans ((P.arc x).extend_apply t.2)
  have hne x t : deriv (f x) t ≠ 0 := by
    rw [hd]
    exact P.derivWithin_ne_zero x _ (Subtype.property _)
  have h1 x : ((deriv (f x) 0).arg : Real.Angle) = initialDirection (P.arc x) := by
    rw [initialDirection, hd, projIcc_left]
  have h2 (c : Fin D.numCrossings) (s : Fin 4) : initialDirection (P.arc (c, s + 2)) =
      initialDirection (P.arc (c, s)) + Real.pi := by
    have := hP (c, s)
    rwa [show (codeMap D).rot ((codeMap D).rot (c, s)) = (c, s + 2) from
      Prod.ext rfl (add_assoc s 1 1)] at this
  refine ⟨{
    point := P.point
    arc := f
    contDiff := hf
    deriv_ne_zero := hne
    arc_zero x := (h0 x 0).trans (P.arc x).source
    arc_edge x t := ?_
    det_pos c s := ?_
    opposite c s := ?_
    point_injective := P.point_injective
    meet x y t u ht hu h := ?_ }, rfl, h0⟩
  · have h3 t : deriv (f (D.edge x)) t = -deriv (f x) (1 - t) := by
      have e : EqOn (P.arc (D.edge x)).extend (fun s => (P.arc x).extend (1 - s)) I := fun s hs =>
        ((P.arc (D.edge x)).extend_apply hs).trans ((P.arc_flip x ⟨s, hs⟩).trans
          ((P.arc x).extend_apply (σ ⟨s, hs⟩).2).symm)
      rw [hd, hd, derivWithin_congr e (e (Subtype.property _)), derivWithin_comp_const_sub,
        show (1 : ℝ) +ᵥ -I = I by simp, ← unitInterval.symm_projIcc, unitInterval.coe_symm_eq]
    have h4 y t : DifferentiableAt ℝ (f y) t := (hf y).differentiable one_ne_zero t
    have h5 t : DifferentiableAt ℝ (fun t => f x (1 - t)) t :=
      (h4 x _).comp t (differentiableAt_id.const_sub 1)
    have h6 := is_const_of_deriv_eq_zero (f := fun t => f (D.edge x) t - f x (1 - t))
      (fun t => (h4 _ t).sub (h5 t))
      (fun t => by rw [deriv_fun_sub (h4 _ t) (h5 t), deriv_comp_const_sub, h3, sub_self]) t 0
    have h7 : f (D.edge x) 0 = f x (1 - 0) := by
      rw [sub_zero]
      exact (h0 (D.edge x) 0).trans ((P.arc (D.edge x)).source.trans
        ((P.arc x).target.symm.trans (h0 x 1).symm))
    exact sub_eq_zero.1 (h6.trans (sub_eq_zero.2 h7))
  · refine complexDet_pos (hne _ _) (hne _ _) ?_
    rw [h1, h1, ← h2]
    exact P.sbtw_rot (c, s) (c, s + 2) rfl
      (fun e => absurd (add_eq_left.1 (congrArg Prod.snd e : s + 2 = s)) (by decide))
      fun e => absurd (add_left_cancel (congrArg Prod.snd e : s + 2 = s + 1)) (by decide)
  · have h3 := h2 c s
    rw [← h1, ← h1, ← Complex.arg_neg_coe_angle (hne _ _), Complex.arg_coe_angle_eq_iff, eq_comm,
      Complex.arg_eq_arg_iff (neg_ne_zero.2 (hne _ _)) (hne _ _), norm_neg] at h3
    refine ⟨‖deriv (f (c, s + 2)) 0‖ / ‖deriv (f (c, s)) 0‖,
      div_pos (norm_pos_iff.2 (hne _ _)) (norm_pos_iff.2 (hne _ _)), ?_⟩
    rw [← smul_neg, Complex.real_smul, Complex.ofReal_div, h3]
  · have ht' : t ∈ I := Ioo_subset_Icc_self ht
    have h3 := P.eq_or_eq_flip x y ⟨t, ht'⟩ ⟨u, hu⟩ (fun e => ht.1.ne' (congrArg Subtype.val e))
      (fun e => ht.2.ne (congrArg Subtype.val e)) ((h0 x ⟨t, ht'⟩).symm.trans
        (h.trans (h0 y ⟨u, hu⟩)))
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [Or.inl ⟨h3, congrArg Subtype.val h4⟩, Or.inr ⟨h3, congrArg Subtype.val h4⟩]

/-- Points and arcs form a plane realisation of a code exactly when they form a plane drawing of its
combinatorial map whose curves are a generic immersion. -/
theorem exists_planeRealisation_iff (D : UnorientedDiagram) (p : Fin D.numCrossings → ℂ)
    (γ : Fin D.numCrossings × Fin 4 → I → ℂ) :
    (∃ R : D.PlaneRealisation, R.point = p ∧ ∀ x (t : I), R.arc x t = γ x t) ↔
      ∃ P : CombinatorialMap.PlaneDrawing (codeMap D),
        P.IsGenericImmersion ∧ P.point = p ∧ ∀ x t, P.arc x t = γ x t := by
  constructor
  · rintro ⟨R, rfl, h⟩
    obtain ⟨P, hP, h1, h2⟩ := exists_planeDrawing R
    exact ⟨P, hP, h1, fun x t => (h2 x t).trans (h x t)⟩
  · rintro ⟨P, hP, rfl, h⟩
    obtain ⟨R, h1, h2⟩ := exists_planeRealisation P hP
    exact ⟨R, h1, fun x t => (h2 x t).trans (h x t)⟩

end Published3.Links

end
