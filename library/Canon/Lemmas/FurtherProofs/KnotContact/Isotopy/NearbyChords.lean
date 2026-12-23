/-
Nondegenerate chords of knots and points near a given one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Stability
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily

/-!
# Nondegenerate chords are stable

The chords of the link of a knot and a point are the solutions of equations for the parameters of
their ends.  These are regular exactly at the nondegenerate chords.  So if knots and points
converge, their chords converge one by one to those of the limit.

## Main results

* `KnotContact.eventually_existsUnique_zero`: regular zeros are stable.
* `KnotContact.exists_tendsto_place`: chords converge to chords.
* `KnotContact.LinkChord.IsNondegenerate.eventually_existsUnique`: a nondegenerate chord is stable.
* `KnotContact.HasMorseLinkChords.eventually_exists_equiv`: nondegenerate chords are stable.
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace KnotContact

section Zeros

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a point where they tend to zero and their derivatives to an injective map, maps have
exactly one zero. -/
private theorem eventually_existsUnique {G : ℕ → E → E} {G' : ℕ → E → E →L[ℝ] E} {A : E →L[ℝ] E}
    {z₀ : E} (hA : Function.Injective A)
    (hd : ∀ᶠ x in atTop ×ˢ 𝓝 z₀, HasFDerivAt (G x.1) (G' x.1 x.2) x.2)
    (hlim : Tendsto (fun n => G n z₀) atTop (𝓝 0))
    (hlim' : Tendsto (fun x : ℕ × E => G' x.1 x.2) (atTop ×ˢ 𝓝 z₀) (𝓝 A)) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, (∃ z ∈ ball z₀ ε, G n z = 0) ∧
      ∀ z ∈ ball z₀ r, ∀ z' ∈ ball z₀ r, G n z = 0 → G n z' = 0 → z = z' := by
  let e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℝ] E) hA).toContinuousLinearEquiv
  rcases e.subsingleton_or_nnnorm_symm_pos with hE | hN
  · exact ⟨1, one_pos, fun ε hε => .of_forall fun n =>
      ⟨⟨z₀, mem_ball_self hε, Subsingleton.elim _ _⟩, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩⟩
  set N := ‖(e.symm : E →L[ℝ] E)‖₊
  have hc : 0 < N⁻¹ / 2 := half_pos (inv_pos.2 hN)
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1
    (hd.and (hlim'.eventually (closedBall_mem_nhds A (NNReal.coe_pos.2 hc))))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  refine ⟨r, hr, fun ε hε => ?_⟩
  have hρ : 0 < min (ε / 2) (r / 2) := lt_min (half_pos hε) (half_pos hr)
  filter_upwards [ha, hlim.eventually (ball_mem_nhds 0 (mul_pos (NNReal.coe_pos.2 hc) hρ))]
    with n hn h0
  have happ : ApproximatesLinearOn (G n) (e : E →L[ℝ] E) (ball z₀ r) (N⁻¹ / 2) :=
    fun z hz z' hz' => (convex_ball z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun w hw => (h hn (hb w hw)).1.hasFDerivWithinAt)
      (fun w hw => mem_closedBall_iff_norm.1 (h hn (hb w hw)).2) hz' hz
  refine ⟨?_, fun z hz z' hz' h1 h2 => happ.injOn (Or.inr (half_lt_self (inv_pos.2 hN)))
    hz hz' (h1.trans h2.symm)⟩
  obtain ⟨z, hz, h1⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse
    e.toNonlinearRightInverse hρ.le
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr))) (a := 0) (by
      rw [mem_closedBall, dist_comm]
      refine (mem_ball.1 h0).le.trans_eq ?_
      change _ = ((N : ℝ)⁻¹ - _) * _
      push_cast
      ring)
  exact ⟨z, closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)) hz, h1⟩

/-- Near a regular zero of the limit, maps that converge with their derivatives have exactly one
zero, and these zeros converge. -/
theorem eventually_existsUnique_zero {G : ℕ → E → E} {G₀ : E → E} {z₀ : E} {V : Set E}
    (hV : V ∈ 𝓝 z₀) (hG : ∀ n, ContDiffOn ℝ 1 (G n) V) (hG₀ : ContDiffOn ℝ 1 G₀ V) (h₀ : G₀ z₀ = 0)
    (hreg : Function.Injective (fderiv ℝ G₀ z₀)) (hlim : TendstoUniformlyOn G G₀ atTop V)
    (hlim' : TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ G₀) atTop V) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, (∃ z ∈ ball z₀ ε, G n z = 0) ∧
      ∀ z ∈ ball z₀ r, ∀ z' ∈ ball z₀ r, G n z = 0 → G n z' = 0 → z = z' := by
  refine eventually_existsUnique (G' := fun n => fderiv ℝ (G n)) hreg ?_
    (h₀ ▸ hlim.tendsto_at (mem_of_mem_nhds hV)) ?_
  · exact tendsto_snd.eventually (eventually_eventually_nhds.2 hV) |>.mono fun x hx =>
      (((hG x.1).contDiffAt hx).differentiableAt one_ne_zero).hasFDerivAt
  · exact tendsto_comp_of_locally_uniform_limit (F := fun x : ℕ × E => fderiv ℝ (G x.1))
      ((hG₀.contDiffAt hV).continuousAt_fderiv one_ne_zero) tendsto_snd
      fun u hu => ⟨V, hV, tendsto_fst.eventually (hlim' u hu)⟩

end Zeros

section Parameters

variable {K : SpaceKnot} {p : Space} {b b' : Bool} {z : ℝ × ℝ}

/-- The curve on which an end of a chord lies: the knot, or the constant curve at the point. -/
private def endCurve (K : SpaceKnot) (p : Space) (b : Bool) : ℝ → Space :=
  bif b then K 0 else fun _ => p

/-- The jets of the two curves at two parameters. -/
private def endJets (K : SpaceKnot) (p : Space) (b b' : Bool) (z : ℝ × ℝ) :
    (Fin 3 → Space) × (Fin 3 → Space) :=
  (jet (endCurve K p b) z.1, jet (endCurve K p b') z.2)

/-- The equations for the parameters of the ends of a chord.  An end at the point has the parameter
zero. -/
private def endEquations (K : SpaceKnot) (p : Space) (b b' : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  (flatMap (endJets K p b b' z)).1 + (cond b 0 1 * z.1, cond b' 0 1 * z.2)

/-- The derivative of the equations in terms of the jets. -/
private def endDerivative (b b' : Bool) (x : (Fin 3 → Space) × (Fin 3 → Space)) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let i := ContinuousLinearMap.inl ℝ ℝ ℝ
  let j := ContinuousLinearMap.inr ℝ ℝ ℝ
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((flatMap x).2.1 + cond b 0 1) • i.comp f - ⟪x.1 1, x.2 1⟫ • i.comp g +
    ⟪x.1 1, x.2 1⟫ • j.comp f + (cond b' 0 1 - (flatMap x).2.2) • j.comp g

/-- The determinant of the derivative of the equations. -/
private def endDet (b b' : Bool) (x : (Fin 3 → Space) × (Fin 3 → Space)) : ℝ :=
  ((flatMap x).2.1 + cond b 0 1) * (cond b' 0 1 - (flatMap x).2.2) + ⟪x.1 1, x.2 1⟫ ^ 2

private theorem continuous_flatMap : Continuous flatMap := by
  unfold flatMap
  fun_prop

private theorem continuous_endDerivative : Continuous (endDerivative b b') := by
  unfold endDerivative flatMap
  fun_prop

private theorem contDiff_endCurve : ContDiff ℝ 2 (endCurve K p b) := by
  cases b
  · exact contDiff_const
  · exact (K.contDiff 0).of_le ENat.LEInfty.out

private theorem hasFDerivAt_endEquations :
    HasFDerivAt (endEquations K p b b') (endDerivative b b' (endJets K p b b' z)) z := by
  have h1 (b : Bool) (x : ℝ) : HasFDerivAt (endCurve K p b) _ x :=
    (contDiff_endCurve.differentiable two_ne_zero x).hasDerivAt.hasFDerivAt
  have h2 (b : Bool) (x : ℝ) : HasFDerivAt (deriv (endCurve K p b)) _ x :=
    (contDiff_endCurve.differentiable_deriv_two x).hasDerivAt.hasFDerivAt
  have h3 := ((h1 b z.1).comp z hasFDerivAt_fst).sub ((h1 b' z.2).comp z hasFDerivAt_snd)
  refine (((h3.inner ℝ ((h2 b z.1).comp z hasFDerivAt_fst)).prodMk
    (h3.inner ℝ ((h2 b' z.2).comp z hasFDerivAt_snd))).add
      ((hasFDerivAt_fst.const_mul _).prodMk (hasFDerivAt_snd.const_mul _))).congr_fderiv ?_
  ext <;> simp [endDerivative, endJets, flatMap, jet, inner_sub_left, real_inner_comm] <;> ring

private theorem injective_endDerivative {x : (Fin 3 → Space) × (Fin 3 → Space)}
    (h : endDet b b' x ≠ 0) : Function.Injective (endDerivative b b' x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp [endDerivative] at h1 h2
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_left h) ((mul_eq_zero.1 ?_).resolve_left h) <;>
    rw [endDet]
  · linear_combination (cond b' 0 1 - (flatMap x).2.2) * h1 + ⟪x.1 1, x.2 1⟫ * h2
  · linear_combination ((flatMap x).2.1 + cond b 0 1) * h2 - ⟪x.1 1, x.2 1⟫ * h1

/-- The chord has its ends on the curves `b` and `b'` at the parameters `z`. -/
private structure HasParameters (c : LinkChord K p) (b b' : Bool) (z : ℝ × ℝ) : Prop where
  eq : endEquations K p b b' z = 0
  start : endCurve K p b z.1 = c.start.1
  finish : endCurve K p b' z.2 = c.finish.1

private theorem exists_end {y : Phase} (hy : y ∈ unitConormal K ∪ unitFibre p) :
    ∃ b, ∃ s ∈ Icc 0 (2 * Real.pi), endCurve K p b s = y.1 ∧
      ⟪y.2, deriv (endCurve K p b) s⟫ = 0 ∧ cond b 0 1 * s = 0 := by
  obtain ⟨s, hs, -, h⟩ | hy := hy
  · obtain ⟨s', hs', h1, h2⟩ := exists_mem_Icc_eq K s
    exact ⟨true, s', hs', h1.symm.trans hs, (congrArg (inner ℝ y.2) h2).symm.trans h, zero_mul _⟩
  · exact ⟨false, 0, ⟨le_rfl, Real.two_pi_pos.le⟩, hy.1.symm, by simp [endCurve], mul_zero _⟩

private theorem mem_link {y : Phase} {s : ℝ} (h : ‖y.2‖ = 1) (hy : endCurve K p b s = y.1)
    (h0 : ⟪y.2, deriv (endCurve K p b) s⟫ = 0) : y ∈ unitConormal K ∪ unitFibre p := by
  cases b
  · exact Or.inr ⟨hy.symm, h⟩
  · exact Or.inl ⟨s, hy, h, h0⟩

private theorem norm_start (c : LinkChord K p) : ‖c.start.2‖ = 1 :=
  c.start_mem.elim (fun ⟨_, _, h, _⟩ => h) And.right

/-- The start and the length of the chord with given ends. -/
private def placeOf (x : Space × Space) : Phase × ℝ :=
  ((x.1, ‖x.2 - x.1‖⁻¹ • (x.2 - x.1)), ‖x.2 - x.1‖)

/-- The start and the length of a chord. -/
def LinkChord.place (c : LinkChord K p) : Phase × ℝ :=
  (c.start, c.length)

theorem LinkChord.place_injective : Function.Injective (place (K := K) (p := p)) := fun _ _ h =>
  LinkChord.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem placeOf_eq (c : LinkChord K p) : placeOf (c.start.1, c.finish.1) = c.place := by
  have h1 : c.finish.1 - c.start.1 = c.length • c.start.2 := add_sub_cancel_left _ _
  have h2 : ‖c.finish.1 - c.start.1‖ = c.length := by
    rw [h1, norm_smul, norm_start, mul_one, Real.norm_of_nonneg c.length_pos.le]
  simp only [placeOf, LinkChord.place, h2]
  rw [h1, inv_smul_smul₀ c.length_pos.ne']

/-- Every chord has parameters in one period. -/
private theorem exists_hasParameters (c : LinkChord K p) :
    ∃ b b', ∃ z ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi), HasParameters c b b' z := by
  obtain ⟨b, s, hs, h1, h2, h3⟩ := exists_end c.start_mem
  obtain ⟨b', t, ht, h4, h5, h6⟩ := exists_end c.finish_mem
  have h0 : endCurve K p b s - endCurve K p b' t = -(c.length • c.start.2) := by
    rw [h1, h4]
    exact sub_add_cancel_left _ _
  refine ⟨b, b', (s, t), ⟨hs, ht⟩, Prod.ext ?_ ?_, h1, h4⟩
  · simp [endEquations, endJets, flatMap, jet, h0, h2, h3, inner_smul_left]
  · change ⟪c.start.2, _⟫ = 0 at h5
    simp [endEquations, endJets, flatMap, jet, h0, h5, h6, inner_smul_left]

private theorem inner_eq_zero (h : endEquations K p b b' z = 0) :
    ⟪endCurve K p b z.1 - endCurve K p b' z.2, deriv (endCurve K p b) z.1⟫ = 0 ∧
      ⟪endCurve K p b z.1 - endCurve K p b' z.2, deriv (endCurve K p b') z.2⟫ = 0 ∧
        cond b 0 1 * z.1 = 0 ∧ cond b' 0 1 * z.2 = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [endEquations, endJets, flatMap, jet] at h1 h2
  cases b <;> cases b' <;> simp_all [endCurve]

/-- Solutions of the equations are parameters of chords. -/
private theorem exists_linkChord (h : endEquations K p b b' z = 0)
    (hne : endCurve K p b z.1 ≠ endCurve K p b' z.2) :
    ∃ c : LinkChord K p, HasParameters c b b' z := by
  obtain ⟨h1, h2, -⟩ := inner_eq_zero h
  set x := endCurve K p b z.1
  set y := endCurve K p b' z.2
  have h0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have h3 : ‖‖y - x‖⁻¹ • (y - x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have h4 : x + ‖y - x‖ • ‖y - x‖⁻¹ • (y - x) = y := by
    rw [smul_inv_smul₀ h0.ne', add_sub_cancel]
  have h5 (v : Space) (hv : ⟪x - y, v⟫ = 0) : ⟪‖y - x‖⁻¹ • (y - x), v⟫ = 0 := by
    rw [← neg_sub x, real_inner_smul_left, inner_neg_left, hv, neg_zero, mul_zero]
  exact ⟨⟨(x, ‖y - x‖⁻¹ • (y - x)), ‖y - x‖, h0, mem_link h3 rfl (h5 _ h1),
    mem_link h3 h4.symm (h5 _ h2)⟩, h, rfl, h4.symm⟩

/-- Parameters of the same chord differ by periods. -/
private theorem exists_shift {s s' : ℝ} (h : endCurve K p b s = endCurve K p b s')
    (hs : cond b 0 1 * s = 0) (hs' : cond b 0 1 * s' = 0) :
    ∃ w : ℝ, s' + w = s ∧ ∀ (K : SpaceKnot) (p : Space) (r : ℝ),
      jet (endCurve K p b) (r + w) = jet (endCurve K p b) r ∧
        cond b 0 1 * (r + w) = (cond b 0 1 * r : ℝ) := by
  cases b
  · refine ⟨0, ?_, fun K p r => by simp⟩
    rw [show s' = 0 by simpa using hs', show s = 0 by simpa using hs, add_zero]
  · obtain ⟨-, k, hk⟩ := K.injective h
    exact ⟨k * (2 * Real.pi), by rw [← hk]; ring, fun K p r =>
      ⟨jet_add_int_mul K r k, by simp⟩⟩

private theorem mem_iff {y : Phase} {s : ℝ} (hp : ∀ s, K 0 s ≠ p)
    (hy : y ∈ unitConormal K ∪ unitFibre p) (h : endCurve K p b s = y.1) :
    (y ∈ unitConormal K ↔ b = true) ∧ (y ∈ unitFibre p ↔ b = false) := by
  cases b
  · have h1 : y ∉ unitConormal K := fun ⟨t, ht, _⟩ => hp t (ht.trans h.symm)
    simp [h1, hy.resolve_left h1]
  · have h1 : y ∉ unitFibre p := fun hy => hp s (h.trans hy.1)
    simp [h1, hy.resolve_right h1]

/-- The degree of a chord in terms of the jets at its ends. -/
private def endDegree (b b' : Bool) (x : (Fin 3 → Space) × (Fin 3 → Space)) : ℕ :=
  match b, b' with
  | true, true => if 0 < endDet true true x then 1 else
    if (flatMap x).2.1 + (flatMap x).2.2 < 0 then 2 else 0
  | true, false => if endDet true false x < 0 then 2 else 1
  | false, b' => if 0 < endDet false b' x then 1 else 0

private theorem ends_ne (c : LinkChord K p) : c.start.1 ≠ c.finish.1 := fun h => by
  have h1 : c.length • c.start.2 = 0 := add_eq_left.1 h.symm
  have h2 := norm_start c
  rw [(smul_eq_zero.1 h1).resolve_left c.length_pos.ne', norm_zero] at h2
  exact zero_ne_one h2

private theorem HasParameters.placeOf_eq {c : LinkChord K p} (h : HasParameters c b b' z) :
    placeOf (endCurve K p b z.1, endCurve K p b' z.2) = c.place := by
  rw [h.start, h.finish, KnotContact.placeOf_eq]

private theorem HasParameters.ne {c : LinkChord K p} (h : HasParameters c b b' z) :
    endCurve K p b z.1 ≠ endCurve K p b' z.2 := fun he =>
  ends_ne c (h.start.symm.trans (he.trans h.finish))

private theorem footHessian_eq (s : ℝ) :
    footHessian K p (K 0 s) = (footMap (jet (K 0) s, p)).2 := by
  rw [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2]
  rfl

private theorem hessian_eq {c : ReebChord K} (hs : K 0 z.1 = c.start.1)
    (ht : K 0 z.2 = c.finish.1) :
    c.hessian = !![(flatMap (endJets K p true true z)).2.1, -⟪deriv (K 0) z.1, deriv (K 0) z.2⟫;
      -⟪deriv (K 0) z.1, deriv (K 0) z.2⟫, (flatMap (endJets K p true true z)).2.2] := by
  rw [ReebChord.hessian, ← hs, ← ht]
  simp only [deriv_parameter]
  rfl

/-- The equations are regular exactly at the nondegenerate chords. -/
private theorem HasParameters.isNondegenerate_iff {c : LinkChord K p} (h : HasParameters c b b' z)
    (hp : ∀ s, K 0 s ≠ p) : c.IsNondegenerate ↔ endDet b b' (endJets K p b b' z) ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_iff hp c.start_mem h.start
  obtain ⟨h3, h4⟩ : (c.finish ∈ unitConormal K ↔ b' = true) ∧
      (c.finish ∈ unitFibre p ↔ b' = false) := mem_iff hp c.finish_mem h.finish
  have hs := h.start
  have ht := h.finish
  unfold LinkChord.IsNondegenerate
  cases b <;> cases b'
  · exact (ends_ne c (hs.symm.trans ht)).elim
  · have e1 : ¬ c.IsPure := fun h => by simpa using h1.1 h.1
    have e2 : c.IsToKnot := ⟨h2.2 rfl, h3.2 rfl⟩
    have e3 : ¬ c.IsFromKnot := fun h => by simpa using h1.1 h.1
    simp only [e1, e2, e3, IsEmpty.forall_iff, true_and, forall_const, and_true, ← ht]
    change footHessian K p (K 0 z.2) ≠ 0 ↔ _
    rw [footHessian_eq]
    refine not_congr ?_
    simp only [footMap, endDet, endJets, flatMap, jet, endCurve, inner_sub_left]
    simp
    constructor <;> intro h <;> linarith
  · have e1 : ¬ c.IsPure := fun h => by simpa using h3.1 h.2
    have e2 : ¬ c.IsToKnot := fun h => by simpa using h3.1 h.2
    have e3 : c.IsFromKnot := ⟨h1.2 rfl, h4.2 rfl⟩
    simp only [e1, e2, e3, IsEmpty.forall_iff, true_and, forall_const, ← hs]
    change footHessian K p (K 0 z.1) ≠ 0 ↔ _
    rw [footHessian_eq]
    simp [footMap, endDet, endJets, flatMap, jet, endCurve]
  · have e1 : c.IsPure := ⟨h1.2 rfl, h3.2 rfl⟩
    have e2 : ¬ c.IsToKnot := fun h => by simpa using h2.1 h.1
    have e3 : ¬ c.IsFromKnot := fun h => by simpa using h4.1 h.2
    rw [forall_prop_of_true e1, hessian_eq (c := c.toReebChord e1) (p := p) hs ht,
      Matrix.det_fin_two_of]
    simp only [e2, e3, IsEmpty.forall_iff, and_true]
    refine not_congr ?_
    simp only [endDet, endJets, jet, endCurve, cond_true]
    simp
    constructor <;> intro h <;> linarith

/-- The chords of a link are nondegenerate if each of them is. -/
theorem hasMorseLinkChords_iff_forall : HasMorseLinkChords K p ↔
    (∀ s, K 0 s ≠ p) ∧ ∀ c : LinkChord K p, c.IsNondegenerate := by
  refine ⟨fun h => ⟨h.notMem, h.isNondegenerate⟩, fun ⟨hp, h⟩ => ⟨hp, fun c => ?_, fun s hs => ?_⟩⟩
  · exact (h ⟨c.start, c.length, c.length_pos, Or.inl c.start_mem, Or.inl c.finish_mem⟩).1
      ⟨c.start_mem, c.finish_mem⟩
  · obtain ⟨c, hc⟩ := exists_linkChord (K := K) (p := p) (b := true) (b' := false) (z := (s, 0))
      (by simpa [endEquations, endJets, flatMap, jet, endCurve] using hs) (hp s)
    have h1 := (h c).2.2 ⟨(mem_iff hp c.start_mem hc.start).1.2 rfl,
      (mem_iff hp c.finish_mem hc.finish).2.2 rfl⟩
    rwa [← hc.start] at h1

/-- Two chords, also of different links, go from the same component to the same one. -/
def LinkChord.IsLike {K K' : SpaceKnot} {p p' : Space} (x : LinkChord K p) (c : LinkChord K' p') :
    Prop :=
  (x.IsPure ↔ c.IsPure) ∧ (x.IsToKnot ↔ c.IsToKnot) ∧ (x.IsFromKnot ↔ c.IsFromKnot)

private theorem HasParameters.isLike {K' : SpaceKnot} {p' : Space} {x : LinkChord K p}
    {c : LinkChord K' p'} {z' : ℝ × ℝ} (hx : HasParameters x b b' z) (hp : ∀ s, K 0 s ≠ p)
    (hc : HasParameters c b b' z') (hp' : ∀ s, K' 0 s ≠ p') : x.IsLike c := by
  obtain ⟨h1, h2⟩ := mem_iff hp x.start_mem hx.start
  obtain ⟨h3, h4⟩ := mem_iff hp x.finish_mem hx.finish
  obtain ⟨h5, h6⟩ := mem_iff hp' c.start_mem hc.start
  obtain ⟨h7, h8⟩ := mem_iff hp' c.finish_mem hc.finish
  exact ⟨and_congr (h1.trans h5.symm) (h3.trans h7.symm),
    and_congr (h2.trans h6.symm) (h3.trans h7.symm),
    and_congr (h1.trans h5.symm) (h4.trans h8.symm)⟩

private theorem degree_eq {c : LinkChord K p} (h : HasParameters c b b' z)
    (hp : ∀ s, K 0 s ≠ p) : c.degree = endDegree b b' (endJets K p b b' z) := by
  obtain ⟨h1, h2⟩ := mem_iff hp c.start_mem h.start
  obtain ⟨h3, h4⟩ : (c.finish ∈ unitConormal K ↔ b' = true) ∧
      (c.finish ∈ unitFibre p ↔ b' = false) := mem_iff hp c.finish_mem h.finish
  have hs := h.start
  have ht := h.finish
  unfold LinkChord.degree
  cases b <;> cases b'
  · exact (ends_ne c (hs.symm.trans ht)).elim
  · rw [dif_neg fun h => by simpa using h1.1 h.1, if_neg fun h => by simpa using h1.1 h.1, ← ht]
    change (if footHessian K p (K 0 z.2) < 0 then 1 else 0) = if _ then 1 else 0
    refine if_congr ?_ rfl rfl
    rw [footHessian_eq]
    simp only [footMap, endDet, endJets, flatMap, jet, endCurve, inner_sub_left]
    simp
    constructor <;> intro h <;> linarith
  · rw [dif_neg fun h => by simpa using h3.1 h.2, if_pos ⟨h1.2 rfl, h4.2 rfl⟩, ← hs]
    change (if footHessian K p (K 0 z.1) < 0 then 2 else 1) = if _ then 2 else 1
    refine if_congr ?_ rfl rfl
    rw [footHessian_eq]
    simp [footMap, endDet, endJets, flatMap, jet, endCurve, inner_sub_left]
  · have hc : c.IsPure := ⟨h1.2 rfl, h3.2 rfl⟩
    rw [dif_pos hc, ReebChord.degree, hessian_eq (c := c.toReebChord hc) (p := p) hs ht,
      Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
    refine if_congr ?_ rfl rfl
    simp only [endDet, endJets, jet, endCurve, cond_true]
    simp
    constructor <;> intro h <;> linarith

/-- Near nondegenerate chords there are only nondegenerate ones, of the same degree. -/
private theorem eventually_endDegree_eq {ι : Type*} {l : Filter ι}
    {f : ι → (Fin 3 → Space) × (Fin 3 → Space)} {x : (Fin 3 → Space) × (Fin 3 → Space)}
    (hf : Tendsto f l (𝓝 x)) (hx : endDet b b' x ≠ 0) :
    ∀ᶠ i in l, endDet b b' (f i) ≠ 0 ∧ endDegree b b' (f i) = endDegree b b' x := by
  have key {a : ι → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (h0 : a₀ ≠ 0) :
      ∀ᶠ i in l, a i ≠ 0 ∧ (a i < 0 ↔ a₀ < 0) ∧ (0 < a i ↔ 0 < a₀) := by
    rcases h0.lt_or_gt with h0 | h0
    · filter_upwards [ha.eventually_lt_const h0] with i hi
      exact ⟨hi.ne, iff_of_true hi h0, iff_of_false hi.not_gt h0.not_gt⟩
    · filter_upwards [ha.eventually_const_lt h0] with i hi
      exact ⟨hi.ne', iff_of_false hi.not_gt h0.not_gt, iff_of_true hi h0⟩
  have h1 : Continuous fun x => endDet b b' x := by
    unfold endDet flatMap
    fun_prop
  have h2 : Continuous fun x => (flatMap x).2.1 + (flatMap x).2.2 := by
    unfold flatMap
    fun_prop
  have h3 := key ((h1.tendsto x).comp hf) hx
  cases b <;> cases b'
  · exact h3.mono fun i hi => ⟨hi.1, if_congr hi.2.2 rfl rfl⟩
  · exact h3.mono fun i hi => ⟨hi.1, if_congr hi.2.2 rfl rfl⟩
  · exact h3.mono fun i hi => ⟨hi.1, if_congr hi.2.1 rfl rfl⟩
  · by_cases h4 : 0 < endDet true true x
    · refine h3.mono fun i hi => ⟨hi.1, ?_⟩
      have := hi.2.2.2 h4
      simp_all [endDegree]
    · have h5 : (flatMap x).2.1 + (flatMap x).2.2 ≠ 0 := fun h0 => by
        simp only [endDet, cond_true] at h4 hx
        rw [add_eq_zero_iff_eq_neg.1 h0] at h4 hx
        refine h4 (lt_of_le_of_ne ?_ hx.symm)
        nlinarith [sq_nonneg (flatMap x).2.2, sq_nonneg ⟪x.1 1, x.2 1⟫]
      filter_upwards [h3, key ((h2.tendsto x).comp hf) h5] with i hi hi'
      exact ⟨hi.1, if_congr hi.2.2 rfl (if_congr hi'.2.1 rfl rfl)⟩

end Parameters

section Limits

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space} {ι : Type*}
  {ν : ι → ℕ} {b b' : Bool} {z : ι → ℝ × ℝ} {z₀ : ℝ × ℝ}

private theorem tendsto_endJets (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    {l : Filter ι} (hν : Tendsto ν l atTop) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => endJets (K (ν i)) (p (ν i)) b b' (z i)) l (𝓝 (endJets K₀ p₀ b b' z₀)) := by
  have key (b : Bool) {s : ι → ℝ} {s₀ : ℝ} (hs : Tendsto s l (𝓝 s₀)) :
      Tendsto (fun i => jet (endCurve (K (ν i)) (p (ν i)) b) (s i)) l
        (𝓝 (jet (endCurve K₀ p₀ b) s₀)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    cases b
    · fin_cases j
      · exact hp.comp hν
      · simpa [jet, endCurve] using tendsto_const_nhds
      · simpa [jet, endCurve] using tendsto_const_nhds
    · have h (m : ℕ) : Tendsto (fun i => iteratedDeriv m (K (ν i) 0) (s i)) l
          (𝓝 (iteratedDeriv m (K₀ 0) s₀)) :=
        TendstoUniformly.tendsto_comp (F := fun i => iteratedDeriv m (K (ν i) 0))
          (fun u hu => hν.eventually (hK m u hu))
          ((K₀.contDiff 0).continuous_iteratedDeriv m (mod_cast le_top)).continuousAt hs
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h0 h1 h2
      fin_cases j
      exacts [h0, h1, h2]
  exact (key b ((continuous_fst.tendsto _).comp hz)).prodMk_nhds
    (key b' ((continuous_snd.tendsto _).comp hz))

private theorem tendsto_endEquations (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    {l : Filter ι} (hν : Tendsto ν l atTop) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => endEquations (K (ν i)) (p (ν i)) b b' (z i)) l
      (𝓝 (endEquations K₀ p₀ b b' z₀)) := by
  have h : Continuous fun z : ℝ × ℝ => ((cond b 0 1 * z.1, cond b' 0 1 * z.2) : ℝ × ℝ) := by
    fun_prop
  exact (((continuous_fst.comp continuous_flatMap).tendsto _).comp
    (tendsto_endJets hK hp hν hz)).add ((h.tendsto _).comp hz)

private theorem eventually_ne (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) : ∀ᶠ n in atTop, ∀ s, K n 0 s ≠ p n := by
  have h1 := ((K₀.periodic 0).compact_of_continuous Real.two_pi_pos.ne' (K₀.contDiff 0).continuous)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl p₀ fun ⟨s, hs⟩ => h s hs
  filter_upwards [Metric.tendstoUniformly_iff.1 (hK 0) _ (half_pos hδ),
    hp.eventually (ball_mem_nhds _ (half_pos hδ))] with n hn hn' s hs
  simp only [iteratedDeriv_zero] at hn
  have h3 := hn s
  rw [hs] at h3
  have h4 : K₀ 0 s ∈ ball p₀ δ := mem_ball.2 (by
    linarith [dist_triangle (K₀ 0 s) (p n) p₀, mem_ball.1 hn'])
  exact h2 h4 ⟨s, rfl⟩

/-- Between the ends of a secant that is normal to a vector there is a tangent normal to it. -/
private theorem exists_inner_deriv_eq_zero {γ : ℝ → Space} (hγ : Differentiable ℝ γ) {s t : ℝ}
    {v : Space} (hst : s ≠ t) (h : ⟪γ s - γ t, v⟫ = 0) : ∃ r ∈ uIcc s t, ⟪deriv γ r, v⟫ = 0 := by
  have hd (r : ℝ) : HasDerivAt (fun r => ⟪γ r, v⟫) ⟪deriv γ r, v⟫ r := by
    simpa using (hγ r).hasDerivAt.inner ℝ (hasDerivAt_const r v)
  have hc := HasDerivAt.continuousOn (s := univ) fun r _ => hd r
  rw [inner_sub_left, sub_eq_zero] at h
  rcases hst.lt_or_gt with hlt | hlt
  · obtain ⟨r, hr, h0⟩ := exists_hasDerivAt_eq_zero hlt (hc.mono (subset_univ _)) h fun r _ => hd r
    exact ⟨r, Icc_subset_uIcc (Ioo_subset_Icc_self hr), h0⟩
  · obtain ⟨r, hr, h0⟩ := exists_hasDerivAt_eq_zero hlt (hc.mono (subset_univ _)) h.symm
      fun r _ => hd r
    exact ⟨r, Icc_subset_uIcc' (Ioo_subset_Icc_self hr), h0⟩

/-- The parameters of chords do not tend to those of one point of the knot. -/
private theorem endCurve_ne (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) {l : Filter ι} [l.NeBot] (hν : Tendsto ν l atTop)
    (hz : Tendsto z l (𝓝 z₀))
    (hc : ∀ᶠ i in l, ∃ c : LinkChord (K (ν i)) (p (ν i)), HasParameters c b b' (z i))
    (hb : cond b 0 1 * z₀.1 = 0) (hb' : cond b' 0 1 * z₀.2 = 0) :
    endCurve K₀ p₀ b z₀.1 ≠ endCurve K₀ p₀ b' z₀.2 := fun he => by
  cases b <;> cases b'
  · obtain ⟨i, c, hi⟩ := hc.exists
    exact ends_ne c (hi.start.symm.trans hi.finish)
  · exact h _ he.symm
  · exact h _ he
  obtain ⟨w, hw, hw'⟩ := exists_shift he hb hb'
  have h1 : ∀ᶠ i in l, ∃ r, r ∈ uIcc (z i).1 ((z i).2 + w) ∧
      ⟪deriv (K (ν i) 0) r, deriv (K (ν i) 0) (z i).1⟫ = 0 := by
    filter_upwards [hc] with i ⟨c, hi⟩
    have h2 : K (ν i) 0 ((z i).2 + w) = K (ν i) 0 (z i).2 :=
      congrFun (hw' (K (ν i)) (p (ν i)) _).1 0
    refine exists_inner_deriv_eq_zero (((K (ν i)).contDiff 0).differentiable (by simp))
      (fun h => ?_) ?_
    · exact ends_ne c (hi.start.symm.trans ((congrArg (K (ν i) 0) h).trans (h2.trans hi.finish)))
    · rw [h2]
      exact (inner_eq_zero hi.eq).1
  obtain ⟨r, h1⟩ := h1.choice
  have hs : Tendsto (fun i => (z i).1) l (𝓝 z₀.1) := (continuous_fst.tendsto _).comp hz
  have ht : Tendsto (fun i => (z i).2 + w) l (𝓝 z₀.1) :=
    hw ▸ ((continuous_snd.tendsto _).comp hz).add_const w
  have hr : Tendsto r l (𝓝 z₀.1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (min_self z₀.1 ▸ hs.min ht) (max_self z₀.1 ▸ hs.max ht) (h1.mono fun i hi => hi.1.1)
      (h1.mono fun i hi => hi.1.2)
  have h2 : Continuous fun x : (Fin 3 → Space) × (Fin 3 → Space) => ⟪x.1 1, x.2 1⟫ := by fun_prop
  have h3 := (h2.tendsto _).comp
    (tendsto_endJets (b := true) (b' := true) hK hp hν (hr.prodMk_nhds hs))
  exact K₀.deriv_ne_zero 0 z₀.1 (inner_self_eq_zero.1 (tendsto_nhds_unique h3
    ((tendsto_congr' (h1.mono fun i hi => hi.2)).2 tendsto_const_nhds)))

/-- Chords of the knots converge to chords of the limit, along ultrafilters. -/
private theorem exists_limit (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) {V : Ultrafilter ι} (hν : Tendsto ν V atTop)
    (c : ∀ i, LinkChord (K (ν i)) (p (ν i))) :
    ∃ (c₀ : LinkChord K₀ p₀) (b b' : Bool) (z₀ : ℝ × ℝ) (z : ι → ℝ × ℝ),
      HasParameters c₀ b b' z₀ ∧ Tendsto z V (𝓝 z₀) ∧
        ∀ᶠ i in (V : Filter ι), HasParameters (c i) b b' (z i) := by
  choose b b' z hz hc using fun i => exists_hasParameters (c i)
  have hb (b : ι → Bool) : ∃ b₀, ∀ᶠ i in (V : Filter ι), b i = b₀ := by
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (V : Filter ι)) fun i =>
      (b i).eq_false_or_eq_true) with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨b₀, hb₀⟩ := hb b
  obtain ⟨b₁, hb₁⟩ := hb b'
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_Icc.prod isCompact_Icc).ultrafilter_le_nhds' (V.map z)
    (Ultrafilter.mem_map.2 (Eventually.of_forall hz))
  have hz₀ : Tendsto z V (𝓝 z₀) := hz₀
  have hc : ∀ᶠ i in (V : Filter ι), HasParameters (c i) b₀ b₁ (z i) := by
    filter_upwards [hb₀, hb₁] with i h0 h1 using h0 ▸ h1 ▸ hc i
  have h0 : endEquations K₀ p₀ b₀ b₁ z₀ = 0 :=
    tendsto_nhds_unique (tendsto_endEquations hK hp hν hz₀)
      ((tendsto_congr' (hc.mono fun i hi => hi.eq)).2 tendsto_const_nhds)
  obtain ⟨c₀, hc₀⟩ := exists_linkChord h0 (endCurve_ne hK hp h hν hz₀
    (hc.mono fun i hi => ⟨c i, hi⟩) (inner_eq_zero h0).2.2.1 (inner_eq_zero h0).2.2.2)
  exact ⟨c₀, b₀, b₁, z₀, z, hc₀, hz₀, hc⟩

/-- The segment between the ends depends continuously on the parameters. -/
private theorem tendsto_placeOf (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    {l : Filter ι} (hν : Tendsto ν l atTop) (hz : Tendsto z l (𝓝 z₀))
    (hne : endCurve K₀ p₀ b z₀.1 ≠ endCurve K₀ p₀ b' z₀.2) :
    Tendsto (fun i => placeOf (endCurve (K (ν i)) (p (ν i)) b (z i).1,
      endCurve (K (ν i)) (p (ν i)) b' (z i).2)) l
        (𝓝 (placeOf (endCurve K₀ p₀ b z₀.1, endCurve K₀ p₀ b' z₀.2))) := by
  have h1 := tendsto_endJets (b := b) (b' := b') hK hp hν hz
  have h2 : Tendsto (fun i => (endCurve (K (ν i)) (p (ν i)) b (z i).1,
      endCurve (K (ν i)) (p (ν i)) b' (z i).2)) l
        (𝓝 (endCurve K₀ p₀ b z₀.1, endCurve K₀ p₀ b' z₀.2)) :=
    ((by fun_prop : Continuous fun x : (Fin 3 → Space) × (Fin 3 → Space) =>
      (x.1 0, x.2 0)).tendsto _).comp h1
  refine (ContinuousAt.tendsto ?_).comp h2
  have h3 : ‖endCurve K₀ p₀ b' z₀.2 - endCurve K₀ p₀ b z₀.1‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero.2 hne.symm)
  unfold placeOf
  fun_prop (disch := exact h3)

/-- Near the parameters of a nondegenerate chord the equations have one solution, and they are
regular there. -/
private theorem exists_ball (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    {c : LinkChord K₀ p₀} (hc : HasParameters c b b' z₀)
    (hd : endDet b b' (endJets K₀ p₀ b b' z₀) ≠ 0) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      (∃ z ∈ ball z₀ ε, endEquations (K n) (p n) b b' z = 0) ∧
        (∀ z ∈ ball z₀ r, ∀ z' ∈ ball z₀ r, endEquations (K n) (p n) b b' z = 0 →
          endEquations (K n) (p n) b b' z' = 0 → z = z') ∧
        ∀ z ∈ ball z₀ r, endDet b b' (endJets (K n) (p n) b b' z) ≠ 0 ∧
          endDegree b b' (endJets (K n) (p n) b b' z) = endDegree b b' (endJets K₀ p₀ b b' z₀) := by
  have hJ := tendsto_endJets (b := b) (b' := b') hK hp (tendsto_fst (f := atTop) (g := 𝓝 z₀))
    tendsto_snd
  obtain ⟨r, hr, h1⟩ := eventually_existsUnique
    (G' := fun n z => endDerivative b b' (endJets (K n) (p n) b b' z))
    (injective_endDerivative hd) (.of_forall fun _ => hasFDerivAt_endEquations)
    (hc.eq ▸ tendsto_endEquations hK hp tendsto_id tendsto_const_nhds)
    ((continuous_endDerivative.tendsto _).comp hJ)
  obtain ⟨pa, ha, pb, hb, h2⟩ := eventually_prod_iff.1 (eventually_endDegree_eq hJ hd)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  refine ⟨min r ρ, lt_min hr hρ, fun ε hε => ?_⟩
  filter_upwards [ha, h1 ε hε] with n hn ⟨h3, h4⟩
  exact ⟨h3, fun z hz z' hz' => h4 z (ball_subset_ball (min_le_left _ _) hz) z'
    (ball_subset_ball (min_le_left _ _) hz'),
    fun z hz => h2 hn (hb z (ball_subset_ball (min_le_right _ _) hz))⟩

/-- Chords that converge to a given one have parameters near those of the limit. -/
private theorem eventually_exists_hasParameters (hK : KnotTendsto K K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (h : ∀ s, K₀ 0 s ≠ p₀) {c : LinkChord K₀ p₀}
    (hc : HasParameters c b b' z₀) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ x : LinkChord (K n) (p n), dist x.place c.place < δ →
      ∃ z ∈ ball z₀ r, HasParameters x b b' z := by
  let f (i : Σ n, LinkChord (K n) (p n)) : ℕ × Phase × ℝ := (i.1, i.2.place)
  suffices h : ∀ᶠ i in comap f (atTop ×ˢ 𝓝 c.place), ∃ z ∈ ball z₀ r, HasParameters i.2 b b' z by
    obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 (eventually_comap.1 h)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
    exact ⟨δ, hδ, ha.mono fun n hn x hx => h hn (hb _ hx) ⟨n, x⟩ rfl⟩
  refine mem_iff_ultrafilter.2 fun V hV => ?_
  have hf : Tendsto f V (atTop ×ˢ 𝓝 c.place) := tendsto_iff_comap.2 hV
  have hν : Tendsto (fun i => (f i).1) V atTop := tendsto_fst.comp hf
  obtain ⟨c₁, b₁, b₁', z₁, z, hc₁, hz, hx⟩ := exists_limit hK hp h hν fun i => i.2
  have h1 := (tendsto_placeOf hK hp hν hz hc₁.ne).congr' (hx.mono fun i hi => hi.placeOf_eq)
  rw [hc₁.placeOf_eq] at h1
  obtain rfl : c₁ = c := LinkChord.place_injective (tendsto_nhds_unique h1 (tendsto_snd.comp hf))
  obtain rfl : b = b₁ := Bool.eq_iff_iff.2 ((mem_iff h c₁.start_mem hc.start).1.symm.trans
    (mem_iff h c₁.start_mem hc₁.start).1)
  obtain rfl : b' = b₁' := Bool.eq_iff_iff.2 ((mem_iff h c₁.finish_mem hc.finish).1.symm.trans
    (mem_iff h c₁.finish_mem hc₁.finish).1)
  obtain ⟨-, -, h5, h6⟩ := inner_eq_zero hc.eq
  obtain ⟨-, -, h7, h8⟩ := inner_eq_zero hc₁.eq
  obtain ⟨w, hw, hw'⟩ := exists_shift (hc.start.trans hc₁.start.symm) h5 h7
  obtain ⟨v, hv, hv'⟩ := exists_shift (hc.finish.trans hc₁.finish.symm) h6 h8
  have hz' : Tendsto (fun i => z i + (w, v)) V (𝓝 z₀) := by
    rw [show z₀ = z₁ + (w, v) from Prod.ext hw.symm hv.symm]
    exact hz.add_const _
  filter_upwards [hx, hz'.eventually (ball_mem_nhds _ hr)] with i hi h9
  obtain ⟨e1, e2⟩ := hw' (K i.1) (p i.1) (z i).1
  obtain ⟨e3, e4⟩ := hv' (K i.1) (p i.1) (z i).2
  exact ⟨_, h9, by simpa only [endEquations, endJets, Prod.fst_add, Prod.snd_add, e1, e2, e3, e4]
    using hi.eq, (congrFun e1 0).trans hi.start, (congrFun e3 0).trans hi.finish⟩

/-- **Chords converge**, along ultrafilters, to chords of the limit between the same components. -/
theorem exists_tendsto_place (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) {V : Ultrafilter ι} (hν : Tendsto ν V atTop)
    (x : ∀ i, LinkChord (K (ν i)) (p (ν i))) :
    ∃ c : LinkChord K₀ p₀, Tendsto (fun i => (x i).place) V (𝓝 c.place) ∧
      ∀ᶠ i in (V : Filter ι), (x i).IsLike c := by
  obtain ⟨c, b, b', z₀, z, hc, hz, hx⟩ := exists_limit hK hp h hν x
  refine ⟨c, hc.placeOf_eq ▸ (tendsto_placeOf hK hp hν hz hc.ne).congr'
    (hx.mono fun i hi => hi.placeOf_eq), ?_⟩
  filter_upwards [hx, hν.eventually (eventually_ne hK hp h)] with i hi hn
  exact hi.isLike hn hc h

/-- A property holds for all chords of near knots and points if it holds for those of a family that
converges to a chord of the limit. -/
theorem eventually_forall_linkChord (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) {P : ∀ n, LinkChord (K n) (p n) → Prop}
    (hP : ∀ (c : LinkChord K₀ p₀) (V : Ultrafilter (Σ n, LinkChord (K n) (p n))),
      Tendsto (fun i : Σ n, LinkChord (K n) (p n) => i.1) V atTop →
        Tendsto (fun i : Σ n, LinkChord (K n) (p n) => i.2.place) V (𝓝 c.place) →
          (∀ᶠ i in (V : Filter (Σ n, LinkChord (K n) (p n))), i.2.IsLike c) →
            ∀ᶠ i in (V : Filter (Σ n, LinkChord (K n) (p n))), P i.1 i.2) :
    ∀ᶠ n in atTop, ∀ x, P n x := by
  suffices h : ∀ᶠ i : Σ n, LinkChord (K n) (p n) in comap Sigma.fst atTop, P i.1 i.2 from
    (eventually_comap.1 h).mono fun n hn x => hn ⟨n, x⟩ rfl
  refine mem_iff_ultrafilter.2 fun V hV => ?_
  have hν : Tendsto (fun i : Σ n, LinkChord (K n) (p n) => i.1) V atTop := tendsto_iff_comap.2 hV
  obtain ⟨c, hc, hx⟩ := exists_tendsto_place hK hp h hν fun i => i.2
  exact hP c V hν hc hx

/-- **A nondegenerate chord is stable**: near it there is exactly one chord of near knots and
points, of the same degree. -/
theorem LinkChord.IsNondegenerate.eventually_existsUnique {c : LinkChord K₀ p₀}
    (hc : c.IsNondegenerate) (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) :
    ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, (∃ x : LinkChord (K n) (p n), dist x.place c.place < ε) ∧
      (∀ x y : LinkChord (K n) (p n), dist x.place c.place < δ → dist y.place c.place < δ →
        x = y) ∧
      ∀ x : LinkChord (K n) (p n), dist x.place c.place < δ →
        x.IsNondegenerate ∧ x.degree = c.degree ∧ x.IsLike c := by
  obtain ⟨b, b', z₀, -, hz₀⟩ := exists_hasParameters c
  obtain ⟨r, hr, h1⟩ := exists_ball hK hp hz₀ ((hz₀.isNondegenerate_iff h).1 hc)
  obtain ⟨δ, hδ, h2⟩ := eventually_exists_hasParameters hK hp h hz₀ hr
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have h3 := tendsto_placeOf (b := b) (b' := b') hK hp (tendsto_fst (f := atTop) (g := 𝓝 z₀))
    tendsto_snd hz₀.ne
  have h4 := tendsto_endJets (b := b) (b' := b') hK hp (tendsto_fst (f := atTop) (g := 𝓝 z₀))
    tendsto_snd
  have h5 : Continuous fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.1 0 - x.2 0 := by fun_prop
  rw [hz₀.placeOf_eq] at h3
  obtain ⟨pa, ha, pb, hb, h6⟩ := eventually_prod_iff.1 ((h3.eventually (ball_mem_nhds _ hε)).and
    (((h5.tendsto _).comp h4).eventually_ne (sub_ne_zero.2 hz₀.ne)))
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  filter_upwards [ha, h1 ρ hρ, h2, eventually_ne hK hp h] with n hn ⟨⟨z, hz, h0⟩, hu, hd⟩ h2 hne
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · obtain ⟨h7, h8⟩ := h6 hn (hb z hz)
    obtain ⟨x, hx⟩ := exists_linkChord h0 (sub_ne_zero.1 h8)
    exact ⟨x, hx.placeOf_eq ▸ h7⟩
  · obtain ⟨z, hz, hx⟩ := h2 x hx
    obtain ⟨z', hz', hy⟩ := h2 y hy
    exact LinkChord.place_injective (hx.placeOf_eq.symm.trans
      (hu z hz z' hz' hx.eq hy.eq ▸ hy.placeOf_eq))
  · obtain ⟨z, hz, hx⟩ := h2 x hx
    obtain ⟨h7, h8⟩ := hd z hz
    exact ⟨(hx.isNondegenerate_iff hne).2 h7, (degree_eq hx hne).trans
      (h8.trans (degree_eq hz₀ h).symm), hx.isLike hne hz₀ h⟩

/-- Chords that converge to a nondegenerate chord are nondegenerate. -/
theorem LinkChord.IsNondegenerate.eventually_isNondegenerate {c : LinkChord K₀ p₀}
    (hc : c.IsNondegenerate) (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ s, K₀ 0 s ≠ p₀) {x : ∀ n, LinkChord (K n) (p n)}
    (hs : Tendsto (fun n => (x n).start) atTop (𝓝 c.start))
    (hl : Tendsto (fun n => (x n).length) atTop (𝓝 c.length)) :
    ∀ᶠ n in atTop, (x n).IsNondegenerate := by
  obtain ⟨δ, hδ, h1⟩ := hc.eventually_existsUnique hK hp h
  filter_upwards [h1 1 one_pos, (hs.prodMk_nhds hl).eventually (ball_mem_nhds _ hδ)]
    with n h1 h2 using (h1.2.2 _ h2).1

end Limits

/-- Finitely many points in a metric space are apart from each other. -/
theorem exists_forall_eq_of_dist_lt {ι X : Type*} [Finite ι] [MetricSpace X] {f : ι → X}
    (hf : Function.Injective f) {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ ≤ ε ∧ (∀ i, ρ ≤ δ i) ∧ ∀ x i j, dist x (f i) < ρ → dist x (f j) < ρ → i = j := by
  have h0 {η : ℝ} (hη : 0 < η) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ η :=
    mem_of_superset (Ioc_mem_nhdsGT hη) fun ρ hρ => hρ.2
  have h1 (x : ι × ι) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x.1 ≠ x.2 → ρ ≤ dist (f x.1) (f x.2) / 2 := by
    by_cases hx : x.1 = x.2
    · exact .of_forall fun _ h => (h hx).elim
    · exact (h0 (half_pos (dist_pos.2 (hf.ne hx)))).mono fun _ h _ => h
  obtain ⟨ρ, hρ, hρε, hρδ, h2⟩ := (eventually_mem_nhdsWithin.and ((h0 hε).and
    ((eventually_all.2 fun i => h0 (hδ i)).and (eventually_all.2 h1)))).exists
  refine ⟨ρ, hρ, hρε, hρδ, fun x i j hi hj => by_contra fun hij => ?_⟩
  have := h2 (i, j) hij
  linarith [dist_triangle_left (f i) (f j) x]

/-- **Nondegenerate chords are stable**: the chords of near knots and points are near those of the
limit, one by one, with the same degrees. -/
theorem HasMorseLinkChords.eventually_exists_equiv {K : ℕ → SpaceKnot} {K₀ : SpaceKnot}
    {p : ℕ → Space} {p₀ : Space} (h : HasMorseLinkChords K₀ p₀) (hK : KnotTendsto K K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, HasMorseLinkChords (K n) (p n) ∧
      ∃ e : LinkChord K₀ p₀ ≃ LinkChord (K n) (p n), ∀ c,
        ‖(e c).start - c.start‖ < ε ∧ |(e c).length - c.length| < ε ∧ (e c).degree = c.degree ∧
          ((e c).IsPure ↔ c.IsPure) ∧ ((e c).IsToKnot ↔ c.IsToKnot) ∧
            ((e c).IsFromKnot ↔ c.IsFromKnot) := by
  have := h.finite_linkChord
  obtain ⟨hne, hc⟩ := hasMorseLinkChords_iff_forall.1 h
  choose δ hδ h1 using fun c => (hc c).eventually_existsUnique hK hp hne
  obtain ⟨ρ, hρ, hρε, hρδ, hu⟩ := exists_forall_eq_of_dist_lt LinkChord.place_injective hδ hε
  have h2 := eventually_forall_linkChord hK hp hne
    (P := fun n x => ∃ c : LinkChord K₀ p₀, dist x.place c.place < ρ)
    fun c V _ hc _ => (hc.eventually (ball_mem_nhds _ hρ)).mono fun i hi => ⟨c, hi⟩
  filter_upwards [eventually_all.2 fun c => h1 c ρ hρ, h2, eventually_ne hK hp hne]
    with n h1 h2 hn
  choose e he using fun c => (h1 c).1
  refine ⟨hasMorseLinkChords_iff_forall.2 ⟨hn, fun x => ?_⟩, .ofBijective e
    ⟨fun c c' hcc => hu _ c c' (he c) (hcc ▸ he c'), fun x => ?_⟩, fun c => ?_⟩
  · obtain ⟨c, hx⟩ := h2 x
    exact ((h1 c).2.2 x (hx.trans_le (hρδ c))).1
  · obtain ⟨c, hx⟩ := h2 x
    exact ⟨c, (h1 c).2.1 _ _ ((he c).trans_le (hρδ c)) (hx.trans_le (hρδ c))⟩
  · obtain ⟨-, h5, h6⟩ := (h1 c).2.2 (e c) ((he c).trans_le (hρδ c))
    have h7 := (he c).trans_le hρε
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at h7
    exact ⟨h7.1, h7.2, h5, h6⟩

end KnotContact
