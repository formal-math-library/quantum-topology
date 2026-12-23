import Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelOrientation
import Canon.Lemmas.Links2.Proofs.TangleGeneral.VectorExtension

/-!
# Turning vectors for framed level sets

Let the members of a family of framed tangles be framed level sets of an equation, with planes that
contain the fixed axes and that extend to the closure of the family near the last time. Then the
family is one of those that the proofs make of an equation and of vectors that turn its gradient to
the last axis of space. The equation is a multiple of the given one that vanishes on the faces of
the boxes, where the planes need not have a limit at the other times.

## Main definitions

* `Published2.Links.LevelTangle.ExtendsNearEnd τ`: near the last time the planes of the framing
  extend to the closure of the family.

## Main results

* `Published2.Links.LevelTangle.IsLevelFamily.exists_toTang_eq`: the family is one of the proofs.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values unitInterval
open TangleGeneral.Values.Equation (point)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Published2.Links.LevelTangle

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}

/-- Near the last time the planes of the framing of a family of tangles extend continuously to the
closure of the family, which also has points on the faces of the boxes. -/
def ExtendsNearEnd (τ : TangSimplex 0 (j + 1) n K l) : Prop :=
  ∃ P : C((Space j n × ExtSimplex l) × I, Space j n →L[ℝ] Space j n),
    ∀ q ∈ closure {q : Space j n × ExtSimplex l | q.1 ∈ fibre τ.M q.2}, ∀ᶠ p in 𝓝 (q, (1 : I)),
      ∀ h : p.1.1 ∈ fibre τ.M p.1.2, P p = plane τ ⟨p.1, h⟩ p.2

/-- A smooth function on the space of points and parameters that is positive exactly on the
boxes. -/
theorem exists_contDiff_box (B : ∀ i, IntSimplex (K i) l) :
    ∃ ρ : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧
      ∀ q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l, 0 ≤ ρ (q.1, q.2.1) ∧
        (0 < ρ (q.1, q.2.1) ↔ q ∈ boxFamily B) := by
  obtain ⟨W, hW, hWB⟩ := exists_isOpen_ambient_box 0 B
  obtain ⟨ρ, h1, h2, h3⟩ := (hW.preimage (f := fun p : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) =>
    ((0, p) : Ambient 0 (j + 1 + n) l)) (by fun_prop)).exists_contDiff_support_eq (n := ⊤)
  refine ⟨ρ, h2, fun q => ?_⟩
  have h4 := (h3 (mem_range_self (q.1, q.2.1))).1
  refine ⟨h4, h4.lt_iff_ne'.trans ?_⟩
  exact (Set.ext_iff.1 h1 (q.1, q.2.1)).trans (hWB (0, q))

/-- The equations of the members are continuous in the parameter too. -/
theorem continuous_levelMap {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous fun q : Space j n × ExtSimplex l => levelMap f q.2 q.1 := by
  refine continuous_pi fun i => ?_
  unfold levelMap
  split_ifs with h
  · fun_prop
  · exact hf.continuous.comp (by fun_prop)

/-- Vectors on the whole space that turn the gradient of an equation at its zeros give the data of
the proofs. -/
theorem exists_hypersurface (E : Equation j n l K)
    (L : C((Space j n × ExtSimplex l) × I, Space j n))
    (hL : ∀ q : Points E.carrier, (∀ t, L (q, t) ∈ (fixedPlane j n)ᗮ ∧ L (q, t) ≠ 0) ∧
      L (q, 0) = gradVector E.eqn q ∧ L (q, 1) = lastAxis j n) :
    ∃ H : Hypersurface j n l K, H.toEquation = E ∧
      ∀ (q : Points E.carrier) t, turnVector H q.1.2 (q.1.1, t) = L (q, t) := by
  let line : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × I → Fin (j + 1 + n) → ℝ := fun p i =>
    if (i : ℕ) < j then 0 else coords (L ((planeVector p.1.1, p.1.2), p.2)) i
  have h1 : ∀ q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l, IsZero E.I E.eqn q → ∀ t,
      line (q, t) = coords (L ((planeVector q.1, q.2), t)) := fun q hq t => by
    refine funext fun i => ite_eq_right_iff.2 fun hi => ?_
    exact (mem_orthogonal_fixedPlane.1 ((hL ⟨(planeVector q.1, q.2), hq⟩).1 t).1 ⟨i, hi⟩).symm
  refine ⟨⟨E, line, continuous_pi fun i => ?_, fun p a => if_pos a.2, fun q hq t h => ?_,
    fun q hq i hi => ?_, fun q hq => ?_⟩, rfl, fun q t => ?_⟩
  · by_cases h : (i : ℕ) < j
    · simp only [line, if_pos h]
      exact continuous_const
    · simp only [line, if_neg h]
      exact (continuous_apply i).comp (coords.continuous.comp (L.continuous.comp
        (((continuous_planeVector.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop))))
  · rw [h1 q hq] at h
    refine ((hL ⟨(planeVector q.1, q.2), hq⟩).1 t).2 ?_
    rw [← planeVector_coords (L _), h]
    ext (a | i)
    exacts [a.elim0, rfl]
  · rw [h1 q hq, (hL ⟨(planeVector q.1, q.2), hq⟩).2.1]
    exact if_pos hi
  · rw [h1 q hq, (hL ⟨(planeVector q.1, q.2), hq⟩).2.2]
    rfl
  · show planeVector (line (point q.1.1 q.1.2, t)) = _
    rw [h1 _ q.2, planeVector_coords]
    exact congrArg (fun v => L ((v, q.1.2), t)) (planeVector_coords q.1.1)

namespace IsLevelFamily

variable {τ : TangSimplex 0 (j + 1) n K l} {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  (h : IsLevelFamily f τ) (hB : ∀ q t, fixedPlane j n ≤ (plane τ q t).range)
  (hE : ExtendsNearEnd τ)
include h hB hE

/-- Turning vectors for the multiple of the equation by a function that is positive exactly on the
boxes. -/
theorem exists_turning {ε : ℝ} (hε : |ε| = 1)
    (hpos : ∀ q, 0 < ε * ⟪gradVector f q.1, axisLift τ q 0⟫)
    {ρ : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρB : ∀ q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l, 0 ≤ ρ (q.1, q.2.1) ∧
      (0 < ρ (q.1, q.2.1) ↔ q ∈ boxFamily τ.I)) :
    ∃ L : C((Space j n × ExtSimplex l) × I, Space j n), ∀ q : Points τ.M,
      (∀ t, ∃ c : ℝ, 0 < c ∧ L (q, t) = c • unitLift τ q t) ∧
        L (q, 0) = (ε * ρ (coords q.1.1, q.1.2.1)) • gradVector f q.1 ∧
          L (q, 1) = lastAxis j n := by
  obtain ⟨P, hP⟩ := hE
  have hmem : ∀ q : Space j n × ExtSimplex l,
      q.1 ∈ fibre τ.M q.2 ↔ point q.1 q.2 ∈ boxFamily τ.I ∧ levelMap f q.2 q.1 = 0 := fun q =>
    (h.2 q.2).mem_iff q.1
  have hρc : Continuous fun q : Space j n × ExtSimplex l => ρ (coords q.1, q.2.1) :=
    hρ.continuous.comp (by fun_prop)
  have hU : IsOpen {q : Space j n × ExtSimplex l | point q.1 q.2 ∈ boxFamily τ.I} := by
    have h1 : {q : Space j n × ExtSimplex l | point q.1 q.2 ∈ boxFamily τ.I} =
        {q | 0 < ρ (coords q.1, q.2.1)} := Set.ext fun q => (hρB (point q.1 q.2)).2.symm
    rw [h1]
    exact isOpen_lt continuous_const hρc
  have hZ : ∀ q ∈ closure {q : Space j n × ExtSimplex l | q.1 ∈ fibre τ.M q.2},
      q ∈ {q : Space j n × ExtSimplex l | point q.1 q.2 ∈ boxFamily τ.I} →
        q ∈ {q : Space j n × ExtSimplex l | q.1 ∈ fibre τ.M q.2} := by
    intro q hq hqU
    have h1 : IsClosed {q : Space j n × ExtSimplex l | levelMap f q.2 q.1 = 0} :=
      isClosed_eq (continuous_levelMap h.1) continuous_const
    exact (hmem q).2 ⟨hqU, closure_minimal (fun q hq => ((hmem q).1 hq).2) h1 hq⟩
  have hm : Continuous fun q : Space j n × ExtSimplex l =>
      ρ (coords q.1, q.2.1) * ‖gradVector f q‖ := hρc.mul (continuous_gradVector h.1).norm
  obtain ⟨L, hL⟩ := exists_extension (a := ⟨fun p => P p (lastAxis j n),
    P.continuous.clm_apply continuous_const⟩) hU (fun q hq => ((hmem q).1 hq).1) hZ
      (continuous_unitLift hB) (norm_unitLift hB) norm_lastAxis (unitLift_one hB) hm
      (fun q hq => mul_pos ((hρB _).2.2 ((hmem q).1 hq).1)
        (norm_pos_iff.2 (h.gradVector_ne_zero ⟨q, hq⟩)))
      (fun q hq => by
        obtain ⟨h1, h2⟩ := hρB (point q.1 q.2)
        exact mul_eq_zero_of_left (h1.antisymm (not_lt.1 fun h => hq (h2.1 h))).symm _)
      (fun q hq => (hP q hq).mono fun p hp h => by
        show P p (lastAxis j n) = _
        rw [hp h, plane_lastAxis hB])
  refine ⟨L, fun q => ⟨(hL q).1, ?_, (hL q).2.2⟩⟩
  rw [(hL q).2.1, h.unitLift_zero hB hε q (hpos q), smul_smul]
  congr 1
  have h1 := norm_ne_zero_iff.2 (h.gradVector_ne_zero q)
  field_simp

/-- **A family of framed level sets is a tangle of the proofs** if its planes contain the fixed axes
and extend to the closure of the family near the last time. -/
theorem exists_toTang_eq : ∃ H : Hypersurface j n l K, H.toTang = τ := by
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ q, 0 < ε * ⟪gradVector f q.1, axisLift τ q 0⟫ := by
    rcases h.inner_axisLift_pos_or_neg hB with h | h
    · exact ⟨1, abs_one, fun q => by rw [one_mul]; exact h q⟩
    · exact ⟨-1, by simp, fun q => by rw [neg_one_mul]; exact neg_pos.2 (h q)⟩
  obtain ⟨ρ, hρ, hρB⟩ := exists_contDiff_box τ.I
  obtain ⟨L, hL⟩ := h.exists_turning hB hE hε hpos hρ hρB
  have hL0 : ∀ (q : Points τ.M) t, L (q, t) ∈ (fixedPlane j n)ᗮ ∧ L (q, t) ≠ 0 ∧
      L (q, t) ∈ (plane τ q t).range := fun q t => by
    obtain ⟨c, hc, h1⟩ := (hL q).1 t
    rw [h1, unitLift, smul_smul]
    exact ⟨Submodule.smul_mem _ _ (axisLift_mem hB q t).2, smul_ne_zero (mul_ne_zero hc.ne'
      (inv_ne_zero (norm_ne_zero_iff.2 (axisLift_ne_zero hB q t)))) (axisLift_ne_zero hB q t),
        Submodule.smul_mem _ _ (axisLift_mem hB q t).1⟩
  obtain ⟨E, hE, hE'⟩ := h.exists_equation (contDiff_const.mul hρ : ContDiff ℝ ∞ fun p => ε * ρ p)
    fun q hq => mul_ne_zero (fun h => by simp [h] at hε) ((hρB q).2.2 hq).ne'
  have hM : E.carrier = τ.M := congrArg PBordSimplex.M hE
  obtain ⟨H, rfl, h1⟩ := exists_hypersurface E L fun ⟨q, hq⟩ => by
    rw [hM] at hq
    exact ⟨fun t => ⟨(hL0 ⟨q, hq⟩ t).1, (hL0 ⟨q, hq⟩ t).2.1⟩,
      (hL ⟨q, hq⟩).2.1.trans (hE' ⟨q, hq⟩).symm, (hL ⟨q, hq⟩).2.2⟩
  refine ⟨H, TangSimplex.ext_framing hE fun s v hv hv' t => ?_⟩
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    ((H.toTang.framing s).toFun ⟨v, hv⟩ t).2.1 ((τ.framing s).toFun ⟨v, hv'⟩ t).2.1).2
      ((toSubmodule_toTang H s ⟨v, hv⟩ t).trans ?_))
  obtain ⟨h3, h4, h5⟩ := hL0 ⟨(v, s), hv'⟩ t
  rw [h1 ⟨(v, s), hv⟩ t]
  exact (eq_sup_span (hB ⟨(v, s), hv'⟩ t) (finrank_plane _ t) h5 h3 h4).symm

end IsLevelFamily

end Published2.Links.LevelTangle
