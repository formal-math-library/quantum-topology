/-
Orientations over a cylinder which give the signs of the differential of monopole Floer homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConditionSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialTrajectories

/-!
# The signs of the differential

The official signs of trajectories belong to the direction of the velocity, and the signs of
linearised problems belong to a chosen basis of the conditions.  One sign for each limit of odd
degree accounts for the difference for trajectories of index one.  So there are orientations of the
linearised monopole equations over the cylinder which give the signs of the differential.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.officialSigns d σ`: the signs `σ`, changed at limits of
  odd degree.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialLine.isNormalLine_officialSigns`: they are in
  normal form.
* `FurtherProofs.MonopoleKnot.SliceDatum.sgn_eq_of_areGivenBy`: the signs of trajectories with
  conditions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialLine.hasOfficialSigns`: **the signs of the
  differential**.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory MonopoleFloer Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- A sign to the power of a degree. -/
private theorem pow_val_mul_pow_val {u : ℤ} (hu : u * u = 1) {k : ℕ} {a b : ZMod 2}
    (h : ((0 + k : ℕ) : ZMod 2) = a + b) : u ^ a.val * u ^ b.val = u ^ k := by
  have h1 : ((k : ℕ) : ZMod 2) = ((a.val + b.val : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← h, zero_add]
  rw [← pow_add, pow_eq_pow_mod _ ((pow_two u).trans hu), pow_eq_pow_mod k ((pow_two u).trans hu),
    (ZMod.natCast_eq_natCast_iff' _ _ 2).1 h1]

private theorem mul_mul_neg {u : ℤ} (hu : u * u = 1) (a b : ℤ) :
    u * a * ((-u) ^ 1 * b) = -a * b := by
  linear_combination -a * b * hu

variable {D : SliceDatum} (d : D.OrientationData) (σ : D.LineSigns)

/-- The sign of a limit.  The official orientation of the line is opposite to that by the
velocity. -/
private def limitSign (s : D.Label) : ℤ := (-frameSign (Basis.singleton (Fin 1) ℝ)) ^
  (s.degree fun a => (((d.framing a).n + (d.framing a).m : ℕ) : ZMod 2)).val

/-- The signs `σ`, changed at limits of odd degree. -/
def officialSigns : D.LineSigns := twistedSigns (limitSign d) σ

private theorem neg_frameSign_mul_self : -frameSign (Basis.singleton (Fin 1) ℝ) *
    -frameSign (Basis.singleton (Fin 1) ℝ) = 1 :=
  (neg_mul_neg _ _).trans (frameSign_mul_self _)

variable {d σ}

/-- The changed signs are in normal form, too. -/
theorem IsOfficialLine.isNormalLine_officialSigns (h : D.IsOfficialLine d σ) (hD : D.IsRegular) :
    IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.Label => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
      (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) (D.officialSigns d σ) := by
  refine h.isNormalLine.twist (fun s => ?_) (fun r s t => .of_forall fun a =>
    isGlueing_lines hD.hasRegularLines (-1) (by norm_num) a r s t) ?_ fun g s => ?_
  · rw [limitSign, ← mul_pow, neg_frameSign_mul_self, one_pow]
  · rintro _ ⟨β, rfl⟩
    exact pow_zero _
  · rw [limitSign, Label.degree_smul]
    rfl

/-- The change at `k` equations. -/
theorem officialSigns_apply (hD : D.IsRegular) {s t : D.Label} {k : ℕ}
    {S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S ∈ D.lines (-1) (by norm_num) s.term t.term) (hi : S.IsInvertible) :
    D.officialSigns d σ s t S = (-frameSign (Basis.singleton (Fin 1) ℝ)) ^ k * σ s t S :=
  congrArg (· * σ s t S) (pow_val_mul_pow_val neg_frameSign_mul_self
    (hasParity_lines hD.hasRegularLines d (fun _ => rfl) (-1) (by norm_num) s t hS hi))

variable {o : D.Signs} (ho : o.AreGivenBy (D.officialSigns d σ)) {x y : D.Monopole}
  {z : ℝ → MonopoleFloer.Field D.Slice}

include ho in
/-- **The signs of trajectories with `k` conditions** which the changed signs give. -/
theorem sgn_eq_of_areGivenBy (hD : D.IsRegular)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) {Φ : Type*}
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {k : ℕ}
    (φ : Basis (Fin k) ℝ Φ) {C : Unit → (ℝ × D.Slice → PairSpace) → Φ}
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : ((D.family Unit).problem C).IsLinearization ((), D.pathEquiv (0, z)) L)
    (hLi : L.IsInvertible) {S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = D.operator (D.pathEquiv (0, z))) (hSi : S.IsInvertible)
    {J : Fin k → D.spinc.pairs.jets} (hJ : ∀ j, D.operator (D.pathEquiv (0, z)) (J j) = 0)
    (h0 : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) :
    (o (limits x.toClass y.toClass)).sgn ((), D.pathEquiv (0, z)) L =
      frameSign φ * SignType.sign (φ.det fun j => (L ((), J j)).2) *
        ((-frameSign (Basis.singleton (Fin 1) ℝ)) ^ k * σ (.inl y) (.inl x) S) := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨τ, -, hτ, h1⟩ := ho x y
  have h2 : corner S ∈ D.lines (-1) (by norm_num) (Label.term (.inl y)) (Label.term (.inl x)) :=
    (congrArg (· ∈ _) hS).mpr (operator_mem_lines (hN x) (hN y) hz)
  have h3 : corner S ∈ D.lines 1 (one_mul 1) (Label.term (.inl x)) (Label.term (.inl y)) :=
    (lines_of_neg (by norm_num) (one_mul 1) (neg_neg 1).symm _ _).superset h2
  refine (sgn_eq_of_isGivenBy hD hz h1 φ hL hLi hS hSi hJ h0).trans (congrArg (HMul.hMul _) ?_)
  exact (hτ S h3 hSi).trans ((one_mul _).trans (officialSigns_apply hD h2 hSi))

/-- **The signs are those of the differential.** -/
theorem IsOfficialLine.hasOfficialSigns (h : D.IsOfficialLine d σ) (hD : D.IsRegular)
    (ho : o.AreGivenBy (D.officialSigns d σ)) : D.HasOfficialSigns d o := by
  rintro x y z s t hz hs ht hdim hm
  have hx := hs.isGenerator
  have hy := ht.isGenerator
  obtain rfl := (Monopole.isRepresentedBy ⟨x, hx⟩).eq hs
  obtain rfl := (Monopole.isRepresentedBy ⟨y, hy⟩).eq ht
  have h1 : D.flow x y = 1 := ((hD.hasDimension_iff hx hy hz).1 hdim).symm
  obtain ⟨t, ht⟩ : ∃ t, timeDeriv 1 z t ≠ 0 := by
    by_contra! h2
    exact hm.elim fun τ hτ => hτ (eq_of_timeDeriv_eq_zero hz.smooth h2 τ)
  refine ⟨_, h.isSignOf_iff_velocityOperator (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hD.hasRegularLines hz h1
    ht, fun f L hL hLi J hJ => ?_⟩
  have h2 := sgn_eq_of_areGivenBy (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) ho hD hz
    (Basis.singleton (Fin 1) ℝ) hL hLi (S := D.velocityOperator hz.smooth t) rfl
    (isInvertible_velocityOperator hz hD.hasRegularLines hx hy h1 ht) (J := fun _ => J)
    (fun _ => operator_timeDeriv hz (hD.isNondegenerate hx.1) (hD.isNondegenerate hy.1) hJ)
    (by
      rw [Matrix.det_fin_one]
      exact velocityForm_atTime_pos hz.smooth ht hJ 0)
  refine h2.trans ?_
  rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply, Basis.singleton_repr]
  exact mul_mul_neg (frameSign_mul_self _) _ _

end FurtherProofs.MonopoleKnot.SliceDatum
