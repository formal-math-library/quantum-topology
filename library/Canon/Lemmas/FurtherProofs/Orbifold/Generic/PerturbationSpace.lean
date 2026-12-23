/-
Banach spaces of perturbations of the equation of anti-self-duality, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSeries

/-!
# Spaces of perturbations over orbifolds

Countably many perturbations which depend on the connection on one compact set are directions in a
separable Banach space of perturbations.  Small elements of the space are perturbations with small
bounds.

## Main definitions

* `FurtherProofs.Orbifold.PerturbationSpace F X`: perturbations which depend linearly on an
  element of `X`.
* `FurtherProofs.Orbifold.PerturbationSpace.perturbation D w`: the perturbation `w`.

## Main results

* `FurtherProofs.Orbifold.PerturbationSpace.exists_small`: small elements.
* `FurtherProofs.Orbifold.exists_perturbationSpace`: countably many directions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- **A space of perturbations.**  The element `w` of the space `X` stands for the sum of the
perturbations `term i` with the coefficients `coordinate i w`. -/
structure PerturbationSpace (F : QuaternionBundle T) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] where
  /-- The perturbations. -/
  term : ℕ → Perturbation F
  /-- The set on which they depend. -/
  domain : Set M
  isSummable : Perturbation.IsSummable term domain
  /-- The coefficients. -/
  coordinate : ℕ → X →L[ℝ] ℝ
  norm_coordinate_le (i : ℕ) : ‖coordinate i‖ ≤ 1

namespace PerturbationSpace

variable (D : PerturbationSpace F X) {w v : X} {t : ℝ≥0} {A a : M → FormSpace}

omit [I.Boundaryless] in
private theorem nnnorm_coordinate_apply_le (i : ℕ) (h : ‖w‖₊ ≤ t) : ‖D.coordinate i w‖₊ ≤ t :=
  (show ‖D.coordinate i w‖ ≤ ‖w‖ by
    simpa using (D.coordinate i).le_of_opNorm_le (D.norm_coordinate_le i) w).trans h

private theorem isSummable_scaled (ht : 0 < t) (h : ‖w‖₊ ≤ min t (t ^ 3)) :
    Perturbation.IsSummable (fun i => (D.term i).rescale (D.coordinate i w) ht
      (D.nnnorm_coordinate_apply_le i (h.trans (min_le_left _ _)))
      (D.nnnorm_coordinate_apply_le i (h.trans (min_le_right _ _)))) D.domain :=
  D.isSummable.rescale ht _ _

/-- The perturbation `w` with averages which are multiplied by `t`. -/
def scaled (w : X) (ht : 0 < t) (h : ‖w‖₊ ≤ min t (t ^ 3)) : Perturbation F :=
  .series (D.isSummable_scaled ht h)

omit [NormedSpace ℝ X] in
private theorem nnnorm_le_min (w : X) : ‖w‖₊ ≤ min (1 + ‖w‖₊) ((1 + ‖w‖₊) ^ 3) :=
  le_min le_add_self (le_add_self.trans (le_self_pow₀ le_self_add three_ne_zero))

/-- **The perturbation** `w`. -/
def perturbation (w : X) : Perturbation F :=
  D.scaled (t := 1 + ‖w‖₊) w (by positivity) (nnnorm_le_min w)

variable (w) in
theorem perturbation_toFun (A : M → FormSpace) (x : M) :
    (D.perturbation w).toFun A x = ∑' i, D.coordinate i w • (D.term i).toFun A x := rfl

/-- The elements are series of perturbations. -/
theorem exists_eq_series (w : X) : ∃ (R : ℕ → Perturbation F)
    (hR : Perturbation.IsSummable R D.domain), D.perturbation w = .series hR ∧
      ∀ i A, (R i).toFun A = D.coordinate i w • (D.term i).toFun A :=
  ⟨_, D.isSummable_scaled _ (nnnorm_le_min w), rfl, fun _ _ => rfl⟩

theorem hasCompactDomain_perturbation : (D.perturbation w).HasCompactDomain :=
  ⟨D.domain, D.isSummable.isCompact, fun _ _ h => funext fun x => tsum_congr fun i =>
    congrArg (_ * ·) (congrFun (D.isSummable.majorant_congr i h) x)⟩

theorem hasSum_toFun (hA : F.IsConnection A) (w : X) (x : M) :
    HasSum (fun i => D.coordinate i w • (D.term i).toFun A x) ((D.perturbation w).toFun A x) :=
  Perturbation.hasSum_toFun (D.isSummable_scaled _ (nnnorm_le_min w)) hA x

theorem perturbation_add_toFun (hA : F.IsConnection A) (w v : X) :
    (D.perturbation (w + v)).toFun A = (D.perturbation w).toFun A + (D.perturbation v).toFun A :=
  funext fun x => (D.hasSum_toFun hA _ x).unique <| by
    simp only [map_add, add_smul]
    exact (D.hasSum_toFun hA w x).add (D.hasSum_toFun hA v x)

theorem perturbation_smul_toFun (hA : F.IsConnection A) (c : ℝ) (w : X) :
    (D.perturbation (c • w)).toFun A = c • (D.perturbation w).toFun A :=
  funext fun x => (D.hasSum_toFun hA _ x).unique <| by
    simp only [map_smul, smul_eq_mul, mul_smul]
    exact (D.hasSum_toFun hA w x).const_smul c

/-- **Small elements** stand for perturbations with small averages and bounds. -/
theorem exists_small {ε : ℝ≥0} (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ w : X, ‖w‖₊ ≤ δ →
    ∃ R : Perturbation F, R.toFun = (D.perturbation w).toFun ∧ R.deriv = (D.perturbation w).deriv ∧
      R.support = D.domain ∧ R.majorant.bound ≤ ε ∧ R.bound ≤ ε ∧ ∀ f h, EqOn f h D.domain →
        R.majorant.toFun f = R.majorant.toFun h := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + ∑' i, (D.term i).majorant.bound + ∑' i, (D.term i).bound :=
    ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = ε / s := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ div_pos hε hs0
  refine ⟨min t (t ^ 3), lt_min ht0 (pow_pos ht0 3), fun w hw => ⟨D.scaled w ht0 hw, rfl, rfl, rfl,
    ?_, ?_, fun f h hfh => funext fun x => tsum_congr fun i =>
      congrArg (_ * ·) (congrFun (D.isSummable.majorant_congr i hfh) x)⟩⟩
  · refine (NNReal.tsum_mul_left t _).trans_le ?_
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ hs0]
    exact mul_le_mul' le_rfl (hs ▸ le_add_self.trans le_self_add)
  · refine (NNReal.tsum_mul_left t _).trans_le ?_
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ hs0]
    exact mul_le_mul' le_rfl (hs ▸ le_add_self)

end PerturbationSpace

/-- **Countably many perturbations as directions in a Banach space**, on countably many bundles at
once.  The factors are the same on all bundles, and they may be so small that their products with
given numbers are summable. -/
theorem exists_perturbationSpace {ι : Type*} [Countable ι] {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
    {L : ∀ i, Set (M i)} (hL : ∀ i, IsCompact (L i)) {Q : ∀ i, ℕ → Perturbation (F i)}
    (hs : ∀ i m, (Q i m).support ⊆ L i) (hQ : ∀ i m f h, EqOn f h (L i) →
      (Q i m).majorant.toFun f = (Q i m).majorant.toFun h) (B : ℕ → ℝ≥0) :
    ∃ (D : ∀ i, PerturbationSpace (F i) (lp (fun _ : ℕ => ℝ) 1)) (s : ℕ → ℝ≥0),
      (Summable fun m => s m * B m) ∧ ∀ i, (D i).domain = L i ∧
        (∀ m w, (D i).coordinate m w = w m) ∧
          (∀ m A, ((D i).term m).toFun A = (s m : ℝ) • (Q i m).toFun A) ∧
            (∀ m, ∃ t : ℝ≥0, ∀ f x,
              ((D i).term m).majorant.toFun f x = t * (Q i m).majorant.toFun f x) ∧
                ∀ m, ∃ w, ((D i).perturbation w).toFun = (Q i m).toFun := by
  choose σ t ht h1 h3 hσ0 hσB hσ using fun i =>
    Perturbation.exists_isSummable (Q i) (hL i) (hs i) (hQ i) B
  -- the common factors
  obtain ⟨ν, hν⟩ := exists_surjective_nat (Option ι)
  obtain ⟨s, hs0, -, hsν⟩ := InstantonKnot.exists_forall_summable_mul fun m j =>
    (ν j).elim (B m) fun i => (σ i m)⁻¹
  have hsB : Summable fun m => s m * B m := by
    obtain ⟨j, hj⟩ := hν none
    simpa [hj] using hsν j
  have hsσ (i : ι) : ∃ C : ℝ≥0, ∀ m, s m * (σ i m)⁻¹ ≤ C := by
    obtain ⟨j, hj⟩ := hν (some i)
    have h : Summable fun m => s m * (σ i m)⁻¹ := by simpa [hj] using hsν j
    exact ⟨_, fun m => h.le_tsum m fun _ _ => zero_le⟩
  choose C hC using hsσ
  have h1' (i : ι) (m : ℕ) : ‖((s m * (σ i m)⁻¹ : ℝ≥0) : ℝ)‖₊ ≤ 1 + C i := by
    rw [NNReal.nnnorm_eq]
    exact (hC i m).trans le_add_self
  have h3' (i : ι) (m : ℕ) : ‖((s m * (σ i m)⁻¹ : ℝ≥0) : ℝ)‖₊ ≤ (1 + C i) ^ 3 :=
    (h1' i m).trans (le_self_pow₀ le_self_add three_ne_zero)
  have hm (i : ι) (m : ℕ) (A : M i → FormSpace) :
      ((s m * (σ i m)⁻¹ : ℝ≥0) : ℝ) • (σ i m : ℝ) • (Q i m).toFun A =
        (s m : ℝ) • (Q i m).toFun A := by
    rw [smul_smul, ← NNReal.coe_mul, inv_mul_cancel_right₀ (hσ0 i m).ne']
  refine ⟨fun i => ⟨_, L i, (hσ i).rescale (t := 1 + C i) (by positivity) (h1' i) (h3' i),
    fun m => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 m, fun m => ?_⟩, s, hsB, fun i =>
      ⟨rfl, fun _ _ => rfl, hm i, fun m => ⟨(1 + C i) * t i m, fun f x => ?_⟩, fun m => ?_⟩⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
      (lp.norm_apply_le_norm one_ne_zero w m).trans_eq (one_mul _).symm
  · exact ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (ENNReal.coe_mul _ _).symm))
  · refine ⟨lp.single 1 m (s m : ℝ)⁻¹, funext₂ fun A x => ?_⟩
    rw [PerturbationSpace.perturbation_toFun, tsum_eq_single m fun j hj => ?_]
    · refine (congrArg (_ • ·) (congrFun (hm i m A) x)).trans ?_
      show lp.single (E := fun _ : ℕ => ℝ) 1 m (s m : ℝ)⁻¹ m • (s m : ℝ) • (Q i m).toFun A x = _
      rw [lp.single_apply_self, smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (hs0 m).ne'),
        one_smul]
    · show lp.single (E := fun _ : ℕ => ℝ) 1 m (s m : ℝ)⁻¹ j • _ = _
      rw [lp.single_apply_ne _ _ _ hj, zero_smul]

end FurtherProofs.Orbifold
