/-
Coherent signs of linear equations with given limits at the ends of a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermFredholm
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearPieces
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndTerms
import Canon.Lemmas.FloerApplications.Taubes.Systems.FrameOperators
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees

/-!
# Equations with given limits at the ends

The operators over a punctured surface with given limits at the ends are comparable with each other,
if their terms of order one agree.  Coherent signs on the cylinder give such signs of these
operators: they multiply if an operator over the cylinder is joined to an end.

## Main definitions

* `FarFloer.Taubes.SurfaceEnds.limitClass W x L`: the operators with the limits `x`.
* `FarFloer.Taubes.SurfaceEnds.AreSigns W σ₀ d r τ`: coherent signs.

## Main results

* `FarFloer.Taubes.SurfaceEnds.read_mem_limitClass`: **linear equations have their limits.**
* `FarFloer.Taubes.SurfaceEnds.exists_areSigns`: **there are coherent signs.**
-/

universe u

open EmbeddedContact Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- The operator on the cylinder that belongs to a loop. -/
def constantLine (A : Loop) : CylinderSobolev →L[ℝ] CylinderSquare :=
  cylinderLine (.const ℝ (loopTerm A.1))

theorem constantLine_eq (A : Loop) : constantLine A = periodicMap fun p => A.1 p.2 := by
  obtain ⟨A, hA, -⟩ := A
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_ends (a := fun p => A p.2) (R := 0)
    (hA.contDiff.continuous.comp continuous_snd) (fun _ => hA.periodic) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  exact (periodicMap_eq_cylinderLine (hA.contDiff.continuous.comp continuous_snd)
    (fun _ => hA.contDiff) (fun _ => hA.periodic) hC fun _ => rfl).symm

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ} {Y : v.Domain → ℂ} {hY : IsSurfaceField v σ l Y}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- The terms of order zero only depend on the values. -/
private theorem exists_termOperator_eq (h : IsEndTerm σ l A B) :
    ∃ U : SquareField hY →L[ℝ] SquareField hY, ∀ K : SobolevField hY,
      termOperator hY h.isBoundedTerm K = termOperator hY h.firstOrder.isBoundedTerm K +
        U ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue K) := by
  set μ := (surfaceMetric hY).volume
  obtain ⟨C, hC⟩ := h.isBoundedTerm.exists_norm_le
  have hM : MemLp (fun z : surface v => (B z).comp (.inl ℝ ℂ (ℂ × ℂ))) ∞ μ :=
    memLp_top_of_bound ((h.isBoundedTerm.continuousOn.clm_comp
      continuousOn_const).comp_continuous continuous_subtype_val
        fun z : surface v => z.2).aestronglyMeasurable (C * ‖ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ)‖)
      (.of_forall fun z => ((B z).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hC z z.2) (norm_nonneg _)))
  refine ⟨-fieldMulL μ _ hM, fun K => (termOperator_eq_iff _).2 ?_⟩
  set u := (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue K with hu
  filter_upwards [(termOperator_eq_iff h.firstOrder.isBoundedTerm).1
    (rfl : termOperator hY h.firstOrder.isBoundedTerm K = _), coeFn_fieldMulL hM u,
      Lp.coeFn_add (termOperator hY h.firstOrder.isBoundedTerm K) ((-fieldMulL μ _ hM) u),
      Lp.coeFn_neg (fieldMulL μ _ hM u)] with z k1 k2 k3 k4
  have k5 : B z (weakJet hY K z) = B z (0, (weakJet hY K z).2) + B z (u z, 0) := by
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    rfl
  have k6 : (-fieldMulL μ _ hM) u z = - B z (u z, 0) := k4.trans (congrArg Neg.neg k2)
  rw [k1, k3, Pi.add_apply, k5, k6, firstOrder_apply]
  ring

namespace SurfaceEnds

variable {R₀ : ℝ} (W : SurfaceEnds hY R₀)

/-- The terms of order zero only depend on the values. -/
private theorem exists_read_sub_eq (h : IsEndTerm σ l A B) :
    ∃ U : Lp ℂ 2 W.metric.volume →L[ℝ] Lp ℂ 2 W.metric.volume,
      W.read (termOperator hY h.isBoundedTerm) - W.read (h.principal (hY := hY)).1 =
        U ∘L (MetricBundle.trivial W.metric ℂ).jetValue := by
  obtain ⟨U, hU⟩ := exists_termOperator_eq (hY := hY) h
  obtain ⟨e, he⟩ : ∃ e : Lp ℂ 2 W.metric.volume →L[ℝ] SquareField hY,
      ∀ f, e f =ᵐ[(surfaceMetric hY).volume] f := by
    rw [W.volume_eq]
    exact ⟨.id ℝ _, fun _ => .rfl⟩
  refine ⟨W.squares.toContinuousLinearMap ∘L U ∘L e, ContinuousLinearMap.ext fun J => ?_⟩
  have h2 : (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue (W.jets.symm J) =
      e ((MetricBundle.trivial W.metric ℂ).jetValue J) := by
    refine Lp.ext ?_
    have h2 := W.ae_metric.1 (W.jetValue_jets (W.jets.symm J))
    rw [W.jets.apply_symm_apply] at h2
    filter_upwards [h2, he ((MetricBundle.trivial W.metric ℂ).jetValue J)] with z h3 h4
    rw [h4, h3]
  have h3 := hU (W.jets.symm J)
  rw [h2] at h3
  exact (map_sub W.squares _ _).symm.trans (congrArg W.squares (sub_eq_of_eq_add' h3))

variable [CompactSpace v.Domain]

/-- The operators with the limits `x` at the ends whose terms of order one belong to the operator
`L`. -/
def limitClass (x : v.punctures → Loop) (L : SobolevField hY →L[ℝ] SquareField hY) :
    Set ((MetricBundle.trivial W.metric ℂ).jets →L[ℝ] Lp ℂ 2 W.metric.volume) :=
  endClass atTop W.pieces (W.read L) fun k => constantLine (x k)

theorem areEndCuts : AreEndCuts atTop W.pieces
    fun k (a : Ioi (0 : ℝ)) => endPieces (sign_mul_self (σ := σ) k) a :=
  W.isEndSystem.areEndCuts (W := ℂ) (F' := fun _ => .trivial circleMetric.cylinder ℂ)
    (B := .trivial W.metric ℂ) (fun _ => isIdentification_cylinder)
      fun k => (W.isIdentification k).trivial

set_option maxSynthPendingDepth 3 in
private theorem hasCylinder (k : v.punctures) : HasCylinder atTop (W.pieces k)
    (fun a : Ioi (0 : ℝ) => endPieces (sign_mul_self (σ := σ) k) a) constantLine
      (endLoops (sign_mul_self (σ := σ) k)) :=
  W.isEndSystem.hasCylinder (k := k) (F := circleBundle)
    (F' := .trivial circleMetric.cylinder ℂ) (B := .trivial W.metric ℂ) (γ := ![.id ℝ ℂ, mulI])
    (L := .id ℝ ℂ) (L' := .id ℝ ℂ) isIdentification_cylinder (W.isIdentification k).trivial
    (β := fun A : Loop => loopTerm A.1) fun A => exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2

/-- The operator of a linear equation splits farther and farther out on an end. -/
private theorem isSplitting_read (h : IsEndTerm σ l A B) (k : v.punctures) (hA : Continuous (A k))
    (hp : Periodic (A k) 1) : IsSplitting atTop (W.pieces k)
      (fun _ => W.read (termOperator hY h.isBoundedTerm))
      ((W.read (termOperator hY h.isBoundedTerm)).prodMap (periodicMap fun p => A k p.2)) := by
  intro ε hε
  obtain ⟨a, ha⟩ := exists_forall_mem_source (σ k.1) (h.hasEndLoops k k.2 (ε / 8) (by positivity))
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_ends (a := fun p => A k p.2) (R := 0)
    (hA.comp continuous_snd) (fun _ => hp) (fun _ _ _ => rfl) fun _ _ _ => rfl
  have h0 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ)) atTop atTop := (map_val_Ioi_atTop 0).le
  have h1 := (((h0.const_div_atTop neckSlope).const_mul 3).add_const (2 * (ε / 8))).const_mul 2
  filter_upwards [h1.eventually_le_const (by linarith : _ < ε),
    h0.eventually_ge_atTop (2 * (a - R₀))] with r h2 h3
  refine (W.isSplit_read k h.isBoundedTerm h.isBoundedTerm (memLp_top_of_bound
    (aestronglyMeasurable_onCylinder (hA.comp continuous_snd)) C (.of_forall fun p => hC _))
    (fun _ => hp) h.norm_le h.norm_le r (ε := ε / 8) (by positivity) (fun z _ _ => ?_)
    fun z hz _ h4 q => ha z hz (by linarith) q).mono h2
  rw [sub_self, norm_zero]
  positivity

/-- **The operator of a linear equation** has its limits at the ends. -/
theorem read_mem_limitClass (h : IsEndTerm σ l A B) {x : v.punctures → Loop}
    (hx : ∀ k, A k.1 = (x k).1) : W.read (termOperator hY h.isBoundedTerm) ∈
      W.limitClass x (h.principal (hY := hY)).1 := by
  obtain ⟨U, hU⟩ := W.exists_read_sub_eq h
  refine ⟨.of_forall fun a => ?_, fun k => ?_⟩
  · rw [hU]
    exact W.isEndSystem.comp_core_mem (F' := fun _ => .trivial circleMetric.cylinder ℂ)
      (G := .trivial W.metric ℂ) (fun _ => isIdentification_cylinder)
        (fun k => (W.isIdentification k).trivial) U a
  · have h1 := (x k).2.1
    dsimp only
    rw [constantLine_eq, ← hx]
    exact W.isSplitting_read h k (hx k ▸ h1.contDiff.continuous) (hx k ▸ h1.periodic)

/-- Operators with given limits exist for all terms of order one. -/
theorem hasEnds_isMoving [DecidableEq v.punctures] (h : IsEndTerm σ l A B)
    {x₀ : v.punctures → Loop} (hx₀ : ∀ k, A k.1 = (x₀ k).1) :
    (∀ L : principalOperators hY, HasEnds atTop W.pieces
        (fun k (a : Ioi (0 : ℝ)) => endPieces (sign_mul_self (σ := σ) k) a)
        (fun x => W.limitClass x L.1) fun k => endLoops (sign_mul_self (σ := σ) k)) ∧
      ∀ x, IsMoving (fun L : principalOperators hY => W.read L.1) fun L => W.limitClass x L.1 := by
  refine W.areEndCuts.hasEnds_isMoving W.hasCylinder (W.continuous_read.comp continuous_subtype_val)
    (fun L L' k => ?_) (W.read_mem_limitClass h hx₀) fun L => ?_
  · obtain ⟨_, B₁, h₁, rfl⟩ := L
    obtain ⟨_, B₂, h₂, rfl⟩ := L'
    have h3 := (W.isSplitting_read h₂ k continuous_const fun _ => rfl).sub
      (W.isSplitting_read h₁ k continuous_const fun _ => rfl)
    have h4 : (W.read (termOperator hY h₂.isBoundedTerm)).prodMap (periodicMap fun _ => 0) -
        (W.read (termOperator hY h₁.isBoundedTerm)).prodMap (periodicMap fun _ => 0) =
          (W.read (termOperator hY h₂.isBoundedTerm) -
            W.read (termOperator hY h₁.isBoundedTerm)).prodMap 0 :=
      ContinuousLinearMap.ext fun v => Prod.ext rfl (sub_self _)
    exact h4 ▸ h3
  · obtain ⟨_, B₁, h₁, rfl⟩ := L
    have h2 := isFredholm_termOperator hY (h.replace h₁).isBoundedTerm
      (fun z hz P => ((h.replace h₁).norm_le z hz P).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg P)))
      fun p hp => ⟨hx₀ ⟨p, hp⟩ ▸ (x₀ ⟨p, hp⟩).2.1, hx₀ ⟨p, hp⟩ ▸ (x₀ ⟨p, hp⟩).2.2,
        (h.replace h₁).hasEndLoops p hp⟩
    have h3 := (FloerAnalysis.isFredholm_equiv_comp h2 W.jets.symm W.squares).1
    rw [h.termOperator_replace h₁] at h3
    have h4 : W.read (termOperator hY h.isBoundedTerm + (termOperator hY h₁.isBoundedTerm -
      termOperator hY h.firstOrder.isBoundedTerm)) = W.read (termOperator hY h.isBoundedTerm) +
        (W.read (termOperator hY h₁.isBoundedTerm) -
          W.read (termOperator hY h.firstOrder.isBoundedTerm)) := by
      rw [read_add, read_sub]
    exact h4 ▸ h3

variable (σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare)
  (d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2) {R : Type*} [LinearOrder R] (r : v.Domain → R)

open Classical in
/-- The signs `τ x L` of the operators with the limits `x`, whose terms of order one belong to the
operator `L`, multiply if operators over the cylinder are joined to the ends. -/
structure AreSigns (τ : (v.punctures → Loop) → principalOperators hY →
    BorderFunction (MetricBundle.trivial W.metric ℂ).jets (Lp ℂ 2 W.metric.volume)) : Prop where
  orientsMoving (x : v.punctures → Loop) :
    OrientsMoving (fun L : principalOperators hY => W.read L.1) (fun L => W.limitClass x L.1) (τ x)
  exists_multiplies : ∃ a : (v.punctures → Loop) → ZMod 2,
    (∀ x (L : principalOperators hY), HasParity (W.limitClass x L.1) (a x)) ∧
    ∀ x k t (L : principalOperators hY), Multiplies atTop (W.pieces k)
      (endSign (fun k => ((σ k.1 : ℤ) : ℝ)) (fun k => r k.1) (fun _ A => d A.1) a x k t)
      (W.limitClass (update x k t) L.1) (τ (update x k t) L) (W.limitClass x L.1) (τ x L)
      (endLoops (sign_mul_self (σ := σ) k) (x k) t)
      (endSigns ((σ k.1 : ℤ) : ℝ) (fun A B : Loop => σ₀ A.1 B.1) (x k) t)

variable {σ₀ d r}

/-- **There are coherent signs.** -/
theorem exists_areSigns (hσ₀ : AreLoopSigns σ₀ d)
    (hr : ∀ p ∈ v.punctures, ∀ q ∈ v.punctures, σ p = σ q → r p = r q → p = q)
    (h : IsEndTerm σ l A B) {x₀ : v.punctures → Loop} (hx₀ : ∀ k, A k.1 = (x₀ k).1) :
    ∃ τ, W.AreSigns σ₀ d r τ := by
  classical
  have := (convex_principalOperators hY).contractibleSpace ⟨_, (h.principal (hY := hY)).2⟩
  have := (convex_principalOperators hY).locallyPathConnectedSpace
  obtain ⟨h1, h2⟩ := W.hasEnds_isMoving h hx₀
  obtain ⟨c, h3, τ, h4, h5⟩ := HasEnds.exists_orientsMoving_endSign (Z := principalOperators hY)
    (κ := v.punctures) (𝓛 := fun _ => Loop) (E₀ := fun _ => CylinderSobolev)
    (F₀ := fun _ => CylinderSquare) (D := fun L : principalOperators hY => W.read L.1)
    (𝒟 := fun x (L : principalOperators hY) => W.limitClass x L.1) (P := W.pieces)
    (Y := fun k (a : Ioi (0 : ℝ)) => endPieces (sign_mul_self (σ := σ) k) a)
    (𝒟₀ := fun k => endLoops (sign_mul_self (σ := σ) k))
    (σ₀ := fun k => endSigns ((σ k.1 : ℤ) : ℝ) (fun A B : Loop => σ₀ A.1 B.1))
    (ε := fun k : v.punctures => ((σ k.1 : ℤ) : ℝ)) (r := fun k => r k.1) (d := fun _ A => d A.1)
    h1 h2 (fun k s t => hσ₀.orients_endSigns (sign_mul_self k) s t)
    (fun k s t u => .of_forall fun a => hσ₀.multiplies_endSigns (sign_mul_self k) a s t u)
    (fun k => hσ₀.hasParity_endLoops (sign_mul_self k)) sign_mul_self fun j k hjk hjk' =>
      Subtype.ext (hr _ j.2 _ k.2 (Units.ext (Int.cast_injective hjk)) hjk')
  exact ⟨τ, h4, _, h3, h5⟩

end SurfaceEnds

end FarFloer.Taubes
