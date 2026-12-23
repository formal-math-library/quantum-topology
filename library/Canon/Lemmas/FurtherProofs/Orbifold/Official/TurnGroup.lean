/-
The automorphisms of a marked bundle as a group of symmetries over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnIso
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# The group of a marked bundle over the orbifold

A group of automorphisms of a marked bundle which acts freely on the critical connections is a group
of symmetries of the bundle of quaternion algebras over the orbifold.

## Main definition

* `turnGroup 𝔗`: the automorphisms over the orbifold which belong to those in `𝔗`.

## Main results

* `turn_conjTurn`: the automorphisms of unit sections.
* `IsSymmetryGroup.isSymmetryGroup_turnGroup`: they are symmetries of the slice.
* `IsSymmetryGroup.orbit_eq_iff`: their orbits.
-/

open scoped Manifold Quaternion
open InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FarTopology.Excision.ParallelFrame (conjTurn)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (formMap_one_apply)
open FurtherProofs.InstantonKnot.Official (isRotation_of_lifts quaternionTurn
  quaternionTurn_mul_apply quaternionTurn_of_lifts quaternionTurn_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Turns

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M K}

/-- The automorphisms of the bundle over the orbifold which belong to those in `𝔗`. -/
def turnGroup (𝔗 : Set (FrameZeroForm A)) : Subgroup (Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  .closure (turn '' 𝔗)

variable {P : BifoldBundle A} {τ σ : FrameZeroForm A}

private theorem turn_mul (hτ : P.IsBundleIso P τ) (hσ : P.IsBundleIso P σ) :
    turn (fun i x => τ i x * σ i x) = turn τ * turn σ :=
  funext fun _ => LinearIsometryEquiv.ext fun q => quaternionTurn_mul_apply
    (hτ.2.1 _ _ (Over.coord_mem _)) (hσ.2.1 _ _ (Over.coord_mem _)) q

/-- **Unit sections** turn the fibres by conjugation. -/
theorem turn_conjTurn {q : A.Index → Coord n → ℍ[ℝ]} (hq : IsUnitSection P q)
    (p : Bifold A) (w : ℍ[ℝ]) : turn (fun i x => conjTurn (q i x)) p w =
      toGauge q p * w * (toGauge q p)⁻¹ := by
  have h1 := hq.liftsRotation (Over.coord_mem (lift p : Over A))
  refine (quaternionTurn_of_lifts (isRotation_of_lifts h1) h1 w).trans ?_
  rw [toGauge, Quaternion.inv_def]
  simp [Quaternion.normSq_eq_norm_mul_self, h1.1]

private theorem turn_star (hτ : P.IsBundleIso P τ) :
    turn (fun i x => star (τ i x)) = (turn τ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ((turn_mul (isBundleIso_star hτ) hτ).symm.trans
    (funext fun p => LinearIsometryEquiv.ext fun q => ?_))
  rw [turn, (hτ.2.1 _ _ (Over.coord_mem _)).1]
  exact quaternionTurn_one q

end Turns

section Carry

variable {N : BifoldSlice} {τ : FrameZeroForm N.atlas} (hτ : N.bundle.IsBundleIso N.bundle τ)
  {D C : FrameOneForm N.atlas}
include hτ

private theorem exists_isTurn : ∃ c, N.quaternions.IsTurn N.quaternions (turn τ) c := by
  obtain ⟨B, hB, h1⟩ := exists_isConnection_carries hτ N.isConnection
  exact ⟨_, (isBundleMap_turn _ N.isOriented _ N.isConnection N.isConnection hτ hB h1).isTurn⟩

/-- The connections which correspond under an automorphism. -/
private theorem carry_toForm {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hc : N.quaternions.IsTurn N.quaternions (turn τ) c) (hD : N.bundle.IsConnection D)
    (hC : N.bundle.IsConnection C) (h : Carries τ D C) :
    hc.carry (toForm N.metric N.convex_domain (C - N.form)) =
      toForm N.metric N.convex_domain (D - N.form) := by
  obtain ⟨B, hB, h1⟩ := exists_isConnection_carries hτ N.isConnection
  rw [hc.carry_eq (isBundleMap_turn _ N.isOriented _ N.isConnection N.isConnection hτ hB h1).isTurn
    (isConnection_toForm _ _ _ N.isConnection (isOneForm_sub hC N.isConnection))]
  exact ((toForm_sub_eq _ _ hτ hB N.isConnection hC h1 hD).1 h).symm

end Carry

variable {N : BifoldSlice} {U w : Set N.Space} {π : InstantonWeb.Perturbation N.atlas U w}
  {L : SpinLift N.bundle (U \ (N.singular ∪ w))} {𝔗 : Set (FrameZeroForm N.atlas)}
  (h : IsSymmetryGroup N.metric π L 𝔗) {S : SliceTerm N.quaternions}

private theorem exists_toForm_eq {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : N.quaternions.IsConnection A) :
    ∃ C, N.bundle.IsConnection C ∧ toForm N.metric N.convex_domain (C - N.form) = A :=
  ⟨_, isConnection_add_ofForm _ _ _ N.isConnection hA,
    toForm_add_ofForm_sub _ _ _ N.isConnection hA⟩

namespace IsSymmetryGroup

include h

private theorem mem_of_isUnitSection {q : N.atlas.Index → Coord 3 → ℍ[ℝ]}
    (hq : IsUnitSection N.bundle q) : (fun i x => conjTurn (q i x)) ∈ 𝔗 :=
  h.mem_of_isCompatible hq.isBundleIso fun _ T L => hq.isCompatible L T

private theorem exists_turn_eq {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hu : u ∈ N.quaternions.innerAutomorphisms) : ∃ τ ∈ 𝔗, turn τ = u := by
  obtain ⟨v, hv, hvu⟩ := hu
  obtain ⟨q, hq, rfl⟩ := exists_isUnitSection_of_mem_gaugeGroup _ _ _ N.isConnection hv
  exact ⟨_, h.mem_of_isUnitSection hq, funext fun p => LinearIsometryEquiv.ext fun w =>
    (turn_conjTurn hq p w).trans (hvu p w).symm⟩

theorem mem_turnGroup_iff {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} :
    u ∈ turnGroup 𝔗 ↔ ∃ τ ∈ 𝔗, turn τ = u := by
  refine ⟨fun hu => ?_, fun hu => Subgroup.subset_closure hu⟩
  induction hu using Subgroup.closure_induction with
  | mem u hu => exact hu
  | one => exact h.exists_turn_eq (one_mem _)
  | mul u v _ _ hu hv =>
    obtain ⟨τ, hτ, rfl⟩ := hu
    obtain ⟨σ, hσ, rfl⟩ := hv
    exact ⟨_, h.mul_mem hτ hσ, turn_mul (h.isBundleIso hτ) (h.isBundleIso hσ)⟩
  | inv u _ hu =>
    obtain ⟨τ, hτ, rfl⟩ := hu
    exact ⟨_, h.star_mem hτ, turn_star (h.isBundleIso hτ)⟩

section Free

variable (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
  {τ : FrameZeroForm N.atlas} (hτ : τ ∈ 𝔗) {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hc : N.quaternions.IsTurn N.quaternions (turn τ) c)
include hS hτ

/-- The automorphisms commute with the term. -/
private theorem keeps_toFun : hc.Keeps S.toFun := fun A hA x => by
  have hτ' := h.isBundleIso hτ
  obtain ⟨C, hC, rfl⟩ := exists_toForm_eq hA
  obtain ⟨D, hD, hDC⟩ := exists_isConnection_carries hτ' hC
  rw [carry_toForm hτ' hc hD hC hDC, hS D hD, hS C hC,
    (h.keeps hτ).gradient_eq_of_carries hτ' hD hC hDC]
  refine PiLp.ext fun j => ?_
  rw [formMap_one_apply]
  refine (LinearIsometryEquiv.eq_symm_apply _).2 (turn_toForm _ _ hτ'
    (isOneForm_gradient π N.metric L hD) (fun i x hx μ => ?_) x j)
  rw [conjForm, mul_assoc, (hτ'.2.1 i x hx).1, mul_one]

/-- The automorphisms act freely. -/
private theorem isInner {X : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : S.IsCritical X)
    (hg : N.quaternions.IsGaugeEquivalent (hc.carry X) X) : hc.IsInner := by
  have hτ' := h.isBundleIso hτ
  obtain ⟨C, hC, rfl⟩ := exists_toForm_eq hX.1
  obtain ⟨D, hD, hDC⟩ := exists_isConnection_carries hτ' hC
  rw [carry_toForm hτ' hc hD hC hDC] at hg
  obtain ⟨q, hq, hqc⟩ := exists_isUnitSection_of_isGaugeEquivalent _ _ _ N.isConnection hD hC hg
  have hσ := hq.isBundleIso
  have h1 := h.star_mem (h.mem_of_isUnitSection hq)
  have h2 := h.eq_one (h.mul_mem hτ h1) ((isCritical_toForm_iff _ _ _ N.isConnection hS hC).1 hX)
    (carries_trans (h.isBundleIso h1).1 hτ'.1 (carries_symm hσ.1 hσ.2.1 hqc) hDC)
  have h3 := hq.toGauge_mem_gaugeGroup N.metric N.isOriented N.convex_domain N.isConnection
  refine ⟨_, h3, fun p w => ?_⟩
  have h4 : turn τ p = turn (fun i x => conjTurn (q i x)) p := by
    have hp := Over.coord_mem (lift p : Over N.atlas)
    refine congrArg quaternionTurn ?_
    rw [← mul_one (τ _ _), ← (hσ.2.1 _ _ hp).1, ← mul_assoc, h2 _ _ hp, one_mul]
  rw [h4, LinearIsometryEquiv.symm_apply_eq, turn_conjTurn hq]
  simp [mul_assoc, QuaternionBundle.ne_zero_of_mem_gaugeGroup h3 p]

end Free

/-- **The automorphisms of a marked bundle** as symmetries of the slice. -/
theorem isSymmetryGroup_turnGroup
    (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S) :
    (N.datum S).IsSymmetryGroup (turnGroup (A := N.atlas) 𝔗) where
  le_automorphisms u hu := by
    obtain ⟨τ, hτ, rfl⟩ := h.mem_turnGroup_iff.1 hu
    exact (exists_isTurn (h.isBundleIso hτ)).imp fun _ => QuaternionBundle.IsTurn.isBundleMap
  innerAutomorphisms_le u hu := h.mem_turnGroup_iff.2 (h.exists_turn_eq hu)
  isFreeSymmetry {u c} hc hu := by
    obtain ⟨τ, hτ, rfl⟩ := h.mem_turnGroup_iff.1 hu
    exact ⟨h.keeps_toFun hS hτ hc, h.isInner hS hτ hc⟩

/-- Gauge equivalent connections correspond under an automorphism. -/
private theorem exists_carries_of_isGaugeEquivalent {D C : FrameOneForm N.atlas}
    (hD : N.bundle.IsConnection D) (hC : N.bundle.IsConnection C)
    (e : N.quaternions.IsGaugeEquivalent (toForm N.metric N.convex_domain (D - N.form))
      (toForm N.metric N.convex_domain (C - N.form))) : ∃ τ ∈ 𝔗, Carries τ D C := by
  obtain ⟨q, hq, h1⟩ := exists_isUnitSection_of_isGaugeEquivalent _ _ _ N.isConnection hD hC e
  exact ⟨_, h.mem_of_isUnitSection hq, h1⟩

/-- Critical connections which correspond under an automorphism in `𝔗`. -/
private def setoid : Setoid {B // S.IsCritical B} where
  r X Y := ∃ τ ∈ 𝔗, Carries τ (N.form + ofForm N.metric N.convex_domain N.bundle X.1)
    (N.form + ofForm N.metric N.convex_domain N.bundle Y.1)
  iseqv := by
    refine ⟨fun X => ?_, fun ⟨τ, hτ, h1⟩ => ?_, fun ⟨τ, hτ, h1⟩ ⟨σ, hσ, h2⟩ => ?_⟩
    · have hC := isConnection_add_ofForm N.metric N.isOriented N.convex_domain N.isConnection X.2.1
      exact h.exists_carries_of_isGaugeEquivalent hC hC (.refl _)
    · exact ⟨_, h.star_mem hτ, carries_symm (h.isBundleIso hτ).1 (h.isBundleIso hτ).2.1 h1⟩
    · exact ⟨_, h.mul_mem hσ hτ, carries_trans (h.isBundleIso hτ).1 (h.isBundleIso hσ).1 h1 h2⟩

private theorem setoid_of_carry {τ : FrameZeroForm N.atlas} (hτ : τ ∈ 𝔗)
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hc : N.quaternions.IsTurn N.quaternions (turn τ) c) {X Y : {B // S.IsCritical B}}
    (hXY : hc.carry X.1 = Y.1) : h.setoid X Y := by
  have hX := isConnection_add_ofForm N.metric N.isOriented N.convex_domain N.isConnection X.2.1
  obtain ⟨D, hD, hDX⟩ := exists_isConnection_carries (h.isBundleIso hτ) hX
  have h1 := carry_toForm (h.isBundleIso hτ) hc hD hX hDX
  rw [toForm_add_ofForm_sub _ N.isOriented _ N.isConnection X.2.1, hXY] at h1
  refine h.setoid.symm ⟨τ, hτ, ?_⟩
  rwa [h1, ofForm_toForm _ _ (isOneForm_sub hD N.isConnection), add_sub_cancel]

/-- **The orbits** are the classes of critical connections modulo `𝔗`. -/
theorem orbit_eq_iff {X Y : {B // S.IsCritical B}} :
    SliceDatum.orbit (N := N.datum S) (turnGroup (A := N.atlas) 𝔗) ⟦X⟧ =
        SliceDatum.orbit (N := N.datum S) (turnGroup (A := N.atlas) 𝔗) ⟦Y⟧ ↔
      ∃ τ ∈ 𝔗, Carries τ (N.form + ofForm N.metric N.convex_domain N.bundle X.1)
        (N.form + ofForm N.metric N.convex_domain N.bundle Y.1) := by
  have hC (X : {B // S.IsCritical B}) :=
    isConnection_add_ofForm N.metric N.isOriented N.convex_domain N.isConnection X.2.1
  have hX (X : {B // S.IsCritical B}) :=
    toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain N.isConnection X.2.1
  refine ⟨fun e => ?_, fun ⟨τ, hτ, h1⟩ => ?_⟩
  · have h1 {X Y : {B // S.IsCritical B}} (e : S.criticalSetoid X Y) : h.setoid X Y :=
      h.exists_carries_of_isGaugeEquivalent (hC X) (hC Y) (by rw [hX, hX]; exact e)
    let f : (N.datum S).Orbit (turnGroup (A := N.atlas) 𝔗) → Quotient h.setoid :=
      Quot.lift (Quotient.map id fun _ _ e => h1 e) fun x y => ?_
    · exact Quotient.exact (congrArg f e)
    · rintro ⟨u, hu, c, hc, A, B, rfl, rfl, hAB⟩
      obtain ⟨τ, hτ, rfl⟩ := h.mem_turnGroup_iff.1 hu
      exact Quotient.sound (h.setoid_of_carry hτ hc hAB)
  · obtain ⟨c, hc⟩ := exists_isTurn (h.isBundleIso hτ)
    have h2 := carry_toForm (h.isBundleIso hτ) hc (hC X) (hC Y) h1
    rw [hX, hX] at h2
    have h3 : turn τ ∈ turnGroup 𝔗 := h.mem_turnGroup_iff.2 ⟨τ, hτ, rfl⟩
    exact (Quot.sound ⟨_, h3, c, hc, Y, X, rfl, rfl, h2⟩).symm

end IsSymmetryGroup

end FurtherProofs.Orbifold.Official
