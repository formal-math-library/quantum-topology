/-
Critical connections of closed three-orbifolds with isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Critical connections for isomorphic bundles

Let two bundles over a closed three-orbifold be isomorphic, and let perturbations of the
Chern-Simons functions have the same values at corresponding connections. Then the classes of
critical connections correspond, the connections near them and the functions which tell them apart.
Over the cylinders the perturbed equations correspond, and the limits of their solutions.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.classes`: **the classes of critical
  connections** which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isRegular`: non-degenerate ones.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isClock_classes`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isIndicator_classes`: clocks and indicators.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isImage_family`: the equations over the
  cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_mem_withLimits_limits`: the limits.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot
  (formMap formMap_formMap formMap_one_apply headForm norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

open SliceDatum

/-- Conditions on gauge transforms. -/
private theorem exists_gaugeTransform_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace J X] {n : ℕ} {T : MetricFrame J X n}
    {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {p : (X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → Prop} :
    (∃ g ∈ F.gaugeGroup, p (F.gaugeTransform g A)) ↔ ∃ C, F.IsGaugeEquivalent A C ∧ p C :=
  ⟨fun ⟨g, hg, h⟩ => ⟨_, ⟨g, hg, rfl⟩, h⟩, fun ⟨_, ⟨g, hg, h⟩, h'⟩ => ⟨g, hg, h ▸ h'⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : QuaternionBundle N.frame}
  {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
  (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)

omit [J.Boundaryless] in
include h hP in
/-- The functions of corresponding connections. -/
private theorem function_eq (A A' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (_ : B.IsConnection A)
    (hA' : N.bundle.IsConnection A')
    (hAA' : ∀ x, A x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A' x) + b x) :
    P.function A = N.term.function A' :=
  (congrArg P.function (funext hAA')).trans (hP A' hA')

include hP in
/-- **The gradients** at corresponding connections. -/
theorem toFun_carry (hA : N.bundle.IsConnection A) (x : N.Slice) :
    P.toFun (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (N.term.toFun A x) :=
  h.isBundleMap.toFun_eq (h.function_eq hP) hA (h.carry_apply A) x

include hP in
/-- Critical connections correspond. -/
theorem isCritical_carry : P.IsCritical (h.carry A) ↔ N.term.IsCritical A := by
  obtain ⟨G, h1, -, h2, -⟩ := h.isBundleMap.exists_carry (h.function_eq hP)
  rw [← h2, (h1 (h.carry A) A).2 fun x => h.carry_apply A x]

include hP in
/-- **Non-degenerate critical connections** correspond. -/
theorem isRegular (hN : N.term.IsRegular) : P.IsRegular := by
  refine h.symm.isBundleMap.isRegular (fun A A' hA _ hAA' => ?_) hN
  refine (hP A hA).symm.trans (congrArg P.function (funext fun x => ?_))
  rw [h.carry_apply, hAA', map_add, map_neg, formMap_formMap, formMap_formMap]
  simp

/-- The critical connections which correspond. -/
def critical : {A // N.term.IsCritical A} ≃ {A // P.IsCritical A} :=
  h.carry.subtypeEquiv fun _ => (h.isCritical_carry hP).symm

/-- **The classes of critical connections** which correspond. -/
def classes : N.CriticalClass ≃ (N.withBundle B P).CriticalClass :=
  Quotient.congr (h.critical hP) fun _ _ => h.isGaugeEquivalent_carry.symm

theorem classes_mk (A : {A // N.term.IsCritical A}) :
    h.classes hP ⟦A⟧ = ⟦⟨h.carry A.1, (h.isCritical_carry hP).2 A.2⟩⟧ := rfl

/-- **Connections near critical ones** correspond. -/
theorem isNear_classes {s : N.CriticalClass} {δ : ℝ} :
    (N.withBundle B P).IsNear δ (h.carry A) (h.classes hP s) ↔ N.IsNear δ A s := by
  have h1 (X : {A // N.term.IsCritical A}) : (∃ g ∈ B.gaugeGroup,
      ∀ y, ‖B.gaugeTransform g (h.carry A) y - h.carry X.1 y‖ ≤ δ) ↔
        ∃ g ∈ N.bundle.gaugeGroup, ∀ y, ‖N.bundle.gaugeTransform g A y - X.1 y‖ ≤ δ := by
    refine (exists_gaugeTransform_iff (p := fun C => ∀ y, ‖C y - h.carry X.1 y‖ ≤ δ)).trans
      (Iff.trans ?_ (exists_gaugeTransform_iff (p := fun C => ∀ y, ‖C y - X.1 y‖ ≤ δ)).symm)
    refine h.carry.surjective.exists.trans (exists_congr fun C => ?_)
    simp only [h.isGaugeEquivalent_carry, h.norm_carry_sub]
  exact (h.critical hP).surjective.exists.trans
    (exists_congr fun X => and_congr ((h.classes hP).apply_eq_iff_eq (x := ⟦X⟧)) (h1 X))

variable {S : SliceTerm N.bundle} {S' : SliceTerm B}
  (hS : ∀ A, S'.function (h.carry A) = S.function A)
include hS

/-- **Clocks** correspond. -/
theorem isClock_classes {s : N.CriticalClass} :
    (N.withBundle B P).IsClock S' (h.classes hP s) ↔ N.IsClock S s := by
  refine exists_congr fun δ => and_congr_right' (h.carry.surjective.forall.trans ?_)
  refine forall_congr' fun A => imp_congr h.isConnection_carry (and_congr ?_ ?_)
  · exact imp_congr (h.isNear_classes hP) (by rw [hS])
  · refine (h.classes hP).surjective.forall.trans (forall_congr' fun s' => ?_)
    exact imp_congr (h.classes hP).apply_eq_iff_eq.not
      (imp_congr (h.isNear_classes hP) (by rw [hS]))

/-- **Indicators** correspond. -/
theorem isIndicator_classes {Z : Set (N.withBundle B P).CriticalClass} :
    IsIndicator (N := N.withBundle B P) S' Z ↔ IsIndicator S (h.classes hP ⁻¹' Z) := by
  refine exists_congr fun δ => and_congr_right' (h.carry.surjective.forall.trans ?_)
  refine forall_congr' fun A => imp_congr h.isConnection_carry ?_
  refine (h.classes hP).surjective.forall.trans (forall_congr' fun s => ?_)
  exact imp_congr (h.isNear_classes hP) (by rw [hS]; rfl)

omit hS

omit [J.Boundaryless] in
/-- Connections over the cylinder which are equal to one on the slice at a point. -/
theorem carry_eq_liftForm_iff {A : ℝ × N.Slice → FormSpace}
    {C : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : ℝ × N.Slice} :
    h.cylinder.carry A p = liftForm (h.carry C p.2) ↔ A p = liftForm (C p.2) := by
  have h1 : liftForm (h.carry C p.2) =
      formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (liftForm (C p.2)) + headForm 3 ℍ[ℝ] (b p.2) :=
    PiLp.ext fun i => by
      rw [PiLp.add_apply, formMap_one_apply]
      refine Fin.cases ((add_zero _).trans (map_zero _)).symm (fun i => ?_) i
      exact congrArg (· + b p.2 i) (formMap_one_apply (U p.2).symm (C p.2) i)
  rw [h1, h.cylinder.carry_apply, add_left_inj, ← sub_eq_zero, ← map_sub, ← norm_eq_zero,
    norm_formMap_one, norm_eq_zero, sub_eq_zero]

/-- **Connections over the cylinders which correspond** have limits which correspond. -/
theorem carry_mem_withLimits_limits {A : ℝ × N.Slice → FormSpace} {s t : N.CriticalClass} :
    h.cylinder.carry A ∈ (N.withBundle B P).cylinder.withLimits
        (limits (h.classes hP s) (h.classes hP t)) ↔ A ∈ N.cylinder.withLimits (limits s t) := by
  have h1 (X : {A // N.term.IsCritical A}) (s : N.CriticalClass) :
      (⟦h.critical hP X⟧ : (N.withBundle B P).CriticalClass) = h.classes hP s ↔
        (⟦X⟧ : N.CriticalClass) = s :=
    (h.classes hP).apply_eq_iff_eq (x := ⟦X⟧)
  refine h.cylinder.carry.surjective.exists.trans (exists_congr fun A₀ => exists_congr fun R => ?_)
  refine and_congr h.cylinder.isConnection_carry (and_congr h.cylinder.inClass_carry ?_)
  refine forall_congr' fun k => ?_
  rcases k with k | k
  · exact (h.critical hP).surjective.exists.trans (exists_congr fun X => and_congr (h1 X s)
      (forall₂_congr fun τ y => imp_congr_right fun _ =>
        h.carry_eq_liftForm_iff (A := A₀) (C := X.1)))
  · exact (h.critical hP).surjective.exists.trans (exists_congr fun X => and_congr (h1 X t)
      (forall₂_congr fun τ y => imp_congr_right fun _ =>
        h.carry_eq_liftForm_iff (A := A₀) (C := X.1)))

include hP in
/-- **The equations over the cylinders** correspond. -/
theorem isImage_family {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {f f' : Λ → (ℝ × N.Slice → FormSpace) → Φ} (hf : ∀ l A, f' l (h.cylinder.carry A) = f l A) :
    h.cylinder.IsImage ((N.family Λ).problem f) (((N.withBundle B P).family Λ).problem f') where
  metric_eq _ _ := rfl
  term_eq l A x hA := by
    show ((N.withBundle B P).family Λ).term l (h.cylinder.carry A) x =
      formMap 1 ((U x.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((N.family Λ).term l A x)
    rw [SliceDatum.family, SliceDatum.family, Perturbation.family_term, Perturbation.family_term]
    refine (P.perturbation_toFun _ _ _ x).trans (Eq.trans ?_ (congrArg _
      (N.term.perturbation_toFun _ _ A x).symm))
    rw [one_smul, one_smul, h.timeSlice_carry,
      h.toFun_carry hP (hA.isConnectionPath_timeSlice.isConnection _)]
    refine PiLp.ext fun i => Eq.trans ?_ (formMap_one_apply _ _ i).symm
    exact Fin.cases (map_zero _).symm (fun i => formMap_one_apply _ _ i) i
  condition_eq := hf

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
