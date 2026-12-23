/-
Isomorphisms of the bundles of a closed three-orbifold after gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap

/-!
# Isomorphisms of bundles after gauge transformations

An isomorphism of two bundles over a closed three-orbifold may be changed by a gauge transformation.
Then the classes of critical connections which correspond stay the same, and so do the orientations
of the linearised equations over the cylinders.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_mul_gauge`: **gauge transformations
  change neither the classes nor the signs which correspond**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.CarriesNormalSigns.of_gauge`: the same for the
  signs of all limits.
-/

open scoped Manifold Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation carried conjugate formMap
  formMap_one_apply isInvertible_carried toForm toForm_conjugate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

section Isomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F F' : QuaternionBundle T}
  {U U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {g : M → ℍ[ℝ]}

omit [TopologicalSpace M] in
private theorem symm_apply_of_forall_eq (hg : ∀ x, g x ≠ 0)
    (hU : ∀ x q, U' x q = g x * U x q * (g x)⁻¹) (x : M) (q : ℍ[ℝ]) :
    (U' x).symm q = (U x).symm ((g x)⁻¹ * q * g x) :=
  (U' x).symm_apply_eq.2 (by simp [hU, mul_assoc, hg])

/-- The isomorphism after a gauge transformation. -/
private theorem of_mem_gaugeGroup [I.Boundaryless] [CompactSpace M] (h : F'.IsTurn F U b)
    (hg : g ∈ F.gaugeGroup) (hU : ∀ x q, U' x q = g x * U x q * (g x)⁻¹) :
    F'.IsTurn F U' (h.carry (F.gaugeTransform g 0)) := by
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hg.2 y)
  have h1 := h.isBundleMap.trans (isBundleMap_of_mem_gaugeGroup hg (U := V) fun y q =>
    (V y).symm_apply_eq.2 (by simp [hV, mul_assoc, ne_zero_of_mem_gaugeGroup hg]))
  obtain rfl : U' = fun x => (U x).trans (V x) :=
    funext fun x => LinearIsometryEquiv.ext fun q => (hU x q).trans (hV x _).symm
  have h2 : h.carry (F.gaugeTransform g 0) = fun x => b x +
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.gaugeTransform g 0 x) :=
    funext fun x => add_comm _ _
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  exact h2 ▸ IsBundleMap.isTurn h1

/-- The connections which correspond. -/
private theorem carry_eq (h : F'.IsTurn F U b) (h' : F'.IsTurn F U' b') (hg : ∀ x, g x ≠ 0)
    (hU : ∀ x q, U' x q = g x * U x q * (g x)⁻¹)
    (hb : ∀ x, b' x = h.carry (F.gaugeTransform g 0) x) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    h'.carry A = h.carry (F.gaugeTransform g A) := by
  refine funext fun x => PiLp.ext fun i => ?_
  rw [carry_apply, carry_apply, hb, carry_apply]
  simp only [PiLp.add_apply, formMap_one_apply, symm_apply_of_forall_eq hg hU, gaugeTransform_apply,
    Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add, map_add, add_assoc]

end Isomorphisms

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {U U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' : M → FormSpace} {h : F'.IsTurn F U b}
  {h' : F'.IsTurn F U' b'} {Λ Φ : Type*} [NormedAddCommGroup Λ] {P : Problem F.theory Λ Φ}
  {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P') (hP' : h'.IsImage P P') (g : F.boundedGaugeGroup)
  (hU : ∀ x q, (U' x).symm q = (U x).symm (g.1.1 x * q * (g.1.1 x)⁻¹))
include hU

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem variation_eq (x : M) (a : ImaginaryForm 4) :
    h'.variation x a = h.variation x (conjugate g.1.1 x a) :=
  toForm.injective (PiLp.ext fun i => by
    rw [toForm_variation, toForm_variation, toForm_conjugate, formMap_one_apply, formMap_one_apply]
    exact hU x _)

/-- One-forms of class `L²_1` which correspond. -/
private theorem jets_eq (J : F.imaginaryForms.jets) :
    hP'.transfer.jets J = hP.transfer.jets (conjugateJets g J) := by
  refine MetricBundle.jets_induction (P := fun J => hP'.transfer.jets J =
    hP.transfer.jets (conjugateJets g J)) (isClosed_eq hP'.transfer.jets.continuous
      (hP.transfer.jets.continuous.comp (conjugateJets g).continuous)) (fun J w _ hJ => ?_) J
  have h1 := (hP'.transfer.isJet_iff J w).2 hJ
  have h2 := (hP.transfer.isJet_iff _ _).2 (isJet_conjugateJets g hJ)
  exact Subtype.ext (h1.eq ((congrArg (F'.imaginaryForms.IsJet _) (funext fun x =>
    (variation_eq (h := h) (h' := h') g hU x (w x)).symm)).mp h2))

/-- Square integrable one-forms which correspond. -/
private theorem values_eq (l : Λ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    hP'.transfer.values l f = hP.transfer.values l (conjugateLp g.1 f) := by
  refine Lp.ext ?_
  filter_upwards [h'.exists_lpEquiv.choose_spec f, h.exists_lpEquiv.choose_spec (conjugateLp g.1 f),
    coeFn_conjugateLp g.1 f] with x h1 h2 h3
  exact h1.trans ((variation_eq g hU x _).trans ((congrArg _ h3.symm).trans h2.symm))

/-- Orientations which correspond. -/
private theorem isTurned_of_isTurned [NormedSpace ℝ Λ] {Q : Family F Λ} {Q' : Family F' Λ}
    (hQ : h.IsImage (Q.problem fun _ _ => ()) (Q'.problem fun _ _ => ()))
    (hQ' : h'.IsImage (Q.problem fun _ _ => ()) (Q'.problem fun _ _ => ()))
    (hg : ∀ A, h'.carry A = h.carry (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A))
    {S S' : Set (M → FormSpace)} (hS : ∀ A, h.carry A ∈ S' → A ∈ S) {o : Q.Signs S}
    {o' : Q'.Signs S'} (ho : o.IsInvariant) (hoo : hQ.transfer.isomorphism.IsTurned o o' 1) :
    hQ'.transfer.isomorphism.IsTurned o o' 1 := by
  intro z z' hz hzz' p q L hL hi
  have h1 : z'.1 = (z.1.1, h.carry (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2)) := by
    rw [hzz', ← hg]
    rfl
  have h2 : z'.1.2 ∈ S' := z'.2
  let z₁ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} :=
    ⟨(z.1.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2), hS _ (by rwa [h1] at h2)⟩
  have h3 := hoo z₁ z' (isField_gaugeTransform g⁻¹ hz) h1 (Orientation.corner_carried_eq
    (D' := (Q.problem fun _ _ => ()).fieldOperator) (z' := z₁.1) (a := conjugateJets g)
      (b := (conjugateLp g.1).toContinuousLinearEquiv) (Q.fieldOperator_gaugeTransform g z.1) hL)
        (isInvertible_carried hi)
  exact (congrArg (o'.sign z') (carried_eq (jets_eq hQ hQ' g hU) (values_eq hQ hQ' g hU z.1.1)
    L)).trans (h3.trans (congrArg (1 * ·) (ho g z z₁ hz rfl hL hi)))

end Forms

open SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : QuaternionBundle N.frame}
  {U U' : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {P : SliceTerm B} {g : N.Slice → ℍ[ℝ]}

/-- The connections over the cylinders which correspond. -/
private theorem cylinder_carry_eq (h : B.IsTurn N.bundle U b) (h' : B.IsTurn N.bundle U' b')
    (hg : g ∈ N.bundle.gaugeGroup) (hU : ∀ x q, U' x q = g x * U x q * (g x)⁻¹)
    (hb : b' = h.carry (N.bundle.gaugeTransform g 0)) (A : ℝ × N.Slice → FormSpace) :
    h'.cylinder.carry A = h.cylinder.carry
      (N.bundle.cylinder.gaugeTransform (fun p => ((staticInv hg).1.1 p)⁻¹) A) := by
  have h0 : (fun p => ((staticInv hg).1.1 p)⁻¹) = fun p => g p.2 := funext fun _ => inv_inv _
  rw [h0]
  refine h.cylinder.carry_eq h'.cylinder (fun p => ne_zero_of_mem_gaugeGroup hg p.2)
    (fun p => hU p.2) (fun p => ?_) A
  subst hb
  exact (h.carry_eq_liftForm_iff.2 (gaugeTransform_static hg (A := 0) (fun _ => rfl) p.1 p.2)).symm

/-- **Gauge transformations of a slice** change neither the classes nor the signs that correspond
under an isomorphism of its bundle. -/
theorem exists_mul_gauge (h : B.IsTurn N.bundle U b)
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)
    (hg : g ∈ N.bundle.gaugeGroup) (hU : ∀ x q, U' x q = g x * U x q * (g x)⁻¹) :
    ∃ (b' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (h' : B.IsTurn N.bundle U' b')
      (hP' : ∀ A, N.bundle.IsConnection A → P.function (h'.carry A) = N.term.function A),
      (∀ A, h'.carry A = h.carry (N.bundle.gaugeTransform g A)) ∧ h'.classes hP' = h.classes hP ∧
        ∀ (o : N.Signs) (o' : (N.withBundle B P).Signs), (∀ x, (o x).IsInvariant) →
          h.CarriesSigns hP o o' → h'.CarriesSigns hP' o o' := by
  have h' := h.of_mem_gaugeGroup hg hU
  have h1 := h.carry_eq h' (ne_zero_of_mem_gaugeGroup hg) hU fun _ => rfl
  have hP' (A) (hA : N.bundle.IsConnection A) : P.function (h'.carry A) = N.term.function A := by
    rw [h1, hP _ (hA.gaugeTransform hg), N.term.function_gaugeTransform hA hg]
  have h2 : h'.classes hP' = h.classes hP := Equiv.ext <| Quotient.ind fun A => by
    rw [classes_mk, classes_mk]
    refine (Quotient.sound ?_).symm
    show B.IsGaugeEquivalent (h.carry A.1) (h'.carry A.1)
    exact h1 A.1 ▸ h.isGaugeEquivalent_carry.2 ⟨g, hg, rfl⟩
  have hγ (x : ℝ × N.Slice) (q : ℍ[ℝ]) : (U' x.2).symm q =
      (U x.2).symm ((staticInv hg).1.1 x * q * ((staticInv hg).1.1 x)⁻¹) := by
    rw [symm_apply_of_forall_eq (ne_zero_of_mem_gaugeGroup hg) hU]
    exact congrArg (fun v => (U x.2).symm ((g x.2)⁻¹ * q * v)) (inv_inv _).symm
  refine ⟨_, h', hP', h1, h2, fun o o' ho hoo s t => ?_⟩
  rw [h2]
  exact isTurned_of_isTurned (staticInv hg) hγ _ _ (h.cylinder_carry_eq h' hg hU rfl)
    (fun _ => (h.carry_mem_withLimits_limits hP).1) (ho _) (hoo s t)

/-- **Gauge transformations of a slice** do not change which signs of all limits correspond. -/
theorem CarriesNormalSigns.of_gauge {h : B.IsTurn N.bundle U b}
    {hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A}
    {D : N.NormalSigns} {D' : (N.withBundle B P).NormalSigns} (hD : h.CarriesNormalSigns hP D D')
    (hN : N.term.IsRegular) (h' : B.IsTurn N.bundle U' b')
    (hP' : ∀ A, N.bundle.IsConnection A → P.function (h'.carry A) = N.term.function A)
    (hg : g ∈ N.bundle.gaugeGroup) (hU : ∀ x q, U' x q = g x * U x q * (g x)⁻¹)
    (hc : ∀ A, h'.carry A = h.carry (N.bundle.gaugeTransform g A)) :
    h'.CarriesNormalSigns hP' D D' := by
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := hD
  obtain ⟨Ψ', h1', h2', h3'⟩ := h'.exists_isomorphism hP'
  have hγ (x : ℝ × N.Slice) (q : ℍ[ℝ]) : (U' x.2).symm q =
      (U x.2).symm ((staticInv hg).1.1 x * q * ((staticInv hg).1.1 x)⁻¹) := by
    rw [symm_apply_of_forall_eq (ne_zero_of_mem_gaugeGroup hg) hU]
    exact congrArg (fun v => (U x.2).symm ((g x.2)⁻¹ * q * v)) (inv_inv _).symm
  refine ⟨Ψ', h1', h2', h3', h4.of_gauge hN ⟨g, hg⟩⁻¹ (fun K => ?_) (fun f => ?_) fun B => ?_⟩
  · rw [h1', h1]
    exact jets_eq _ _ (staticInv hg) hγ K
  · rw [h2', h2]
    exact values_eq _ _ (staticInv hg) hγ () f
  · refine Subtype.ext ((h3' B).trans ((hc B.1).trans (Eq.trans ?_ (h3 _).symm)))
    show _ = h.carry (N.bundle.gaugeTransform ((⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup)⁻¹).1 B.1)
    rw [inv_inv]

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
