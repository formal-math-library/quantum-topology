/-
Numbers of trajectories for isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Terms
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Signs

/-!
# Numbers of trajectories for isomorphic bundles

Let two bundles over a closed three-orbifold be isomorphic, and let perturbations of the
Chern-Simons functions have the same values at corresponding connections. Then the trajectories
correspond. If one of the perturbations has regular trajectories, then also the other one, and the
numbers of trajectories are the same for orientations which correspond.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.CarriesSigns hP o o'`: the orientations `o'` of
  the linearised equations are those which the isomorphism carries over from `o`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.IsImage.number_eq`: numbers of solutions with
  conditions, for isomorphic bundles over a four-orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isRegularTo`: regular trajectories.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.hasParity_cylinder`: the parities.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.CarriesSigns.isCount`: **the numbers of
  trajectories**.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation bordered carried corner
  corner_bordered formMap_formMap isInvertible_bordered isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Isomorphisms of problems and the operators with finite borders. -/
private theorem Problem.Isomorphism.bordered_operators {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] {𝒯 𝒯' : Theory T V D} {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ} (e : P.Isomorphism P') (l : Λ)
    (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) :
    bordered (e.operators l L) = carried e.jets (e.values l) (bordered L) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := (congrArg (fun J => e.operators l L ((Module.finBasis ℝ Λ).equivFunL.symm x.2, J))
    (e.jets.apply_symm_apply x.1)).symm.trans (e.operators_apply _ _ _ _)
  exact congrArg (fun v : Lp D 2 T.volume × Φ => (v.1, (Module.finBasis ℝ Φ).equivFunL v.2)) h1

namespace QuaternionBundle.IsTurn

/-- **Solutions with conditions** correspond, and their signs. -/
theorem IsImage.number_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
    {h : F'.IsTurn F U b} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {P : Family F Λ} {P' : Family F' Λ}
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
    {C : Λ → (M → FormSpace) → Φ} {C' : Λ → (M → FormSpace) → Φ}
    (hC : ∀ l A, C' l (h.carry A) = C l A) (hC' : F'.theory.IsCondition C')
    {S S' : Set (M → FormSpace)} (hS : ∀ A, h.carry A ∈ S' ↔ A ∈ S) {o : P.Signs S}
    {o' : P'.Signs S'} (ho : o'.IsInvariant) (hoo : hP.transfer.isomorphism.IsTurned o o' 1) :
    (P'.problem C').number {z | z.2 ∈ S'} o'.sgn = (P.problem C).number {z | z.2 ∈ S} o.sgn := by
  have hI : h.IsImage (P.problem C) (P'.problem C') := ⟨hP.metric_eq, hP.term_eq, hC⟩
  set e := hI.transfer.isomorphism
  have hK : e.pairs ⁻¹' {z | z.2 ∈ S'} = {z | z.2 ∈ S} := ext fun z => hS z.2
  refine (e.number_eq (K := {z | z.2 ∈ S'}) (sgn := o'.sgn) fun z hz z' hz' h1 h2 hr =>
    ho.sgn_eq hC' hz.1.isField hz'.1.isField hz.2 hz'.2 h1 h2 hr).symm.trans ?_
  rw [hK]
  refine finsum_congr fun c => ?_
  split_ifs with hr
  · obtain ⟨L, hL, hi⟩ := hr
    have hz := c.out.2.2
    have hz' := (hS _).2 hz
    beta_reduce
    rw [hL.linearization_eq]
    refine (dif_pos hz').trans (Eq.trans ?_ (dif_pos hz).symm)
    refine (congrArg (o'.sign _) (e.bordered_operators _ L)).trans ?_
    exact (hoo ⟨_, hz⟩ ⟨_, hz'⟩ c.out.2.1.isField rfl ((corner_bordered L).trans
      (Family.fst_comp_eq_fieldOperator hL c.out.2.1.isField)) (isInvertible_bordered hi)).trans
        (one_mul _)
  · rfl

open SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : QuaternionBundle N.frame}
  {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

section Regular

variable (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
  (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)

/-- The limits of a connection over the cylinder come from classes on the first bundle. -/
private theorem exists_limits_eq (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N.withBundle B P)
    (fun _ : Fin 1 => N.withBundle B P) k).CriticalClass) :
    ∃ s t, x = limits (h.classes hP s) (h.classes hP t) := by
  obtain ⟨s, hs⟩ := (h.classes hP).surjective (x (.inl 0))
  obtain ⟨t, ht⟩ := (h.classes hP).surjective (x (.inr 0))
  refine ⟨s, t, funext fun k => ?_⟩
  rcases k with k | k
  · rw [Subsingleton.elim k 0]
    exact hs.symm
  · rw [Subsingleton.elim k 0]
    exact ht.symm

include hP in
/-- **Regular trajectories** correspond. -/
theorem isRegularTo {k : ℤ}
    (hN : ∀ x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass,
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} k)
    (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N.withBundle B P)
      (fun _ : Fin 1 => N.withBundle B P) k).CriticalClass) :
    (N.withBundle B P).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (N.withBundle B P).cylinder.withLimits x} k := by
  obtain ⟨s, t, rfl⟩ := h.exists_limits_eq hP x
  have h1 := h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl
  refine h1.transfer.isomorphism.isRegularTo_iff.2 ((hN (limits s t)).mono fun z hz => ?_)
  exact (h.carry_mem_withLimits_limits hP).1 hz

/-- **The parities** of the linearised equations over the cylinder. -/
theorem hasParity_cylinder {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0))) :
    (N.withBundle B P).cylinder.HasParity ((N.withBundle B P).family Unit) fun x =>
      d ((h.classes hP).symm (x (.inl 0))) + d ((h.classes hP).symm (x (.inr 0))) := by
  intro x z hz p q S hS hi
  obtain ⟨s, t, rfl⟩ := h.exists_limits_eq hP x
  obtain ⟨l, A⟩ := z
  obtain ⟨A, rfl⟩ := h.cylinder.carry.surjective A
  have h1 := h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl
  let a : B.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets :=
    h1.transfer.jets.symm
  let c : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume := (h1.transfer.values l).symm
  have h2 (K : B.cylinder.imaginaryForms.jets) :
      ((N.family Unit).problem fun _ _ => ()).fieldOperator (l, A) (a K) =
        c ((((N.withBundle B P).family Unit).problem
          fun _ _ => ()).fieldOperator (l, h.cylinder.carry A) K) :=
    (h1.transfer.values l).eq_symm_apply.2 ((h1.fieldOperator_carry (l, A) _).symm.trans
      (congrArg _ (h1.transfer.jets.apply_symm_apply K)))
  exact (hd (x := limits s t) (z := (l, A)) ((h.carry_mem_withLimits_limits hP).1 hz)
    (S := carried a c S) (Orientation.corner_carried_eq h2 hS) (isInvertible_carried hi)).trans
      (congrArg₂ (fun u v => d u + d v) ((h.classes hP).symm_apply_apply s).symm
        ((h.classes hP).symm_apply_apply t).symm)

/-- The orientations `o'` of the linearised equations over the second cylinder are those which the
isomorphism of the bundles carries over from the orientations `o` over the first one. -/
def CarriesSigns (o : N.Signs) (o' : (N.withBundle B P).Signs) : Prop :=
  ∀ s t, (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl).transfer.isomorphism.IsTurned (o (limits s t))
      (o' (limits (h.classes hP s) (h.classes hP t))) 1

end Regular

variable {h : B.IsTurn N.bundle U b} {P : SliceTerm B}
  {hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A}
  {o : N.Signs} {o' : (N.withBundle B P).Signs}

/-- The numbers of trajectories which correspond, with conditions which correspond. -/
private theorem CarriesSigns.hasNumber (ho : h.CarriesSigns hP o o')
    (ho' : ∀ x, (o' x).IsInvariant) {f f' : (ℝ × N.Slice → FormSpace) → ℝ}
    (hf : ∀ A, f' (h.cylinder.carry A) = f A)
    (hC : B.cylinder.theory.IsCondition fun (_ : Unit) A => f' A) {s t : N.CriticalClass} {n : ℤ}
    (hn : HasNumber o s t f n) :
    HasNumber (N := N.withBundle B P) o' (h.classes hP s) (h.classes hP t) f' n := by
  have hI := h.isImage_family hP (Λ := Unit) (f := fun _ A => f A) (f' := fun _ A => f' A)
    fun _ A => hf A
  have hI₀ := h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl
  refine ⟨hI.transfer.isomorphism.isRegularTo_iff.2 (hn.1.mono fun z hz => ?_),
    (hI₀.number_eq (fun _ A => hf A) hC (fun A => h.carry_mem_withLimits_limits hP) (ho' _)
      (ho s t)).trans hn.2⟩
  exact (h.carry_mem_withLimits_limits hP).1 hz

omit [J.Boundaryless] in
/-- The clocks of corresponding connections. -/
private theorem clock_carry {S : SliceTerm N.bundle} {S' : SliceTerm B}
    (hS : ∀ A, S'.function (h.carry A) = S.function A) (ρ R : ℝ) (A : ℝ × N.Slice → FormSpace) :
    (N.withBundle B P).cylinder.clock (k := .inr 0) S' ρ R (h.cylinder.carry A) =
        N.cylinder.clock (k := .inr 0) S ρ R A ∧
      (N.withBundle B P).cylinder.clock (k := .inl 0) S' ρ R (h.cylinder.carry A) =
        N.cylinder.clock (k := .inl 0) S ρ R A := by
  constructor
  · refine congrArg (InstantonKnot.clock ρ R) (funext fun t => ?_)
    exact (congrArg S'.function (h.timeSlice_carry A _)).trans (hS _)
  · refine congrArg (InstantonKnot.clock ρ R) (funext fun t => ?_)
    exact (congrArg S'.function (h.timeSlice_carry A _)).trans (hS _)

/-- **The numbers of trajectories** are the same. -/
theorem CarriesSigns.isCount (ho : h.CarriesSigns hP o o') (ho' : ∀ x, (o' x).IsInvariant)
    {n : N.CriticalClass → N.CriticalClass → ℤ} (hn : IsCount o n) :
    IsCount (N := N.withBundle B P) o' fun s t =>
      n ((h.classes hP).symm s) ((h.classes hP).symm t) := by
  obtain ⟨K, hK⟩ := h.symm.exists_sliceTerm
  have h1 (S' : SliceTerm B) : ∃ S : SliceTerm N.bundle,
      ∀ A, S'.function (h.carry A) = S.function A := by
    obtain ⟨S, -, -, hS, -⟩ := hK S'
    refine ⟨S, fun A => (hS _).symm.trans (congrArg S.function (funext fun x => ?_))⟩
    rw [h.symm.carry_apply, h.carry_apply, map_add, formMap_formMap]
    simp
  have h2 {s t : N.CriticalClass} (Z : Set (N.withBundle B P).CriticalClass) :
      ((h.classes hP ⁻¹' Z).indicator 1 s - (h.classes hP ⁻¹' Z).indicator 1 t) * n s t =
        (Z.indicator 1 (h.classes hP s) - Z.indicator 1 (h.classes hP t)) *
          n ((h.classes hP).symm (h.classes hP s)) ((h.classes hP).symm (h.classes hP t)) := by
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  constructor
  · intro S' Z hS'
    obtain ⟨S, hS⟩ := h1 S'
    filter_upwards [hn.outgoing ((h.isIndicator_classes hP hS).1 hS')] with ρ hρ c hc R hR
    refine (h.classes hP).surjective.forall₂.2 fun s t => h2 Z ▸ ho.hasNumber ho'
      (fun A => congrArg (· - c) (clock_carry hS ρ R A).1) ?_ (hρ c hc R hR s t)
    exact ((N.withBundle B P).cylinder.isCondition_clock (k := .inr 0) S' hR Unit).comp
      (f := fun x => x.2 - c) (contDiff_snd.sub contDiff_const)
  · intro S' Z hS'
    obtain ⟨S, hS⟩ := h1 S'
    filter_upwards [hn.incoming ((h.isIndicator_classes hP hS).1 hS')] with ρ hρ c hc R hR
    refine (h.classes hP).surjective.forall₂.2 fun s t => h2 Z ▸ ho.hasNumber ho'
      (fun A => congrArg (· - c) (clock_carry hS ρ R A).2) ?_ (hρ c hc R hR s t)
    exact ((N.withBundle B P).cylinder.isCondition_clock (k := .inl 0) S' hR Unit).comp
      (f := fun x => x.2 - c) (contDiff_snd.sub contDiff_const)

end QuaternionBundle.IsTurn

end FurtherProofs.Orbifold
