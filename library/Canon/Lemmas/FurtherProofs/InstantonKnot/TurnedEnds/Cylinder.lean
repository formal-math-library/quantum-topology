/-
Signs over a cylinder and gauge transformations which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.TurnedEnds.Limits

/-!
# Signs over a cylinder and gauge transformations of the slice

Gauge transformations of a closed three-manifold move the critical connections and so the limits of
trajectories.  Over the cylinder they do not depend on the time.  They carry the linearised
equations along, and orientations which are invariant under gauge transformations keep their signs.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.staticInv`: the inverse of a gauge transformation of the
  slice, over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Family.fieldOperator_gaugeTransform`: the linearised equations at
  gauge transforms.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_isPullback`: **gauge transformations of the slice
  keep the signs**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Over infinitely many disjoint sets there are infinitely many directions. -/
theorem not_finiteDimensional_Lp {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {c : V} (hc : c ≠ 0)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (h0 : ∀ n, μ (s n) ≠ 0)
    (h1 : ∀ n, μ (s n) ≠ ⊤) (hd : Pairwise (Disjoint on s)) :
    ¬FiniteDimensional ℝ (Lp V 2 μ) := fun _ => by
  have h2 : LinearIndependent ℝ fun n => indicatorConstLp 2 (hs n) (h1 n) c := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun n h => ?_) fun n m hnm => ?_
    · have h3 := norm_indicatorConstLp (hs := hs n) (hμs := h1 n) (c := c) two_ne_zero
        ENNReal.ofNat_ne_top
      rw [h, norm_zero] at h3
      have h4 : 0 < μ.real (s n) := ENNReal.toReal_pos (h0 n) (h1 n)
      have h5 := norm_pos_iff.2 hc
      exact (show 0 < ‖c‖ * μ.real (s n) ^ (1 / ENNReal.toReal 2) by positivity).ne h3
    · refine (L2.inner_indicatorConstLp_indicatorConstLp (hs n) (hs m) (h1 n) (h1 m) c c).trans ?_
      rw [(hd hnm).inter_eq]
      simp
  exact not_finite_iff_infinite.2 inferInstance h2.finite

/-- Between spaces of infinite dimension no finite border makes zero invertible. -/
theorem finiteDimensional_of_corner_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S = 0) (hi : S.IsInvertible) :
    FiniteDimensional ℝ F := by
  refine Module.Finite.of_surjective ((ContinuousLinearMap.fst ℝ F _ ∘L S ∘L
    ContinuousLinearMap.inr ℝ E (Fin p → ℝ)) : (Fin p → ℝ) →ₗ[ℝ] F) fun f => ?_
  obtain ⟨x, hx⟩ := hi.surjective (f, 0)
  refine ⟨x.2, ?_⟩
  have h1 : S x = S (x.1, 0) + S (0, x.2) := by rw [← map_add]; simp
  have h2 : (S (x.1, 0)).1 = 0 := congrArg (fun L : E →L[ℝ] F => L x.1) hS
  have h3 := congrArg Prod.fst (hx.symm.trans h1)
  rw [Prod.fst_add, h2, zero_add] at h3
  exact h3.symm

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Problem F.theory Λ Unit} {l : Λ}
  {A : M → FormSpace} {g : F.boundedGaugeGroup}

omit [FiniteDimensional ℝ E] in
private theorem gaugeTransform_gaugeTransform_inv (g : F.boundedGaugeGroup) (A : M → FormSpace) :
    F.gaugeTransform g.1.1 (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) = A := by
  rw [← QuaternionBundle.gaugeTransform_mul (QuaternionBundle.inv_mem_gaugeGroup g.1.2) g.1.2]
  have h : (fun x => (g.1.1 x)⁻¹) * g.1.1 = 1 := funext fun x =>
    inv_mul_cancel₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup g.1.2 x)
  rw [h, QuaternionBundle.gaugeTransform_one]

private theorem isField_gaugeTransform_inv [I.Boundaryless] [T2Space M] :
    F.theory.IsField (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) ↔ F.theory.IsField A := by
  refine ⟨fun h => ?_, QuaternionBundle.isField_gaugeTransform g⁻¹⟩
  have h1 := QuaternionBundle.isField_gaugeTransform g h
  rwa [gaugeTransform_gaugeTransform_inv] at h1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

private theorem fieldOperator_apply (hA : F.theory.IsField A) (J : F.imaginaryForms.jets) :
    Q.fieldOperator (l, A) J = (Q.linearization (l, A) (0, J)).1 :=
  congrArg (fun L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume => L J) (if_pos hA)

private theorem fieldOperator_apply_eq_zero (hA : ¬F.theory.IsField A) (J : F.imaginaryForms.jets) :
    Q.fieldOperator (l, A) J = 0 :=
  congrArg (fun L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume => L J) (if_neg hA)

variable [I.Boundaryless] [T2Space M]

/-- The linearised problems at a transform. -/
private theorem linearization_gaugeTransform (hQ : Q.IsGaugeInvariant) (hA : F.theory.IsField A)
    (J : F.imaginaryForms.jets) :
    Q.linearization (l, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A)
      (0, QuaternionBundle.conjugateJets g J) =
        Problem.conjugateValue Unit g.1 (Q.linearization (l, A) (0, J)) := by
  by_cases h : ∃ L, Q.IsLinearization (l, A) L
  · obtain ⟨L, hL⟩ := h
    rw [hL.linearization_eq, (hL.gaugeTransform hQ hA g).linearization_eq]
    exact congrArg (fun J => Problem.conjugateValue Unit g.1 (L (0, J)))
      ((QuaternionBundle.conjugateJets g).symm_apply_apply J)
  · have h1 : ¬∃ L, Q.IsLinearization (l, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) L := by
      rintro ⟨L, hL⟩
      have h2 := hL.gaugeTransform hQ (isField_gaugeTransform_inv.2 hA) g⁻¹
      have h3 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
      rw [h3, gaugeTransform_gaugeTransform_inv] at h2
      exact h ⟨_, h2⟩
    have h2 : Q.linearization (l, A) = 0 := dif_neg h
    have h3 : Q.linearization (l, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) = 0 := dif_neg h1
    rw [h2, h3]
    exact (map_zero (Problem.conjugateValue Unit g.1)).symm

/-- **The linearised equations at gauge transforms** correspond. -/
theorem Family.fieldOperator_gaugeTransform (P : Family F Λ) (g : F.boundedGaugeGroup)
    (z : Λ × (M → FormSpace)) (J : F.imaginaryForms.jets) :
    (P.problem fun _ _ => ()).fieldOperator (z.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.2)
      (QuaternionBundle.conjugateJets g J) = QuaternionBundle.conjugateLp g.1
        ((P.problem fun _ _ => ()).fieldOperator z J) := by
  obtain ⟨l, A⟩ := z
  by_cases h : F.theory.IsField A
  · rw [fieldOperator_apply (isField_gaugeTransform_inv.2 h), fieldOperator_apply h]
    exact congrArg Prod.fst (linearization_gaugeTransform (P.isGaugeInvariant_problem
      (F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const)) h J)
  · rw [fieldOperator_apply_eq_zero fun h' => h (isField_gaugeTransform_inv.1 h'),
      fieldOperator_apply_eq_zero h]
    exact (map_zero (QuaternionBundle.conjugateLp g.1)).symm

end Family

namespace SliceDatum

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {N : SliceDatum J} {u : N.Slice → ℍ[ℝ]}

/-- Gauge transformations of the slice have bounded derivatives over the cylinder. -/
private theorem exists_norm_deriv_le (hu : u ∈ N.bundle.gaugeGroup) :
    ∃ C : ℝ≥0, ∀ (p : ℝ × N.Slice) (i : Fin 4),
      ‖N.bundle.cylinder.deriv i (fun p => u p.2) p‖ ≤ C := by
  have h1 := (QuaternionBundle.isConnection_zero (F := N.bundle)).gaugeTransform hu
  obtain ⟨C, hC⟩ := (isCompact_range h1.1.continuous_norm).bddAbove
  refine ⟨C.toNNReal, fun p i => ?_⟩
  have h2 := congrArg (fun a : FormSpace => ‖a i‖) (QuaternionBundle.gaugeTransform_static (A := 0)
    hu (fun _ => rfl) p.1 p.2)
  have h3 (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ‖liftForm b i‖ ≤ ‖b‖ :=
    Fin.cases (norm_zero.trans_le (norm_nonneg b)) (fun i => PiLp.norm_apply_le b i) i
  refine (Eq.trans ?_ h2).trans_le ((h3 _).trans ((hC ⟨p.2, rfl⟩).trans (Real.le_coe_toNNReal C)))
  rw [QuaternionBundle.gaugeTransform_apply]
  simp [hu.2]

/-- The inverse of a gauge transformation of the slice, over the cylinder. -/
def staticInv (hu : u ∈ N.bundle.gaugeGroup) : N.bundle.cylinder.boundedGaugeGroup :=
  ⟨⟨fun p => (u p.2)⁻¹, QuaternionBundle.static_mem_gaugeGroup
    (QuaternionBundle.inv_mem_gaugeGroup hu)⟩,
      exists_norm_deriv_le (u := fun y => (u y)⁻¹) (QuaternionBundle.inv_mem_gaugeGroup hu)⟩

/-- Connections near one with given limits. -/
private theorem gaugeTransform_mem_near (hu : u ∈ N.bundle.gaugeGroup)
    {B C : {B // N.term.IsCritical B}} {A : ℝ × N.Slice → FormSpace}
    (hA : A ∈ N.cylinder.near fun | .inl _ => B | .inr _ => C) :
    N.bundle.cylinder.gaugeTransform (fun p => ((staticInv hu).1.1 p)⁻¹) A ∈
      N.cylinder.near fun | .inl _ => transform hu B | .inr _ => transform hu C := by
  obtain ⟨A₀, R, h1, h2, h3⟩ := hA
  have h0 : (fun p => ((staticInv hu).1.1 p)⁻¹) = fun p => u p.2 := funext fun _ => inv_inv _
  have hu' := QuaternionBundle.static_mem_gaugeGroup hu
  rw [h0]
  refine ⟨_, R, h1.gaugeTransform hu', QuaternionBundle.isNear_gaugeTransform h2 hu',
    fun k t y ht => ?_⟩
  rcases k with k | k
  · exact gaugeTransform_eq_liftForm hu (B := B.1) (h3 (.inl k) t y ht)
  · exact gaugeTransform_eq_liftForm hu (B := C.1) (h3 (.inr k) t y ht)

/-- The connections which correspond. -/
private def transforms (hu : u ∈ N.bundle.gaugeGroup) (B C : {B // N.term.IsCritical B})
    (z : N.frame.cylinder.FieldSpace {z : Unit × (ℝ × N.Slice → FormSpace) |
      z.1 ∈ univ ∧ z.2 ∈ N.cylinder.near fun | .inl _ => B | .inr _ => C}) :
    N.frame.cylinder.FieldSpace {z : Unit × (ℝ × N.Slice → FormSpace) | z.1 ∈ univ ∧
      z.2 ∈ N.cylinder.near fun | .inl _ => transform hu B | .inr _ => transform hu C} :=
  ⟨(z.1.1, N.bundle.cylinder.gaugeTransform (fun p => ((staticInv hu).1.1 p)⁻¹) z.1.2), trivial,
    gaugeTransform_mem_near hu z.2.2⟩

/-- Over the cylinder only the linearised equations at bounded connections are invertible after a
finite change. -/
private theorem isField_of_isInvertible {z : Unit × (ℝ × N.Slice → FormSpace)} {p q : ℕ}
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S = ((N.family Unit).problem fun _ _ => ()).fieldOperator z)
    (hi : S.IsInvertible) : N.bundle.cylinder.theory.IsField z.2 := by
  by_contra hz
  have h1 := finiteDimensional_of_corner_eq_zero (hS.trans (if_neg hz)) hi
  rcases isEmpty_or_nonempty N.Slice with hN | hN
  · have h2 : z.2 = 0 := funext fun p => (hN.false p.2).elim
    exact hz (h2 ▸ ⟨QuaternionBundle.isConnection_zero, 0, fun _ => norm_zero.le⟩)
  · have hc : imaginaryPart (WithLp.toLp 2 fun _ : Fin 4 => (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) ≠ 0 := by
      intro h
      have h3 := congrArg (fun a : ImaginaryForm 4 => (toForm a 0).imI) h
      rw [toForm_imaginaryPart fun _ => rfl, map_zero] at h3
      exact one_ne_zero h3
    refine not_finiteDimensional_Lp hc (s := fun n : ℕ => Ioo (n : ℝ) (n + 1) ×ˢ univ)
      (fun n => measurableSet_Ioo.prod .univ) (fun n => ?_) (fun n => ?_) (fun n m hnm => ?_) h1
    · exact (isOpen_Ioo.prod isOpen_univ).measure_ne_zero _
        ((nonempty_Ioo.2 (lt_add_one _)).prod univ_nonempty)
    · exact ((measure_mono (prod_mono_left Ioo_subset_Icc_self)).trans_lt
        (isCompact_Icc.prod isCompact_univ).measure_lt_top).ne
    · refine disjoint_left.2 fun p hp hp' => hnm (le_antisymm ?_ ?_)
      · exact Nat.lt_succ_iff.1 (by exact_mod_cast hp.1.1.trans hp'.1.2)
      · exact Nat.lt_succ_iff.1 (by exact_mod_cast hp'.1.1.trans hp.1.2)

private theorem sign_congr {o : N.Signs}
    {x y : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass} (hxy : x = y)
    {z : Unit × (ℝ × N.Slice → FormSpace)} (hx : z.2 ∈ N.cylinder.withLimits x)
    (hy : z.2 ∈ N.cylinder.withLimits y) {p q : ℕ}
    (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)) :
    (o x).sign ⟨z, hx⟩ S = (o y).sign ⟨z, hy⟩ S := by
  subst hxy
  rfl

/-- **Gauge transformations of the slice keep the signs** over the cylinder. -/
theorem exists_isPullback {o : N.Signs} (ho : ∀ x, (o x).IsInvariant) (hu : u ∈ N.bundle.gaugeGroup)
    (B C : {B // N.term.IsCritical B}) : ∃ e, Orientation.IsPullback
      (N.cylinder.nearSigns o univ fun | .inl _ => B | .inr _ => C)
      (N.cylinder.nearSigns o univ fun | .inl _ => transform hu B | .inr _ => transform hu C) e
      (QuaternionBundle.conjugateJets (staticInv hu))
      (QuaternionBundle.conjugateLp (staticInv hu).1).toContinuousLinearEquiv := by
  refine ⟨transforms hu B C, fun z J =>
    (N.family Unit).fieldOperator_gaugeTransform (staticInv hu) z.1 J, fun {z p q S} hS hi => ?_⟩
  have h1 := N.cylinder.near_subset _ (transforms hu B C z).2.2
  have h2 := N.cylinder.near_subset _ z.2.2
  have h3 : (fun k => ⟦(fun | .inl _ => transform hu B | .inr _ => transform hu C :
      ∀ k : Fin 1 ⊕ Fin 1, {B // (Sum.elim (fun _ => N) (fun _ => N) k).term.IsCritical B}) k⟧ :
        ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass) =
      fun k => ⟦(fun | .inl _ => B | .inr _ => C :
        ∀ k : Fin 1 ⊕ Fin 1, {B // (Sum.elim (fun _ => N) (fun _ => N) k).term.IsCritical B}) k⟧ :=
    funext (Sum.rec (fun _ => mk_transform hu B) fun _ => mk_transform hu C)
  refine ((sign_congr h3 h1 (h3 ▸ h1) _).trans ?_).symm
  exact ho _ (staticInv hu) ⟨z.1, h2⟩ ⟨(transforms hu B C z).1, h3 ▸ h1⟩
    (isField_of_isInvertible hS hi) rfl hS hi

end SliceDatum

end FurtherProofs.InstantonKnot
