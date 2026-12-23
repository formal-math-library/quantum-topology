/-
Numbers of trajectories which satisfy a condition.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OneEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.ConstantSign
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Unique

/-!
# Numbers of trajectories

If a condition holds at exactly one time of each trajectory of index one, the trajectories at which
it holds are regular solutions on the cylinder.  Their number is that of the trajectories up to
translation, with the signs of the linearised equation which the velocity orients.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.rigidTrajectories`: trajectories of index one.
* `FurtherProofs.Orbifold.SliceDatum.IsCut`: the condition holds once on each of them.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsCut.number_eq`: **the number of solutions**.
* `FurtherProofs.Orbifold.SliceDatum.IsCut.hasNumber`: the number with signs.
* `FurtherProofs.Orbifold.SliceDatum.number_eq_zero_of_forall_ne`: conditions which never hold.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold Module MeasureTheory Filter Function
open FurtherProofs.InstantonKnot
  (ImaginaryForm corner isFredholm_of_fst_comp_inr lineSign pathForm pathVelocity
  toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Any equation which does not vanish on the kernel makes the operator an isomorphism. -/
private theorem isInvertible_of_equation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {S : X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ)} {L : Unit × X →L[ℝ] Y × ℝ} {v : X}
    (hS : S.IsInvertible) (hL : ∀ x, (L ((), x)).1 = (S (x, 0)).1) (hv : (S (v, 0)).1 = 0)
    (h0 : (S (v, 0)).2 0 ≠ 0) (h : (L ((), v)).2 ≠ 0) : L.IsInvertible := by
  have hLv (x : X) (c : ℝ) :
      L ((), x + c • v) = ((S (x, 0)).1, (L ((), x)).2 + c * (L ((), v)).2) := by
    have h1 : (((), x + c • v) : Unit × X) = ((), x) + c • ((), v) := rfl
    rw [h1, map_add, map_smul]
    refine Prod.ext ?_ rfl
    rw [Prod.fst_add, Prod.smul_fst, hL, hL, hv, smul_zero, add_zero]
  refine ⟨.ofBijective L ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · obtain ⟨⟨⟩, x⟩ := z
    have hz : L ((), x) = 0 := hz
    set c := -((S (x, 0)).2 0 / (S (v, 0)).2 0)
    have h1 : x + c • v = 0 := congrArg Prod.fst (hS.injective (a₁ := (x + c • v, 0)) (a₂ := 0) (by
      have h2 : ((x + c • v, 0) : X × (Fin 0 → ℝ)) = (x, 0) + c • (v, 0) := by simp
      have h3 : (S (x, 0)).2 0 + c * (S (v, 0)).2 0 = 0 := by
        rw [neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel]
      rw [h2, map_add, map_smul, map_zero]
      refine Prod.ext ?_ (funext fun i => ?_)
      · rw [Prod.fst_add, Prod.smul_fst, hv, smul_zero, add_zero, ← hL, hz]
        rfl
      · rwa [Subsingleton.elim i 0]))
    have h2 := congrArg Prod.snd (hLv x c)
    rw [h1, hz] at h2
    have h3 : L ((), (0 : X)) = 0 := map_zero L
    rw [h3, Prod.snd_zero, zero_add, eq_comm, mul_eq_zero, or_iff_left h] at h2
    rw [h2, zero_smul, add_zero] at h1
    exact Prod.ext rfl h1
  · obtain ⟨x, hx⟩ := hS.surjective (y.1, 0)
    refine ⟨((), x.1 + ((y.2 - (L ((), x.1)).2) / (L ((), v)).2) • v), (hLv _ _).trans ?_⟩
    rw [div_mul_cancel₀ _ h, add_sub_cancel, show (x.1, (0 : Fin 0 → ℝ)) = x from
      Prod.ext rfl (Subsingleton.elim _ _), hx]

private theorem sign_neg_cast {c : ℤ} (hc : c = 1 ∨ c = -1) : (-c : ℝ) ≠ 0 ∧
    lineSign * (SignType.sign (-c : ℝ) : ℤ) = -(c * lineSign) := by
  rcases hc with rfl | rfl <;> simp

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}

/-- The linearised problem with one condition, in terms of another equation which is positive on the
kernel of the linearised equation. -/
private theorem sgn_eq_mul_sign {P : Problem 𝒯 Unit ℝ} {R : Problem 𝒯 Unit Unit}
    {K : Set (Unit × (M → V))} (o : R.Signs K) {z : Unit × (M → V)} (hz : z ∈ K)
    {S : 𝒯.bundle.jets × (Fin 0 → ℝ) →L[ℝ] Lp D 2 T.volume × (Fin 1 → ℝ)}
    (hS : corner S = R.fieldOperator z) (hSi : S.IsInvertible) {v : 𝒯.bundle.jets}
    (hv : (S (v, 0)).1 = 0) (h0 : 0 < (S (v, 0)).2 0)
    {L : Unit × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × ℝ} (hL : P.IsLinearization z L)
    (hLi : L.IsInvertible) (hL' : .fst ℝ _ ℝ ∘L L ∘L .inr ℝ Unit _ = R.fieldOperator z) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (h : (L ((), v)).2 = -c) :
    o.sgn z (P.linearization z) = -(c * lineSign) * o.sign (⟨z, hz⟩ : T.FieldSpace K) S := by
  rw [hL.linearization_eq, Problem.Signs.sgn, dif_pos hz,
    o.signOf_eq_mul_sign (z := (⟨z, hz⟩ : T.FieldSpace K)) hL' hLi hS hSi
      ((congrArg (· v) hS).symm.trans hv) h0, h, (sign_neg_cast hc).2]

open Classical in
/-- A sum over a set in bijection with the regular elements. -/
private theorem finsum_eq_mul_signedSum {X Y : Type*} {r : X → Prop} {F : X → ℤ} {S : Set Y}
    {R : Y → ℤ → Prop} {e : X → Y} {c : ℤ} (he : BijOn e {x | r x} S)
    (h : ∀ x, r x → ∃ σ, (∀ σ', R (e x) σ' ↔ σ' = σ) ∧ F x = c * σ) :
    ∑ᶠ x, (if r x then F x else 0) = c * InstantonFloer.Closed.signedSum S R := by
  rw [InstantonFloer.Closed.signedSum, mul_finsum_mem, ← finsum_mem_eq_of_bijOn (f := F) e he,
    finsum_mem_def]
  · exact finsum_congr fun x => (indicator_apply {x | r x} F x).symm
  · intro x hx
    obtain ⟨σ, hσ, h1⟩ := h x hx
    have h2 : ∃! σ', R (e x) σ' := ⟨σ, (hσ σ).2 rfl, fun σ' => (hσ σ').1⟩
    rw [h1, dif_pos h2, (hσ _).1 h2.choose_spec.1]

/-- **The number of solutions** which are given by the elements of a set, up to gauge. -/
private theorem number_eq_mul_signedSum {P : Problem 𝒯 Unit ℝ} {K : Set (Unit × (M → V))}
    {σ : Unit × (M → V) → (Unit × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × ℝ) → ℤ} {α β : Type*}
    [Nonempty α] {A : Set α} {f : α → M → V} {e : α → β} {S : Set β} {R : β → ℤ → Prop} {c : ℤ}
    (hA : ∀ z ∈ P.solutions K, P.IsRegular z → ∃ a ∈ A, 𝒯.IsGaugeEquivalent z.2 (f a))
    (hf : ∀ a ∈ A, ((), f a) ∈ P.solutions K) (he : BijOn e A S)
    (hi : ∀ a ∈ A, ∀ a' ∈ A, 𝒯.IsGaugeEquivalent (f a) (f a') → a = a')
    (hs : ∀ a ∈ A, ∃ s, (∀ s', R (e a) s' ↔ s' = s) ∧ ∀ z ∈ P.solutions K,
      𝒯.IsGaugeEquivalent z.2 (f a) → P.IsRegular z ∧ σ z (P.linearization z) = c * s) :
    P.number K σ = c * InstantonFloer.Closed.signedSum S R := by
  choose! a ha using fun (q : Quotient (P.setoid K)) (hq : P.IsRegular q.out.1) =>
    hA q.out.1 q.out.2 hq
  have h1 : BijOn a {q | P.IsRegular q.out.1} A := by
    refine ⟨fun q hq => (ha q hq).1, fun q hq q' hq' h => ?_, fun b hb => ?_⟩
    · exact Quotient.out_equiv_out.1 ⟨rfl, 𝒯.equivalence.trans (ha q hq).2
        (𝒯.equivalence.symm (h ▸ (ha q' hq').2))⟩
    · let q : Quotient (P.setoid K) := ⟦⟨_, hf b hb⟩⟧
      have h2 : 𝒯.IsGaugeEquivalent q.out.1.2 (f b) := (Quotient.mk_out (s := P.setoid K) _).2
      obtain ⟨s, -, h3⟩ := hs b hb
      have h4 := (h3 _ q.out.2 h2).1
      exact ⟨q, h4, hi _ (ha q h4).1 b hb
        (𝒯.equivalence.trans (𝒯.equivalence.symm (ha q h4).2) h2)⟩
  refine finsum_eq_mul_signedSum (he.comp h1) fun q hq => ?_
  obtain ⟨s, h2, h3⟩ := hs _ (ha q hq).1
  exact ⟨s, h2, (h3 _ q.out.2 (ha q hq).2).2⟩

end General

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {h : (ℝ × N.Slice → FormSpace) → ℝ}

/-- The dimension of a trajectory at which a condition holds. -/
theorem hasDimension_pathForm {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hE : finrank ℝ E = 3) (hN : N.IsMorse)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h)
    (ha : N.term.IsTrajectory X Y a) : ((N.family Unit).problem fun _ => h).HasDimension
      ((), pathForm a) ((N.operator (pathForm a)).toLinearMap.index - 1) := by
  have := hN.connectedSpace
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hA := isField_pathForm hE ha
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := N.family Unit) (z := ((), pathForm a))
    hC hA (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)
  obtain ⟨h1, h2⟩ := isFredholm_of_fst_comp_inr (ha.isFredholm_operator hE hN.isRegular)
    (fst_linearization_apply hA hL)
  exact ⟨L, hL, h1, h2.trans (by simp [finrank_zero_of_subsingleton])⟩

/-- **The solutions of the problem** are trajectories at which the condition holds. -/
theorem exists_isTrajectory_of_mem (hE : finrank ℝ E = 3) (hN : N.IsMorse)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) {X : {B // N.term.IsCritical B}}
    {t : N.CriticalClass} {z : Unit × (ℝ × N.Slice → FormSpace)}
    (hz : z ∈ ((N.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)}) :
    ∃ (Y : {B // N.term.IsCritical B}) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      ⟦Y⟧ = t ∧ N.term.IsTrajectory X.1 Y.1 a ∧
        N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a) ∧ h (pathForm a) = 0 ∧
          ((N.family Unit).problem fun _ => h).HasDimension z
            ((N.operator (pathForm a)).toLinearMap.index - 1) := by
  have := hN.connectedSpace
  have hz1 := hz.1.isField
  obtain ⟨Y, a, hY, ha, h1⟩ := exists_isTrajectory hE hN.isRegular
    ((equation_family_eq_zero_iff_isSolutionOn hz1.1).1 hz.1.equation_eq_zero) X hz.2
  have hA := isField_pathForm hE ha
  exact ⟨Y, a, hY, ha, h1, (hC.eq_of_isGaugeEquivalent () hz1 h1).symm.trans hz.1.condition_eq_zero,
    (hasDimension_pathForm hE hN hC ha).of_isGaugeEquivalent
      ((N.family Unit).isGaugeInvariant_problem hC) hA hz1 h1.symm⟩

/-- The number of solutions vanishes if there are none of dimension at most zero. -/
private theorem number_eq_zero {P : Problem N.bundle.cylinder.theory Unit ℝ}
    {K : Set (Unit × (ℝ × N.Slice → FormSpace))}
    (h : ∀ z ∈ P.solutions K, ∃ d > 0, P.HasDimension z d)
    (σ : Unit × (ℝ × N.Slice → FormSpace) → (Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × ℝ) → ℤ) :
    P.IsRegularTo K 0 ∧ P.number K σ = 0 := by
  refine ⟨fun z hz L hL _ hi => ?_, ?_⟩
  · obtain ⟨d, hd, L', hL', -, rfl⟩ := h z hz
    exact absurd hd (hL.eq hL' ▸ hi).not_gt
  · refine finsum_eq_zero_of_forall_eq_zero fun q => if_neg fun hq => ?_
    obtain ⟨L, hL, -, h0⟩ := hq.hasDimension
    obtain ⟨d, hd, L', hL', -, rfl⟩ := h q.out.1 q.out.2
    exact hd.ne' (hL.eq hL' ▸ h0)

/-- **Trajectories which never satisfy the condition.** -/
theorem number_eq_zero_of_forall_ne (hE : finrank ℝ E = 3) (hN : N.IsMorse)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) {s t : N.CriticalClass}
    (h0 : ∀ (X Y : {B // N.term.IsCritical B}) a, ⟦X⟧ = s → ⟦Y⟧ = t →
      N.term.IsTrajectory X.1 Y.1 a → (N.operator (pathForm a)).toLinearMap.index ≤ 1 →
        h (pathForm a) ≠ 0)
    (σ : Unit × (ℝ × N.Slice → FormSpace) → (Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × ℝ) → ℤ) :
    ((N.family Unit).problem fun _ => h).IsRegularTo
        {z | z.2 ∈ N.cylinder.withLimits (limits s t)} 0 ∧
      ((N.family Unit).problem fun _ => h).number {z | z.2 ∈ N.cylinder.withLimits (limits s t)} σ =
        0 := by
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  refine number_eq_zero (fun z hz => ?_) σ
  obtain ⟨Y, a, hY, ha, -, h1, h2⟩ := exists_isTrajectory_of_mem hE hN hC hz
  exact ⟨_, sub_pos.2 (lt_of_not_ge fun h3 => h0 X Y a rfl hY ha h3 h1), h2⟩

/-- **The linearised problem at a trajectory** is regular if the condition changes when the
trajectory is moved in time. -/
private theorem exists_isLinearization_pathForm {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hE : finrank ℝ E = 3) (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h)
    (ha : N.term.IsTrajectory X Y a) {j S} (hS : N.IsVelocityOperator a j S) {c : ℤ}
    (hc : c = 1 ∨ c = -1)
    (h1 : HasDerivAt (fun τ : ℝ => h (pathForm a + τ • pathForm (pathVelocity a))) (-c) 0) :
    ∃ L, ((N.family Unit).problem fun _ => h).IsLinearization ((), pathForm a) L ∧
      L.IsInvertible ∧ .fst ℝ _ ℝ ∘L L ∘L .inr ℝ Unit _ = N.operator (pathForm a) ∧
        (L ((), j)).2 = -c := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hA := isField_pathForm hE ha
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := N.family Unit) (z := ((), pathForm a))
    hC hA (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)
  have hv := ha.isFlowLine.isConnectionPath.velocity.isConnection_pathForm
  have h2 : (L ((), j)).2 = -c := by
    refine (hL () j _ hS.isJet).2.unique (h1.congr_of_eventuallyEq (.of_forall fun τ => ?_))
    exact congrArg (fun b => h (pathForm a + τ • b)) (funext fun p => toForm_imaginaryPart (hv.2 p))
  have h3 := Family.fst_comp_eq_fieldOperator hL hA
  exact ⟨L, hL, isInvertible_of_equation hS.isInvertible
    (fun x => congrArg (· x) (h3.trans hS.corner_eq.symm)) hS.apply_eq_zero hS.pos.ne'
      (h2.trans_ne (sign_neg_cast hc).1), h3, h2⟩

/-- **The sign of a trajectory at which a condition holds**, if the condition changes when the
trajectory is moved in time. -/
private theorem sgn_pathForm {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hE : finrank ℝ E = 3)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (ha : N.term.IsTrajectory X Y a)
    {K : Set (ℝ × N.Slice → FormSpace)} (o : (N.family Unit).Signs K) (haK : pathForm a ∈ K)
    {j S} (hS : N.IsVelocityOperator a j S) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (h1 : HasDerivAt (fun τ : ℝ => h (pathForm a + τ • pathForm (pathVelocity a))) (-c) 0) :
    ((N.family Unit).problem fun _ => h).IsRegular ((), pathForm a) ∧
      o.sgn ((), pathForm a) (((N.family Unit).problem fun _ => h).linearization ((), pathForm a)) =
        -(c * lineSign) * o.sign ⟨((), pathForm a), haK⟩ S := by
  obtain ⟨L, hL, hi, hL', h2⟩ := exists_isLinearization_pathForm hE hC ha hS hc h1
  exact ⟨⟨L, hL, hi⟩, sgn_eq_mul_sign o haK hS.corner_eq hS.isInvertible hS.apply_eq_zero hS.pos hL
    hi hL' hc h2⟩

variable (N) in
/-- The trajectories of index one from `X` to critical connections of the class `t`. -/
def rigidTrajectories (X : {B // N.term.IsCritical B}) (t : N.CriticalClass) :
    Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
  {a | (N.operator (pathForm a)).toLinearMap.index = 1 ∧
    ∃ Y : {B // N.term.IsCritical B}, ⟦Y⟧ = t ∧ N.term.IsTrajectory X.1 Y.1 a}

/-- The condition `h` holds for exactly one translate of each trajectory of index one from `X` to
`t`.  When the trajectory is run through, its value falls there for `c = 1` and grows for
`c = -1`. -/
structure IsCut (X : {B // N.term.IsCritical B}) (t : N.CriticalClass)
    (h : (ℝ × N.Slice → FormSpace) → ℝ) (c : ℤ) : Prop where
  eq_one_or : c = 1 ∨ c = -1
  ne : ⟦X⟧ ≠ t
  existsUnique {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : a ∈ N.rigidTrajectories X t →
    ∃! τ : ℝ, h (pathForm fun θ => a (θ + τ)) = 0
  hasDerivAt {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : a ∈ N.rigidTrajectories X t →
    h (pathForm a) = 0 →
      HasDerivAt (fun τ : ℝ => h (pathForm a + τ • pathForm (pathVelocity a))) (-c) 0

variable {X : {B // N.term.IsCritical B}} {t : N.CriticalClass} {c : ℤ} {o : N.Signs}

/-- **Trajectories of index one have a sign.** -/
theorem exists_isVelocitySign_of_mem (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (ha : a ∈ N.rigidTrajectories X t)
    (o : N.Signs) : ∃ σ, IsVelocitySign (o (limits ⟦X⟧ t)) a σ := by
  obtain ⟨h1, Y, rfl, ha⟩ := ha
  exact exists_isVelocitySign hE hN ha h1 _ fun τ => pathForm_mem_withLimits hE (ha.comp_add τ)

/-- Translations keep the trajectories of index one. -/
theorem mem_rigidTrajectories_translate (hE : finrank ℝ E = 3) (hN : N.IsMorse)
    (ha : a ∈ N.rigidTrajectories X t) (τ : ℝ) :
    (fun θ => a (θ + τ)) ∈ N.rigidTrajectories X t := by
  have := hN.connectedSpace
  obtain ⟨h1, Y, hY, ha⟩ := ha
  exact ⟨(index_operator_translate hE hN.isRegular ha τ).trans h1, Y, hY, ha.comp_add τ⟩

/-- **Trajectories at which the condition holds** are regular. -/
private theorem IsCut.isRegular (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (hh : IsCut X t h c)
    (ha : a ∈ N.rigidTrajectories X t) (h0 : h (pathForm a) = 0)
    {z : Unit × (ℝ × N.Slice → FormSpace)} (hz : z ∈ ((N.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)})
    (hza : N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a)) :
    ((N.family Unit).problem fun _ => h).IsRegular z := by
  have h1 := hh.hasDerivAt ha h0
  obtain ⟨h2, Y, -, ha⟩ := ha
  obtain ⟨j, S, hS⟩ := exists_isVelocityOperator hE hN ha h2
  obtain ⟨L, hL, hi, -⟩ := exists_isLinearization_pathForm hE hC ha hS hh.eq_one_or h1
  have h3 : ((N.family Unit).problem fun _ => h).IsRegular ((), pathForm a) := ⟨L, hL, hi⟩
  exact h3.of_isGaugeEquivalent ((N.family Unit).isGaugeInvariant_problem hC)
    (isField_pathForm hE ha) hz.1.isField hza.symm

/-- **The sign of a trajectory at which the condition holds.** -/
private theorem IsCut.sgn_eq (hE : finrank ℝ E = 3)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (hh : IsCut X t h c)
    (hi : (o (limits ⟦X⟧ t)).IsInvariant) (ha : a ∈ N.rigidTrajectories X t)
    (h0 : h (pathForm a) = 0) {σ : ℤ} (hσ : IsVelocitySign (o (limits ⟦X⟧ t)) a σ)
    {z : Unit × (ℝ × N.Slice → FormSpace)} (hz : z ∈ ((N.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)})
    (hza : N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a)) : (o (limits ⟦X⟧ t)).sgn z
      (((N.family Unit).problem fun _ => h).linearization z) = -(c * lineSign) * σ := by
  have h1 := hh.hasDerivAt ha h0
  have h2 := hσ 0
  simp only [add_zero] at h2
  obtain ⟨j, S, hS, haK, hσ⟩ := h2
  have ha' := ha.2.choose_spec.2
  have h3 := sgn_pathForm hE hC ha' (o (limits ⟦X⟧ t)) haK hS hh.eq_one_or h1
  have h4 := hi.sgn_eq hC (z := ((), pathForm a)) (w := z) (isField_pathForm hE ha') hz.1.isField
    haK hz.2 rfl hza.symm h3.1
  exact h4.2.symm.trans (h3.2.trans (congrArg _ hσ))

/-- **Trajectories of index at most zero** are constant. -/
theorem eq_of_index_operator_nonpos (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) {Y : {B // N.term.IsCritical B}}
    (ha : N.term.IsTrajectory X.1 Y.1 a) (h0 : (N.operator (pathForm a)).toLinearMap.index ≤ 0)
    (τ : ℝ) : a τ = X.1 := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  have h1 := (surjective_operator hE hN ha (h0.trans zero_le_one)).2
  have h2 := (ha.isFredholm_operator hE hM.isRegular).finite_ker
  obtain ⟨j, hj, hj0⟩ := exists_isJet_velocity hE ha
  have h3 : j = 0 := ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1
    (Nat.le_zero.1 (Int.ofNat_le.1 (h1.trans_le h0))))) j hj0
  exact eq_of_jetValue_eq_zero ha hj (h3 ▸ map_zero _) τ

/-- **Trajectories of index at most one** between different classes have the index one. -/
theorem index_operator_eq_one (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) {Y : {B // N.term.IsCritical B}}
    (ha : N.term.IsTrajectory X.1 Y.1 a) (hXY : (⟦X⟧ : N.CriticalClass) ≠ ⟦Y⟧)
    (h1 : (N.operator (pathForm a)).toLinearMap.index ≤ 1) :
    (N.operator (pathForm a)).toLinearMap.index = 1 := by
  refine h1.eq_or_lt.resolve_right fun h2 => hXY (congrArg _ (Subtype.ext (funext fun y => ?_)))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun τ => ?_) (ha.tendsto_atTop y)
  exact (congrFun (eq_of_index_operator_nonpos hE hN ha (Int.lt_add_one_iff.1 h2) τ) y).symm

/-- Solutions of dimension at most zero are trajectories of index one. -/
private theorem IsCut.exists_mem (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (hh : IsCut X t h c)
    {z : Unit × (ℝ × N.Slice → FormSpace)} (hz : z ∈ ((N.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)}) {L}
    (hL : ((N.family Unit).problem fun _ => h).IsLinearization z L) (hd : L.toLinearMap.index ≤ 0) :
    ∃ a ∈ N.rigidTrajectories X t,
      N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a) ∧ h (pathForm a) = 0 := by
  obtain ⟨Y, a, hY, ha, h1, h2, L', hL', -, h3⟩ := exists_isTrajectory_of_mem hE
    (hN.isMorse (.inl 0)) hC hz
  have h4 : (N.operator (pathForm a)).toLinearMap.index ≤ 1 :=
    sub_nonpos.1 (h3.symm.trans_le (hL.eq hL' ▸ hd))
  exact ⟨a, ⟨index_operator_eq_one hE hN ha (fun h5 => hh.ne (h5.trans hY)) h4, Y, hY, ha⟩, h1, h2⟩

/-- **Trajectories at which a condition holds once** are regular solutions. -/
theorem IsCut.isRegularTo (hE : finrank ℝ E = 3) (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (hh : IsCut X t h c) :
    ((N.family Unit).problem fun _ => h).IsRegularTo
      {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)} 0 := fun z hz L hL _ hd => by
  obtain ⟨a, ha, hza, h0⟩ := hh.exists_mem hE hN hC hz hL hd
  obtain ⟨L', hL', f, hf⟩ := hh.isRegular hE hN hC ha h0 hz hza
  rw [hL.eq hL', ← hf]
  exact f.surjective

/-- **Trajectories at which a condition holds once** are counted up to translation. -/
theorem IsCut.number_eq (hE : finrank ℝ E = 3) (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (hh : IsCut X t h c) {β : Type*}
    {R : β → ℤ → Prop} {e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β}
    (he : ∀ a ∈ N.rigidTrajectories X t, ∀ a' ∈ N.rigidTrajectories X t,
      e a = e a' ↔ ∃ τ : ℝ, a' = fun θ => a (θ + τ))
    {σ : Unit × (ℝ × N.Slice → FormSpace) → (Unit × N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × ℝ) → ℤ} {m : ℤ}
    (hσ : ∀ a ∈ N.rigidTrajectories X t, h (pathForm a) = 0 → ∃ s, (∀ s', R (e a) s' ↔ s' = s) ∧
      ∀ z ∈ ((N.family Unit).problem fun _ => h).solutions
        {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)},
      N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a) →
        σ z (((N.family Unit).problem fun _ => h).linearization z) = m * s) :
    ((N.family Unit).problem fun _ => h).number {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t)} σ =
      m * InstantonFloer.Closed.signedSum (e '' N.rigidTrajectories X t) R := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  refine number_eq_mul_signedSum (A := {a | a ∈ N.rigidTrajectories X t ∧ h (pathForm a) = 0})
    (f := pathForm) (e := e) (fun z hz hr => ?_) (fun a ha => ?_) ?_ (fun a ha a' ha' h1 => ?_)
      fun a ha => ?_
  · obtain ⟨L, hL, -, h0⟩ := hr.hasDimension
    obtain ⟨a, ha, hza, h1⟩ := hh.exists_mem hE hN hC hz hL h0.le
    exact ⟨a, ⟨ha, h1⟩, hza⟩
  · obtain ⟨⟨-, Y, hY, ha⟩, h1⟩ := ha
    have h2 := (pathForm_mem_solutions hE ha).1
    exact ⟨⟨h2.isField, h2.equation_eq_zero, h1⟩, hY ▸ pathForm_mem_withLimits hE ha⟩
  · refine ⟨fun a ha => ⟨a, ha.1, rfl⟩, fun a ha a' ha' h1 => ?_, fun b hb => ?_⟩
    · obtain ⟨τ, rfl⟩ := (he a ha.1 a' ha'.1).1 h1
      have h2 : τ = 0 := (hh.existsUnique ha.1).unique ha'.2 (by simpa only [add_zero] using ha.2)
      simp only [h2, add_zero]
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨τ, hτ, -⟩ := hh.existsUnique ha
      have h1 := mem_rigidTrajectories_translate hE hM ha τ
      exact ⟨_, ⟨h1, hτ⟩, ((he a ha _ h1).2 ⟨τ, rfl⟩).symm⟩
  · obtain ⟨-, Y, -, ha⟩ := ha.1
    obtain ⟨-, Y', -, ha'⟩ := ha'.1
    exact eq_of_isGaugeEquivalent_pathForm hM.isRegular ha ha' h1
  · obtain ⟨s, h1, h2⟩ := hσ a ha.1 ha.2
    exact ⟨s, h1, fun z hz hza => ⟨hh.isRegular hE hN hC ha.1 ha.2 hz hza, h2 z hz hza⟩⟩

/-- **Trajectories at which a condition holds once** are counted with their signs. -/
theorem IsCut.hasNumber (hE : finrank ℝ E = 3) (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hC : N.bundle.cylinder.theory.IsCondition fun _ : Unit => h) (hh : IsCut X t h c)
    (hi : (o (limits ⟦X⟧ t)).IsInvariant) {β : Type*} {R : β → ℤ → Prop}
    {e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β}
    (he : ∀ a ∈ N.rigidTrajectories X t, ∀ a' ∈ N.rigidTrajectories X t,
      e a = e a' ↔ ∃ τ : ℝ, a' = fun θ => a (θ + τ))
    (hR : ∀ a ∈ N.rigidTrajectories X t, ∀ σ, IsVelocitySign (o (limits ⟦X⟧ t)) a σ →
      ∀ σ', R (e a) σ' ↔ σ' = -lineSign * σ) :
    N.HasNumber o ⟦X⟧ t h
      (c * InstantonFloer.Closed.signedSum (e '' N.rigidTrajectories X t) R) := by
  refine ⟨hh.isRegularTo hE hN hC, hh.number_eq hE hN hC he fun a ha h0 => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_isVelocitySign_of_mem hE hN ha o
  exact ⟨_, hR a ha σ hσ, fun z hz hza => (hh.sgn_eq hE hC hi ha h0 hσ hz hza).trans (by ring)⟩

end SliceDatum

end FurtherProofs.Orbifold
