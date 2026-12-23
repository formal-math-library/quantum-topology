/-
The number of a point on closed manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IrreducibleNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SolutionNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedLimits

/-!
# The number of a point on closed sums

The number of a point on a closed four-manifold can be computed on a slice of a long neck.  This
slice also belongs to the halves.  So the number tends, up to a sign, to the number of the flat
connections on one half times an integral over the other half.  If one half is replaced by another
one, then the number of a point changes by the quotient of the numbers of flat connections.

## Main results

* `FurtherProofs.InstantonKnot.Half.HasFlatNumber.integral_one`: the number of a half as an
  integral.
* `FurtherProofs.InstantonKnot.ClosedSum.exists_integral_pointForm_eq`: the points of the neck.
* `FurtherProofs.InstantonKnot.ClosedSum.HasNumbers.tendsto_left`,
  `FurtherProofs.InstantonKnot.ClosedSum.HasNumbers.tendsto_right`: **the number of a point** for
  another half.
-/

open scoped Manifold ContDiff Real Quaternion Topology
open Set Manifold Filter Module MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- **Connections near one with irreducible slices** have irreducible slices. -/
theorem isNeighbourhood_irreducibleOn {A : M → FormSpace} (hA : F.IsConnection A) {S : Set ℝ}
    (hS : IsCompact S) (hS0 : S ⊆ Ioi 0) (h : A ∈ W.irreducibleOn S) :
    F.IsNeighbourhood (W.irreducibleOn S) A := by
  have h2 (k : κ) := hA.isNeighbourhood_slice (W.endAt k).isIdentification
    (O := {t | 0 < ε k * t}) (S := (ε k * ·) '' S)
    (Set.ext fun p => ((W.endAt k).mem_source_map p).trans (by simp))
    (hS.image (continuous_const_mul (ε k))) (image_subset_iff.2 fun t ht =>
      (hS0 ht).trans_eq (by rw [← mul_assoc, W.sign_mul_self, one_mul] : ε k * (ε k * t) = t).symm)
      (forall_mem_image.2 fun t ht => h k t ht)
  convert IsNeighbourhood.iInter h2 using 1
  ext B
  simp [irreducibleOn]

variable (W) in
/-- **The points of a slice of an end** give a form which can be integrated. -/
theorem isIntegrand_pointForm {t : ℝ} (ht : 0 < t) (k : κ) :
    F.IsIntegrand {A | F.IsConnection A ∧ A ∈ W.irreducibleOn {t}}
      ((N k).pointForm.comap (sliceForm (W.endAt k).map (ε k * t))) 0 := by
  have h1 : (N k).bundle.forms.IsExtDeriv (N k).bundle.irreducibles (N k).pointForm 0 := by
    have h := (isExtDeriv_pointClassForm (F := (N k).bundle)).const_smul
      ((N k).frame.volume.real univ)⁻¹
    rwa [smul_zero] at h
  exact W.isIntegrand_comap_slice ht (fun A hA => isNeighbourhood_irreducibleOn hA.1
    isCompact_singleton (singleton_subset_iff.2 ht) hA.2) h1 (isBasic_pointClassForm.const_smul _)
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {K : SliceDatum J} [ConnectedSpace K.Slice]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H₁ X] [IsManifold I₁ ∞ X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SigmaCompactSpace X] [ConnectedSpace X] {x y : K.CriticalClass} {a b : ℕ}

section Half

variable {ε : ℝ} {L : Half I₁ X K ε} (hL : L.HasFlatNumber x a)
include hL

omit [ConnectedSpace K.Slice] [SigmaCompactSpace X] [ConnectedSpace X] in
/-- The solutions of dimension zero have only the limit `x`. -/
theorem Half.HasFlatNumber.integral_eq_zero_of_ne {u : K.CriticalClass} (hu : u ≠ x)
    (o : ((0 : Perturbation L.bundle).family Unit).Signs (L.ends.withLimits (singleLimit u)))
    (Ω : SectionForm X FormSpace 0) : L.ends.integral o Ω = 0 := by
  have : IsEmpty (OrbitSpace L.bundle.boundedGaugeGroup
      ((0 : Perturbation L.bundle).problem.SolutionSpace (L.ends.ofDimension
        (0 : Perturbation L.bundle).problem (singleLimit u) (0 : ℕ)))) := ⟨fun q =>
    (hL.solutions_eq_empty hu).le q.exists_mk_eq.choose.2⟩
  exact congrArg Complex.ofReal (integral_of_isEmpty ..)

/-- **The number of a half** as an integral. -/
theorem Half.HasFlatNumber.integral_one (hE₁ : finrank ℝ E₁ = 4) :
    L.ends.integral (L.signs (singleLimit x))
      (fun _ => AlternatingMap.constOfIsEmpty ℝ (X → FormSpace) (Fin 0) (1 : ℝ)) = a := by
  obtain ⟨t₀⟩ : Nonempty K.Slice := ConnectedSpace.toNonempty
  have h0 := hL.isRegularUpTo (0 : ℕ)
  refine (h0.integral_one Perturbation.hasSmoothBounds_zero.isSmoothTerm hE₁ (fun U hU hU' =>
    L.ends.exists_mem_time_pos (k := .inl ()) t₀ hU hU')
      (Perturbation.isInvariant_planeSigns _ _ _ _)).trans ?_
  have hr (z : (0 : Perturbation L.bundle).problem.SolutionSpace (L.ends.ofDimension
      (0 : Perturbation L.bundle).problem (singleLimit x) (0 : ℕ))) :
      (0 : Perturbation L.bundle).problem.IsRegular (z.parameter, z.field) :=
    (h0.isRegularTo _).isRegular ⟨z.isSolution, z.mem.1⟩ z.mem.2 le_rfl
  have h1 := Problem.count_eq_finsum (P := (0 : Perturbation L.bundle).problem)
    (P' := (0 : Perturbation L.bundle).problem) (Y := univ)
    (K := L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit x) (0 : ℕ))
    (K' := {z | z.2 ∈ L.ends.withLimits (singleLimit x)}) (σ := fun _ => 1)
    (τ := fun z => (L.signs (singleLimit x)).sgn z
      ((0 : Perturbation L.bundle).problem.linearization z))
    (fun z _ => ⟨⟨z.isSolution, z.mem.1⟩, hr z,
      Perturbation.sgn_planeSigns _ _ _ _ z.mem.1 z.isSolution.isField (hr z)⟩)
    fun z hz hr => ⟨⟨z, hz.1, hz.2, hr.hasDimension⟩, rfl, mem_univ _⟩
  have h2 := Problem.count_eq_finsum (P := (0 : Perturbation L.bundle).problem)
    (P' := (0 : Perturbation L.bundle).problem) (Y := univ)
    (K := L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit x) (0 : ℕ))
    (K' := L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit x) (0 : ℕ))
    (σ := fun _ => 1) (τ := fun z => 1) (fun z _ => ⟨z.2, hr z, rfl⟩)
    fun z hz _ => ⟨⟨z, hz⟩, rfl, mem_univ _⟩
  have h3 := h1.trans (h2.symm.trans hL.number_eq)
  exact (congrArg (Int.cast (R := ℂ)) h3).trans (Int.cast_natCast a)

end Half

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₁ Y] [IsManifold I₁ ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  {L : Half I₁ X K 1} {R : Half I₁ Y K (-1)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {S : ClosedSum I M L R} {p q : ℕ → ℝ}

/-- **The number of a point** comes from the points of each slice far out on the neck, as a form on
the left half and as one on the right half. -/
theorem ClosedSum.exists_integral_pointForm_eq (S : ClosedSum I M L R) (hL : L.HasFlatNumber x a)
    (hR : R.HasFlatNumber y b) (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4)
    (hE' : finrank ℝ E' = 3) {o : ∀ n, ((0 : Perturbation (S.bundle n)).family Unit).Signs univ}
    (h : ∀ᶠ n in atTop, (∀ A, (S.bundle n).IsSolution 0 A →
        (0 : Perturbation (S.bundle n)).IsRegularPoint 4 A) ∧
      ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () ∧ (o n).IsInvariant ∧
        -(1 / (2 * π ^ 2)) * (0 : Perturbation (S.bundle n)).problem.integral univ (o n).sgn
          ((S.bundle n).pointClassForm.onPairs Unit) = p n * (S.frame n).volume.real univ) :
    ∃ t₀ : ℝ, ∀ t > t₀, ∀ᶠ n in atTop,
      (S.ends n).integral (P := 0) (x := isEmptyElim) ((o n).mono fun _ _ => trivial)
        ((S.neck n).wedge
          (fun _ => AlternatingMap.constOfIsEmpty ℝ (X → FormSpace) (Fin 0) (1 : ℝ))
          (K.pointForm.comap (sliceForm (R.ends.endAt (.inl ())).map (-t)))) =
            (-(2 * π ^ 2 * p n) : ℝ) ∧
      (S.ends n).integral (P := 0) (x := isEmptyElim) ((o n).mono fun _ _ => trivial)
        ((S.neck n).wedge (K.pointForm.comap (sliceForm (L.ends.endAt (.inl ())).map t))
          fun _ => AlternatingMap.constOfIsEmpty ℝ (Y → FormSpace) (Fin 0) (1 : ℝ)) =
            (-(2 * π ^ 2 * p n) : ℝ) := by
  obtain ⟨t₀⟩ : Nonempty K.Slice := ConnectedSpace.toNonempty
  obtain ⟨a₀, ha₀⟩ := S.isStretching.eventually_mem_sliceIrreducibles
    (fun U hU hU' => L.ends.exists_mem_time_pos (k := .inl ()) t₀ hU hU')
    (fun U hU hU' => R.ends.exists_mem_time_pos (k := .inl ()) t₀ hU hU') hE hE₁ hE₁ hE' (d := 4)
    (by norm_num) (hL.isRegularUpTo _) (hR.isRegularUpTo _)
  refine ⟨max a₀ 3, fun t ht => ?_⟩
  obtain ⟨hta, ht3⟩ := max_lt_iff.1 ht
  filter_upwards [h, ha₀ t hta, eventually_ge_atTop ⌈t⌉₊] with n ⟨hreg, hp, ho, h⟩ ha hn
  have hn : t ≤ n := Nat.ceil_le.1 hn
  set v := (S.frame n).volume.real univ
  have hv : v ≠ 0 := (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne'
    (measure_ne_top _ _)).ne'
  have h3 : v⁻¹ * (0 : Perturbation (S.bundle n)).problem.integral univ (o n).sgn
      ((S.bundle n).pointClassForm.onPairs Unit) = -(2 * π ^ 2 * p n) := by
    field_simp at h ⊢
    linarith
  have h4 (A) (hA : (S.bundle n).IsSolution (0 : Perturbation (S.bundle n)).toFun A) :
      A ∈ (S.neck n).sliceIrreducibles (S.bundle n) L.ends t :=
    ha isEmptyElim A (((S.ends n).solutions_ofDimension_eq (P := 0) (k := 4) hreg isEmptyElim).ge
      ⟨Perturbation.isSolution_problem_iff.2 hA, trivial⟩)
  have hX := S.isStretching.joinsEnds n
  exact ⟨(hX.integral_one_wedge_pointForm () (S.ends n) isEmptyElim
      Perturbation.hasSmoothBounds_zero.isSmoothTerm hreg hp ho h4 ht3 ⟨le_rfl, by linarith⟩
        (by linarith)).trans (congrArg Complex.ofReal h3),
    (hX.integral_wedge_pointForm () (S.ends n) isEmptyElim
      Perturbation.hasSmoothBounds_zero.isSmoothTerm hreg hp ho h4 ht3 ⟨le_rfl, by linarith⟩
        (by linarith)).trans (congrArg Complex.ofReal h3)⟩

/-- Limits up to signs. -/
private theorem tendsto_norm_of_signs {f : ℕ → ℂ} {χ : ℕ → ℤ} (hχ : ∀ n, χ n = 1 ∨ χ n = -1) {z : ℂ}
    (h : Tendsto (fun n => f n - χ n * z) atTop (𝓝 0)) :
    Tendsto (fun n => ‖f n‖) atTop (𝓝 ‖z‖) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.1 h))
  have h1 : ‖(χ n : ℂ) * z‖ = ‖z‖ := by rcases hχ n with h | h <;> simp [h]
  rw [← h1]
  exact abs_norm_sub_norm_le _ _

/-- **The number of a point** for long necks, from the number of one half and an integral over the
other half. -/
theorem ClosedSum.HasNumbers.exists_tendsto (h : S.HasNumbers p q) (hL : L.HasFlatNumber x a)
    (hR : R.HasFlatNumber y b)
    (hS : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S.bundle n).IsConnection A ∧
        (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3) :
    ∃ t₀ : ℝ, ∀ t > t₀, Tendsto (fun n => 2 * π ^ 2 * |p n|) atTop
      (𝓝 (a * ‖R.ends.integral (R.signs (singleLimit x))
        (K.pointForm.comap (sliceForm (R.ends.endAt (.inl ())).map (-t)))‖)) ∧
      Tendsto (fun n => 2 * π ^ 2 * |p n|) atTop
      (𝓝 (b * ‖L.ends.integral (L.signs (singleLimit y))
        (K.pointForm.comap (sliceForm (L.ends.endAt (.inl ())).map t))‖)) := by
  obtain ⟨R₁, hR₁⟩ := (hL.isRegularUpTo 4).exists_isNeighbourhood
  obtain ⟨R₂, hR₂⟩ := (hR.isRegularUpTo 4).exists_isNeighbourhood
  have h1 (n) : ∃ o : ((0 : Perturbation (S.bundle n)).family Unit).Signs univ,
      (S.bundle n).HasNumbers (fun _ => surfaceBivector (1 / π)) (p n) (q n) → o.IsInvariant ∧
        -(1 / (2 * π ^ 2)) * (0 : Perturbation (S.bundle n)).problem.integral univ o.sgn
          ((S.bundle n).pointClassForm.onPairs Unit) = p n * (S.frame n).volume.real univ := by
    by_cases hn : (S.bundle n).HasNumbers (fun _ => surfaceBivector (1 / π)) (p n) (q n)
    · exact hn.exists_signs.imp fun o ho _ => ⟨ho.1, ho.2.1⟩
    · exact ⟨S.signs n univ, fun h => (hn h).elim⟩
  choose o ho using h1
  obtain ⟨χ, hχ, key⟩ := S.tendsto_integral hL hR hE hE₁ hE'
    (h.mono fun n h A hA => h.isRegularPoint hA) (hS.mono fun _ h => h.1) (hS.mono fun _ h => h.2)
    (o := o)
  obtain ⟨t₀, ht₀⟩ := S.exists_integral_pointForm_eq hL hR hE hE₁ hE' (o := o) (p := p)
    ((h.and hS).mono fun n h => ⟨fun A hA => h.1.isRegularPoint hA, h.2.1, ho n h.1⟩)
  refine ⟨max (max R₁ R₂) (max t₀ 0), fun t ht => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at ht
  obtain ⟨⟨ht₁, ht₂⟩, ht, ht0⟩ := ht
  let 𝒟 := {A | L.bundle.IsConnection A ∧ A ∈ L.ends.irreducibleOn {t}}
  let 𝒟' := {A | R.bundle.IsConnection A ∧ A ∈ R.ends.irreducibleOn {t}}
  have iR : R.bundle.IsIntegrand 𝒟'
      (K.pointForm.comap (sliceForm (R.ends.endAt (.inl ())).map (-1 * t))) 0 :=
    R.ends.isIntegrand_pointForm ht0 (.inl ())
  have iL : L.bundle.IsIntegrand 𝒟
      (K.pointForm.comap (sliceForm (L.ends.endAt (.inl ())).map (1 * t))) 0 :=
    L.ends.isIntegrand_pointForm ht0 (.inl ())
  rw [neg_one_mul] at iR
  rw [one_mul] at iL
  have hR' := key (k := 0) (j := 4) rfl (𝒟' := univ) (𝒟'' := 𝒟') (fun _ _ _ _ => mem_univ _)
    (fun A hA u hu => ⟨hA.1.gaugeTransform hu, R.ends.gaugeTransform_mem_irreducibleOn (by simpa)
      hA.2 hu⟩) (fun A _ => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ _ _ => mem_univ _⟩)
    (fun A hA => (hR₂ {t} isCompact_singleton (by simpa) A hA).mono fun B hB hB' => ⟨hB, hB'⟩)
    (isIntegrand_one _) iR
  have hL' := key (k := 4) (j := 0) rfl (𝒟' := 𝒟) (𝒟'' := univ)
    (fun A hA u hu => ⟨hA.1.gaugeTransform hu, L.ends.gaugeTransform_mem_irreducibleOn (by simpa)
      hA.2 hu⟩) (fun _ _ _ _ => mem_univ _)
    (fun A hA => (hR₁ {t} isCompact_singleton (by simpa) A hA).mono fun B hB hB' => ⟨hB, hB'⟩)
    (fun A _ => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ _ _ => mem_univ _⟩) iL (isIntegrand_one _)
  rw [finsum_eq_single _ x fun u hu => by rw [hL.integral_eq_zero_of_ne hu, zero_mul],
    hL.integral_one hE₁] at hR'
  rw [finsum_eq_single _ y fun u hu => by rw [hR.integral_eq_zero_of_ne hu, mul_zero],
    hR.integral_one hE₁, mul_comm] at hL'
  have h2 (n : ℕ) : ‖((-(2 * π ^ 2 * p n) : ℝ) : ℂ)‖ = 2 * π ^ 2 * |p n| := by
    rw [Complex.norm_real, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.norm_eq_abs]
  have hR'' := tendsto_norm_of_signs hχ hR'
  have hL'' := tendsto_norm_of_signs hχ hL'
  rw [norm_mul, Complex.norm_natCast] at hR'' hL''
  exact ⟨hR''.congr' ((ht₀ t ht).mono fun n hn => (congrArg norm hn.1).trans (h2 n)),
    hL''.congr' ((ht₀ t ht).mono fun n hn => (congrArg norm hn.2).trans (h2 n))⟩

section Compare

variable {X' Y' : Type*} [TopologicalSpace X'] [ChartedSpace H₁ X'] [IsManifold I₁ ∞ X']
  [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] [ConnectedSpace X']
  [TopologicalSpace Y'] [ChartedSpace H₁ Y'] [IsManifold I₁ ∞ Y'] [MeasurableSpace Y']
  [BorelSpace Y'] [T2Space Y'] [SigmaCompactSpace Y'] [ConnectedSpace Y']
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [ChartedSpace H₂ M₁] [IsManifold I₂ ∞ M₁] [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁]
  [CompactSpace M₁] [ConnectedSpace M₁] {L' : Half I₁ X' K 1} {R' : Half I₁ Y' K (-1)} {a' b' : ℕ}
  {p₁ q₁ : ℕ → ℝ}

/-- **The number of a point** on closed sums with the same right half. -/
theorem ClosedSum.HasNumbers.tendsto_left (h : S.HasNumbers p q) {S₁ : ClosedSum I₂ M₁ L' R}
    (h₁ : S₁.HasNumbers p₁ q₁) (hL : L.HasFlatNumber x a) (hL' : L'.HasFlatNumber x a')
    (hR : R.HasFlatNumber y b)
    (hS : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S.bundle n).IsConnection A ∧
        (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4)
    (hS₁ : ∀ᶠ n in atTop, ((0 : Perturbation (S₁.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S₁.bundle n).IsConnection A ∧
        (0 : Perturbation (S₁.bundle n)).problem.HasDimension ((), A) 4)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hE' : finrank ℝ E' = 3) :
    Tendsto (fun n => a' * |p n| - a * |p₁ n|) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁⟩ := h.exists_tendsto hL hR hS hE hE₁ hE'
  obtain ⟨t₂, ht₂⟩ := h₁.exists_tendsto hL' hR hS₁ hE₂ hE₁ hE'
  obtain ⟨t, ht⟩ := exists_gt (max t₁ t₂)
  have h1 := (((ht₁ t ((le_max_left _ _).trans_lt ht)).1.const_mul (a' : ℝ)).sub
    ((ht₂ t ((le_max_right _ _).trans_lt ht)).1.const_mul (a : ℝ))).const_mul (2 * π ^ 2)⁻¹
  rw [mul_left_comm, sub_self, mul_zero] at h1
  refine h1.congr fun n => ?_
  field_simp

/-- **The number of a point** on closed sums with the same left half. -/
theorem ClosedSum.HasNumbers.tendsto_right (h : S.HasNumbers p q) {S₁ : ClosedSum I₂ M₁ L R'}
    (h₁ : S₁.HasNumbers p₁ q₁) (hL : L.HasFlatNumber x a) (hR : R.HasFlatNumber y b)
    (hR' : R'.HasFlatNumber y b')
    (hS : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S.bundle n).IsConnection A ∧
        (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4)
    (hS₁ : ∀ᶠ n in atTop, ((0 : Perturbation (S₁.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S₁.bundle n).IsConnection A ∧
        (0 : Perturbation (S₁.bundle n)).problem.HasDimension ((), A) 4)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hE' : finrank ℝ E' = 3) :
    Tendsto (fun n => b' * |p n| - b * |p₁ n|) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁⟩ := h.exists_tendsto hL hR hS hE hE₁ hE'
  obtain ⟨t₂, ht₂⟩ := h₁.exists_tendsto hL hR' hS₁ hE₂ hE₁ hE'
  obtain ⟨t, ht⟩ := exists_gt (max t₁ t₂)
  have h1 := (((ht₁ t ((le_max_left _ _).trans_lt ht)).2.const_mul (b' : ℝ)).sub
    ((ht₂ t ((le_max_right _ _).trans_lt ht)).2.const_mul (b : ℝ))).const_mul (2 * π ^ 2)⁻¹
  rw [mul_left_comm, sub_self, mul_zero] at h1
  refine h1.congr fun n => ?_
  field_simp

end Compare

end FurtherProofs.InstantonKnot
