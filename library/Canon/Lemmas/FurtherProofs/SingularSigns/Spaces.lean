/-
The weighted spaces of the singular instanton complex over an orbifold exist.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinSet
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.SquarePaths
import Canon.Lemmas.FurtherProofs.SingularForms.TestForms
import Canon.Lemmas.FurtherProofs.SingularSigns.Shift
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSpaces

/-!
# The weighted spaces exist

For a link with an arc in the three-sphere and a metric which has cone angle `π` along the link, the
weighted spaces of sections over `ℝ × S³` are spaces of square integrable sections over the cylinder
over an orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_weightedSpaces`: **the spaces** for a link with an arc.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set SingularInstanton MeasureTheory UniformSpace Filter

noncomputable section

/-- A square space as another normed space. -/
private theorem SingularInstanton.SobolevData.SquareSpace.exists_map {S : SobolevData}
    {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ} {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : S.SquareSpace N ε Y) (e : Y ≃ₗ[ℝ] Z)
    (he : ∀ y, ‖e y‖ = ‖y‖) : ∃ B : S.SquareSpace N ε Z, ∀ u y, B.Is u (e y) ↔ A.Is u y := by
  refine ⟨⟨A.space, A.coe_space, A.equiv.trans e, fun u => ?_⟩, fun u y => ?_⟩
  · exact (A.normSq_eq u).trans (congrArg (fun c => ENNReal.ofReal (c ^ 2)) (he _).symm)
  · unfold SobolevData.SquareSpace.Is
    simp

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace
open FurtherProofs.InstantonKnot (imaginary imaginaryPair pairsIn readPair valuesIn)

set_option maxSynthPendingDepth 3

/-- A pair in the orthonormal frame depends on its values only. -/
private theorem readPair_congr {X : Type*} (R : Gram) (r : X → ℍ[ℝ]) {u v : Pair} {x : X}
    (h : ((u.1 (r x), fun a => u.2 a (r x)) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =
      (v.1 (r x), fun a => v.2 a (r x))) : readPair R r u x = readPair R r v x :=
  congrArg (fun z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => WithLp.toLp 2
    (z.1, (WithLp.toLp 2 fun i => ∑ a, R (r x) i a • z.2 a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}

/-- The pointwise norm is a positive quadratic form. -/
private theorem isQuadratic (h : IsSphere V G A₀ R F r) :
    (cylinderData V G).IsQuadratic fun u t => pairNorm G (u t) := by
  refine isQuadratic_cylinderData h.isReading.isOpen h.eq_inter h.isReading.smoothOn_gram
    fun q hq => (Matrix.IsUnit.posDef_star_right_conjugate_iff (U := R q) <|
      (Matrix.isUnit_iff_isUnit_det _).2 (h.isReading.det_pos hq).ne'.isUnit).1 ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    h.isReading.mul_mul_transpose hq]
  exact Matrix.PosDef.one

variable [MeasurableSpace X] [BorelSpace X] {ε : ℝ} {u : SectionClass}
  {y : Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume}

/-- The section `y` over the orbifold is `exp (ε t) u`. -/
private def Reads (T : MetricFrame I X 3) (V : Set ℍ[ℝ]) (G R : Gram) (r : X → ℍ[ℝ]) (ε : ℝ)
    (u : SectionClass) (y : Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume) :
    Prop :=
  u ∈ (cylinderData V G).values ε ∧
    ∀ᵐ p ∂T.cylinder.volume, (y p).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2

private theorem norm_toPairs (f : Lp (InstantonKnot.ImaginaryForm 4) 2 T.cylinder.volume) :
    ‖toPairs T f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ((coeFn_toPairs f).mono fun p hp =>
    (congrArg norm hp).trans (imaginaryPair.norm_map _)))

variable [I.Boundaryless] [CompactSpace X]

/-- **Square integrable sections** over the complement as pairs over the orbifold. -/
private theorem exists_pairSpace (h : IsSphere V G A₀ R F r) (ε : ℝ) :
    ∃ A : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε
        (Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume),
      ∀ u y, A.Is u y ↔ Reads T V G R r ε u y := by
  obtain ⟨A, hA⟩ := h.exists_squareSpace ε
  obtain ⟨B, hB⟩ := A.exists_map (toPairs T).toLinearEquiv norm_toPairs
  refine ⟨B, fun u y => ?_⟩
  obtain ⟨z, rfl⟩ := (toPairs T).toLinearEquiv.surjective y
  have h1 : ∀ᵐ p ∂T.cylinder.volume, (toPairs T z p).1 = (imaginaryPair (z p)).1 :=
    (coeFn_toPairs z).mono fun p hp => congrArg Subtype.val hp
  rw [hB]
  constructor
  · intro h2
    refine ⟨A.mem_space_iff.1 h2.mem, ?_⟩
    filter_upwards [h1, (hA u h2.mem z).1 h2] with p h4 h5
    exact h4.trans h5
  · intro h2
    refine (hA u (A.mem_space_iff.2 h2.1) z).2 ?_
    filter_upwards [h1, h2.2] with p h4 h5
    exact h4.symm.trans h5

/-- **The moved sections.** -/
private theorem reads_shift (h : IsSphere V G A₀ R F r) (c : ℝ) (hu : Reads T V G R r ε u y) :
    Reads T V G R r ε (mapClass (shift c) u) (Real.exp (ε * c) •
      (T.isIdentification_translate (-c)).lpEquiv (pairsIn imaginary (valuesIn 3 imaginary))
        rfl rfl y) := by
  refine ⟨mapClass_shift_mem c hu.1, ?_⟩
  have hi := T.isIdentification_translate (-c)
  filter_upwards [Lp.coeFn_smul (Real.exp (ε * c)) (hi.lpEquiv _ rfl rfl y),
    hi.coeFn_lpEquiv rfl rfl y, hi.ae_comp hu.2,
    h.quasiMeasurePreserving.ae (coeFn_mapClass_shift c u)] with p h1 h2 h3 h4
  have h5 : readPair R r (ofClass (mapClass (shift c) u) p.1) p.2 =
      readPair R r (ofClass u (p.1 + -c)) p.2 := readPair_congr R r h4
  rw [h1, Pi.smul_apply, h2, Submodule.coe_smul, h5]
  refine (congrArg _ (h3 (mem_univ _))).trans ?_
  rw [smul_smul, ← Real.exp_add]
  refine congrArg₂ (fun a b => Real.exp a • b) ?_ rfl
  show ε * c + ε * (p.1 + -c) = ε * p.1
  ring

/-- **Test sections.** -/
private theorem reads_toClass (h : IsSphere V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cylinderData V G).testSections) {w : ℝ × X → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : ∀ p, (w p).1 = readPair R r (φ p.1) p.2) :
    Reads T V G R r ε (toClass φ) y ↔
      y =ᵐ[T.cylinder.volume] fun p => Real.exp (ε * p.1) • w p := by
  have h1 : toClass φ ∈ (cylinderData V G).values ε := h.isQuadratic.toClass_mem ε hφ
  have h2 : ∀ᵐ p ∂T.cylinder.volume, readPair R r (ofClass (toClass φ) p.1) p.2 = (w p).1 := by
    filter_upwards [h.quasiMeasurePreserving.ae
      (coeFn_toClass (SobolevData.aestronglyMeasurable_of_test hφ))] with p hp
    exact (readPair_congr R r hp).trans (hw p).symm
  refine (and_iff_right h1).trans (eventually_congr ?_)
  filter_upwards [h2] with p hp
  rw [hp, Subtype.ext_iff]
  exact Iff.rfl

variable [T2Space X]

/-- **The paths** of the sections. -/
private theorem exists_path (F : QuaternionBundle T) (V : Set ℍ[ℝ]) (G R : Gram) (r : X → ℍ[ℝ]) :
    ∃ p : SectionClass → ℝ → Completion (SmoothSection F.imaginaryPairs), ∀ {ε u y},
      Reads T V G R r ε u y →
        F.imaginaryPairs.sliceEquiv y =ᵐ[volume] fun t => Real.exp (ε * t) • p u t :=
  MetricBundle.exists_path F.imaginaryPairs fun {a b u y z} h1 h2 => by
    filter_upwards [h1.2, h2.2] with p h1 h2
    refine Subtype.ext (h2.trans (Eq.trans ?_ (congrArg (Real.exp ((b - a) * p.1) • ·) h1).symm))
    beta_reduce
    rw [smul_smul, ← Real.exp_add, ← add_mul, sub_add_cancel]

/-- **The linear forms** are inner products with paths that do not depend on the weight. -/
private theorem exists_form (h : IsSphere V G A₀ R F r) {q : SectionClass → ℝ}
    (hq : q ∈ (cylinderData V G).forms) :
    ∃ η : ℝ → Completion (SmoothSection F.imaginaryPairs), Continuous η ∧ HasCompactSupport η ∧
      ∀ ε, ∃ l : Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume →L[ℝ] ℝ,
        ∀ u y, Reads T V G R r ε u y → q u = l y ∧
          ∀ p : ℝ → Completion (SmoothSection F.imaginaryPairs),
            F.imaginaryPairs.sliceEquiv y =ᵐ[volume] (fun t => Real.exp (ε * t) • p t) →
              q u = ∫ t, ⟪η t, p t⟫ := by
  obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hq
  have h0 := h.exists_integralAgainst_eq hη
  obtain ⟨w, hw, hc, he⟩ := h0
  have h0 := MetricBundle.exists_inner_path hw hc
  obtain ⟨η', h1, h2, h3⟩ := h0
  refine ⟨η', h1, h2, fun ε => ?_⟩
  have h0 := h3 ε
  obtain ⟨l, hl⟩ := h0
  refine ⟨l, fun u y hu => ?_⟩
  have h4 : integralAgainst η (ofClass u) = l y := by
    refine (he u).trans (Eq.trans (integral_congr_ae ?_) (hl y).1.symm)
    filter_upwards [hu.2] with p hp
    rw [Submodule.coe_inner, hp, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact ⟨h4, fun p hp => h4.trans ((hl y).2 p hp)⟩

/-- **Test sections are dense.** -/
private theorem dense_reads (h : IsSphere V G A₀ R F r) (ε : ℝ) :
    Dense {y | ∃ φ ∈ (cylinderData V G).testSections, Reads T V G R r ε (toClass φ) y} := by
  refine ((MetricBundle.denseRange_jetValue F.imaginaryPairs.cylinder).dense_image
    F.imaginaryPairs.cylinder.jetValue.continuous (MetricBundle.dense_isJet_of_isThin
      F.imaginaryPairs.cylinder (S := {x | r x ∉ V}) h.isThin)).mono ?_
  rintro _ ⟨J, ⟨w, hJ, hc, hs⟩, rfl⟩
  have hθ : ContDiff ℝ ∞ fun t => Real.exp (-(ε * t)) := by fun_prop
  have h1 : F.imaginaryPairs.cylinder.IsSmooth fun p => Real.exp (-(ε * p.1)) • w p :=
    hJ.isSmooth.smul (hθ.contMDiff.comp contMDiff_fst)
  have h2 : tsupport (fun p => Real.exp (-(ε * p.1)) • w p) ⊆ tsupport w :=
    closure_mono fun p hp h0 => hp ((congrArg _ h0).trans (smul_zero _))
  obtain ⟨φ, hφ, hw⟩ := h.exists_mem_testSections h1 (hc.mono' (subset_closure.trans h2))
    fun p hp => not_not.1 (hs (h2 hp)).2
  refine ⟨φ, hφ, (h.reads_toClass hφ fun p => (hw p).symm).2 (hJ.fst_ae_eq.trans (.of_forall fun p => ?_))⟩
  beta_reduce
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

end FurtherProofs.Orbifold.IsSphere

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (imaginary pairsIn valuesIn)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}

/-- **The weighted spaces** of the singular instanton complex are spaces over the orbifold of the
link. -/
theorem IsSphere.exists_weightedSpaces (h : IsSphere V G A₀ R N.bundle r) :
    ∃ 𝒮 : WeightedSpaces N V G, 𝒮.IsReadBy R r := by
  choose A hA using h.exists_pairSpace
  obtain ⟨p, hp⟩ := IsSphere.exists_path N.bundle V G R r
  have h0 {ε : ℝ} {u : SectionClass} (hu : u ∈ (cylinderData V G).values ε)
      (h1 : ∀ q ∈ (cylinderData V G).forms, q u = 0) : u = 0 :=
    SobolevData.eq_zero_of_forall_integralAgainst h.isQuadratic
      (isOpenPart_cylinderData h.isReading.isOpen h.eq_inter) hu fun η hη =>
        h1 _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  have hl (ε : ℝ) (q : SectionClass → ℝ) (hq : q ∈ (cylinderData V G).forms) :
      ∃ l : Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume →L[ℝ] ℝ,
        ∀ u : (A ε).space, q u = l ((A ε).equiv u) := by
    have h1 := h.exists_form hq
    obtain ⟨_, -, -, h1⟩ := h1
    have h2 := h1 ε
    obtain ⟨l, hl⟩ := h2
    exact ⟨l, fun u => (hl _ _ ((hA ε _ _).1 ((A ε).is_equiv u))).1⟩
  choose ρ hρ₁ hρ₂ hρ₃ hρ₄ using fun ε => SobolevData.exists_realisation (A := A ε) (B := A ε)
    (MetricBundle.injective_jetValue N.bundle.imaginaryPairs.cylinder) (hl ε)
      fun u hu => h0 ((A ε).mem_space_iff.1 hu)
  have hr (ε : ℝ) (u : (A ε).space) : IsSphere.Reads N.frame V G R r ε u ((ρ ε).tgt u) :=
    (hA ε _ _).1 (hρ₃ ε u)
  have hu {ε : ℝ} {u : SectionClass} (h : u ∈ SobolevData.unknowns (A ε)
      N.bundle.imaginaryPairs.cylinder.jetValue) : u ∈ (A ε).space :=
    (SobolevData.mem_unknowns_iff.1 h).elim fun _ hx => hx.mem
  have h1 (ε : ℝ) : AreWeightedPaths (ρ ε) p (fun c => mapClass (shift c)) ε := by
    refine ⟨fun _ => hu, fun u => (hρ₂ ε u).eq (hρ₃ ε ⟨u, hu u.2⟩), hρ₁ ε, fun f => hp (hr ε f),
      fun c hf => (A ε).mem_space_iff.2 (mapClass_shift_mem c ((A ε).mem_space_iff.1 hf)),
      fun c hf => ?_, fun c hq => comp_mapClass_shift_mem c hq, fun c hf => ?_⟩
    · have h1 := SobolevData.mem_unknowns_iff.1 hf
      obtain ⟨x, hx⟩ := h1
      have h2 := MetricBundle.exists_jetValue_translate (Real.exp (ε * c)) (-c) x
      obtain ⟨J, hJ⟩ := h2
      exact SobolevData.mem_unknowns_iff.2
        ⟨J, (hA ε _ _).2 (hJ ▸ h.reads_shift c ((hA ε _ _).1 hx))⟩
    · have h1 := (hA ε _ _).1 ((A ε).is_equiv ⟨_, hf⟩)
      exact MetricBundle.path_translate (hp h1) (hp (h.reads_shift c h1))
  have h2 {b : Border PairPath PairPath} (hb : (cylinderData V G).IsTestBorder b) :
      IsCompactBorder (⋃ ε, (SobolevData.unknowns (A ε)
        N.bundle.imaginaryPairs.cylinder.jetValue : Set SectionClass))
          (⋂ ε, ((A ε).space : Set SectionClass)) (cylinderData V G).forms p (classBorder b) := by
    have hv (ε : ℝ) (j : Fin b.m) : toClass (b.ψ j) ∈ (A ε).space :=
      (A ε).mem_space_iff.2 (h.isQuadratic.toClass_mem ε (hb.1 j))
    have hf (k : Fin b.n) : (fun u => (classBorder b).Q u k) ∈ (cylinderData V G).forms :=
      ⟨_, hb.2 k, rfl⟩
    refine ⟨fun j => mem_iInter.2 fun ε => hv ε j, hf, fun j => ?_, fun k => ?_⟩
    · have h1 := h.exists_isSmooth_readPair (hb.1 j)
      obtain ⟨w, hw, hc, he⟩ := h1
      have h3 := (hA 0 _ _).1 ((A 0).is_equiv ⟨_, hv 0 j⟩)
      exact MetricBundle.exists_path_eq_zero hw hc ((h.reads_toClass (hb.1 j) he).1 h3) (hp h3)
    · have h1 := h.exists_form (hf k)
      obtain ⟨η, hη, hc, he⟩ := h1
      refine ⟨η, hη, hc, fun u hu => ?_⟩
      have h2 := mem_iUnion.1 hu
      obtain ⟨ε, hu⟩ := h2
      have h2 := SobolevData.mem_unknowns_iff.1 hu
      obtain ⟨x, hx⟩ := h2
      have h2 := he ε
      obtain ⟨l, hl⟩ := h2
      exact (hl _ _ ((hA ε _ _).1 hx)).2 _ (hp ((hA ε _ _).1 hx))
  have h3 (ε : ℝ) : Dense {y | ∃ u : (A ε).space, (∃ φ ∈ (cylinderData V G).testSections,
      toClass φ = u) ∧ (ρ ε).tgt u = y} := by
    refine (h.dense_reads ε).mono fun y hy => ?_
    obtain ⟨φ, hφ, hy⟩ := hy
    have h1 := (hA ε _ _).2 hy
    exact ⟨⟨_, h1.mem⟩, ⟨φ, hφ, rfl⟩, (hρ₃ ε _).eq h1⟩
  exact ⟨⟨_, _, ρ, p, fun ε => (A ε).coe_space, h1, h2, h3,
    fun {ε u} hu => h0 ((A ε).mem_space_iff.1 hu)⟩, fun ε u => (hr ε u).2⟩

end FurtherProofs.Orbifold
