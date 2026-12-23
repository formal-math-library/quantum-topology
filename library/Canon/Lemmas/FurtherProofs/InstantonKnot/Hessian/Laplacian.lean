/-
The Laplacian of an irreducible connection on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Green

/-!
# The covariant Laplacian

Let `A` be a connection without parallel sections over a closed three-manifold.  Then the covariant
divergence of the covariant derivative is a bijection of the imaginary sections, and its inverse
carries smooth families to smooth families.  Up to the sign and a term of order zero this operator
is the square of the extended Hessian on sections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_covDivergence_covForm_eq`: the Laplacian of
  an irreducible connection is onto.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothFamily_of_covDivergence`: smooth families.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The bracket of a form with a pair of imaginary values. -/
def imaginaryBracket : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) where
  toFun a := (hessianBracket a).restrict fun p _ => hessianBracket_mem a p
  map_add' a b := LinearMap.ext fun p => Subtype.ext (by simp)
  map_smul' c a := LinearMap.ext fun p => Subtype.ext (by simp)

/-- The section of a pair, as a pair. -/
def sectionPart : pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) where
  toFun p := ⟨WithLp.toLp 2 (p.1.fst, 0), p.2.1, zero_mem _⟩
  map_add' _ _ := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero _).symm))
  map_smul' c _ := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm))

variable {T : MetricFrame I M 3} {F : QuaternionBundle T}

/-- The bracket of a quaternion with both parts of a pair. -/
private def lieBoth : ℍ[ℝ] →ₗ[ℝ] WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ]
    WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
  LinearMap.mk₂ ℝ (fun q p => WithLp.toLp 2 (⁅q, p.fst⁆, WithLp.toLp 2 fun j => ⁅q, p.snd j⁆))
    (fun a b p => WithLp.ofLp_injective 2 (Prod.ext (by
      simp [Ring.lie_def, add_mul, mul_add, add_sub_add_comm]) (PiLp.ext fun j => by
        simp [Ring.lie_def, add_mul, mul_add, add_sub_add_comm])))
    (fun c a p => WithLp.ofLp_injective 2 (Prod.ext (by simp [Ring.lie_def, smul_sub])
      (PiLp.ext fun j => by simp [Ring.lie_def, smul_sub])))
    (fun a p q => WithLp.ofLp_injective 2 (Prod.ext (by
      simp [Ring.lie_def, add_mul, mul_add, add_sub_add_comm]) (PiLp.ext fun j => by
        simp [Ring.lie_def, add_mul, mul_add, add_sub_add_comm])))
    (fun c a p => WithLp.ofLp_injective 2 (Prod.ext (by simp [Ring.lie_def, smul_sub])
      (PiLp.ext fun j => by simp [Ring.lie_def, smul_sub])))

/-- The bracket of a form with a pair in terms of the symbol. -/
private theorem hessianBracket_eq_sum (a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    hessianBracket a p = ∑ i, hessianMap i (lieBoth (a i) p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · exact (hessianBracket_fst a p).trans (map_sum (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 =>
      ℍ[ℝ])) (fun i => hessianMap i (lieBoth (a i) p)) .univ).symm
  · refine (hessianBracket_snd a p j).trans ((map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 =>
      ℍ[ℝ]) j ∘ₗ (WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).toLinearMap) (fun i =>
        hessianMap i (lieBoth (a i) p)) .univ).trans ?_).symm
    show ∑ i, (hessianMap i (lieBoth (a i) p)).snd j = _
    simp only [hessianMap_snd, Fin.sum_univ_three, lieBoth, LinearMap.mk₂_apply]
    fin_cases j <;> simp <;> abel

private theorem turn_lieBoth (k : T.Index) (x : M) (q : ℍ[ℝ])
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    (F.prod F.forms).turn k x (lieBoth q p) =
      lieBoth (F.turn k x q) ((F.prod F.forms).turn k x p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (F.turn_lie k x q p.fst) (PiLp.ext fun j => ?_))
  show F.forms.turn k x (WithLp.toLp 2 fun j => ⁅q, p.snd j⁆) j =
    ⁅F.turn k x q, F.forms.turn k x p.snd j⁆
  simp only [MetricBundle.forms_turn_apply, Ring.lie_def, map_sub, F.turn_mul, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]

/-- The bracket of a form with a pair in a gauge. -/
theorem turn_imaginaryBracket {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    F.imaginaryPairs.turn k x (imaginaryBracket a p) =
      imaginaryBracket (F.forms.turn k x a) (F.imaginaryPairs.turn k x p) := by
  refine Subtype.ext ?_
  show (F.prod F.forms).turn k x (hessianBracket a p.1) =
    hessianBracket (F.forms.turn k x a) ((F.prod F.forms).turn k x p.1)
  have h (i : Fin 3) (q) : (F.prod F.forms).turn k x (hessianMap i q) =
      ∑ j, T.turn k x j i • hessianMap j ((F.prod F.forms).turn k x q) :=
    (isParallelSymbol_hessianSymbol F.toMetricBundle).turn hk i q
  rw [hessianBracket_eq_sum, hessianBracket_eq_sum, map_sum]
  simp only [h, turn_lieBoth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MetricBundle.forms_turn_apply, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, map_smul]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- The brackets with a smooth family of forms are a smooth family of fields of linear maps. -/
theorem contMDiffOn_imaginaryBracket {a : P → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily U a) (k : T.Index) (q : pairsIn imaginary (valuesIn 3 imaginary)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞
      (fun z : P × M => F.imaginaryPairs.turn k z.2 (imaginaryBracket (a z.1 z.2)
        ((F.imaginaryPairs.turn k z.2).symm q))) (U ×ˢ T.source k) := by
  have h : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞
      (fun z : P × M => imaginaryBracket.toContinuousBilinearMap (F.forms.read k (a z.1) z.2) q)
      (U ×ˢ T.source k) :=
    ((ContinuousLinearMap.contMDiff _).comp_contMDiffOn (ha k)).clm_apply contMDiffOn_const
  refine h.congr fun z hz => (turn_imaginaryBracket hz.2 _ _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The pair of the imaginary part of a quaternion. -/
private def ofSection : ℍ[ℝ] →ₗ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) where
  toFun q := ⟨WithLp.toLp 2 (q.im, 0), q.re_im, zero_mem _⟩
  map_add' p q := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (by simp) (add_zero _).symm))
  map_smul' c q := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (by simp) (smul_zero c).symm))

/-- The pairs of a smooth family of sections. -/
private theorem isSmoothFamily_ofSection {g : P → M → ℍ[ℝ]} (hg : F.IsSmoothFamily U g) :
    F.imaginaryPairs.IsSmoothFamily U fun p x => ofSection (g p x) :=
  fun k => (ofSection.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hg k)).congr fun z hz =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (F.isParallel_im.turn hz.2 (g z.1 z.2))
      (map_zero (F.forms.turn k z.2))))

/-- The section of a smooth family of pairs. -/
private theorem isSmoothFamily_fst {u : P → M → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : F.imaginaryPairs.IsSmoothFamily U u) : F.IsSmoothFamily U fun p x => (u p x).1.fst :=
  fun k => ((WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).comp
    (pairsIn imaginary (valuesIn 3 imaginary)).subtypeL).contMDiff.comp_contMDiffOn (hu k)

private theorem contMDiffOn_imaginaryBracket_const {a : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) (k : T.Index) (q : pairsIn imaginary (valuesIn 3 imaginary)) :
    ContMDiffOn I 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞
      (fun x => F.imaginaryPairs.turn k x (imaginaryBracket (a x)
        ((F.imaginaryPairs.turn k x).symm q))) (T.source k) := by
  have h := contMDiffOn_imaginaryBracket (ha.isSmoothFamily (U := univ) (P := ℝ)) k q
  exact h.comp (f := fun x => ((0 : ℝ), x)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun _ hx => ⟨mem_univ _, hx⟩

private theorem inner_sectionPart (q r : pairsIn imaginary (valuesIn 3 imaginary)) :
    ⟪sectionPart q, r⟫ = ⟪q, sectionPart r⟫ := by
  show ⟪q.1.fst, r.1.fst⟫ + ⟪0, r.1.snd⟫ = ⟪q.1.fst, r.1.fst⟫ + ⟪q.1.snd, 0⟫
  rw [inner_zero_left, inner_zero_right]

private theorem turn_sectionPart (k : T.Index) (x : M)
    (q : pairsIn imaginary (valuesIn 3 imaginary)) :
    F.imaginaryPairs.turn k x (sectionPart q) = sectionPart (F.imaginaryPairs.turn k x q) :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero (F.forms.turn k x))))

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
  {u : SmoothSection F.imaginaryPairs}

/-- The extended Hessian on sections. -/
private theorem coe_hessian_section (hu : ∀ x, sectionPart (u x) = u x) (x : M) :
    (F.hessian hA u x).1 = WithLp.toLp 2 (0, -F.covForm A (fun y => (u y).1.fst) x) := by
  have h0 : (fun y => (u y).1.snd) = 0 := funext fun y => (congrArg (fun p => p.1.snd) (hu y)).symm
  have h1 (i : Fin 3) : (u x).1.snd i = 0 := congrArg (fun a => a x i) h0
  have h2 (i j : Fin 3) : F.forms.deriv i 0 x j = 0 := by
    have h := F.forms.deriv_const_smul (f := 0) (i := i) (MetricBundle.isSmooth_zero.isDiffAt x) 0
    simp only [zero_smul] at h
    exact congrArg (fun a => a j) h
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · refine (hessian_fst hA u x).trans ?_
    simp [h0, MetricBundle.divergence, h2, h1, Ring.lie_def]
  · refine (hessian_snd hA u x i).trans ?_
    simp [covExtDeriv, h0, MetricBundle.extDeriv, h2, h1, Ring.lie_def]

/-- The square of the extended Hessian on sections. -/
private theorem hessian_hessian_section (hu : ∀ x, sectionPart (u x) = u x) (x : M) :
    (F.hessian hA (F.hessian hA u) x).1.fst =
      -F.covDivergence A (F.covForm A fun y => (u y).1.fst) x ∧
    F.hessian hA (F.hessian hA u) x = sectionPart (F.hessian hA (F.hessian hA u) x) +
      imaginaryBracket (F.starCurvature A x) (u x) := by
  have hf : F.IsSmooth fun y => (u y).1.fst := (isSmooth_imaginaryPairs.1 u.isSmooth).1
  have hd := (isSmooth_covForm hA hf).isDiffAt x
  have h1 : (fun y => (F.hessian hA u y).1.snd) = (-1 : ℝ) • F.covForm A fun y => (u y).1.fst :=
    funext fun y => (congrArg WithLp.snd (coe_hessian_section hA hu y)).trans
      (neg_one_smul ℝ _).symm
  have h2 : (fun y => (F.hessian hA u y).1.fst) = 0 :=
    funext fun y => congrArg WithLp.fst (coe_hessian_section hA hu y)
  have h4 : (u x).1.snd = 0 := (congrArg (fun p => p.1.snd) (hu x)).symm
  constructor
  · refine (hessian_fst hA (F.hessian hA u) x).trans ?_
    refine Eq.trans ?_ ((covDivergence_smul hd (-1)).trans (neg_one_smul ℝ _))
    rw [← h1, covDivergence]
  · refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_)))
    · show (F.hessian hA (F.hessian hA u) x).1.fst = (F.hessian hA (F.hessian hA u) x).1.fst +
        ∑ i, ⁅F.starCurvature A x i, (u x).1.snd i⁆
      simp [h4, Ring.lie_def]
    · refine (hessian_snd hA (F.hessian hA u) x i).trans ?_
      have h7 : F.covForm A 0 x = 0 := by
        have h := congrFun (F.covForm_smul A (φ := 0) MetricBundle.isSmooth_zero 0) x
        simpa using h
      show _ = 0 + (⁅F.starCurvature A x (i + 1), (u x).1.snd (i + 2)⁆ -
        ⁅F.starCurvature A x (i + 2), (u x).1.snd (i + 1)⁆ - ⁅F.starCurvature A x i, (u x).1.fst⁆)
      rw [h1, h2, covExtDeriv_smul hd, covExtDeriv_covForm (hA.isDiffAt x) (hf.isSmoothAt x), h7,
        h4]
      simp [Ring.lie_def, starCurvature]

/-- The extended Hessian in terms of the symbol of the pairs. -/
private theorem hessian_apply (u : SmoothSection F.imaginaryPairs) (x : M) : F.hessian hA u x =
    ∑ i, (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i) (F.imaginaryPairs.deriv i u x) +
      (imaginaryBracket (A x)).toContinuousLinearMap (u x) := by
  refine Subtype.ext ((coe_hessian hA u x).trans (congrArg (· + _) ?_))
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ => congrArg (hessianMap i)
    (MetricBundle.coe_deriv_restrict _ i u x).symm

/-- A section as a pair. -/
private def sectionPair {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0) :
    SmoothSection F.imaginaryPairs :=
  .mk _ (fun x => ⟨WithLp.toLp 2 (f x, 0), h0 x, zero_mem _⟩)
    (isSmooth_imaginaryPairs.2 ⟨hf, MetricBundle.isSmooth_zero⟩)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] in
/-- The curvature as a one-form is smooth. -/
private theorem isSmooth_starCurvature (hA : F.forms.IsSmooth A) :
    F.forms.IsSmooth (F.starCurvature A) := by
  refine (congrArg F.forms.IsSmooth (funext fun x => PiLp.ext fun i => ?_)).mp
    ((F.isParallel_curlForm.isSmooth (isSmooth_curvatureForm hA)).const_smul 2⁻¹)
  show (2⁻¹ : ℝ) • (F.curvature A (i + 1) (i + 2) x - F.curvature A (i + 2) (i + 1) x) =
    F.curvature A (i + 1) (i + 2) x
  rw [F.curvature_swap A (i + 2) (i + 1) x, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

include hA

/-- Sections in the kernel of the extended Hessian are parallel. -/
private theorem eq_zero_of_hessian (hirr : F.IsIrreducible A) (hu : ∀ x, sectionPart (u x) = u x)
    (hD : F.hessian hA u = 0) : u = 0 := by
  have h1 := hirr (fun y => (u y).1.fst) (isSmooth_imaginaryPairs.1 u.isSmooth).1
    (fun y => (u y).2.1) <| funext fun x => by
      have h3 := congrArg (fun p => -p.snd) ((coe_hessian_section hA hu x).symm.trans
        (congrArg Subtype.val (DFunLike.congr_fun hD x)))
      exact (neg_neg _).symm.trans (h3.trans neg_zero)
  refine DFunLike.ext _ _ fun x => ?_
  rw [← hu x]
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrFun h1 x) rfl))

/-- **The Laplacian of an irreducible connection is onto.** -/
theorem exists_covDivergence_covForm_eq (hirr : F.IsIrreducible A) {g : M → ℍ[ℝ]}
    (hg : F.IsSmooth g) (h0 : ∀ x, (g x).re = 0) : ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧
      ∀ x, F.covDivergence A (F.covForm A f) x = g x := by
  obtain ⟨u, hu, h⟩ := MetricBundle.exists_square_eq (F := F.imaginaryPairs)
    (σ := fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
    (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (fun k x hk => F.isParallelSymbol_imaginaryPairs.turn hk)
    (Y := fun x => (imaginaryBracket (A x)).toContinuousLinearMap)
    (contMDiffOn_imaginaryBracket_const hA) (hessian_apply hA) (isSymmetric_hessian hA)
    (ζ := sectionPart.toContinuousLinearMap) (fun _ => rfl) inner_sectionPart
    (fun k x _ q => turn_sectionPart k x q)
    (ρ := fun x => (imaginaryBracket (F.starCurvature A x)).toContinuousLinearMap)
    (contMDiffOn_imaginaryBracket_const (isSmooth_starCurvature hA))
    (fun u hu x => (hessian_hessian_section hA hu x).2)
    (fun u hu hD => eq_zero_of_hessian hA hirr hu hD)
    (sectionPair hg.neg fun x => by rw [Quaternion.re_neg, h0, neg_zero])
  refine ⟨fun x => (u x).1.fst, (isSmooth_imaginaryPairs.1 u.isSmooth).1, fun x => (u x).2.1,
    fun x => neg_injective ?_⟩
  exact (hessian_hessian_section hA hu x).1.symm.trans (congrArg (fun p => p.1.fst) (h x))

omit hA

/-- **The Laplacians of a smooth family of irreducible connections** are inverted in smooth
families. -/
theorem isSmoothFamily_of_covDivergence [FiniteDimensional ℝ P] (hU : IsOpen U)
    {B : P → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.forms.IsSmoothFamily U B)
    (hirr : ∀ p ∈ U, F.IsIrreducible (B p)) {f : P → M → ℍ[ℝ]} (hf : ∀ p ∈ U, F.IsSmooth (f p))
    (h0 : ∀ p ∈ U, ∀ x, (f p x).re = 0)
    (h : F.IsSmoothFamily U fun p => F.covDivergence (B p) (F.covForm (B p) (f p))) :
    F.IsSmoothFamily U f := by
  classical
  let D : P → End ℝ (SmoothSection F.imaginaryPairs) := fun p =>
    if hp : p ∈ U then F.hessian (hB.isSmooth hp) else 0
  have hD {p} (hp : p ∈ U) : D p = F.hessian (hB.isSmooth hp) := dif_pos hp
  let u : P → SmoothSection F.imaginaryPairs := fun p =>
    if hp : p ∈ U then sectionPair (hf p hp) (h0 p hp) else 0
  have hu {p} (hp : p ∈ U) : u p = sectionPair (hf p hp) (h0 p hp) := dif_pos hp
  have h1 : F.imaginaryPairs.IsSmoothFamily U fun p => u p := by
    refine MetricBundle.isSmoothFamily_of_square (F := F.imaginaryPairs) (D := D)
      (σ := fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
      (fun i p q => inner_hessianMap i p.1 q.1)
      (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
      (fun k x hk => F.isParallelSymbol_imaginaryPairs.turn hk)
      (Y := fun p x => (imaginaryBracket (B p x)).toContinuousLinearMap)
      (contMDiffOn_imaginaryBracket hB) (fun p hp u x => ?_) (fun p hp => ?_) hU
      (ζ := sectionPart.toContinuousLinearMap) (fun _ => rfl) inner_sectionPart
      (fun k x _ q => turn_sectionPart k x q)
      (ρ := fun p x => (imaginaryBracket (F.starCurvature (B p) x)).toContinuousLinearMap)
      (fun p hp => contMDiffOn_imaginaryBracket_const (isSmooth_starCurvature (hB.isSmooth hp)))
      (fun p hp u hu x => ?_) (fun p hp u hu h => ?_) (fun p hp x => ?_) ?_
    · rw [hD hp]
      exact hessian_apply _ u x
    · rw [hD hp]
      exact isSymmetric_hessian _
    · rw [hD hp]
      exact (hessian_hessian_section _ hu x).2
    · rw [hD hp] at h
      exact eq_zero_of_hessian _ (hirr p hp) hu h
    · rw [hu hp]
      rfl
    · refine (isSmoothFamily_ofSection (h.const_smul (-1))).congr fun p hp x => ?_
      rw [hD hp, hu hp]
      have h3 := (hessian_hessian_section (hB.isSmooth hp) (u := sectionPair (hf p hp) (h0 p hp))
        (fun _ => rfl) x).1
      have h4 (q : pairsIn imaginary (valuesIn 3 imaginary)) : q.1.fst = q.1.fst.im := by
        have h : q.1.fst.re = 0 := q.2.1
        ext <;> simp [h]
      exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ((h4 _).trans
        ((congrArg _ h3).trans (congrArg _ (neg_one_smul ℝ _).symm))) rfl))
  refine (isSmoothFamily_fst h1).congr fun p hp x => ?_
  rw [hu hp]
  rfl

/-- The Laplacians of the irreducible connections over a closed three-manifold have inverses. -/
instance : T.HasGreen where
  exists_covDivergence_covForm_eq _ _ _ hA hirr hg h0 :=
    exists_covDivergence_covForm_eq hA hirr hg h0
  isSmoothFamily_of_covDivergence _ _ _ _ _ _ _ _ hU hB hirr hf h0 h :=
    isSmoothFamily_of_covDivergence hU hB hirr hf h0 h

end FurtherProofs.InstantonKnot.QuaternionBundle
