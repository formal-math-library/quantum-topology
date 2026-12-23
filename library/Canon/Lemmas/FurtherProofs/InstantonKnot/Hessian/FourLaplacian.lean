/-
The Laplacian of an irreducible connection on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrbitTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ValuesParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Laplacian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ProdSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector

/-!
# The covariant Laplacian in dimension four

Let `A` be a connection without parallel sections over a closed four-manifold.  Then every imaginary
section is the covariant divergence of a covariant derivative, and smooth families of such equations
have smooth families of solutions.  The deformation operator of `A` and its formal adjoint together
are a symmetric operator of Dirac type.  On sections its square is the Laplacian, up to the sign and
the self-dual curvature.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.double`: the symbol of an operator and its
  adjoint.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_covDivergence_covForm_eq_four`: the
  Laplacian is onto.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothFamily_of_covDivergence_four`: smooth
  families.
-/

open Set Module MeasureTheory Manifold WithLp
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open FurtherProofs.PropertyP (FormSpace formBracket doubleSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The adjoint of the bracket with a one-form on sections. -/
private theorem adjoint_formBracket_single (a : FormSpace) (q : ℍ[ℝ]) :
    ContinuousLinearMap.adjoint (formBracket a) (toLp 2 (Pi.single 0 q)) =
      -toLp 2 fun i => ⁅a i, q⁆ := by
  refine ext_inner_right ℝ fun b => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left, PiLp.inner_apply, PiLp.inner_apply,
    Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp),
    PropertyP.formBracket_apply_zero, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_lie_left, neg_neg]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- An operator with a parallel symbol and its formal adjoint. -/
theorem IsParallelSymbol.double {n : ℕ} {T : MetricFrame I M n} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
    {γ : Fin n → V →L[ℝ] W} (h : IsParallelSymbol F F' γ) :
    IsParallelSymbol (F.prod F') (F.prod F') (doubleSymbol γ) := by
  have h1 : IsParallel (F'.prod F) (F.prod F') (LinearIsometryEquiv.withLpProdComm 2 ℝ W
      V).toContinuousLinearEquiv.toContinuousLinearMap := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact h1.comp_symbol (h.prod h.adjoint)

namespace QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The bracket with a one-form and its adjoint, on the pairs of a one-form and a value. -/
private def pairBracket : FormSpace →ₗ[ℝ] WithLp 2 (FormSpace × FormSpace) →ₗ[ℝ]
    WithLp 2 (FormSpace × FormSpace) :=
  LinearMap.mk₂ ℝ (fun a p =>
      toLp 2 (ContinuousLinearMap.adjoint (formBracket a) p.snd, formBracket a p.fst))
    (fun a b p => by simp only [map_add, _root_.add_apply]; rfl)
    (fun c a p => by simp only [map_smulₛₗ, _root_.smul_apply]; rfl)
    (fun a p q => ofLp_injective 2 (Prod.ext (map_add _ p.snd q.snd) (map_add _ p.fst q.fst)))
    fun c a p => ofLp_injective 2 (Prod.ext (map_smul _ c p.snd) (map_smul _ c p.fst))

private theorem inner_pairBracket (a : FormSpace) (p q : WithLp 2 (FormSpace × FormSpace)) :
    ⟪pairBracket a p, q⟫ = ⟪p, pairBracket a q⟫ := by
  show ⟪ContinuousLinearMap.adjoint (formBracket a) p.snd, q.fst⟫ + ⟪formBracket a p.fst, q.snd⟫ =
    ⟪p.fst, ContinuousLinearMap.adjoint (formBracket a) q.snd⟫ + ⟪p.snd, formBracket a q.fst⟫
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

private theorem turn_pairBracket {k : T.Index} {x : M} (hk : x ∈ T.source k) (a : FormSpace)
    (p : WithLp 2 (FormSpace × FormSpace)) : (F.forms.prod F.values).turn k x (pairBracket a p) =
      pairBracket (F.forms.turn k x a) ((F.forms.prod F.values).turn k x p) := by
  have h (b : FormSpace) : F.values.turn k x (formBracket a b) =
      formBracket (F.forms.turn k x a) (F.forms.turn k x b) :=
    F.isParallelPairing_formBracket.turn hk a b
  refine ofLp_injective 2 (Prod.ext (ext_inner_right ℝ fun b => ?_) (h p.fst))
  obtain ⟨b, rfl⟩ := (F.forms.turn k x).surjective b
  show ⟪F.forms.turn k x (ContinuousLinearMap.adjoint (formBracket a) p.snd), F.forms.turn k x b⟫ =
    ⟪ContinuousLinearMap.adjoint (formBracket (F.forms.turn k x a)) (F.values.turn k x p.snd),
      F.forms.turn k x b⟫
  rw [LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ← h, LinearIsometryEquiv.inner_map_map]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

private theorem contMDiffOn_pairBracket {a : P → M → FormSpace} (ha : F.forms.IsSmoothFamily U a)
    (k : T.Index) (q : WithLp 2 (FormSpace × FormSpace)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, WithLp 2 (FormSpace × FormSpace)) ∞
      (fun z : P × M => (F.forms.prod F.values).turn k z.2 (pairBracket (a z.1 z.2)
        (((F.forms.prod F.values).turn k z.2).symm q))) (U ×ˢ T.source k) := by
  have h : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, WithLp 2 (FormSpace × FormSpace)) ∞
      (fun z : P × M => pairBracket.toContinuousBilinearMap (F.forms.read k (a z.1) z.2) q)
      (U ×ˢ T.source k) :=
    ((ContinuousLinearMap.contMDiff _).comp_contMDiffOn (ha k)).clm_apply contMDiffOn_const
  refine h.congr fun z hz => (turn_pairBracket hz.2 _ _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem contMDiffOn_pairBracket_const {A : M → FormSpace} (hA : F.forms.IsSmooth A)
    (k : T.Index) (q : WithLp 2 (FormSpace × FormSpace)) :
    ContMDiffOn I 𝓘(ℝ, WithLp 2 (FormSpace × FormSpace)) ∞
      (fun x => (F.forms.prod F.values).turn k x (pairBracket (A x)
        (((F.forms.prod F.values).turn k x).symm q))) (T.source k) := by
  have h := contMDiffOn_pairBracket (hA.isSmoothFamily (U := univ) (P := ℝ)) k q
  exact h.comp (f := fun x => ((0 : ℝ), x)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun _ hx => ⟨mem_univ _, hx⟩

/-- The value of a section as a pair. -/
private def ofSection : ℍ[ℝ] →ₗ[ℝ] WithLp 2 (FormSpace × FormSpace) :=
  (WithLp.linearEquiv 2 ℝ (FormSpace × FormSpace)).symm.toLinearMap ∘ₗ
    LinearMap.prod 0 ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℍ[ℝ])).symm.toLinearMap ∘ₗ
      LinearMap.single ℝ (fun _ => ℍ[ℝ]) 0)

private theorem isParallel_ofSection :
    IsParallel F.toMetricBundle (F.forms.prod F.values) ofSection := by
  obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
  have h : (L : ℍ[ℝ] →ₗ[ℝ] FormSpace) = (WithLp.linearEquiv 2 ℝ (Fin 4 → ℍ[ℝ])).symm.toLinearMap ∘ₗ
      LinearMap.single ℝ (fun _ => ℍ[ℝ]) 0 := LinearMap.ext hL'
  exact .toLp_prod ⟨fun _ _ => map_zero _, fun _ _ _ => map_zero _⟩ (h ▸ hL)

/-- The imaginary part of the section in a pair. -/
private def valuePart : WithLp 2 (FormSpace × FormSpace) →ₗ[ℝ] ℍ[ℝ] :=
  (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 ∘ₗ
    (sndL 2 ℝ FormSpace FormSpace).toLinearMap

private theorem isParallel_valuePart :
    IsParallel (F.forms.prod F.values) F.toMetricBundle valuePart :=
  F.isParallel_im.comp (F.isParallel_values_proj.comp isParallel_sndL)

private theorem inner_ofSection_valuePart (p q : WithLp 2 (FormSpace × FormSpace)) :
    ⟪ofSection (valuePart p), q⟫ = ⟪p, ofSection (valuePart q)⟫ := by
  have h (r : ℍ[ℝ]) (q : WithLp 2 (FormSpace × FormSpace)) : ⟪ofSection r, q⟫ = ⟪r, q.snd 0⟫ := by
    show ⟪(0 : FormSpace), q.fst⟫ + ⟪(toLp 2 (Pi.single 0 r) : FormSpace), q.snd⟫ = _
    rw [inner_zero_left, zero_add, PiLp.inner_apply,
      Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp)]
    simp
  rw [h, real_inner_comm (ofSection _) p, h]
  show ⟪(p.snd 0).im, q.snd 0⟫ = ⟪(q.snd 0).im, p.snd 0⟫
  simp [Quaternion.inner_def, mul_comm]

/-- The curvature part of the square of the operator. -/
private def curvaturePart (F : QuaternionBundle T) (A : M → FormSpace) (x : M) :
    WithLp 2 (FormSpace × FormSpace) →ₗ[ℝ] WithLp 2 (FormSpace × FormSpace) :=
  (WithLp.linearEquiv 2 ℝ (FormSpace × FormSpace)).symm.toLinearMap ∘ₗ LinearMap.prod 0
    (-((WithLp.linearEquiv 2 ℝ (Fin 4 → ℍ[ℝ])).symm.toLinearMap ∘ₗ LinearMap.pi (Fin.cons 0 fun i =>
      LinearMap.mulLeft ℝ (F.selfDualCurvature A i x) -
        LinearMap.mulRight ℝ (F.selfDualCurvature A i x)) ∘ₗ
          PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 ∘ₗ (sndL 2 ℝ FormSpace FormSpace).toLinearMap))

variable [I.Boundaryless] [T2Space M] {A : M → FormSpace}

private theorem contMDiffOn_curvaturePart (hA : F.forms.IsSmooth A) (k : T.Index)
    (q : WithLp 2 (FormSpace × FormSpace)) :
    ContMDiffOn I 𝓘(ℝ, WithLp 2 (FormSpace × FormSpace)) ∞
      (fun x => (F.forms.prod F.values).turn k x (curvaturePart F A x
        (((F.forms.prod F.values).turn k x).symm q))) (T.source k) := by
  refine MetricBundle.contMDiffOn_turn_comp (fun u hu => ?_) k q
  have hf : F.IsSmooth fun x => (u x).snd 0 :=
    F.isParallel_values_proj.isSmooth (MetricBundle.isSmooth_prod.1 hu).2
  have hw : F.values.IsSmooth (F.deformation A (F.covForm A fun x => (u x).snd 0)) :=
    MetricBundle.isSmooth_iff.2 fun x =>
      isSmoothAt_deformation (hA.isSmoothAt x) ((isSmooth_covForm hA hf).isSmoothAt x)
  refine MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ?_⟩
  refine (congrArg F.values.IsSmooth (funext fun x => ?_)).mp
    (MetricBundle.isSmooth_sub_single hw).neg
  refine PiLp.ext fun i => congrArg Neg.neg ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact sub_self _
  · refine (sub_zero _).trans ?_
    exact deformation_covForm (hA.isDiffAt x) (hf.isSmoothAt x) i

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M] (hA : F.forms.IsSmooth A)

/-- The deformation operator of the connection `A` and its formal adjoint. -/
private def deformationPair (hA : F.forms.IsSmooth A) :
    End ℝ (SmoothSection (F.forms.prod F.values)) :=
  F.isParallelSymbol_valueSymbol.double.operator + (F.forms.prod F.values).fieldMap
    (fun x => (pairBracket (A x)).toContinuousLinearMap) (contMDiffOn_pairBracket_const hA)

private theorem deformationPair_apply (u : SmoothSection (F.forms.prod F.values)) (x : M) :
    deformationPair hA u x = ∑ i, doubleSymbol (valueSymbol ℍ[ℝ]) i
      ((F.forms.prod F.values).deriv i u x) + (pairBracket (A x)).toContinuousLinearMap (u x) :=
  congrArg (· + _) (F.isParallelSymbol_valueSymbol.double.operator_apply u x)

private theorem isSymmetric_deformationPair : (deformationPair hA).IsSymmetric := by
  unfold deformationPair
  refine .add (F.isParallelSymbol_valueSymbol.double.isSymmetric_operator
    (PropertyP.doubleSymbol_skew _)) fun u v => ?_
  borelize M
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  exact integral_congr_ae (.of_forall fun x => inner_pairBracket (A x) (u x) (v x))

private theorem deformationPair_eq (u : SmoothSection (F.forms.prod F.values)) (x : M) :
    deformationPair hA u x = toLp 2
      (-∑ i, ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)
        ((F.forms.prod F.values).deriv i u x).snd +
          ContinuousLinearMap.adjoint (formBracket (A x)) (u x).snd,
        ∑ i, valueSymbol ℍ[ℝ] i ((F.forms.prod F.values).deriv i u x).fst +
          formBracket (A x) (u x).fst) := by
  rw [deformationPair_apply]
  set p := fun i => (F.forms.prod F.values).deriv i u x
  refine ofLp_injective 2 (Prod.ext (congrArg (· + _) ?_) (congrArg (· + _) ?_))
  · exact (map_sum (fstL 2 ℝ FormSpace FormSpace) (fun i => doubleSymbol (valueSymbol ℍ[ℝ]) i (p i))
      .univ).trans (Finset.sum_neg_distrib _)
  · exact map_sum (sndL 2 ℝ FormSpace FormSpace) (fun i => doubleSymbol (valueSymbol ℍ[ℝ]) i (p i))
      .univ

/-- The operator on a section. -/
private theorem deformationPair_section {u : SmoothSection (F.forms.prod F.values)} {f : M → ℍ[ℝ]}
    (hf : F.IsSmooth f) (hu : ∀ x, u x = ofSection (f x)) (x : M) :
    deformationPair hA u x = toLp 2 (-F.covForm A f x, 0) := by
  have h1 (i : Fin 4) : (F.forms.prod F.values).deriv i u x = ofSection (F.deriv i f x) :=
    (congrArg ((F.forms.prod F.values).deriv i · x) (funext hu)).trans
      (isParallel_ofSection.deriv (hf.isDiffAt x) i)
  rw [deformationPair_eq, hu]
  simp only [h1]
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (congrArg₂ (-· + ·) (sum_adjoint_valueSymbol_single (F.gradient f x))
      (adjoint_formBracket_single (A x) (f x))).trans (neg_add _ _).symm
  · exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => map_zero (valueSymbol ℍ[ℝ] i))
      (map_zero (formBracket (A x)))).trans (add_zero 0)

/-- The operator on a one-form. -/
private theorem deformationPair_form {u : SmoothSection (F.forms.prod F.values)} {a : M → FormSpace}
    (ha : F.forms.IsSmooth a) (hu : ∀ x, u x = toLp 2 (-a x, 0)) (x : M) :
    deformationPair hA u x = toLp 2 (0, -F.deformation A a x) := by
  have h0 : IsParallel F.forms (F.forms.prod F.values) _ :=
    .toLp_prod (L := -.id) (L' := 0) ⟨fun _ _ => map_neg _ _, fun _ _ _ => map_neg _ _⟩
      ⟨fun _ _ => map_zero _, fun _ _ _ => map_zero _⟩
  have h1 (i : Fin 4) : (F.forms.prod F.values).deriv i u x = toLp 2 (-F.forms.deriv i a x, 0) :=
    (congrArg ((F.forms.prod F.values).deriv i · x) (funext hu)).trans (h0.deriv (ha.isDiffAt x) i)
  rw [deformationPair_eq, hu, deformation_eq]
  simp only [h1]
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (congrArg₂ (-· + ·) (Finset.sum_eq_zero fun i _ => map_zero (ContinuousLinearMap.adjoint
      (valueSymbol ℍ[ℝ] i))) (map_zero (ContinuousLinearMap.adjoint (formBracket (A x))))).trans
        ((add_zero _).trans neg_zero)
  · refine (congrArg₂ (· + ·) ?_ (map_neg (formBracket (A x)) (a x))).trans (neg_add _ _).symm
    exact (Finset.sum_congr rfl fun i _ => map_neg (valueSymbol ℍ[ℝ] i) _).trans
      (Finset.sum_neg_distrib _)

/-- **The square of the operator** on a section. -/
private theorem deformationPair_deformationPair {u : SmoothSection (F.forms.prod F.values)}
    {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (hu : ∀ x, u x = ofSection (f x)) (x : M) :
    deformationPair hA (deformationPair hA u) x =
      ofSection (-F.covDivergence A (F.covForm A f) x) + curvaturePart F A x (u x) := by
  rw [deformationPair_form hA (isSmooth_covForm hA hf) (deformationPair_section hA hf hu), hu]
  refine ofLp_injective 2 (Prod.ext (add_zero 0).symm (PiLp.ext fun i => ?_))
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ((congrArg (-F.covDivergence A (F.covForm A f) x + ·) neg_zero).trans (add_zero _)).symm
  · refine (congrArg Neg.neg (deformation_covForm (hA.isDiffAt x) (hf.isSmoothAt x) i)).trans ?_
    exact (zero_add (-⁅F.selfDualCurvature A i x, f x⁆)).symm

/-- The section in the square of the operator. -/
private theorem valuePart_deformationPair {u : SmoothSection (F.forms.prod F.values)}
    (hu : ∀ x, ofSection (valuePart (u x)) = u x) (x : M) :
    valuePart (deformationPair hA (deformationPair hA u) x) =
      -F.covDivergence A (F.covForm A fun y => valuePart (u y)) x := by
  have hf := isParallel_valuePart.isSmooth u.isSmooth
  have h := re_covDivergence (A := A) ((isSmooth_covForm hA hf).isDiffAt x)
    fun y i => re_covForm A (hf.isDiffAt y) (fun _ => Quaternion.re_im _) i
  rw [deformationPair_deformationPair hA hf (fun y => (hu y).symm), map_add]
  have h1 (q : ℍ[ℝ]) (hq : q.re = 0) : (-q).im + (-(0 : ℍ[ℝ])).im = -q := by
    ext <;> simp [hq]
  exact h1 _ h

private theorem deformationPair_eq_add {u : SmoothSection (F.forms.prod F.values)}
    (hu : ∀ x, ofSection (valuePart (u x)) = u x) (x : M) :
    deformationPair hA (deformationPair hA u) x =
      ofSection (valuePart (deformationPair hA (deformationPair hA u) x)) +
        curvaturePart F A x (u x) := by
  rw [valuePart_deformationPair hA hu]
  exact deformationPair_deformationPair hA (isParallel_valuePart.isSmooth u.isSmooth)
    (fun y => (hu y).symm) x

/-- Sections in the kernel of the operator are parallel. -/
private theorem eq_zero_of_deformationPair (hirr : F.IsIrreducible A)
    {u : SmoothSection (F.forms.prod F.values)} (hu : ∀ x, ofSection (valuePart (u x)) = u x)
    (hD : deformationPair hA u = 0) : u = 0 := by
  have hf := isParallel_valuePart.isSmooth u.isSmooth
  have h := hirr _ hf (fun x => Quaternion.re_im _) <| funext fun x => by
    have h1 := congrArg (fun p => -p.fst) ((deformationPair_section hA hf (fun x => (hu x).symm)
      x).symm.trans (DFunLike.congr_fun hD x))
    exact (neg_neg _).symm.trans (h1.trans neg_zero)
  exact DFunLike.ext _ _ fun x => (hu x).symm.trans ((congrArg ofSection (congrFun h x)).trans
    (map_zero ofSection))

/-- **The Laplacian of an irreducible connection** over a closed four-manifold is onto. -/
theorem exists_covDivergence_covForm_eq_four {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hA : F.forms.IsSmooth A) (hirr : F.IsIrreducible A) {g : M → ℍ[ℝ]} (hg : F.IsSmooth g)
    (h0 : ∀ x, (g x).re = 0) : ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧
      ∀ x, F.covDivergence A (F.covForm A f) x = g x := by
  obtain ⟨u, hu, h⟩ := MetricBundle.exists_square_eq (F := F.forms.prod F.values)
    (σ := doubleSymbol (valueSymbol ℍ[ℝ]))
    (Y := fun x => (pairBracket (A x)).toContinuousLinearMap)
    (PropertyP.doubleSymbol_skew (valueSymbol ℍ[ℝ]))
    (PropertyP.doubleSymbol_anticomm isDiracSymbol_valueSymbol)
    (fun k x hk => F.isParallelSymbol_valueSymbol.double.turn hk)
    (contMDiffOn_pairBracket_const hA) (deformationPair_apply hA) (isSymmetric_deformationPair hA)
    (ζ := (ofSection ∘ₗ valuePart).toContinuousLinearMap) (fun _ => rfl) inner_ofSection_valuePart
    (fun k x hk q => (isParallel_ofSection.comp isParallel_valuePart).turn hk q)
    (ρ := fun x => (curvaturePart F A x).toContinuousLinearMap)
    (contMDiffOn_curvaturePart hA) (fun u hu x => deformationPair_eq_add hA hu x)
    (fun u hu hD => eq_zero_of_deformationPair hA hirr hu hD)
    (.mk _ _ (isParallel_ofSection.isSmooth hg.neg))
  refine ⟨fun x => valuePart (u x), isParallel_valuePart.isSmooth u.isSmooth,
    fun x => Quaternion.re_im _, fun x => neg_injective ?_⟩
  have h1 := congrArg valuePart (h x)
  refine (valuePart_deformationPair hA hu x).symm.trans (h1.trans ?_)
  show (-g x).im = -g x
  ext <;> simp [h0]

/-- **The Laplacians of a smooth family of irreducible connections** over a closed four-manifold are
inverted in smooth families. -/
theorem isSmoothFamily_of_covDivergence_four [FiniteDimensional ℝ P] (hU : IsOpen U)
    {B : P → M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hB : F.forms.IsSmoothFamily U B)
    (hirr : ∀ p ∈ U, F.IsIrreducible (B p)) {f : P → M → ℍ[ℝ]} (hf : ∀ p ∈ U, F.IsSmooth (f p))
    (h0 : ∀ p ∈ U, ∀ x, (f p x).re = 0)
    (h : F.IsSmoothFamily U fun p => F.covDivergence (B p) (F.covForm (B p) (f p))) :
    F.IsSmoothFamily U f := by
  classical
  let D : P → End ℝ (SmoothSection (F.forms.prod F.values)) := fun p =>
    if hp : p ∈ U then deformationPair (hB.isSmooth hp) else 0
  have hD {p} (hp : p ∈ U) : D p = deformationPair (hB.isSmooth hp) := dif_pos hp
  let u : P → SmoothSection (F.forms.prod F.values) := fun p =>
    if hp : p ∈ U then .mk _ _ (isParallel_ofSection.isSmooth (hf p hp)) else 0
  have hu {p} (hp : p ∈ U) (x : M) : u p x = ofSection (f p x) := by
    simp only [u, dif_pos hp]
    rfl
  have him {p} (hp : p ∈ U) (x : M) : valuePart (u p x) = f p x := by
    rw [hu hp]
    show (f p x).im = f p x
    ext <;> simp [h0 p hp]
  have hu' {p} (hp : p ∈ U) (x : M) : ofSection (valuePart (u p x)) = u p x := by
    rw [him hp, hu hp]
  have h1 : (F.forms.prod F.values).IsSmoothFamily U fun p => u p := by
    refine MetricBundle.isSmoothFamily_of_square (F := F.forms.prod F.values) (D := D)
      (σ := doubleSymbol (valueSymbol ℍ[ℝ]))
      (PropertyP.doubleSymbol_skew (valueSymbol ℍ[ℝ]))
      (PropertyP.doubleSymbol_anticomm isDiracSymbol_valueSymbol)
      (fun k x hk => F.isParallelSymbol_valueSymbol.double.turn hk)
      (Y := fun p x => (pairBracket (B p x)).toContinuousLinearMap) (contMDiffOn_pairBracket hB)
      (fun p hp u x => ?_) (fun p hp => ?_) hU
      (ζ := (ofSection ∘ₗ valuePart).toContinuousLinearMap) (fun _ => rfl) inner_ofSection_valuePart
      (fun k x hk q => (isParallel_ofSection.comp isParallel_valuePart).turn hk q)
      (ρ := fun p x => (curvaturePart F (B p) x).toContinuousLinearMap)
      (fun p hp => contMDiffOn_curvaturePart (hB.isSmooth hp))
      (fun p hp u hu x => ?_) (fun p hp u hu h => ?_) (fun p hp x => hu' hp x) ?_
    · rw [hD hp]
      exact deformationPair_apply _ u x
    · rw [hD hp]
      exact isSymmetric_deformationPair _
    · rw [hD hp]
      exact deformationPair_eq_add _ hu x
    · rw [hD hp] at h
      exact eq_zero_of_deformationPair _ (hirr p hp) hu h
    · refine (isParallel_ofSection.isSmoothFamily (h.const_smul (-1))).congr fun p hp x => ?_
      rw [hD hp, neg_one_smul]
      refine congrArg ofSection ((valuePart_deformationPair (hB.isSmooth hp) (hu' hp) x).trans ?_)
      rw [funext (him hp)]
  exact (isParallel_valuePart.isSmoothFamily h1).congr fun p hp x => (him hp x).symm

end QuaternionBundle

end FurtherProofs.InstantonKnot
