/-
Smooth families of sections of metric bundles.
-/
import Canon.Lemmas.Manifold.DerivativeSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth families of sections

Sections of a metric bundle may depend on a parameter in an open set of a normed space.  The family
is smooth if it is smooth in the parameter and the point together, in each gauge.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily`: smooth families of sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.fderiv`: partial derivatives in the
  parameter.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.gradient`: covariant derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.fderiv_deriv`: both commute.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- The derivative of a function of a parameter and a point in both directions is smooth. -/
theorem contMDiffOn_fderiv_add_mfderiv {g : P × M → V} {O : Set (P × M)} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ g O) (w : P) {Y : (x : M) → TangentSpace I x}
    {S : Set M} (hS : IsOpen S)
    (hY : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) S)
    (hOS : ∀ z ∈ O, z.2 ∈ S) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
      (fun z => fderiv ℝ (fun p => g (p, z.2)) z.1 w +
        mvfderiv I (fun x => g (z.1, x)) z.2 (Y z.2)) O := by
  intro z hz
  have hX : ContMDiffAt (𝓘(ℝ, P).prod I) (𝓘(ℝ, P).prod I).tangent ∞
      (fun z : P × M => (⟨z, ((w, Y z.2) : P × E)⟩ : TangentBundle (𝓘(ℝ, P).prod I) (P × M)))
      z := by
    have h1 : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P).tangent ∞
        fun p : P => (⟨p, w⟩ : TangentBundle 𝓘(ℝ, P) P) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp z
      ((h1.comp contMDiff_fst).contMDiffAt.prodMk
        ((hY.contMDiffAt (hS.mem_nhds (hOS z hz))).comp z contMDiffAt_snd))
  refine ((contMDiffAt_mfderiv_section hO hz hg hX).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hO.mem_nhds hz] with y hy
  have h := mfderiv_prod_eq_add_apply (v := ((w, Y y.2) : P × E))
    ((hg.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [h]
  exact congrArg (· + _) (by rw [mfderiv_eq_fderiv]; rfl)

/-- The partial derivative of a smooth function in the parameter is smooth. -/
theorem contMDiffOn_fderiv_fst {g : P × M → V} {O : Set (P × M)} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ g O) (w : P) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z => fderiv ℝ (fun p => g (p, z.2)) z.1 w) O :=
  (contMDiffOn_fderiv_add_mfderiv hO hg w (Y := fun _ => 0) isOpen_univ
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).contMDiffOn
      fun _ _ => mem_univ _).congr fun z _ => by rw [map_zero, add_zero]

/-- The partial derivative of a smooth function along a smooth field is smooth. -/
theorem contMDiffOn_mvfderiv_snd {g : P × M → V} {O : Set (P × M)} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ g O) {Y : (x : M) → TangentSpace I x}
    {S : Set M} (hS : IsOpen S)
    (hY : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) S)
    (hOS : ∀ z ∈ O, z.2 ∈ S) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
      (fun z => mvfderiv I (fun x => g (z.1, x)) z.2 (Y z.2)) O :=
  (contMDiffOn_fderiv_add_mfderiv hO hg 0 hS hY hOS).congr fun z _ => by rw [map_zero, zero_add]

omit [IsManifold I ∞ M] in
/-- The derivative of a function on a manifold in the preferred chart. -/
private theorem mvfderiv_eq_fderiv_symm [I.Boundaryless] {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (v : TangentSpace I x) :
    mvfderiv I f x v = fderiv ℝ (fun e => f ((extChartAt I x).symm e)) (extChartAt I x x) v := by
  have h : mvfderiv I f x v = mfderiv I 𝓘(ℝ, V) f x v := rfl
  rw [h, hf.mfderiv, I.range_eq_univ, fderivWithin_univ]
  rfl

section Commute

variable [I.Boundaryless] {g : P × M → V} {p : P} {x : M}

/-- A function of a parameter and a point in the preferred chart at a point. -/
private theorem contDiffAt_comp_symm (hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 g (p, x)) :
    ContDiffAt ℝ 2 (fun z : P × E => g (z.1, (extChartAt I x).symm z.2)) (p, extChartAt I x x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have h1 : ContMDiffAt 𝓘(ℝ, P × E) (𝓘(ℝ, P).prod I) 2
      (fun z : P × E => (z.1, (extChartAt I x).symm z.2)) (p, extChartAt I x x) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).comp (p, extChartAt I x x)
        contDiff_snd.contMDiff.contMDiffAt)
  have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 g
      (p, (extChartAt I x).symm (extChartAt I x x)) := by rwa [extChartAt_to_inv x]
  exact (h2.comp (p, extChartAt I x x) h1).contDiffAt

/-- The derivative in the point, in the chart. -/
private theorem mvfderiv_eventuallyEq (hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 g (p, x))
    (v : TangentSpace I x) : (fun q => mvfderiv I (fun y => g (q, y)) x v) =ᶠ[𝓝 p] fun q =>
      fderiv ℝ (fun z : P × E => g (z.1, (extChartAt I x).symm z.2)) (q, extChartAt I x x)
        ((0 : P), (v : E)) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  filter_upwards [(Continuous.prodMk_left x).continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg),
    (Continuous.prodMk_left (extChartAt I x x)).continuousAt.eventually
      ((contDiffAt_comp_symm hg).eventually (by simp))] with q hq hq'
  have h3 : MDifferentiableAt I 𝓘(ℝ, V) (fun y => g (q, y)) x :=
    (hq.mdifferentiableAt (by simp)).comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [mvfderiv_eq_fderiv_symm h3]
  exact DFunLike.congr_fun ((hq'.differentiableAt (by simp)).hasFDerivAt.comp (extChartAt I x x)
    ((hasFDerivAt_const q _).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))).fderiv (v : E)

/-- The derivative of its value in the chart. -/
private theorem hasFDerivAt_fderiv_comp_symm
    (hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 g (p, x)) (v : E) :
    HasFDerivAt (fun q => fderiv ℝ (fun z : P × E => g (z.1, (extChartAt I x).symm z.2))
        (q, extChartAt I x x) ((0 : P), v))
      (((ContinuousLinearMap.apply ℝ V ((0, v) : P × E)).comp (fderiv ℝ (fderiv ℝ
        fun z : P × E => g (z.1, (extChartAt I x).symm z.2)) (p, extChartAt I x x))).comp
          (ContinuousLinearMap.inl ℝ P E)) p :=
  HasFDerivAt.comp p (f := fun q : P => (q, extChartAt I x x))
    ((ContinuousLinearMap.apply ℝ V ((0, v) : P × E)).hasFDerivAt.comp (p, extChartAt I x x)
      (((contDiffAt_comp_symm hg).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt)
    ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (extChartAt I x x) p))

/-- The derivative in the point is differentiable in the parameter. -/
theorem differentiableAt_mvfderiv (hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 g (p, x))
    (v : TangentSpace I x) :
    DifferentiableAt ℝ (fun q => mvfderiv I (fun y => g (q, y)) x v) p :=
  (hasFDerivAt_fderiv_comp_symm hg v).differentiableAt.congr_of_eventuallyEq
    (mvfderiv_eventuallyEq hg v)

/-- **Partial derivatives in the parameter and in the point commute.** -/
theorem fderiv_mvfderiv (hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 g (p, x)) (w : P)
    (v : TangentSpace I x) : fderiv ℝ (fun q => mvfderiv I (fun y => g (q, y)) x v) p w =
      mvfderiv I (fun y => fderiv ℝ (fun q => g (q, y)) p w) x v := by
  set c := extChartAt I x with hc
  let h : P × E → V := fun z => g (z.1, c.symm z.2)
  have hh : ContDiffAt ℝ 2 h (p, c x) := contDiffAt_comp_symm hg
  have h2 : (fun y => fderiv ℝ (fun q => g (q, y)) p w) =ᶠ[𝓝 x]
      fun y => fderiv ℝ h (p, c y) (w, (0 : E)) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      (continuousAt_const.prodMk (continuousAt_extChartAt x)).eventually
        (hh.eventually (by simp))] with y hy hy'
    have h3 : (fun q => g (q, y)) = fun q => h (q, c y) := funext fun q => by
      simp only [h, hc, (extChartAt I x).left_inv hy]
    rw [h3]
    exact DFunLike.congr_fun ((hy'.differentiableAt (by simp)).hasFDerivAt.comp p
      ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (c y) p))).fderiv w
  have h4 : HasFDerivAt (fun e => fderiv ℝ h (p, e) (w, (0 : E)))
      (((ContinuousLinearMap.apply ℝ V ((w, 0) : P × E)).comp (fderiv ℝ (fderiv ℝ h) (p, c x))).comp
        (ContinuousLinearMap.inr ℝ P E)) (c x) :=
    ((ContinuousLinearMap.apply ℝ V ((w, 0) : P × E)).hasFDerivAt.comp (p, c x)
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp
        (c x) ((hasFDerivAt_const p (c x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (c x)))
  have h6 : MDifferentiableAt I 𝓘(ℝ, V) (fun y => fderiv ℝ h (p, c y) (w, (0 : E))) x :=
    h4.differentiableAt.comp_mdifferentiableAt (mdifferentiableAt_extChartAt (mem_chart_source H x))
  have h7 : (fun e => fderiv ℝ h (p, c (c.symm e)) (w, (0 : E))) =ᶠ[𝓝 (c x)]
      fun e => fderiv ℝ h (p, e) (w, (0 : E)) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with e he
    rw [hc, (extChartAt I x).right_inv he]
  have h8 : mvfderiv I (fun y => fderiv ℝ (fun q => g (q, y)) p w) x =
      mvfderiv I (fun y => fderiv ℝ h (p, c y) (w, (0 : E))) x := by
    ext u
    exact DFunLike.congr_fun h2.mfderiv_eq u
  rw [(mvfderiv_eventuallyEq hg v).fderiv_eq, h8, mvfderiv_eq_fderiv_symm h6,
    (hasFDerivAt_fderiv_comp_symm hg v).fderiv, h7.fderiv_eq, h4.fderiv]
  exact (hh.isSymmSndFDerivAt (by simp)) ((w, 0) : P × E) ((0, v) : P × E)

end Commute

namespace MetricBundle

variable {F : MetricBundle T V} {f g : P → M → V} {p : P} {x : M} {k : T.Index}

/-- The sections `f p` with parameters in `U` are smooth in the parameter and the point together. -/
def IsSmoothFamily (F : MetricBundle T V) (U : Set P) (f : P → M → V) : Prop :=
  ∀ k, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M => F.read k (f z.1) z.2)
    (U ×ˢ T.source k)

/-- The members of a smooth family are smooth sections. -/
theorem IsSmoothFamily.isSmooth (hf : F.IsSmoothFamily U f) (hp : p ∈ U) : F.IsSmooth (f p) :=
  fun k => (hf k).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hx => ⟨hp, hx⟩

/-- A constant family is smooth. -/
theorem IsSmooth.isSmoothFamily {u : M → V} (hu : F.IsSmooth u) :
    F.IsSmoothFamily U fun _ : P => u :=
  fun k => (hu k).comp contMDiff_snd.contMDiffOn fun _ hz => hz.2

theorem IsSmoothFamily.mono {U' : Set P} (hf : F.IsSmoothFamily U f) (h : U' ⊆ U) :
    F.IsSmoothFamily U' f :=
  fun k => (hf k).mono (prod_mono h Subset.rfl)

theorem IsSmoothFamily.congr (hf : F.IsSmoothFamily U f) (h : ∀ p ∈ U, ∀ x, g p x = f p x) :
    F.IsSmoothFamily U g :=
  fun k => (hf k).congr fun z hz => congrArg _ (h z.1 hz.1 z.2)

/-- A smooth change of the parameter. -/
theorem IsSmoothFamily.comp_param {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : Set Q}
    {φ : Q → P} (hf : F.IsSmoothFamily U f) (hφ : ContDiffOn ℝ ∞ φ W) (h : MapsTo φ W U) :
    F.IsSmoothFamily W fun q => f (φ q) :=
  fun k => (hf k).comp ((hφ.contMDiffOn.comp contMDiff_fst.contMDiffOn fun _ hz => hz.1).prodMk
    contMDiff_snd.contMDiffOn) fun _ hz => ⟨h hz.1, hz.2⟩

theorem IsSmoothFamily.add (hf : F.IsSmoothFamily U f) (hg : F.IsSmoothFamily U g) :
    F.IsSmoothFamily U fun p x => f p x + g p x :=
  fun k => ((hf k).add (hg k)).congr fun _ _ => map_add _ _ _

theorem IsSmoothFamily.sub (hf : F.IsSmoothFamily U f) (hg : F.IsSmoothFamily U g) :
    F.IsSmoothFamily U fun p x => f p x - g p x :=
  fun k => ((hf k).sub (hg k)).congr fun _ _ => map_sub _ _ _

theorem IsSmoothFamily.const_smul (hf : F.IsSmoothFamily U f) (c : ℝ) :
    F.IsSmoothFamily U fun p x => c • f p x :=
  fun k => ((contDiff_const_smul c).contMDiff.comp_contMDiffOn (hf k)).congr fun _ _ =>
    map_smul _ _ _

theorem IsSmoothFamily.sum {ι : Type*} {s : Finset ι} {f : ι → P → M → V}
    (hf : ∀ i ∈ s, F.IsSmoothFamily U (f i)) : F.IsSmoothFamily U fun p x => ∑ i ∈ s, f i p x :=
  fun k => (contMDiffOn_finsetSum fun i hi => hf i hi k).congr fun _ _ => map_sum _ _ _

/-- **The partial derivatives in the parameter form a smooth family.** -/
theorem IsSmoothFamily.fderiv (hU : IsOpen U) (hf : F.IsSmoothFamily U f) (w : P) :
    F.IsSmoothFamily U fun p x => _root_.fderiv ℝ (fun q => f q x) p w :=
  fun k => (contMDiffOn_fderiv_fst (hU.prod (T.isOpen_source k)) (hf k) w).congr fun z _ =>
    (congrArg (· w) ((F.turn k z.2).toContinuousLinearEquiv.comp_fderiv
      (f := fun q => f q z.2) (x := z.1))).symm

/-- A smooth family is differentiable in the parameter at each point. -/
theorem IsSmoothFamily.contDiffOn (hf : F.IsSmoothFamily U f) (x : M) :
    ContDiffOn ℝ ∞ (fun p => f p x) U := by
  have h : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ (fun p => F.read (T.index x) (f p) x) U :=
    (hf (T.index x)).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun _ hp => ⟨hp, T.mem_source_index x⟩
  refine ((F.turn (T.index x) x).symm.contDiff.comp_contDiffOn h.contDiffOn).congr fun p _ => ?_
  exact ((F.turn (T.index x) x).symm_apply_apply _).symm

section Forms

variable [CompleteSpace E] [FiniteDimensional ℝ V]

/-- A family of one-forms is smooth if its components in the gauges are. -/
theorem isSmoothFamily_forms_iff {a : P → M → PiLp 2 fun _ : Fin n => V} :
    F.forms.IsSmoothFamily U a ↔ ∀ k i, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
      (fun z : P × M => ∑ j, T.turn k z.2 i j • F.turn k z.2 (a z.1 z.2 j)) (U ×ˢ T.source k) :=
  ⟨fun h k i => (PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).contMDiff.comp_contMDiffOn (h k),
    fun h k => (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn
      (contMDiffOn_pi_space.2 (h k))⟩

/-- **The covariant derivatives of a smooth family** form a smooth family. -/
theorem IsSmoothFamily.gradient (hU : IsOpen U) (hf : F.IsSmoothFamily U f) :
    F.forms.IsSmoothFamily U fun p => F.gradient (f p) := by
  refine isSmoothFamily_forms_iff.2 fun k i => ?_
  have h1 := contMDiffOn_mvfderiv_snd (hU.prod (T.isOpen_source k)) (hf k) (T.isOpen_source k)
    ((T.isLocalFrameOn_gauge k).contMDiffOn i) fun z hz => hz.2
  let b := stdOrthonormalBasis ℝ V
  have h2 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M =>
      ∑ l, inner ℝ (b l) (F.read k (f z.1) z.2) • ∑ j, T.turn k z.2 i j • F.form k j z.2 (b l))
      (U ×ˢ T.source k) :=
    contMDiffOn_finsetSum fun l _ => ((innerSL ℝ (b l)).contMDiff.comp_contMDiffOn (hf k)).smul
      ((F.contMDiffOn_form k i (b l)).comp contMDiff_snd.contMDiffOn fun z hz => hz.2)
  refine (h1.add h2).congr fun z hz => ?_
  have h3 : ∑ l, inner ℝ (b l) (F.read k (f z.1) z.2) •
      ∑ j, T.turn k z.2 i j • F.form k j z.2 (b l) =
      ∑ j, T.turn k z.2 i j • F.form k j z.2 (F.read k (f z.1) z.2) := by
    conv_rhs => rw [← b.sum_repr (F.read k (f z.1) z.2)]
    simp only [map_sum, map_smul, Finset.smul_sum, b.repr_apply_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have h4 : mvfderiv I (fun x => F.read k (f z.1) x) z.2 (T.gauge k i z.2) =
      ∑ j, T.turn k z.2 i j • frameDeriv T.frame j (F.read k (f z.1)) z.2 :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  refine Eq.trans ?_ (congrArg₂ (· + ·) h4 h3).symm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [gradient_apply, turn_deriv hz.2 ((hf.isSmooth hz.1).isDiffAt z.2), smul_add]

end Forms

/-- **The covariant derivative commutes with the partial derivatives in the parameter.** -/
theorem IsSmoothFamily.fderiv_deriv [FiniteDimensional ℝ V] [I.Boundaryless] (hU : IsOpen U)
    (hf : F.IsSmoothFamily U f) (hp : p ∈ U) (w : P) (i : Fin n) (x : M) :
    _root_.fderiv ℝ (fun q => F.deriv i (f q) x) p w =
      F.deriv i (fun y => _root_.fderiv ℝ (fun q => f q y) p w) x := by
  set k := T.index x
  have hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) 2 (fun z : P × M => F.read k (f z.1) z.2) (p, x) :=
    ((hf k).contMDiffAt ((hU.prod (T.isOpen_source k)).mem_nhds ⟨hp, T.mem_source_index x⟩)).of_le
      ENat.LEInfty.out
  have hr (y : M) : F.read k (fun y => _root_.fderiv ℝ (fun q => f q y) p w) y =
      _root_.fderiv ℝ (fun q => F.read k (f q) y) p w :=
    (congrArg (· w) ((F.turn k y).toContinuousLinearEquiv.comp_fderiv
      (f := fun q => f q y) (x := p))).symm
  have hd : DifferentiableAt ℝ (fun q => F.read k (f q) x) p :=
    (F.turn k x).differentiable.differentiableAt.comp p
      (((hf.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
  have h1 := (F.turn k x).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
    ((differentiableAt_mvfderiv hg (T.frame i x)).hasFDerivAt.add
      ((F.form k i x).toContinuousLinearMap.hasFDerivAt.comp p hd.hasFDerivAt))
  refine (congrArg (· w) h1.fderiv).trans ?_
  have h2 := fderiv_mvfderiv hg w (T.frame i x)
  refine congrArg (F.turn k x).symm (congrArg₂ (· + ·) (h2.trans ?_) (congrArg _ (hr x).symm))
  exact congrArg (fun h => mvfderiv I h x (T.frame i x)) (funext fun y => (hr y).symm)

end MetricBundle

section Parallel

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {f : P → M → V}

/-- Parallel linear maps carry smooth families to smooth families. -/
theorem IsParallel.isSmoothFamily {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L)
    (hf : F.IsSmoothFamily U f) : F'.IsSmoothFamily U fun p x => L (f p x) :=
  fun k => (L.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hf k)).congr fun _ hz =>
    hL.turn hz.2 _

/-- Parallel pairings carry smooth families to smooth families. -/
theorem IsParallelPairing.isSmoothFamily [FiniteDimensional ℝ V'] {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    {g : P → M → V'} (hB : IsParallelPairing F F' F'' B) (hf : F.IsSmoothFamily U f)
    (hg : F'.IsSmoothFamily U g) : F''.IsSmoothFamily U fun p x => B (f p x) (g p x) :=
  fun k => ((B.toContinuousBilinearMap.isBoundedBilinearMap.contDiff (n := ∞)).contMDiff
    |>.comp_contMDiffOn ((hf k).prodMk_space (hg k))).congr fun _ hz => hB.turn hz.2 _ _

end Parallel

end FurtherProofs.InstantonKnot
