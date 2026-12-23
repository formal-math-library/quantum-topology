/-
The canonical grading in terms of the quaternion bundle.
-/
import Canon.InstantonFloer.Admissible.CanonicalParity
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SpectralFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Horizontal
import Canon.Lemmas.SpectralFlow.Graph

/-!
# The canonical grading in terms of the quaternion bundle

The adjoint bundle is the bundle of imaginary quaternions.  There the spectral flow of the extended
Hessians from one connection to another is the flow over a closed slice.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.between`: the operators between two extended Hessians.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.solvableOperator_between`: these are solvable.
* `FurtherProofs.InstantonKnot.QuaternionBundle.not_isIrreducible_iff`: parallel sections.
* `FurtherProofs.InstantonKnot.Official.isReducible_iff`: reducible connections.
* `FurtherProofs.InstantonKnot.Official.isSpectralFlow_hessianPath_iff`: the spectral flow.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Admissible
open SpectralFlow (SolvableOperator IsSpectralFlow eigenspace eigenspace_span_eq_map)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Solvable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {a c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (S) in
/-- The operators between the extended Hessians at two connections. -/
def SliceTerm.between (ha : F.IsConnection a) (hc : F.IsConnection c) (δ s : ℝ) :
    Module.End ℝ (SmoothSection F.imaginaryPairs) :=
  (1 - s) • (F.hessian ha.1 - δ • LinearMap.id) + s • S.hessian hc

/-- The operators between the extended Hessians at two connections are solvable. -/
theorem SliceTerm.solvableOperator_between (ha : F.IsConnection a) (hc : F.IsConnection c)
    (δ s : ℝ) : SolvableOperator (S.between ha hc δ s) := by
  obtain ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian ha.1
  have h1 : IsFunctionLinear (F.hessian hc.1 - F.hessian ha.1) := fun φ hφ u v hv x => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, SmoothSection.coe_sub, SmoothSection.coe_sub,
      Pi.sub_apply, Pi.sub_apply, QuaternionBundle.hasSymbol_hessian hc.1 φ hφ u v hv,
      QuaternionBundle.hasSymbol_hessian ha.1 φ hφ u v hv]
    module
  have h2 : IsBoundedTerm h.solvableOperator (S.hessianTerm hc) :=
    SliceTerm.isBoundedTerm_hessianTerm hc ha
  have h3 : IsBoundedTerm h.solvableOperator LinearMap.id :=
    (isFunctionLinear_of_field (Y := fun _ => LinearMap.id) fun _ _ => rfl).isBoundedTerm h
  have h4 := (((h1.isBoundedTerm h).add h2).smul s).sub (h3.smul ((1 - s) * δ))
  have h5 (u v : SmoothSection F.imaginaryPairs) :=
    QuaternionBundle.isSymmetric_hessian ha.1 u v
  have h6 (u v : SmoothSection F.imaginaryPairs) :=
    QuaternionBundle.isSymmetric_hessian hc.1 u v
  have h7 (u v : SmoothSection F.imaginaryPairs) :=
    SliceTerm.isSymmetric_hessianTerm (S := S) hc u v
  refine (congrArg SolvableOperator ?_).mp
    (h4.solvableOperator_add (fun _ hx => h.exists_embed_eq_of_mem_range 0 hx) fun u v => ?_)
  · rw [SliceTerm.between, SliceTerm.hessian]
    module
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h5, h6, h7]

/-- **The flow between two extended Hessians** is the spectral flow of all operators which have the
same eigenvectors as the operators between them. -/
theorem SliceTerm.isSpectralFlow_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : SmoothSection F.imaginaryPairs →ₗ[ℝ] V} (hf : Function.Injective f) {D : ℝ → V →ₗ.[ℝ] V}
    (ha : F.IsConnection a) (hc : F.IsConnection c) {δ : ℝ}
    (hD : ∀ s μ, eigenspace (D s) μ = (eigenspace ((S.between ha hc δ s).toPMap ⊤) μ).map f)
    {n : ℤ} : IsSpectralFlow D 0 1 n ↔
      IsSliceFlow pairSymbol (F.hessian ha.1 - δ • LinearMap.id) (S.hessian hc) n := by
  have h0 : (0 : SliceTerm F).hessian ha = F.hessian ha.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  have hs : (F.hessian ha.1 - δ • LinearMap.id).IsSymmetric := fun u v => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      QuaternionBundle.isSymmetric_hessian ha.1 u v]
  have h1 {m : ℤ} (h : IsSliceFlow pairSymbol (F.hessian ha.1 - δ • LinearMap.id) (S.hessian hc)
      m) : IsSpectralFlow D 0 1 m := by
    have h2 := h.isSpectralFlow F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
      inner_pairSymbol hs (S.isSymmetric_hessian hc) (S.solvableOperator_between ha hc δ)
    exact h2.of_eigenspace_eq_map_injective f hf hD
  refine ⟨fun h => ?_, h1⟩
  obtain ⟨K, hK⟩ := (0 : SliceTerm F).exists_isExtension_hessian ha
  obtain ⟨K', hK'⟩ := S.exists_isExtension_hessian hc
  rw [h0] at hK
  have h2 : IsSliceFlow pairSymbol (F.hessian ha.1 - δ • LinearMap.id) (S.hessian hc) _ :=
    ⟨_, K', hK.sub_smul δ, hK', rfl⟩
  rwa [h.unique (h1 h2)]

end Solvable

/-- **The reducible connections** on a connected manifold: a section of imaginary units is
parallel. -/
theorem QuaternionBundle.not_isIrreducible_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [ConnectedSpace M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) :
    ¬ F.IsIrreducible A ↔ ∃ s, F.IsParallelUnit A s := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ h => ?_⟩
  · unfold QuaternionBundle.IsIrreducible at h
    push Not at h
    obtain ⟨f, hf, hre, hd, h0⟩ := h
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    have h1 (x : M) : ‖f x‖ = ‖f y‖ :=
      MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre hA).toMetricBundle) isOpen_univ
        isPreconnected_univ (fun z _ => hf.isDiffAt z) (fun z _ i => by
          rw [QuaternionBundle.deriv_recentre hA i f z, ← QuaternionBundle.covForm_apply, hd]
          rfl) (mem_univ x) (mem_univ y)
    refine ⟨‖f y‖⁻¹ • f, ⟨hf.const_smul _, fun x => ?_, fun x => ?_⟩, fun x => ?_⟩
    · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, h1 x,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    · rw [Pi.smul_apply, Quaternion.re_smul, hre, smul_zero]
    · rw [covForm_smul A hf, hd, smul_zero]
      rfl
  · have x : M := Classical.arbitrary M
    have h1 := hs.norm_eq_one x
    rw [h s hs.isSmooth hs.re_eq_zero (funext hs.covForm_eq_zero), Pi.zero_apply, norm_zero] at h1
    exact zero_ne_one h1

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B θ α : FrameOneForm A}
  (hB : P.IsConnection B)

omit [I.Boundaryless] [T2Space M] in
/-- **The reducible connections** are those for which a section of imaginary units is parallel. -/
theorem isReducible_iff [ConnectedSpace M] (hθ : P.IsConnection θ) : IsReducible P θ ↔
    ∃ s, (quaternionBundle (I := I) g ho hA hB).IsParallelUnit
      (toForm (I := I) g ho hA (θ - B)) s := by
  rw [← QuaternionBundle.not_isIrreducible_iff (isSmooth_toForm g ho hA hB (isOneForm_sub hθ hB)),
    isIrreducible_toForm_iff g ho hA hB hθ]
  refine ⟨fun ⟨_, γ, hγ, h0, h⟩ h1 => h0 (h1.2 γ hγ h), fun h => ⟨hθ, ?_⟩⟩
  by_contra h1
  exact h ⟨hθ, fun γ hγ h2 => by_contra fun h0 => h1 ⟨γ, hγ, h0, h2⟩⟩

variable [MeasurableSpace M] [BorelSpace M] {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}

/-- The extended Hessian of smooth pairs is that of pairs of forms. -/
theorem restrictPair_hessian (hS : IsTermOf g ho hA π L hB S) (hα : P.IsConnection α)
    (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair (extendedHessian g π L α ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm
        (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB)) v)).1 := by
  have h := restrictPair_extendedHessian ho hA hB π hS hα (T := 0)
    (Q := S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))) (fun v x => by
      rw [sub_zero]
      rfl) v
  rwa [sub_zero] at h

/-- A linear map on a combination of three vectors. -/
private theorem map_between {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {R : V → W} (h : IsLinearMap ℝ R) (r δ t : ℝ) (a b c : V) :
    R (r • (a - δ • b) + t • c) = r • (R a - δ • R b) + t • R c := by
  rw [h.map_add, h.map_smul, h.map_smul, h.map_sub, h.map_smul]

/-- The operators between two extended Hessians on smooth pairs are those on pairs of forms. -/
theorem restrictPair_hessianPath (hS : IsTermOf g ho hA π L hB S) (hθ : P.IsConnection θ)
    (hα : P.IsConnection α) (δ s : ℝ)
    (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair ((1 - s) • (extendedHessian g ([] : InstantonWeb.Perturbation A univ w) L θ
        ((pairEquiv g ho hA hB).symm v).1 - δ • ((pairEquiv g ho hA hB).symm v).1) +
          s • extendedHessian g π L α ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm
        (S.between (isConnection_toForm g ho hA hB (isOneForm_sub hθ hB))
          (isConnection_toForm g ho hA hB (isOneForm_sub hα hB)) δ s v)).1 := by
  have hS₀ : IsTermOf g ho hA ([] : InstantonWeb.Perturbation A univ w) L hB 0 := fun B' _ => by
    have hz : toForm (I := I) g ho hA (0 : FrameOneForm A) = 0 := by
      simpa using toForm_add (I := I) g ho hA (0 : FrameOneForm A) 0
    rw [FlatModel.gradient_nil_eq, hz]
    rfl
  have hc := isConnection_toForm (I := I) g ho hA hB (isOneForm_sub hθ hB)
  have h0 : (0 : SliceTerm (quaternionBundle (I := I) g ho hA hB)).hessian hc =
      (quaternionBundle (I := I) g ho hA hB).hessian hc.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  have h2 := restrictPair_hessian ho hA hB hS₀ hθ v
  have h3 := restrictPair_hessian ho hA hB hS hα v
  have h4 := restrictPair_eq_self ((pairEquiv (I := I) g ho hA hB).symm v).2
  rw [h0] at h2
  rw [map_between isLinearMap_restrictPair, h4, h2, h3]
  exact (map_between ((pairForms P).subtype ∘ₗ
    (pairEquiv (I := I) g ho hA hB).symm.toLinearMap).isLinear _ _ _ _ _ _).symm

/-- The eigenvectors of the operators between two extended Hessians. -/
theorem eigenspace_hessianPath (hS : IsTermOf g ho hA π L hB S) (hθ : P.IsConnection θ)
    (hα : P.IsConnection α) (δ s μ : ℝ) :
    eigenspace (hessianPath g π L θ α δ s) μ =
      (eigenspace ((S.between (isConnection_toForm g ho hA hB (isOneForm_sub hθ hB))
        (isConnection_toForm g ho hA hB (isOneForm_sub hα hB)) δ s).toPMap ⊤) μ).map
          ((pairForms P).subtype ∘ₗ (pairEquiv (I := I) g ho hA hB).symm.toLinearMap) := by
  have hf : Function.Injective ((pairForms P).subtype ∘ₗ
      (pairEquiv (I := I) g ho hA hB).symm.toLinearMap) :=
    Subtype.val_injective.comp (pairEquiv (I := I) g ho hA hB).symm.injective
  refine eigenspace_span_eq_map hf _ ?_ μ
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨v, hv⟩ := (pairEquiv (I := I) g ho hA hB).symm.surjective ⟨p.1, h1, h2⟩
    have h4 : p.1 = ((pairEquiv (I := I) g ho hA hB).symm v).1 := congrArg Subtype.val hv.symm
    rw [h4] at h3
    exact ⟨v, Prod.ext h4.symm (h3.trans (restrictPair_hessianPath ho hA hB hS hθ hα δ s v)).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨((pairEquiv (I := I) g ho hA hB).symm v).2.1,
      ((pairEquiv (I := I) g ho hA hB).symm v).2.2,
      (restrictPair_hessianPath ho hA hB hS hθ hα δ s v).symm⟩

/-- **The spectral flow of the extended Hessians** from one connection to another. -/
theorem isSpectralFlow_hessianPath_iff (hS : IsTermOf g ho hA π L hB S) (hθ : P.IsConnection θ)
    (hα : P.IsConnection α) (δ : ℝ) (n : ℤ) :
    IsSpectralFlow (hessianPath g π L θ α δ) 0 1 n ↔
      IsSliceFlow pairSymbol
        ((quaternionBundle (I := I) g ho hA hB).hessian
          (isConnection_toForm g ho hA hB (isOneForm_sub hθ hB)).1 - δ • LinearMap.id)
        (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))) n :=
  have hf : Function.Injective ((pairForms P).subtype ∘ₗ
      (pairEquiv (I := I) g ho hA hB).symm.toLinearMap) :=
    Subtype.val_injective.comp (pairEquiv (I := I) g ho hA hB).symm.injective
  SliceTerm.isSpectralFlow_iff hf _ _ (eigenspace_hessianPath ho hA hB hS hθ hα δ)

end Official

end FurtherProofs.InstantonKnot
