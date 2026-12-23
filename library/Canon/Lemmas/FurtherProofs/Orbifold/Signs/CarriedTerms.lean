/-
Automorphisms over a three-orbifold carry the operators over its cylinder along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCongr

/-!
# Automorphisms of slices and terms of order zero over orbifolds

An isometry `U` of the sections over a slice, for example a gauge transformation, carries an
operator `D + b` to another one.  If it acts on the terms `b` of order zero, then the operators over
the cylinder are carried along.

## Main results

* `FurtherProofs.Orbifold.sliceEquiv_compLpL`: the slices of the images of sections.
* `FurtherProofs.Orbifold.IsParallelSymbol.lineOperator_eq`: **operators over a cylinder are
  carried along**.
-/

open scoped Manifold ContDiff BoundedContinuousFunction NNReal
open Set Filter Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.InstantonKnot (CarriesTerm carriedTerm carriesTerm_carriedTerm cylinderSymbol)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- Fields of automorphisms in other coordinates. -/
private theorem coeFn_conj {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {σ : W ≃L[ℝ] V} {Z : X → V →L[ℝ] V} {B : X → W →L[ℝ] W} (hB : ∀ x p, σ (B x p) = Z x (σ p))
    {b : Lp W 2 μ →L[ℝ] Lp W 2 μ} (hb : ∀ f, b f =ᵐ[μ] fun x => B x (f x)) (f : Lp V 2 μ) :
    ((σ.compLpL μ 2).toContinuousLinearMap ∘L b ∘L
      (σ.compLpL μ 2).symm.toContinuousLinearMap) f =ᵐ[μ] fun x => Z x (f x) := by
  have h1 := σ.coeFn_compLpL μ 2 ((σ.compLpL μ 2).symm f)
  rw [(σ.compLpL μ 2).apply_symm_apply] at h1
  filter_upwards [σ.coeFn_compLpL μ 2 (b ((σ.compLpL μ 2).symm f)),
    hb ((σ.compLpL μ 2).symm f), h1] with x h2 h3 h4
  exact h2.trans ((congrArg σ h3).trans ((hB _ _).trans (congrArg (Z x) h4.symm)))

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {K : F.cylinder.jets} {u : ℝ × N → V}

/-- The slices of an operator of first order at a smooth section. -/
private theorem coeFn_sliceEquiv_diracOperator
    (hβ : IsParallelSymbol F F β) (hK : F.cylinder.IsJet K.1 u) :
    F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 K) =ᵐ[volume] fun t =>
      ((hK.isSmooth.cylinder_deriv_zero.path t + hβ.operator (hK.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) := by
  refine (hK.isSmooth.cylinder_deriv_zero.add (hβ.isSmooth_operator_path hK.isSmooth)
    ).coeFn_sliceEquiv ?_
  filter_upwards [hK.coeFn_diracOperator (cylinderSymbol β)] with p hp
  rw [hp, Fin.sum_univ_succ, hβ.operator_apply]
  exact congrArg (F.cylinder.deriv 0 u p + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (β i) (MetricBundle.cylinder_deriv_succ (hK.isSmooth.isDiffAt p) i))

/-- The slices of an evolution operator at a smooth section. -/
private theorem coeFn_sliceEquiv_evolution
    (hβ : IsParallelSymbol F F β)
    (c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (hK : F.cylinder.IsJet K.1 u) :
    F.sliceEquiv (F.evolution β c K) =ᵐ[volume] fun t =>
      ((hK.isSmooth.cylinder_deriv_zero.path t + hβ.operator (hK.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) + c t (hK.isSmooth.path t) := by
  have h2 : F.sliceEquiv (F.evolution β c K) = F.sliceEquiv (F.cylinder.diracOperator
    (cylinderSymbol β) 0 K) + F.sliceEquiv (F.sliceTerm c (F.cylinder.jetValue K)) := map_add _ _ _
  rw [h2]
  filter_upwards [Lp.coeFn_add (F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 K))
    (F.sliceEquiv (F.sliceTerm c (F.cylinder.jetValue K))), coeFn_sliceEquiv_diracOperator hβ hK,
    F.coeFn_sliceEquiv_sliceTerm c (F.cylinder.jetValue K),
    hK.isSmooth.coeFn_sliceEquiv hK.fst_ae_eq] with t h3 h4 h5 h6
  rw [h3, Pi.add_apply, h4, h5]
  exact congrArg (_ + c t ·) h6

variable {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : N → V →L[ℝ] V}

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The derivative of the image of a section. -/
private theorem path_image (hU : ∀ v y, U v y = Z y (v y))
    (hu : F.cylinder.IsSmooth u) (hu' : F.cylinder.IsSmooth fun p => Z p.2 (u p)) (t : ℝ) :
    hu'.cylinder_deriv_zero.path t = U (hu.cylinder_deriv_zero.path t) :=
  DFunLike.ext _ _ fun y => (MetricBundle.hasDerivAt_cylinder (hu'.isDiffAt (t, y))).unique
    ((Z y).hasFDerivAt.comp_hasDerivAt t (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt (t, y))))
      |>.trans (hU (hu.cylinder_deriv_zero.path t) y).symm

/-- The slices of an evolution operator at an image. -/
private theorem sliceEquiv_evolution_image
    (hβ : IsParallelSymbol F F β)
    {c c' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hc : ∀ t, CarriesTerm hβ.operator U (c t) (c' t)) (hU : ∀ v y, U v y = Z y (v y))
    (hK : F.cylinder.IsJet K.1 u) {K' : F.cylinder.jets} {u' : ℝ × N → V}
    (hK' : F.cylinder.IsJet K'.1 u') (hu : ∀ p, u' p = Z p.2 (u p)) :
    F.sliceEquiv (F.evolution β c' K') =
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (F.sliceEquiv (F.evolution β c K)) := by
  obtain rfl := funext hu
  refine Lp.ext ?_
  filter_upwards [coeFn_sliceEquiv_evolution hβ c hK, coeFn_sliceEquiv_evolution hβ c' hK',
    (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
      (F.sliceEquiv (F.evolution β c K))] with t h1 h2 h4
  have h3 : hK'.isSmooth.path t = U (hK.isSmooth.path t) :=
    DFunLike.ext _ _ fun y => (hU (hK.isSmooth.path t) y).symm
  refine h2.trans (Eq.trans ?_ ((congrArg (completionCongr U) h1).symm.trans h4.symm))
  rw [path_image hU hK.isSmooth hK'.isSmooth, h3]
  exact (hc t).add_eq (hK.isSmooth.path t) (hK.isSmooth.cylinder_deriv_zero.path t)

/-- The slices of images of square integrable sections. -/
private theorem sliceEquiv_image (hU : ∀ v y, U v y = Z y (v y))
    {R : Lp V 2 T.cylinder.volume →L[ℝ] Lp V 2 T.cylinder.volume}
    (hR : ∀ f, R f =ᵐ[T.cylinder.volume] fun p => Z p.2 (f p)) {κ : Type*}
    {w : κ → Lp V 2 T.cylinder.volume} (hw : DenseRange w)
    (h : ∀ k, ∃ u, F.cylinder.IsSmooth u ∧ w k =ᵐ[T.cylinder.volume] u ∧
      F.cylinder.IsSmooth fun p => Z p.2 (u p)) (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv (R f) = (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (F.sliceEquiv f) := by
  refine hw.induction_on f (isClosed_eq (F.sliceEquiv.continuous.comp R.continuous)
    ((ContinuousLinearMap.continuous _).comp F.sliceEquiv.continuous)) fun k => Lp.ext ?_
  obtain ⟨u, hu, hwu, hu'⟩ := h k
  have h1 : R (w k) =ᵐ[T.cylinder.volume] fun p => Z p.2 (u p) := by
    filter_upwards [hR (w k), hwu] with p h1 h2
    rw [h1, h2]
  filter_upwards [hu'.coeFn_sliceEquiv h1, hu.coeFn_sliceEquiv hwu,
    (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
      (F.sliceEquiv (w k))] with t h2 h3 h4
  refine h2.trans (Eq.trans ?_ ((congrArg (completionCongr U) h3).symm.trans h4.symm))
  rw [completionCongr_coe]
  exact congrArg _ (DFunLike.ext _ _ fun y => (hU (hu.path t) y).symm)

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {β : Fin n → V →L[ℝ] V} {ρ : V' ≃L[ℝ] V} {σ : W ≃L[ℝ] V}

/-- **The slices of the images** of square integrable sections in other coordinates. -/
theorem sliceEquiv_compLpL (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : Ψ.Slice → V →L[ℝ] V}
    (hU : ∀ v y, U v y = Z y (v y)) {A : Ψ.Slice → V' →L[ℝ] V'} (hA : ∀ y p, ρ (A y p) = Z y (ρ p))
    {B : Ψ.Slice → W →L[ℝ] W} (hB : ∀ y p, σ (B y p) = Z y (σ p)) {a : F'.jets →L[ℝ] F'.jets}
    (ha : ∀ (K : F'.jets) u, F'.IsJet K.1 u → F'.IsJet (a K).1 fun p => A p.2 (u p))
    {b : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B p.2 (f p))
    (f : Lp W 2 Ψ.frame.cylinder.volume) :
    F.sliceEquiv (σ.compLpL Ψ.frame.cylinder.volume 2 (b f)) =
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (F.sliceEquiv (σ.compLpL Ψ.frame.cylinder.volume 2 f)) := by
  have hw : DenseRange fun k : F'.smoothSections =>
      ρ.compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue (F'.smoothJet k)) :=
    (ρ.compLpL Ψ.frame.cylinder.volume 2).surjective.denseRange.comp
      ((MetricBundle.denseRange_jetValue F').comp MetricBundle.denseRange_smoothJet
        F'.jetValue.continuous) (ρ.compLpL Ψ.frame.cylinder.volume 2).continuous
  have h1 := sliceEquiv_image hU (coeFn_conj (X := ℝ × Ψ.Slice) (Z := fun p => Z p.2)
    (fun p => hB p.2) hb) hw (fun k => ?_) (σ.compLpL Ψ.frame.cylinder.volume 2 f)
  · refine Eq.trans (congrArg F.sliceEquiv ?_) h1
    exact congrArg _ (congrArg b ((σ.compLpL Ψ.frame.cylinder.volume 2).symm_apply_apply f).symm)
  · have hk := MetricBundle.isJet_smoothJet k
    refine ⟨fun p => ρ (k.1 p), hρ.isSmooth hk.isSmooth, ?_, ?_⟩
    · filter_upwards [ρ.coeFn_compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue (F'.smoothJet k)),
        hk.fst_ae_eq] with p h2 h3
      exact h2.trans (congrArg ρ h3)
    · exact (funext fun p : ℝ × Ψ.Slice => hA p.2 (k.1 p)) ▸ hρ.isSmooth (ha _ _ hk).isSmooth

/-- **Operators over a cylinder are carried along** by automorphisms of the fibres which do not
depend on the time, if the operators over the slices are. -/
theorem IsParallelSymbol.lineOperator_eq (hβ : IsParallelSymbol F F β)
    (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (h : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p))
    {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : Ψ.Slice → V →L[ℝ] V}
    (hU : ∀ v y, U v y = Z y (v y)) {A : Ψ.Slice → V' →L[ℝ] V'} (hA : ∀ y p, ρ (A y p) = Z y (ρ p))
    {B : Ψ.Slice → W →L[ℝ] W} (hB : ∀ y p, σ (B y p) = Z y (σ p)) {a : F'.jets →L[ℝ] F'.jets}
    (ha : ∀ (K : F'.jets) u, F'.IsJet K.1 u → F'.IsJet (a K).1 fun p => A p.2 (u p))
    {b : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B p.2 (f p))
    {c c' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hc : ∀ t, CarriesTerm hβ.operator U (c t) (c' t)) (K : F'.jets) :
    F.lineOperator F' γ ρ σ.symm c' (a K) = b (F.lineOperator F' γ ρ σ.symm c K) := by
  obtain ⟨Φ, h1, -, h3⟩ := MetricBundle.exists_evolution_eq hρ hρ' h
  refine MetricBundle.jets_induction (P := fun K => F.lineOperator F' γ ρ σ.symm c' (a K) =
    b (F.lineOperator F' γ ρ σ.symm c K)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun K u _ hK => ?_) K
  refine (σ.compLpL Ψ.frame.cylinder.volume 2).injective (F.sliceEquiv.injective ?_)
  refine (congrArg F.sliceEquiv (h3 c' (a K)).symm).trans
    ((sliceEquiv_evolution_image hβ hc hU (h1 K u hK) (h1 _ _ (ha K u hK))
      fun p => hA p.2 (u p)).trans ?_)
  refine Eq.trans ?_ (sliceEquiv_compLpL hρ hU hA hB ha hb (F.lineOperator F' γ ρ σ.symm c K)).symm
  exact congrArg _ (congrArg F.sliceEquiv (h3 c K))

end FurtherProofs.Orbifold
