/-
Paths of connections along which the linearised equation is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ExponentWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.LateKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Onto
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DecayingPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Readings

/-!
# The linearised equation on decaying paths and over the cylinder

Along a path of connections with non-degenerate limits, the linearised gradient flow of a perturbed
Chern-Simons function is onto on the smooth paths which decay exponentially exactly when the
linearised equation of anti-self-duality over the cylinder is onto from `L²_1` to `L²`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isDecayingPath_iff`: decaying paths.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.isFredholm_sliceDeriv`: trajectories between
  non-degenerate critical connections.
* `FurtherProofs.Orbifold.SliceTerm.isOntoAlong_iff_surjective`: the theorem.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.isOntoAlong_iff_surjective`: trajectories.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal BoundedContinuousFunction
open Set Filter Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (IsHyperbolic exp_neg_weightExponent_of_nonneg
  exp_neg_weightExponent_of_nonpos hasSmoothCore_of_isDirac hessianMap_hessianMap hessianSymbol
  inner_hessianMap isDirac_neg isHyperbolic_of_isSymmetric weightedPaths weightedPaths_mono)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open MetricBundle (isReadingPath_iff)

/-- The paths which decay exponentially in every order. -/
private theorem exists_isPathSpace {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : End ℝ S} (hA : SolvableOperator A) : ∃ U : Submodule ℝ (ℝ → S), IsPathSpace hA U.subtype
      (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ) := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨1, mem_Ioi.2 one_pos⟩
  refine ⟨⨆ i : Ioi (0 : ℝ), weightedPaths hA (-i) i, Subtype.val_injective, fun p => ?_⟩
  rw [Submodule.range_subtype, Submodule.mem_iSup_of_directed]
  · simp
  · exact fun i j => ⟨min i j, weightedPaths_mono (by simp) (by simp),
      weightedPaths_mono (by simp) (by simp)⟩

section Bundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  {n : ℕ} {T : MetricFrame I N n} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {p q : ℝ → SmoothSection F}

/-- The derivative of a smooth path at each point. -/
private theorem hasDerivAt_iff [MeasurableSpace N] [BorelSpace N]
    (hp : F.cylinder.IsSmooth fun x : ℝ × N => p x.1 x.2) (t : ℝ) (q : SmoothSection F) :
    HasDerivAt (fun s => (p s : Completion (SmoothSection F))) q t ↔
      ∀ x, HasDerivAt (fun s => p s x) (q x) t := by
  have h1 : HasDerivAt (fun s => (p s : Completion (SmoothSection F)))
      (hp.cylinder_deriv_zero.path t) t :=
    (Completion.toComplL (𝕜 := ℝ) (E := SmoothSection F)).hasFDerivAt.comp_hasDerivAt t
      (hp.hasDerivAt_path t)
  have h2 (x : N) : HasDerivAt (fun s => p s x) (hp.cylinder_deriv_zero.path t x) t :=
    MetricBundle.hasDerivAt_cylinder (hp.isDiffAt (t, x))
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · rw [Completion.coe_injective _ (h.unique h1)]
    exact h2 x
  · rwa [DFunLike.ext q _ fun x => (h x).unique (h2 x)]

variable [T2Space N]

/-- **Decaying paths** are weighted in every order. -/
theorem MetricBundle.isDecayingPath_iff {D : End ℝ (SmoothSection F)} {a b}
    (h : F.readings.IsDirac (finBasis ℝ E) D a b) : F.IsDecayingPath (fun t => p t) ↔
      ∃ δ : Ioi (0 : ℝ), p ∈ weightedPaths h.solvableOperator (-δ) δ := by
  have key (δ : ℝ) : p ∈ weightedPaths h.solvableOperator (-δ) δ ↔
      F.cylinder.IsSmooth (fun q : ℝ × N => p q.1 q.2) ∧ ∀ m, ∃ C : ℝ≥0, ∀ q,
        F.cylinder.orderSize m (fun q : ℝ × N => p q.1 q.2) q ≤
          C * ENNReal.ofReal (Real.exp (-δ * |q.1|)) := by
    have hw (t : ℝ) : Real.exp (-weightExponent (-δ) δ t) ≤ Real.exp |δ| * Real.exp (-δ * |t|) ∧
        Real.exp (-δ * |t|) ≤ Real.exp |δ| * Real.exp (-weightExponent (-δ) δ t) := by
      rcases le_total t 0 with ht | ht
      · simpa using exp_neg_weightExponent_of_nonpos (r := -δ) (s := δ) ht
      · exact exp_neg_weightExponent_of_nonneg ht
    have hle {C : ℝ≥0} {x y : ℝ} (hxy : x ≤ Real.exp |δ| * y) : C * ENNReal.ofReal x ≤
        (C * (Real.exp |δ|).toNNReal : ℝ≥0) * ENNReal.ofReal y := by
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal hxy).trans_eq ?_) _
      exact ENNReal.ofReal_mul (Real.exp_pos _).le
    rw [mem_weightedPaths_iff h, isReadingPath_iff fun t => (Real.exp_pos _).le]
    exact and_congr_right fun _ => forall_congr' fun m =>
      ⟨fun ⟨C, hC⟩ => ⟨_, fun q => (hC q).trans (hle (hw q.1).1)⟩,
        fun ⟨C, hC⟩ => ⟨_, fun q => (hC q).trans (hle (hw q.1).2)⟩⟩
  simp only [key]
  exact ⟨fun ⟨hs, δ, hδ, h⟩ => ⟨⟨δ, hδ⟩, hs, h⟩, fun ⟨δ, hs, h⟩ => ⟨hs, δ, δ.2, h⟩⟩

end Bundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F}

/-- **The linearised equation** along a path of connections with non-degenerate limits is
Fredholm. -/
theorem SliceTerm.isFredholm_sliceDeriv_path [SecondCountableTopology N] [Nonempty N]
    (h0 : F.IsConnection 0) {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a)
    {B : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hB : ∀ t (u : SmoothSection F.imaginaryPairs), B t (u : Completion _) =
      ((S.hessian (ha.isConnection t) - F.hessian h0.1) u : SmoothSection F.imaginaryPairs))
    {α β : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : F.IsConnection α) (hβ : F.IsConnection β)
    (hl : TendstoUniformly a α atBot) (hr : TendstoUniformly a β atTop)
    (hnα : ∀ u, S.hessian hα u = 0 → u = 0) (hnβ : ∀ u, S.hessian hβ u = 0 → u = 0)
    {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
    (hAa : ∀ p, A p = liftForm (a p.1 p.2)) {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
    {hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C} (hφ1 : ∀ t, φ t = 1)
    (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    IsFredholm ((S.perturbation φ hφ hφ').sliceDeriv hA hb hC 0) := by
  have h1 {γ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hγ : F.IsConnection γ)
      (hn : ∀ u, S.hessian hγ u = 0 → u = 0) :
      ∃ P : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
        Completion (SmoothSection F.imaginaryPairs), (∀ u : SmoothSection F.imaginaryPairs,
          P u = ((S.hessian hγ - F.hessian h0.1) u : SmoothSection F.imaginaryPairs)) ∧
            ∃ c > 0, IsHyperbolic F.isParallelSymbol_imaginaryPairs.operator P c := by
    obtain ⟨P, hP⟩ := S.exists_coe_hessian_sub hγ h0
    obtain ⟨c, hc, h⟩ := SliceTerm.exists_isSliceOperator_hessian hγ hn
    refine ⟨P, hP, c, hc, isHyperbolic_of_isSymmetric hP
      ((S.isSymmetric_hessian hγ).sub (QuaternionBundle.isSymmetric_hessian h0.1)) ?_⟩
    rw [← QuaternionBundle.hessian_eq_operator h0.1, add_sub_cancel]
    exact h.toIsPathBounded
  obtain ⟨P, hP, c, hc, h2⟩ := h1 hα hnα
  obtain ⟨P', hP', c', hc', h3⟩ := h1 hβ hnβ
  have h4 := F.isParallelSymbol_imaginaryPairs.isFredholm_evolution
    (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (SliceTerm.tendsto_hessian_sub ha hα hB hP hl) (SliceTerm.tendsto_hessian_sub ha hβ hB hP' hr)
    (lt_min hc hc') (h2.mono (lt_min hc hc').le (min_le_left _ _))
    (h3.mono (lt_min hc hc').le (min_le_right _ _))
  have h5 : (S.perturbation φ hφ hφ').sliceDeriv hA hb hC 0 =
      (toPairs T).symm.toContinuousLinearMap ∘L F.imaginaryPairs.evolution (fun i =>
        (hessianSymbol ℍ[ℝ] i).restrict (InstantonKnot.QuaternionBundle.hessianSymbol_mem i)) B ∘L
          F.toPairJets.toContinuousLinearMap := by
    ext1 J
    exact (toPairs T).injective ((SliceTerm.toPairs_sliceDeriv ha hA hAa hφ1 hb hC hB J).trans
      ((toPairs T).apply_symm_apply _).symm)
  rw [h5]
  exact (FloerAnalysis.isFredholm_equiv_comp h4 F.toPairJets (toPairs T).symm).1

/-- **The linearised equation along a trajectory** between non-degenerate critical connections is a
Fredholm operator. -/
theorem SliceTerm.IsTrajectory.isFredholm_sliceDeriv [SecondCountableTopology N] [Nonempty N]
    {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hA : F.cylinder.IsConnection (InstantonKnot.pathForm a))
    (hb : ∃ K, ∀ p, ‖InstantonKnot.pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) : IsFredholm (S.line.sliceDeriv hA hb hC 0) := by
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  obtain ⟨B, hB⟩ := S.exists_isOrderZero_hessian h0 h.isFlowLine.isConnectionPath
    (h.exists_orderSize_path_le hE) (isDirac_neg hd)
  have hX := (h.exists_orderSize_left_le hE).1
  have hY := (h.exists_orderSize_right_le hE).1
  exact isFredholm_sliceDeriv_path h0 h.isFlowLine.isConnectionPath hB.apply_coe hX.1 hY.1
    (h.tendstoUniformly_ends hE).1 (h.tendstoUniformly_ends hE).2 (hS X hX) (hS Y hY) hA
    (fun _ => rfl) (fun _ => rfl) hb hC

/-- **The linearised equation** along a path of connections with non-degenerate limits is onto on
decaying paths exactly when it is so over the cylinder. -/
theorem SliceTerm.isOntoAlong_iff_surjective [SecondCountableTopology N] [Nonempty N]
    {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a)
    (ho : ∀ m, ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤ C)
    {α β : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : F.IsConnection α) (hβ : F.IsConnection β)
    (hl : TendstoUniformly a α atBot) (hr : TendstoUniformly a β atTop)
    (hnα : ∀ u, S.hessian hα u = 0 → u = 0) (hnβ : ∀ u, S.hessian hβ u = 0 → u = 0)
    {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
    (hAa : ∀ p, A p = liftForm (a p.1 p.2)) {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
    {hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C} (hφ1 : ∀ t, φ t = 1)
    (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    S.IsOntoAlong ha ↔
      Function.Surjective ((S.perturbation φ hφ hφ').sliceDeriv hA hb hC 0) := by
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hT := isDirac_neg hd
  have hc := hasSmoothCore_of_isDirac hT
  obtain ⟨B, hB⟩ := S.exists_isOrderZero_hessian h0 ha ho hT
  obtain ⟨U, hU⟩ := exists_isPathSpace hT.solvableOperator
  obtain ⟨D, hD⟩ := hU.exists_isPathOperator hc hB
  have hR := hU.realises_sliceDeriv hc ha hB hD hα hβ hl hr hnα hnβ hA hAa (hφ := hφ) (hφ' := hφ')
    hφ1 hb hC
  have hF := isFredholm_sliceDeriv_path h0 ha hB.apply_coe hα hβ hl hr hnα hnβ hA hAa (hφ := hφ)
    (hφ' := hφ') hφ1 hb hC
  have hU' (p : ℝ → SmoothSection F.imaginaryPairs) :
      p ∈ U ↔ F.imaginaryPairs.IsDecayingPath fun t => p t := by
    have h1 := hU.mem_range_iff p
    rw [Submodule.range_subtype] at h1
    rw [h1, MetricBundle.isDecayingPath_iff hT]
    simp only [forall_const]
  have hs (u f : U) : D u = f ↔ ∀ t x, HasDerivAt (fun s => u.1 s x)
      (f.1 t x - S.hessian (ha.isConnection t) (u.1 t) x) t := by
    rw [← hU.solvesPath_iff hc hB hD]
    refine forall_congr' fun t => Iff.trans ?_ (hasDerivAt_iff ((hU' u).1 u.2).1 t
      (f.1 t - S.hessian (ha.isConnection t) (u.1 t)))
    have e : f.1 t + (-F.hessian h0.1) (u.1 t) -
        (S.hessian (ha.isConnection t) - F.hessian h0.1) (u.1 t) =
          f.1 t - S.hessian (ha.isConnection t) (u.1 t) := by
      rw [LinearMap.neg_apply, LinearMap.sub_apply]
      abel
    exact iff_of_eq (congrArg (fun v : SmoothSection F.imaginaryPairs => HasDerivAt
      (fun s => (u.1 s : Completion (SmoothSection F.imaginaryPairs)))
        (v : Completion (SmoothSection F.imaginaryPairs)) t) e)
  rw [← hR.surjective_iff hF]
  refine ⟨fun h f => ?_, fun h w hw => ?_⟩
  · obtain ⟨u, hu, hd⟩ := h f.1 ((hU' _).1 f.2)
    exact ⟨⟨u, (hU' u).2 hu⟩, (hs ⟨u, (hU' u).2 hu⟩ f).2 hd⟩
  · obtain ⟨u, hu⟩ := h ⟨w, (hU' w).2 hw⟩
    exact ⟨u.1, (hU' u.1).1 u.2, (hs u ⟨w, (hU' w).2 hw⟩).1 hu⟩

/-- **Trajectories** between non-degenerate critical connections along which the linearised equation
is onto. -/
theorem SliceTerm.IsTrajectory.isOntoAlong_iff_surjective [SecondCountableTopology N] [Nonempty N]
    {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hb : ∃ K, ∀ p, ‖InstantonKnot.pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) : S.IsOntoAlong h.isFlowLine.isConnectionPath ↔
      Function.Surjective (S.line.sliceDeriv h.isFlowLine.isConnectionPath.isConnection_pathForm hb
        hC 0) := by
  have hX := (h.exists_orderSize_left_le hE).1
  have hY := (h.exists_orderSize_right_le hE).1
  exact SliceTerm.isOntoAlong_iff_surjective h.isFlowLine.isConnectionPath
    (h.exists_orderSize_path_le hE) hX.1 hY.1 (h.tendstoUniformly_ends hE).1
    (h.tendstoUniformly_ends hE).2 (hS X hX) (hS Y hY) _ (fun _ => rfl) (fun _ => rfl) hb hC

end FurtherProofs.Orbifold
