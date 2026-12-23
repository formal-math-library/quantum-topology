/-
Weak solutions of systems of Dirac type are solutions of local class `L²_1` over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Regularity
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.BoundedJet
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections

/-!
# Weak solutions of local class `L²_1` over orbifolds

A section all of whose products with cut-offs are of class `L²_1` is of local class `L²_1`.  So a
weak solution of a system of Dirac type with a parallel symbol, both sides of which are square
integrable on compact sets, has a covariant derivative and solves the system almost everywhere.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_testCutoff`: cut-offs which are equal to one on a
  compact set.
* `FurtherProofs.Orbifold.MetricBundle.exists_isLocalJet`: the derivative.
* `FurtherProofs.Orbifold.MetricBundle.IsWeakSolution.exists_isLocalJet`: weak solutions.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol ConvergesLocally convergesInMean_finsetSum)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A sequence which is eventually equal to a function converges to it. -/
private theorem convergesInMean_of_eventually {Z V : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [NormedAddCommGroup V] {p : ℝ≥0∞} {u : ℕ → Z → V} {f : Z → V} (h : ∀ m, MemLp (u m) p ν) {N : ℕ}
    (hN : ∀ m, N ≤ m → u m =ᵐ[ν] f) : ConvergesInMean p ν u f := by
  refine ⟨h, (h N).ae_eq (hN N le_rfl), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  have h1 : u m - f =ᵐ[ν] 0 := (hN m hm).mono fun x hx => sub_eq_zero.2 hx
  rw [eLpNorm_congr_ae h1, eLpNorm_zero]

open OrbifoldSpace

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {n : ℕ} {T : MetricFrame I X n}
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {f : X → V} {h : X → W}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- A smooth function with compact support which is equal to one, with vanishing derivatives, on a
compact set. -/
theorem _root_.FurtherProofs.Orbifold.MetricFrame.exists_testCutoff (T : MetricFrame I X n)
    {K : Set X} (hK : IsCompact K) : ∃ θ : X → ℝ, IsSmoothFunction I θ ∧ HasCompactSupport θ ∧
      ∀ x ∈ K, θ x = 1 ∧ ∀ i, T.frameDeriv i θ x = 0 := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ, hθ1, hθ0, -⟩ := exists_isSmoothFunction_one_nhds I hK.isClosed hKL
  refine ⟨θ, hθ, HasCompactSupport.intro hL hθ0, fun x hx => ?_⟩
  have h1 : θ =ᶠ[𝓝 x] fun _ => 1 := hθ1.filter_mono (nhds_le_nhdsSet hx)
  exact ⟨h1.self_of_nhds, fun i => (T.frameDeriv_congr i h1).trans (T.frameDeriv_fun_const i 1 x)⟩

/-- **Sections with cut-offs of class `L²_1`** are of local class `L²_1`. -/
theorem exists_isLocalJet (h : ∀ θ : X → ℝ, IsSmoothFunction I θ → HasCompactSupport θ →
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] fun x => θ x • f x) : ∃ g, F.IsLocalJet f g := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  let K : CompactExhaustion X := default
  choose θ hθ hθc hθ1 using fun m => T.exists_testCutoff (K.isCompact m)
  choose J hJ using fun m => h (θ m) (hθ m) (hθc m)
  have h1 (m : ℕ) : F.IsLocalJet (fun x => θ m x • f x) (F.jetGradient (J m)) :=
    (F.isLocalJet_jet (J m)).congr (hJ m) (ae_eq_refl _)
  -- the derivatives of the cut-offs agree where both are equal to one
  have h2 : ∀ᵐ x ∂T.volume, ∀ m l, x ∈ K m → x ∈ K l →
      F.jetGradient (J m) x = F.jetGradient (J l) x :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun l => by
      have h3 := ((h1 l).smul (hθ m)).congr (ae_of_all _ fun x => smul_comm _ _ _) (ae_eq_refl _)
      filter_upwards [((h1 m).smul (hθ l)).ae_eq h3] with x hx hm hl
      ext i : 1
      have h4 := congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) hx
      simpa [(hθ1 m x hm).1, (hθ1 m x hm).2 i, (hθ1 l x hl).1, (hθ1 l x hl).2 i] using h4
  set g : X → PiLp 2 fun _ : Fin n => V := fun x => F.jetGradient (J (K.find x)) x
  have hg : ∀ᵐ x ∂T.volume, ∀ m, x ∈ K m → F.jetGradient (J m) x = g x :=
    h2.mono fun x hx m hm => hx m _ hm (K.mem_find x)
  refine ⟨g, IsLocalJet.of_convergesLocally h1 (fun L hL => ?_) fun i L hL => ?_⟩
  · obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
    refine convergesInMean_of_eventually (N := N) (fun m => (h1 m).memLp hL) fun m hm => ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
    rw [(hθ1 m x (K.subset hm (hN hx))).1, one_smul]
  · obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
    refine convergesInMean_of_eventually (N := N)
      (fun m => memLp_piLp_iff.1 ((h1 m).memLp_deriv hL) i) fun m hm => ?_
    filter_upwards [ae_restrict_mem hL.measurableSet, ae_restrict_of_ae hg] with x hx hx'
    rw [hx' m (K.subset hm (hN hx))]

/-- **Weak solutions of systems of Dirac type** are of local class `L²_1` and solve the system. -/
theorem IsWeakSolution.exists_isLocalJet (hw : F'.IsWeakSolution γ f h)
    (hP : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hf : ∀ K : Set X, IsCompact K → MemLp f 2 (T.volume.restrict K))
    (hh : ∀ K : Set X, IsCompact K → MemLp h 2 (T.volume.restrict K)) :
    ∃ g, F.IsLocalJet f g ∧ ∀ᵐ x ∂T.volume, ∑ i, γ i (g x i) = h x := by
  obtain ⟨g, hg⟩ := MetricBundle.exists_isLocalJet (F := F) fun θ hθ hc =>
    hw.exists_jet_smul hP hγ hf hh hθ hc
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  obtain ⟨w, hw', h2, h3⟩ := id hg
  have h4 : ConvergesLocally 2 T.volume (fun m x => ∑ i, γ i (F.deriv i (w m) x))
      fun x => ∑ i, γ i (g x i) := fun K hK =>
    convergesInMean_finsetSum Finset.univ fun i => (h3 i K hK).clm (γ i)
  have h1 := MetricFrame.memLp_one_restrict hf
  have h5 := (IsWeakSolution.of_convergesLocally (fun m => hP.isWeakSolution (hw' m)) h2.of_two
    h4.of_two).sub hw h1 h1 (fun K hK => (h4.of_two K hK).2.1) (MetricFrame.memLp_one_restrict hh)
  have h6 := ae_eq_zero_of_integral_inner (F := F') isOpen_univ
    (f := fun x => ∑ i, γ i (g x i) - h x) ?_ fun ψ hψ hc _ => (h5 ψ hψ hc).trans (by simp)
  · exact ⟨g, hg, h6.mono fun x hx => sub_eq_zero.1 (hx (mem_univ x))⟩
  · refine (locallyIntegrable_iff.2 fun K hK => ?_).locallyIntegrableOn _
    exact memLp_one_iff_integrable.1
      ((h4.of_two K hK).2.1.sub (MetricFrame.memLp_one_restrict hh K hK))

end MetricBundle

end FurtherProofs.Orbifold
