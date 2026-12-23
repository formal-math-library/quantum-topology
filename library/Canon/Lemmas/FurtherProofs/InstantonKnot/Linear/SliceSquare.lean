/-
Square integrable sections over a cylinder as functions of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Trace
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Square integrable sections over a cylinder

A square integrable section over the cylinder of a closed manifold is a square integrable function
of the time, with values in the completion of the smooth sections over the slice.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.sliceEquiv F`: the identification.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.coeFn_sliceEquiv`: smooth sections.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A linear map to square integrable paths has dense range if it reaches the products of test
functions of the time with the vectors of a dense set. -/
theorem denseRange_of_smul {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e : X →ₗ[ℝ] Lp H 2 (volume : Measure ℝ)} {D : Set H}
    (hD : Dense D) (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ v ∈ D,
      ∃ x, e x =ᵐ[volume] fun t => θ t • v) : DenseRange e := by
  have h1 : (LinearMap.range e)ᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun g hg => Lp.ext <| by
    have hi : LocallyIntegrable (⇑g) (volume : Measure ℝ) :=
      (Lp.memLp g).locallyIntegrable one_le_two
    have h2 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hi fun θ hθ hc => by
      have hi' : Integrable (fun t => θ t • g t) :=
        hi.integrable_smul_left_of_hasCompactSupport hθ.continuous hc
      refine hD.eq_zero_of_inner_right (𝕜 := ℝ) fun v hv => ?_
      obtain ⟨x, hx⟩ := h θ hθ hc v hv
      rw [← integral_inner hi', ← (Submodule.mem_orthogonal' _ g).1 hg _ ⟨x, rfl⟩, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx] with t ht
      rw [ht, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    filter_upwards [h2, Lp.coeFn_zero H 2 (volume : Measure ℝ)] with t h3 h4
    exact h3.trans h4.symm
  exact (Submodule.dense_iff_topologicalClosure_eq_top (s := LinearMap.range e)).2
    (Submodule.topologicalClosure_eq_top_iff.2 h1)

/-- A linear map to square integrable functions. -/
def toLpL {X α G : Type*} [AddCommGroup X] [Module ℝ X] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : X →ₗ[ℝ] α → G) (hf : ∀ x, MemLp (f x) 2 μ) :
    X →ₗ[ℝ] Lp G 2 μ where
  toFun x := (hf x).toLp
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => congrFun (map_add f x y) t)
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => congrFun (map_smul f c x) t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace MetricBundle

variable {F : MetricBundle T V} {u : ℝ × N → V}

/-- The slices of a square integrable smooth section. -/
theorem IsSmooth.memLp_path (hu : F.cylinder.IsSmooth u) (h : MemLp u 2 T.cylinder.volume) :
    MemLp (fun t => (hu.path t : Completion (SmoothSection F))) 2 volume ∧
      ∫ t, ‖hu.path t‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂T.cylinder.volume := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hi : Integrable (fun p => ‖u p‖ ^ 2) (Measure.prod MeasureTheory.volume T.volume) :=
    T.volume_cylinder ▸ h.norm.integrable_sq
  refine ⟨(memLp_two_iff_integrable_sq_norm
    ((Completion.continuous_coe _).comp hu.continuous_path).aestronglyMeasurable).2 ?_, ?_⟩
  · simpa only [Function.comp_apply, Completion.norm_coe, IsSmooth.norm_path_sq] using
      hi.integral_prod_left
  · rw [T.volume_cylinder, integral_prod _ hi]
    simp only [IsSmooth.norm_path_sq]

variable (F) in
/-- The square integrable smooth sections. -/
private def squareSections : Submodule ℝ (ℝ × N → V) where
  carrier := {u | F.cylinder.IsSmooth u ∧ MemLp u 2 T.cylinder.volume}
  add_mem' := fun ⟨hu, h⟩ ⟨hv, h'⟩ => ⟨hu.add hv, h.add h'⟩
  zero_mem' := ⟨isSmooth_zero, .zero⟩
  smul_mem' := fun c _ ⟨hu, h⟩ => ⟨hu.const_smul c, h.const_smul c⟩

variable (F) in
/-- The classes of square integrable smooth sections. -/
private def squareClass : F.squareSections →ₗ[ℝ] Lp V 2 T.cylinder.volume :=
  toLpL F.squareSections.subtype fun w => w.2.2

variable (F) in
/-- The path of a smooth section as a square integrable function. -/
private def squarePath : F.squareSections →ₗ[ℝ]
    Lp (Completion (SmoothSection F)) 2 (volume : Measure ℝ) :=
  toLpL ((Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap.compLeft ℝ ∘ₗ
    { toFun := fun w t => w.2.1.path t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
    fun w => (w.2.1.memLp_path w.2.2).1

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
private theorem coeFn_squareClass (w : F.squareSections) :
    F.squareClass w =ᵐ[T.cylinder.volume] w.1 := w.2.2.coeFn_toLp

private theorem coeFn_squarePath (w : F.squareSections) :
    F.squarePath w =ᵐ[volume] fun t => (w.2.1.path t : Completion (SmoothSection F)) :=
  (w.2.1.memLp_path w.2.2).1.coeFn_toLp

private theorem norm_squarePath (w : F.squareSections) : ‖F.squarePath w‖ = ‖F.squareClass w‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ((coeFn_squarePath w).mono fun t ht => ?_)).trans
    ((w.2.1.memLp_path w.2.2).2.trans (integral_congr_ae ((coeFn_squareClass w).mono
      fun p hp => ?_)))
  · rw [ht, real_inner_self_eq_norm_sq, Completion.norm_coe]
  · beta_reduce
    rw [hp, real_inner_self_eq_norm_sq]

private theorem denseRange_squareClass : DenseRange F.squareClass := by
  refine ((denseRange_jetValue F.cylinder).comp denseRange_smoothJet
    F.cylinder.jetValue.continuous).mono ?_
  rintro _ ⟨w, rfl⟩
  have hw := isJet_smoothJet w
  exact ⟨⟨w.1, hw.isSmooth, (Lp.memLp _).ae_eq hw.fst_ae_eq⟩,
    Lp.ext ((coeFn_squareClass _).trans hw.fst_ae_eq.symm)⟩

private theorem denseRange_squarePath : DenseRange F.squarePath :=
  denseRange_of_smul Completion.denseRange_coe fun θ hθ hc v hv => by
    obtain ⟨φ, rfl⟩ := hv
    have h : F.cylinder.IsSmooth fun p => θ p.1 • φ p.2 :=
      φ.isSmooth.comp_snd.smul (hθ.contMDiff.comp contMDiff_fst)
    have hs : HasCompactSupport fun p : ℝ × N => θ p.1 • φ p.2 :=
      .intro (hc.isCompact.prod isCompact_univ) fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (f := θ) fun h => hp ⟨h, mem_univ _⟩, zero_smul]
    refine ⟨⟨_, h, h.memLp 2 hs⟩, (coeFn_squarePath _).trans (.of_forall fun t => ?_)⟩
    exact Completion.coe_smul (θ t) φ

variable (F) in
/-- **Square integrable sections over a cylinder** as functions of the time. -/
def sliceEquiv : Lp V 2 T.cylinder.volume ≃ₗᵢ[ℝ] Lp (Completion (SmoothSection F)) 2
    (volume : Measure ℝ) :=
  (LinearEquiv.refl ℝ F.squareSections).extendOfIsometry F.squareClass F.squarePath
    denseRange_squareClass denseRange_squarePath norm_squarePath

/-- Smooth sections as functions of the time. -/
theorem IsSmooth.coeFn_sliceEquiv (hu : F.cylinder.IsSmooth u) {f : Lp V 2 T.cylinder.volume}
    (hf : f =ᵐ[T.cylinder.volume] u) :
    F.sliceEquiv f =ᵐ[volume] fun t => (hu.path t : Completion (SmoothSection F)) := by
  have h : MemLp u 2 T.cylinder.volume := (Lp.memLp f).ae_eq hf
  obtain rfl : F.squareClass ⟨u, hu, h⟩ = f := Lp.ext ((coeFn_squareClass _).trans hf.symm)
  have e : F.sliceEquiv (F.squareClass ⟨u, hu, h⟩) = F.squarePath ⟨u, hu, h⟩ :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _
  rw [e]
  exact coeFn_squarePath _

end MetricBundle

end FurtherProofs.InstantonKnot
