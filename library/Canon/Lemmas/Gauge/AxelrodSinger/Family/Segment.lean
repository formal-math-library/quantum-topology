/-
Transport along the short segments at the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Collar
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Components
import Canon.Lemmas.Manifold.Propagator.ZeroForms

/-!
# Transport along short segments

Two near points are joined by the segment of the collar.  Where the segment lies in the domain of
a parallel section, the values of that section at its ends do not depend on the section up to one
common element of the group.  So an invariant function of the points of the bundle with values in
bilinear forms gives a twisted function on these pairs, locally constant for a constant one.

## Main definitions and results

* `Gauge.AxelrodSinger.Collar.segmentSet`: the pairs with segment in a set.
* `Gauge.AxelrodSinger.Collar.transportDomain`: the pairs with segment in a parallel domain.
* `Gauge.AxelrodSinger.Collar.exists_transported`: the transported function.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The form of degree zero of a function smooth at the points of a set is smooth on it. -/
theorem isSmoothFormOn_constOfIsEmpty {f : M → ℝ} {U : Set M}
    (hf : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    IsSmoothFormOn I U fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x) := fun x hx => by
  rw [formInChart_constOfIsEmpty]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff
    |>.comp_contDiffWithinAt (contMDiffAt_iff.1 (hf x hx)).2

end Manifold

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace Collar

variable (C : Collar τ)

/-- The near pairs whose segment, from the first point to the second, lies in `U`. -/
def segmentSet (U : Set M) : Set (M × M) :=
  {p | p ∈ C.near ∧ ∀ r ∈ Icc (0 : ℝ) 1, C.tip (p.1, r • C.coord p) ∈ U}

variable {C} {U : Set M} {p : M × M}

theorem fst_mem_of_mem_segmentSet (hp : p ∈ C.segmentSet U) : p.1 ∈ U := by
  have h := hp.2 0 (left_mem_Icc.2 zero_le_one)
  rwa [zero_smul, C.tip_zero] at h

theorem snd_mem_of_mem_segmentSet (hp : p ∈ C.segmentSet U) : p.2 ∈ U := by
  have h := hp.2 1 (right_mem_Icc.2 zero_le_one)
  rwa [one_smul, C.tip_coord p hp.1] at h

theorem segmentSet_subset_prod : C.segmentSet U ⊆ U ×ˢ U :=
  fun _ hp => ⟨fst_mem_of_mem_segmentSet hp, snd_mem_of_mem_segmentSet hp⟩

theorem mem_segmentSet_self {y : M} (hy : y ∈ U) : (y, y) ∈ C.segmentSet U :=
  ⟨C.mem_near_self y, fun r _ => by rwa [C.coord_self, smul_zero, C.tip_zero]⟩

theorem norm_smul_coord_lt (hp : p ∈ C.near) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖r • C.coord p‖ < C.radius := by
  rw [norm_smul, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (C.norm_coord_lt p hp)

theorem continuousAt_segment (hp : p ∈ C.near) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun z : (M × M) × ℝ => C.tip (z.1.1, z.2 • C.coord z.1)) (p, r) := by
  refine ContinuousAt.comp (g := C.tip) ?_ ((continuous_fst.fst).prodMk
    (continuous_snd.smul (C.contMDiff_coord.continuous.comp continuous_fst))).continuousAt
  exact (C.contMDiffAt_tip p.1 (r • C.coord p) (norm_smul_coord_lt hp hr)).continuousAt

theorem isPreconnected_segment (hp : p ∈ C.near) :
    IsPreconnected ((fun r : ℝ => C.tip (p.1, r • C.coord p)) '' Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _ fun _ hr =>
    ((continuousAt_segment hp hr).comp (Continuous.prodMk_right p).continuousAt).continuousWithinAt

theorem isOpen_segmentSet (hU : IsOpen U) : IsOpen (C.segmentSet U) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := p)
    (P := fun (z : M × M) (r : ℝ) => C.tip (z.1, r • C.coord z) ∈ U) fun r hr =>
      (continuousAt_segment hp.1 hr).preimage_mem_nhds (hU.mem_nhds (hp.2 r hr))
  filter_upwards [C.isOpen_near.mem_nhds hp.1, h] with z hz hz'
  exact ⟨hz, hz'⟩

end Collar

variable [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}

namespace Collar

variable {C : Collar τ}

/-- **Along a segment in two parallel domains the sections differ by one element.** -/
theorem exists_smul_eq_segment {U U' : Set M} {s s' : M → P.E} (hs : IsParallelSection Θ U s)
    (hs' : IsParallelSection Θ U' s') {p : M × M} (hp : p ∈ C.segmentSet U)
    (hp' : p ∈ C.segmentSet U') : ∃ a : G, s' p.1 = op a • s p.1 ∧ s' p.2 = op a • s p.2 := by
  obtain ⟨a, ha⟩ := exists_forall_smul_eq hs hs' (C.isPreconnected_segment hp.1)
    (image_subset_iff.2 hp.2) (image_subset_iff.2 hp'.2)
  refine ⟨a, ha _ ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩, ha _ ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩⟩
  · show C.tip (p.1, (0 : ℝ) • C.coord p) = p.1
    rw [zero_smul, C.tip_zero]
  · show C.tip (p.1, (1 : ℝ) • C.coord p) = p.2
    rw [one_smul, C.tip_coord p hp.1]

variable (Θ C) in
/-- The near pairs whose segment lies in the domain of a parallel section. -/
def transportDomain : Set (M × M) :=
  ⋃ i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2}, C.segmentSet i.1.1

theorem isOpen_transportDomain : IsOpen (C.transportDomain Θ) :=
  isOpen_iUnion fun i => isOpen_segmentSet i.2.1

theorem segmentSet_subset_transportDomain {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) : C.segmentSet U ⊆ C.transportDomain Θ :=
  fun _ hp => mem_iUnion.2 ⟨⟨(U, s), hs⟩, hp⟩

theorem mem_transportDomain_self
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U) (y : M) :
    (y, y) ∈ C.transportDomain Θ := by
  obtain ⟨U, s, hs, hy⟩ := hsec y
  exact segmentSet_subset_transportDomain hs (mem_segmentSet_self hy)

variable [FiniteDimensional ℝ E]

variable (C) in
/-- **The transported function.**  An equivariant smooth function `γ` of the points of the bundle
with values in bilinear forms gives a twisted function on the transport domain, its value along
one section being that of `γ` at the first point; if `γ` is constant so is that along the
section, and the derivative is zero. -/
theorem exists_transported (γ : P.E → E →L[ℝ] E →L[ℝ] ℝ)
    (hγ : ∀ (a : G) (p : P.E) (ξ ζ : E),
      γ (op a • p) ξ ζ = γ p (adjointMap I a ξ) (adjointMap I a ζ))
    (hsm : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ, ∀ y ∈ U,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => γ (s y) ξ ζ) y) :
    ∃ T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ (C.transportDomain Θ) T ∧
      (∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ v,
        T (s z.1) (s z.2) v ξ ζ = γ (s z.1) ξ ζ) ∧
      ((∀ p q, γ p = γ q) → IsTwistedDerivOn Θ (C.transportDomain Θ) T 0) := by
  obtain ⟨T, hT, hTc⟩ := exists_twisted_of_components (Θ := Θ) (k := 0)
    (isOpen_transportDomain (C := C) (Θ := Θ))
    (fun i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2} => C.segmentSet i.1.1)
    (fun i => isOpen_segmentSet i.2.1) subset_rfl
    (fun i => i.2) (fun i => i.2) (fun _ => segmentSet_subset_prod)
    (fun i ξ ζ z => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace ((𝓡 3).prod (𝓡 3)) z) (Fin 0) (γ (i.1.2 z.1) ξ ζ))
    (fun i z _ _ c ξ ξ' ζ => by
      constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_
      · show γ _ (c • ξ + ξ') ζ = c * γ _ ξ ζ + γ _ ξ' ζ
        simp
      · show γ _ ζ (c • ξ + ξ') = c * γ _ ζ ξ + γ _ ζ ξ'
        simp)
    (fun i j z _ hi hj a b ha hb ξ ζ => by
      obtain ⟨g, hg1, hg2⟩ := exists_smul_eq_segment i.2 j.2 hi hj
      obtain rfl : a = g := P.smul_left_injective _ (ha.symm.trans hg1)
      obtain rfl : b = a := P.smul_left_injective _ (hb.symm.trans hg2)
      rw [ha, hγ])
    (fun i ξ ζ => Manifold.isSmoothFormOn_constOfIsEmpty fun z hz =>
      ((hsm _ _ i.2 ξ ζ z.1 (fst_mem_of_mem_segmentSet hz.1)).comp z contMDiffAt_fst))
  have hval : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U,
      ∀ ξ ζ v, T (s z.1) (s z.2) v ξ ζ = γ (s z.1) ξ ζ := fun U s hs z hz ξ ζ v =>
    congrArg (fun A : (E₃ × E₃) [⋀^Fin 0]→L[ℝ] ℝ => A v)
      (hTc ⟨(U, s), hs⟩ z (segmentSet_subset_transportDomain hs hz) hz ξ ζ)
  refine ⟨T, hT, hval, fun hc => ?_⟩
  refine hT.equivariant.derivOn_of_local (fun _ _ _ _ _ _ _ => rfl) fun z hz => ?_
  obtain ⟨⟨⟨U, s⟩, hs⟩, hzU⟩ := mem_iUnion.1 hz
  refine ⟨U, U, s, s, hs, hs, fst_mem_of_mem_segmentSet hzU, snd_mem_of_mem_segmentSet hzU,
    fun ξ ζ => ?_⟩
  have hev : ∀ᶠ w in 𝓝 z, pairComponent T s s ξ ζ w =
      ((fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I₂ w) (Fin 0)
        (γ (s z.1) ξ ζ)) : (w : M × M) → TangentSpace I₂ w [⋀^Fin 0]→L[ℝ] ℝ) w := by
    filter_upwards [(isOpen_segmentSet hs.1).mem_nhds hzU] with w hw
    refine ContinuousAlternatingMap.ext fun v => ?_
    show T (s w.1) (s w.2) v ξ ζ = γ (s z.1) ξ ζ
    exact (hval U s hs w hw ξ ζ v).trans (by rw [hc (s w.1) (s z.1)])
  rw [Manifold.extDeriv_congr_of_eventuallyEq hev]
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  rw [Manifold.extDeriv_constOfIsEmpty_apply _ _ mdifferentiableAt_const, mfderiv_const]
  rfl

end Collar

end Gauge.AxelrodSinger

end
