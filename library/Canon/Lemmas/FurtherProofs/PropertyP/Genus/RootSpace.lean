/-
The roots of a complex function on a manifold, where it is not zero.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Spaces of roots

Let `F` be a complex function on a manifold `W`.  The points of `W` at which `F` does not vanish,
together with a `k`-th root of `F` at the point, form a manifold, and its projection to `W` is a
local diffeomorphism.  If `F` has no zeros this is the cyclic covering with `k` sheets on which `F`
has a root.

## Main definitions

* `FurtherProofs.PropertyP.RootSpace k F`: the space, with its projection
  `FurtherProofs.PropertyP.RootSpace.proj` and the root
  `FurtherProofs.PropertyP.RootSpace.root`.

## Main results

* `FurtherProofs.PropertyP.RootSpace.isLocalDiffeomorph_proj`,
  `FurtherProofs.PropertyP.RootSpace.contMDiff_root`
* `FurtherProofs.PropertyP.RootSpace.contMDiff_iff`: smooth maps to the space.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

/-- The first projection of the fibre product with a local homeomorphism is a local
homeomorphism. -/
theorem IsLocalHomeomorph.pullback_fst {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {p : W → X} {q : Y → X} (hp : IsLocalHomeomorph p) (hq : Continuous q) :
    IsLocalHomeomorph fun z : {z : Y × W // q z.1 = p z.2} => z.1.1 := by
  classical
  intro z
  obtain ⟨φ, hz, rfl⟩ := hp z.1.2
  have h1 : ∀ z' : {z : Y × W // q z.1 = φ z.2}, z'.1.2 ∈ φ.source → q z'.1.1 ∈ φ.target :=
    fun z' h => z'.2 ▸ φ.map_source h
  let inv : Y → {z : Y × W // q z.1 = φ z.2} := fun y =>
    if h : q y ∈ φ.target then ⟨(y, φ.symm (q y)), (φ.right_inv h).symm⟩ else z
  have hinv : ∀ y, q y ∈ φ.target → (inv y).1 = (y, φ.symm (q y)) := fun y h => by
    simp only [inv, dif_pos h]
  let ψ : OpenPartialHomeomorph {z : Y × W // q z.1 = φ z.2} Y :=
    { toFun := fun z => z.1.1
      invFun := inv
      source := {z | z.1.2 ∈ φ.source}
      target := q ⁻¹' φ.target
      map_source' := h1
      map_target' := fun y hy => by
        show (inv y).1.2 ∈ φ.source
        rw [hinv y hy]
        exact φ.map_target hy
      left_inv' := fun z' hz' => Subtype.ext ((hinv _ (h1 z' hz')).trans (Prod.ext rfl
        ((congrArg φ.symm z'.2).trans (φ.left_inv hz'))))
      right_inv' := fun y hy => congrArg Prod.fst (hinv y hy)
      open_source := φ.open_source.preimage (continuous_snd.comp continuous_subtype_val)
      open_target := φ.open_target.preimage hq
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
        (continuousOn_id.prodMk (φ.continuousOn_symm.comp hq.continuousOn fun y hy => hy)) hinv) }
  exact ⟨ψ, hz, rfl⟩

/-- A continuous map is smooth where its composite with a local diffeomorphism is smooth. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_lift {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H H' H'' : Type*}
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners 𝕜 E H}
    {J : ModelWithCorners 𝕜 E' H'} {K : ModelWithCorners 𝕜 E'' H''} {M N P : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace P] [ChartedSpace H'' P] {n : WithTop ℕ∞} {g : N → P} {f : M → N} {x : M}
    (hg : IsLocalDiffeomorphAt J K n g (f x)) (hf : ContinuousAt f x)
    (h : ContMDiffAt I K n (g ∘ f) x) : ContMDiffAt I J n f x := by
  refine (ContMDiffAt.comp (g := hg.localInverse) x hg.localInverse_contMDiffAt
    h).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually hg.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

namespace FurtherProofs.PropertyP

/-- The points at which the function `F` is not zero, with a `k`-th root of `F`. -/
def RootSpace {W : Type*} [TopologicalSpace W] (k : ℕ) (F : C(W, ℂ)) : Type _ :=
  {p : W × ℂˣ // F p.1 = (p.2 : ℂ) ^ k}

namespace RootSpace

variable {W : Type*} [TopologicalSpace W] {k : ℕ} {F : C(W, ℂ)}

instance : TopologicalSpace (RootSpace k F) := inferInstanceAs (TopologicalSpace {_p // _})

instance [T2Space W] : T2Space (RootSpace k F) := inferInstanceAs (T2Space {_p // _})

instance [SigmaCompactSpace W] : SigmaCompactSpace (RootSpace k F) := by
  have : SigmaCompactSpace ℂˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  have h : IsClosed {p : W × ℂˣ | F p.1 = (p.2 : ℂ) ^ k} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact h.isClosedEmbedding_subtypeVal.sigmaCompactSpace

/-- The projection. -/
def proj (p : RootSpace k F) : W := p.1.1

/-- The root. -/
def root (p : RootSpace k F) : ℂ := p.1.2

theorem root_ne_zero (p : RootSpace k F) : root p ≠ 0 := p.1.2.ne_zero

theorem root_pow (p : RootSpace k F) : root p ^ k = F (proj p) := p.2.symm

theorem continuous_proj : Continuous (proj : RootSpace k F → W) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_root : Continuous (root : RootSpace k F → ℂ) :=
  Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)

@[ext]
theorem ext {p p' : RootSpace k F} (h : proj p = proj p') (h' : root p = root p') : p = p' :=
  Subtype.ext (Prod.ext h (Units.ext h'))

/-- The point over `w` with the root `z`. -/
def mk (w : W) (z : ℂ) (hz : z ≠ 0) (h : F w = z ^ k) : RootSpace k F := ⟨(w, Units.mk0 z hz), h⟩

@[simp] theorem proj_mk {w : W} {z : ℂ} (hz : z ≠ 0) (h : F w = z ^ k) :
    proj (mk w z hz h) = w := rfl

@[simp] theorem root_mk {w : W} {z : ℂ} (hz : z ≠ 0) (h : F w = z ^ k) :
    root (mk w z hz h) = z := rfl

theorem isInducing_val : IsInducing fun p : RootSpace k F => (proj p, root p) :=
  (IsInducing.id.prodMap Units.isOpenEmbedding_val.isInducing).comp IsInducing.subtypeVal

theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → RootSpace k F} :
    Continuous g ↔ Continuous (proj ∘ g) ∧ Continuous (root ∘ g) :=
  isInducing_val.continuous_iff.trans continuous_prodMk

variable [NeZero k]

/-- The powers of the numbers which are not zero. -/
theorem isLocalHomeomorph_npow (k : ℕ) [NeZero k] : IsLocalHomeomorph fun z : ℂˣ => (z : ℂ) ^ k :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 <|
    (isCoveringMapOn_npow (𝕜 := ℂ) k (by simp [NeZero.ne])).isLocalHomeomorphOn.comp
      Units.isOpenEmbedding_val.isLocalHomeomorph.isLocalHomeomorphOn fun z _ =>
        pow_ne_zero k z.ne_zero

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj : RootSpace k F → W) :=
  (isLocalHomeomorph_npow k).pullback_fst F.continuous

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞} [ChartedSpace H W]

instance : ChartedSpace H (RootSpace k F) :=
  (isLocalHomeomorph_proj (k := k) (F := F)).pullbackChartedSpace

instance [IsManifold I n W] : IsManifold I n (RootSpace k F) :=
  isLocalHomeomorph_proj.isManifold_pullbackChartedSpace I n

variable (I n) in
theorem isLocalDiffeomorph_proj [IsManifold I n W] :
    IsLocalDiffeomorph I I n (proj : RootSpace k F → W) :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace I n

theorem contMDiff_proj [IsManifold I n W] : ContMDiff I I n (proj : RootSpace k F → W) :=
  (isLocalDiffeomorph_proj I n).contMDiff

/-- **Smooth maps to the space of roots**: their projections are smooth and the roots are
continuous. -/
theorem contMDiff_iff [IsManifold I n W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] {g : X → RootSpace k F} :
    ContMDiff J I n g ↔ ContMDiff J I n (proj ∘ g) ∧ Continuous (root ∘ g) :=
  ⟨fun h => ⟨contMDiff_proj.comp h, continuous_root.comp h.continuous⟩, fun h x =>
    (isLocalDiffeomorph_proj I n (g x)).contMDiffAt_lift
      (continuous_iff.2 ⟨h.1.continuous, h.2⟩).continuousAt (h.1 x)⟩

end Manifold

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I ∞ W]

/-- The roots of a smooth function are smooth. -/
theorem contMDiff_root (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (root : RootSpace k F → ℂ) := fun p => by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => z ^ k) (root p) := by
    refine Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_id.pow k) ?_
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne k)) (pow_ne_zero _ (root_ne_zero p))
  refine h1.contMDiffAt_lift continuous_root.continuousAt ?_
  exact ((hF _).comp p (contMDiff_proj p)).congr_of_eventuallyEq
    (Eventually.of_forall fun p => root_pow p)

end Smooth

end RootSpace

end FurtherProofs.PropertyP
