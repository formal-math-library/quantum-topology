/-
The infinite cyclic covering on which a map to the circle has an angle.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.QuotientPullback
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Infinite cyclic coverings

A map `E` of a manifold `N` to the circle has a height, that is a real angle, on a covering of `N`:
its points are the points of `N` with an angle of `E` there.  It is Mathlib's fibre product of `E`
with the covering of the circle by the line.

## Main definitions

* `FurtherProofs.PropertyP.CyclicCover E`: the covering, with its projection
  `FurtherProofs.PropertyP.CyclicCover.proj` and the angle
  `FurtherProofs.PropertyP.CyclicCover.height`.
* `FurtherProofs.PropertyP.CyclicCover.liftFrame`: the fields over fields of `N`.

## Main results

* `FurtherProofs.PropertyP.CyclicCover.isCoveringMap_proj`,
  `FurtherProofs.PropertyP.CyclicCover.isLocalDiffeomorph_proj`.
* `FurtherProofs.PropertyP.CyclicCover.contMDiff_height`.
* `FurtherProofs.PropertyP.CyclicCover.isCompact_slab`: the points between two heights.
* `FurtherProofs.PropertyP.CyclicCover.isLocalFrameOn_liftFrame`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type*} [TopologicalSpace N]

/-- The covering of `N` on which the map `E` to the circle has an angle. -/
def CyclicCover (E : C(N, Circle)) : Type _ := Function.Pullback E Circle.exp

namespace CyclicCover

variable {E : C(N, Circle)}

instance : TopologicalSpace (CyclicCover E) := inferInstanceAs (TopologicalSpace {_p // _})

instance [T2Space N] : T2Space (CyclicCover E) := inferInstanceAs (T2Space {_p // _})

/-- The projection of the covering. -/
def proj (p : CyclicCover E) : N := p.1.1

/-- The angle of `E` on the covering. -/
def height (p : CyclicCover E) : ℝ := p.1.2

/-- The point over `y` of the height `t`. -/
def mk (y : N) (t : ℝ) (h : (E y : ℂ) = Complex.exp (t * Complex.I)) : CyclicCover E :=
  ⟨(y, t), Subtype.ext (h.trans (Circle.coe_exp t).symm)⟩

@[simp]
theorem proj_mk (y : N) (t : ℝ) (h : (E y : ℂ) = Complex.exp (t * Complex.I)) :
    proj (mk y t h) = y := rfl

@[simp]
theorem height_mk (y : N) (t : ℝ) (h : (E y : ℂ) = Complex.exp (t * Complex.I)) :
    height (mk y t h) = t := rfl

theorem exp_height (p : CyclicCover E) : Complex.exp (height p * Complex.I) = E (proj p) :=
  (Circle.coe_exp _).symm.trans (congrArg Subtype.val p.2).symm

@[ext]
theorem ext {p p' : CyclicCover E} (h : proj p = proj p') (h' : height p = height p') : p = p' :=
  Subtype.ext (Prod.ext h h')

/-- Two heights over one point differ by a multiple of `2 π`. -/
theorem exists_height_eq {p p' : CyclicCover E} (h : proj p = proj p') :
    ∃ n : ℤ, height p = height p' + n * (2 * Real.pi) := by
  have h1 : Circle.exp (height p) = Circle.exp (height p') :=
    Subtype.ext (by rw [Circle.coe_exp, Circle.coe_exp, exp_height, exp_height, h])
  exact Circle.exp_eq_exp.1 h1

theorem continuous_proj : Continuous (proj (E := E)) := continuous_fst.comp continuous_subtype_val

theorem continuous_height : Continuous (height (E := E)) :=
  continuous_snd.comp continuous_subtype_val

theorem isCoveringMap_proj : IsCoveringMap (proj (E := E)) := by
  let := Circle.isAddQuotientCoveringMap_exp.pullbackAddAction E
  exact (Circle.isAddQuotientCoveringMap_exp.pullback E.continuous).isCoveringMap

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj (E := E)) :=
  isCoveringMap_proj.isLocalHomeomorph

theorem surjective_proj : Surjective (proj (E := E)) := fun y => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (E y)
  exact ⟨⟨(y, t), ht.symm⟩, rfl⟩

theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : CyclicCover E → N × ℝ) :=
  IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq (E.continuous.comp continuous_fst)
    (Circle.exp.continuous.comp continuous_snd))

instance [SigmaCompactSpace N] : SigmaCompactSpace (CyclicCover E) :=
  isClosedEmbedding_val.sigmaCompactSpace

/-- The points between two heights over a compact manifold form a compact set. -/
theorem isCompact_slab [CompactSpace N] (α β : ℝ) :
    IsCompact {p : CyclicCover E | α ≤ height p ∧ height p ≤ β} := by
  have h : {p : CyclicCover E | α ≤ height p ∧ height p ≤ β} =
      (Subtype.val : CyclicCover E → N × ℝ) ⁻¹' (univ ×ˢ Icc α β) := by
    ext p
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [h]
  exact isClosedEmbedding_val.isCompact_preimage (isCompact_univ.prod isCompact_Icc)

section Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {n : WithTop ℕ∞} [ChartedSpace H N]

instance : ChartedSpace H (CyclicCover E) :=
  (isLocalHomeomorph_proj (E := E)).pullbackChartedSpace

instance [IsManifold I n N] : IsManifold I n (CyclicCover E) :=
  isLocalHomeomorph_proj.isManifold_pullbackChartedSpace I n

variable (I n) in
theorem isLocalDiffeomorph_proj [IsManifold I n N] : IsLocalDiffeomorph I I n (proj (E := E)) :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace I n

variable [IsManifold I n N]

theorem contMDiff_proj : ContMDiff I I n (proj (E := E)) :=
  (isLocalDiffeomorph_proj I n).contMDiff

/-- The height of a smooth map is smooth. -/
theorem contMDiff_height (hE : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (E y : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℝ) n (height (E := E)) := by
  intro p
  have h1 : ∀ᶠ p' in 𝓝 p, height p' =
      height p + (Complex.log (E (proj p') / E (proj p))).im := by
    have h2 : ∀ᶠ p' in 𝓝 p, height p' ∈ Ioo (height p - Real.pi) (height p + Real.pi) :=
      continuous_height.continuousAt (Ioo_mem_nhds (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]))
    filter_upwards [h2] with p' hp'
    have h3 : (E (proj p') / E (proj p) : ℂ) =
        Complex.exp (((height p' - height p : ℝ) : ℂ) * Complex.I) := by
      rw [← exp_height, ← exp_height, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    have h4 : (((height p' - height p : ℝ) : ℂ) * Complex.I).im = height p' - height p := by
      simp
    rw [h3, Complex.log_exp (by rw [h4]; linarith [hp'.1]) (by rw [h4]; linarith [hp'.2]), h4]
    ring
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  have h2 : ContDiffAt ℝ n (fun z : ℂ => height p + (Complex.log (z / E (proj p))).im)
      (E (proj p)) := by
    have h3 : ((E (proj p) : ℂ) / E (proj p)) ∈ Complex.slitPlane := by
      rw [div_self (Circle.coe_ne_zero _)]
      exact Complex.one_mem_slitPlane
    have h4 : ContDiffAt ℝ n (fun z : ℂ => Complex.log (z / E (proj p))) (E (proj p)) :=
      ContDiffAt.comp (g := Complex.log) (f := fun z : ℂ => z / E (proj p)) _
        ((Complex.contDiffAt_log h3).restrict_scalars ℝ) (contDiffAt_id.div_const _)
    exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _ h4)
  exact ContDiffAt.comp_contMDiffAt (f := fun p => (E (proj p) : ℂ)) h2
    ((hE _).comp p (contMDiff_proj p))

end Manifold

section Frame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H N] [IsManifold I ∞ N]
  {κ : Type*} {e : κ → (y : N) → TangentSpace I y}

variable (E e) in
/-- The fields on the covering over given fields. -/
def liftFrame (k : κ) (p : CyclicCover E) : TangentSpace I p :=
  VectorField.mpullback I I proj (e k) p

omit [CompleteSpace V] in
theorem isInvertible_mfderiv_proj (p : CyclicCover E) : (mfderiv I I proj p).IsInvertible :=
  ⟨(isLocalDiffeomorph_proj I ∞ p).mfderivToContinuousLinearEquiv (by simp), rfl⟩

omit [CompleteSpace V] in
@[simp]
theorem mfderiv_proj_liftFrame (k : κ) (p : CyclicCover E) :
    mfderiv I I proj p (liftFrame E e k p) = e k (proj p) := by
  rw [liftFrame, VectorField.mpullback_apply]
  exact (isInvertible_mfderiv_proj p).self_apply_inverse _

/-- A frame lifts to a frame. -/
theorem isLocalFrameOn_liftFrame [Fintype κ] (he : IsLocalFrameOn I V ∞ e univ) :
    IsLocalFrameOn I V ∞ (liftFrame E e) univ where
  linearIndependent {p} _ := by
    refine LinearIndependent.of_comp (mfderiv I I proj p).toLinearMap ?_
    convert he.linearIndependent (mem_univ (proj p)) using 1
    exact funext fun k => mfderiv_proj_liftFrame k p
  generating {p} _ := by
    rintro v -
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (he.generating
      (mem_univ (proj p)) (Submodule.mem_top (x := mfderiv I I proj p v)))
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨c, ?_⟩
    refine (isInvertible_mfderiv_proj p).injective ?_
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mfderiv_proj_liftFrame]
  contMDiffOn k := contMDiffOn_univ.2 (ContMDiff.mpullback_vectorField
    (contMDiffOn_univ.1 (he.contMDiffOn k)) (contMDiff_proj (n := ∞)) isInvertible_mfderiv_proj
      le_rfl)

end Frame

end CyclicCover

end FurtherProofs.PropertyP
