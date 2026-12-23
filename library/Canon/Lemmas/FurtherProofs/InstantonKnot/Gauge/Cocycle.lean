/-
Connections on bundles which are given by their changes of frames.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# Bundles from their changes of frames

A vector bundle over a manifold is given by its changes of frames alone: a partition of unity yields
a connection.  It respects all products which the changes of frames respect.

## Main results

* `FurtherProofs.InstantonKnot.FrameCover.exists_bundleCover`: the bundle with a connection.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

namespace FrameCover

variable {C : FrameCover I M n} {g : C.Index → C.Index → M → V ≃ₗᵢ[ℝ] V}

/-- The change of frames as a continuous linear map. -/
private def changeMap (g : C.Index → C.Index → M → V ≃ₗᵢ[ℝ] V) (k l : C.Index) (x : M) :
    V →L[ℝ] V :=
  (g k l x).toContinuousLinearEquiv

/-- The derivative of a change of frames along a vector, in the frame on the set `k`. -/
private def changeRate (g : C.Index → C.Index → M → V ≃ₗᵢ[ℝ] V) (k m : C.Index) (x : M) :
    TangentSpace I x →ₗ[ℝ] V →ₗ[ℝ] V :=
  (ContinuousLinearMap.coeLM ℝ).comp ((ContinuousLinearMap.compL ℝ V V V (changeMap g k m x)).comp
    (mfderiv I 𝓘(ℝ, V →L[ℝ] V) (changeMap g m k) x)).toLinearMap

variable (hg : ∀ k l p, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => g k l x p) (C.source k ∩ C.source l))
  (hgg : ∀ k l m x p, x ∈ C.source k → x ∈ C.source l → x ∈ C.source m →
    g k l x (g l m x p) = g k m x p)

omit [FiniteDimensional ℝ V] in
include hgg in
private theorem change_self {k : C.Index} {x : M} (hk : x ∈ C.source k) (p : V) : g k k x p = p :=
  (g k k x).injective (hgg k k k x p hk hk hk)

include hg in
private theorem contMDiffAt_changeMap {k l : C.Index} {x : M} (hk : x ∈ C.source k)
    (hl : x ∈ C.source l) : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (changeMap g k l) x := by
  set b := Module.finBasis ℝ V
  have hG : changeMap g k l = fun y =>
      ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (changeMap g k l y (b j)) := by
    funext y
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hG]
  exact contMDiffAt_finsetSum fun j _ => (ContinuousLinearMap.smulRightL ℝ V V
    (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp x
      ((hg k l (b j)).contMDiffAt (((C.isOpen_source k).inter (C.isOpen_source l)).mem_nhds
        ⟨hk, hl⟩))

include hg in
/-- The derivative of a change of frames along a field of the frame. -/
private theorem changeRate_frame {k m : C.Index} {x : M} (hk : x ∈ C.source k)
    (hm : x ∈ C.source m) (e : Fin n → (x : M) → TangentSpace I x) (i : Fin n) (p : V) :
    changeRate g k m x (e i x) p = g k m x (frameDeriv e i (fun y => g m k y p) x) :=
  congrArg (g k m x) (frameDeriv_fun_apply_const e i
    ((contMDiffAt_changeMap hg hm hk).mdifferentiableAt (by simp)) p).symm

include hgg hg in
/-- The law of a connection, for the frames of one set. -/
private theorem changeRate_change {k l m : C.Index} {x : M} (hk : x ∈ C.source k)
    (hl : x ∈ C.source l) (hm : x ∈ C.source m) (e : Fin n → (x : M) → TangentSpace I x)
    (i : Fin n) (p : V) : g k l x (changeRate g l m x (e i x) p) =
      frameDeriv e i (fun y => g k l y p) x + changeRate g k m x (e i x) (g k l x p) := by
  have h1 : (fun y => g m l y p) =ᶠ[𝓝 x] fun y => changeMap g m k y (g k l y p) := by
    filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl,
      (C.isOpen_source m).mem_nhds hm] with y h1 h2 h3 using (hgg m k l y p h3 h1 h2).symm
  have h2 : MDifferentiableAt I 𝓘(ℝ, V) (fun y => g k l y p) x :=
    ((hg k l p).contMDiffAt (((C.isOpen_source k).inter (C.isOpen_source l)).mem_nhds
      ⟨hk, hl⟩)).mdifferentiableAt (by simp)
  have h3 : frameDeriv e i (fun y => g m l y p) x = frameDeriv e i (changeMap g m k) x (g k l x p) +
      g m k x (frameDeriv e i (fun y => g k l y p) x) := by
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x)) h1.mfderiv_eq).trans ?_
    exact frameDeriv_fun_apply e i ((contMDiffAt_changeMap hg hm hk).mdifferentiableAt (by simp)) h2
  rw [changeRate_frame hg hl hm, hgg k l m x _ hk hl hm, h3, map_add, hgg k m k x _ hk hm hk,
    change_self hgg hk, add_comm]
  rfl

omit [FiniteDimensional ℝ V] in
include hgg in
private theorem map_changeRate {k m : C.Index} {x : M} (hk : x ∈ C.source k) (hm : x ∈ C.source m)
    (e : Unit → (x : M) → TangentSpace I x) (p : V) : g m k x (changeRate g k m x (e () x) p) =
      frameDeriv e () (changeMap g m k) x p :=
  (hgg m k m x _ hm hk hm).trans (change_self hgg hm _)

include hgg hg in
/-- The derivatives of the changes of frames are skew. -/
private theorem inner_changeRate {k m : C.Index} {x : M} (hk : x ∈ C.source k)
    (hm : x ∈ C.source m) (v : TangentSpace I x) (p q : V) :
    ⟪changeRate g k m x v p, q⟫ + ⟪p, changeRate g k m x v q⟫ = 0 := by
  let e : Unit → (y : M) → TangentSpace I y := fun _ _ => (v : E)
  have hG := (contMDiffAt_changeMap hg hm hk).mdifferentiableAt (n := ∞) (by simp)
  have hA (p : V) : MDifferentiableAt I 𝓘(ℝ, V) (fun y => changeMap g m k y p) x :=
    hG.clm_apply mdifferentiableAt_const
  have h1 := frameDeriv_fun_bilin e () (innerSL ℝ) (hA p) (hA q)
  rw [frameDeriv_fun_apply_const e () hG, frameDeriv_fun_apply_const e () hG] at h1
  have h2 : (fun y => innerSL ℝ (changeMap g m k y p) (changeMap g m k y q)) = fun _ => ⟪p, q⟫ :=
    funext fun y => (g m k y).inner_map_map p q
  rw [h2, frameDeriv_fun_const] at h1
  have h3 := map_changeRate hgg hk hm e
  rw [← (g m k x).inner_map_map, ← (g m k x).inner_map_map p]
  exact (congrArg₂ (· + ·) (congrArg (⟪·, g m k x q⟫) (h3 p))
    (congrArg (⟪g m k x p, ·⟫) (h3 q))).trans h1.symm

include hgg hg in
/-- The derivatives of the changes of frames are derivations for all products which they respect. -/
private theorem changeRate_apply_apply {k m : C.Index} {x : M} (hk : x ∈ C.source k)
    (hm : x ∈ C.source m) (v : TangentSpace I x) {β : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hβ : ∀ y p q, g m k y (β p q) = β (g m k y p) (g m k y q)) (p q : V) :
    changeRate g k m x v (β p q) = β (changeRate g k m x v p) q + β p (changeRate g k m x v q) := by
  let e : Unit → (y : M) → TangentSpace I y := fun _ _ => (v : E)
  have hG := (contMDiffAt_changeMap hg hm hk).mdifferentiableAt (n := ∞) (by simp)
  have hA (p : V) : MDifferentiableAt I 𝓘(ℝ, V) (fun y => changeMap g m k y p) x :=
    hG.clm_apply mdifferentiableAt_const
  have h1 := frameDeriv_fun_bilin e () β.toContinuousBilinearMap (hA p) (hA q)
  have h2 : (fun y => β.toContinuousBilinearMap (changeMap g m k y p) (changeMap g m k y q)) =
      fun y => changeMap g m k y (β p q) := funext fun y => (hβ y p q).symm
  rw [h2, frameDeriv_fun_apply_const e () hG, frameDeriv_fun_apply_const e () hG,
    frameDeriv_fun_apply_const e () hG] at h1
  refine (g m k x).injective ?_
  have h3 := map_changeRate hgg hk hm e
  rw [map_add, hβ, hβ]
  refine (h3 _).trans (h1.trans ?_)
  rw [← h3, ← h3]
  rfl

include hg in
private theorem contMDiffAt_changeRate {k m : C.Index} {x : M} (hk : x ∈ C.source k)
    (hm : x ∈ C.source m) (i : Fin n) (p : V) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => changeRate g k m y (C.frame k i y) p) x := by
  have hs := (C.isOpen_source m).inter (C.isOpen_source k)
  let b := Module.finBasis ℝ V
  let f (y : M) := g m k y p
  have h1 (j : _) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => frameDeriv (C.frame k) i (fun z => (b.coord j).toContinuousLinearMap (f z)) y) x :=
    contMDiffAt_mfderiv_apply ((b.coord j).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      ((hg m k p).contMDiffAt (hs.mem_nhds ⟨hm, hk⟩)))
      ((C.isLocalFrameOn k).contMDiffAt (C.isOpen_source k) hk i)
  have h2 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => ∑ j, frameDeriv (C.frame k) i
      (fun z => (b.coord j).toContinuousLinearMap (f z)) y • b j) x :=
    contMDiffAt_finsetSum fun j _ => (h1 j).smul contMDiffAt_const
  refine ((contMDiffAt_changeMap hg hk hm).clm_apply h2).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds ⟨hm, hk⟩] with y hy
  rw [changeRate_frame hg hy.2 hy.1 (C.frame k)]
  refine congrArg (g k m y) ((b.sum_repr _).symm.trans (Finset.sum_congr rfl fun j _ =>
    congrArg (· • b j) ?_))
  exact (frameDeriv_clm_apply (C.frame k) i (b.coord j).toContinuousLinearMap
    (((hg m k p).contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))).symm

include hgg hg in
/-- **Every bundle has a connection**, which respects all products that the changes of frames
respect. -/
theorem exists_bundleCover [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    ∃ B : BundleCover C V, B.change = g ∧ ∀ β : V →ₗ[ℝ] V →ₗ[ℝ] V,
      (∀ k l x p q, g k l x (β p q) = β (g k l x p) (g k l x q)) → ∀ k x v p q,
        B.potential k x v (β p q) = β (B.potential k x v p) q + β p (B.potential k x v q) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ C.source
    C.isOpen_source fun x _ => mem_iUnion.2 (C.exists_mem_source x)
  have hmem {x : M} {m : C.Index} (hm : m ∈ ρ.finsupport x) : x ∈ C.source m :=
    hρ m (subset_tsupport _ ((ρ.mem_finsupport x).1 hm))
  let a (k : C.Index) (x : M) : TangentSpace I x →ₗ[ℝ] V →ₗ[ℝ] V :=
    if x ∈ C.source k then ∑ m ∈ ρ.finsupport x, ρ m x • changeRate g k m x else 0
  have ha {k : C.Index} {x : M} (hk : x ∈ C.source k) (v : TangentSpace I x) (p : V) :
      a k x v p = ∑ m ∈ ρ.finsupport x, ρ m x • changeRate g k m x v p := by
    simp only [a, if_pos hk, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨⟨g, hg, hgg, a, fun k i p x hk => ?_, fun k x v p q => ?_,
    fun k l m i x p hk hl _ => ?_⟩, rfl, fun β hβ k x v p q => ?_⟩
  · refine ((ρ.contMDiffAt_finsum fun m hm => contMDiffAt_changeRate hg hk (hρ m hm) i
      p).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy
    exact (ha hy _ p).trans (ρ.sum_finsupport_smul_eq_finsum y fun m y =>
      changeRate g k m y (C.frame k i y) p)
  · by_cases hk : x ∈ C.source k
    · rw [ha hk, ha hk, sum_inner, inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_add,
        inner_changeRate hg hgg hk (hmem hm), mul_zero]
    · simp only [a, if_neg hk, LinearMap.zero_apply, inner_zero_left, inner_zero_right, add_zero]
  · rw [ha hk, ha hl, map_sum]
    have h1 (j : C.Index) (hj : j ∈ ρ.finsupport x) :=
      changeRate_change hg hgg hk hl (hmem hj) (C.frame m) i p
    simp only [map_smul]
    rw [Finset.sum_congr rfl fun j hj => congrArg (ρ j x • ·) (h1 j hj)]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, ρ.sum_finsupport x (mem_univ x), one_smul]
  · by_cases hk : x ∈ C.source k
    · simp only [ha hk, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [changeRate_apply_apply hg hgg hk (hmem hm) v (hβ m k), smul_add]
    · simp only [a, if_neg hk, LinearMap.zero_apply, map_zero, add_zero]

end FrameCover

end FurtherProofs.InstantonKnot
