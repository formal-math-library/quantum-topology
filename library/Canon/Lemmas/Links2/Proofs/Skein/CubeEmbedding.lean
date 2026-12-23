/-
Oriented coordinate cubes of a 3-manifold as embeddings of all of space.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Skein.CompressInterval
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Oriented coordinate cubes as embeddings of space

The skein relations of a ribbon category are given in an oriented coordinate cube
(`RibbonGraphB.IsOrientedCube`), in the proofs in the cube `[-1, 1]³` of an embedding of space
(`Canon.Skein.IsPositiveEmbedding`).  The two kinds of cubes are the same, up to the affine
identification of the cubes.

## Main results

* `Published2.Links.RibbonSkein.isOrientedCube_comp_slabChart`: the cube of an embedding of space is
  an oriented coordinate cube.
* `Published2.Links.RibbonSkein.exists_isPositiveEmbedding_cube`: an oriented coordinate cube is
  the cube of an embedding of space.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon.Skein (IsPositiveEmbedding)
open RibbonGraphB (IsOrientedCube det3 spaceOrientation)
open RibbonSkein.OtherBridge (slabChart slabSpace)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- **The cube of an embedding of space is an oriented coordinate cube**, after the affine
identification of the cube `[0, 1]³` with the cube `[-1, 1]³`. -/
theorem isOrientedCube_comp_slabChart {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o.toOther φ) : IsOrientedCube o fun p => φ (slabChart (-1) 1 p) :=
  let Φ := slabSpace hφ (by norm_num : (-1 : ℝ) < 1)
  ⟨contMDiffOn_univ.1 Φ.contMDiffOn, fun p => Φ.preservesAt p trivial,
    Φ.injOn.mono (subset_univ _)⟩

/-- An oriented coordinate cube is injective near the closed cube. -/
theorem exists_injOn_of_isOrientedCube {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) :
    ∃ δ > 0, InjOn β (Metric.cthickening δ (Icc 0 1)) := by
  have hp : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o β p := hβ.2.1
  obtain ⟨N, hN, hinj⟩ := hβ.2.2.exists_mem_nhdsSet isCompact_Icc
    (fun p _ => hβ.1.continuous.continuousAt) fun p _ => by
      obtain ⟨Φ, h, e⟩ := (hp p).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (.of_forall fun q => hβ.1 q)
      exact ⟨Φ.source, Φ.open_source.mem_nhds h, Φ.toPartialEquiv.injOn.congr e.symm⟩
  obtain ⟨U, hU, hKU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨δ, hδ, h⟩ := isCompact_Icc.exists_cthickening_subset_open hU hKU
  exact ⟨δ, hδ, hinj.mono (h.trans hUN)⟩

/-- Space squeezed coordinate by coordinate. -/
private def squeezeCube (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (f ((p.2.2 + 1) / 2), f ((p.1 + 1) / 2), f ((p.2.1 + 1) / 2))

/-- **An oriented coordinate cube is the cube of an embedding of space**, after the affine
identification of the cube `[0, 1]³` with the cube `[-1, 1]³`. -/
theorem exists_isPositiveEmbedding_cube {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsPositiveEmbedding o.toOther φ ∧
      ∀ᶠ p in 𝓝ˢ (Icc 0 1), φ (slabChart (-1) 1 p) = β p := by
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_of_isOrientedCube hβ
  obtain ⟨f, hf, hfd, hfm, hfi⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := -δ) (lo := -(δ / 2)) (hi := 1 + δ / 2) (r := 1 + δ) (by linarith) (by linarith)
    (by linarith)
  have hmem : ∀ p, squeezeCube f p ∈ Metric.cthickening δ (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    let m : ℝ → ℝ := fun t => max 0 (min 1 t)
    have hm : ∀ t, 0 ≤ m t ∧ m t ≤ 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have key : ∀ t ∈ Ioo (-δ) (1 + δ), |t - m t| ≤ δ := fun t ht => by
      rcases le_total t 1 with h | h
      · rcases le_total 0 t with h' | h'
        · simp [m, min_eq_right h, max_eq_right h', hδ.le]
        · simp only [m, min_eq_right h, max_eq_left h', abs_le]
          constructor <;> linarith [ht.1]
      · simp only [m, min_eq_left h, max_eq_right (zero_le_one (α := ℝ)), abs_le]
        constructor <;> linarith [ht.2]
    intro p
    refine Metric.mem_cthickening_of_dist_le _ (m (squeezeCube f p).1, m (squeezeCube f p).2.1,
      m (squeezeCube f p).2.2) _ _ ⟨⟨(hm _).1, (hm _).1, (hm _).1⟩, (hm _).2, (hm _).2, (hm _).2⟩ ?_
    simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨key _ (hfm _), key _ (hfm _), key _ (hfm _)⟩
  have hs : ContDiff ℝ ∞ (squeezeCube f) :=
    (hf.comp (by fun_prop)).prodMk ((hf.comp (by fun_prop)).prodMk (hf.comp (by fun_prop)))
  have hsinj : Injective (squeezeCube f) := fun p q h => by
    have hi := (strictMono_of_deriv_pos hfd).injective
    obtain ⟨h0, h12⟩ := Prod.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    have := hi h0
    have := hi h1
    have := hi h2
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  have hpos : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (squeezeCube f) p :=
      fun p => by
    refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
    have k : ∀ t, HasDerivAt (fun s => f ((s + 1) / 2)) (deriv f ((t + 1) / 2) * (1 / 2)) t :=
      fun t => ((hf.differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id t).add_const 1).div_const 2)
    have q0 := HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.1) p (k p.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have q1 := HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.1) p (k p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have q2 := HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.2) p (k p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have H : HasFDerivAt (squeezeCube f) _ p := q2.prodMk (q0.prodMk q1)
    have h0 := hfd ((p.1 + 1) / 2)
    have h1 := hfd ((p.2.1 + 1) / 2)
    have h2 := hfd ((p.2.2 + 1) / 2)
    rw [H.fderiv]
    simp [det3]
    positivity
  have hc : ∀ x, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Knot.coords3 x := fun x => by
    have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := Knot.coords3)
      (o'' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (RibbonGraphB.preserves_ofCoords3 (Knot.coords3 x))
      ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (.of_forall fun p => (_root_.Skein.coords3_ofCoords3 p).symm))
      Knot.coords3.differentiableAt.mdifferentiableAt
      _root_.Skein.ofCoords3.differentiableAt.mdifferentiableAt
    have e : _root_.Skein.ofCoords3 (Knot.coords3 x) = x :=
      Knot.coords3_injective (_root_.Skein.coords3_ofCoords3 _)
    rwa [e] at h
  refine ⟨fun x => β (squeezeCube f (Knot.coords3 x)),
    Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving ?_ (fun x y h =>
      Knot.coords3_injective (hsinj (hinj (hmem _) (hmem _) h))) ?_, ?_⟩
  · exact hβ.1.comp (hs.comp Knot.coords3.contDiff).contMDiff
  · have h : (Manifold.Orientation.euclidean 3).Preserves o fun x =>
        β (squeezeCube f (Knot.coords3 x)) := fun x =>
      Manifold.Orientation.PreservesAt.comp (f := fun x => squeezeCube f (Knot.coords3 x))
        (hβ.2.1 _) ((hpos _).comp (hc x) (hs.differentiable (by simp) _).mdifferentiableAt
          Knot.coords3.differentiableAt.mdifferentiableAt)
        ((hβ.1 _).mdifferentiableAt (by simp))
        ((hs.comp Knot.coords3.contDiff).differentiable (by simp) x).mdifferentiableAt
    have h' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 h
    rwa [Manifold.Orientation.toOther_euclidean] at h'
  · have hU : IsOpen {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) ∧
        p.2.1 ∈ Ioo (-(δ / 2)) (1 + δ / 2) ∧ p.2.2 ∈ Ioo (-(δ / 2)) (1 + δ / 2)} :=
      (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
    filter_upwards [hU.mem_nhdsSet.2 fun p (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) => by
      obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := hp
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a b c a' b' c'
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith] with p hp
    obtain ⟨h0, h1, h2⟩ := hp
    refine congrArg β (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (congrArg f (by simp [slabChart, Knot.coords3_apply])).trans
        (hfi _ (Ioo_subset_Icc_self h0))
    · exact (congrArg f (by simp [slabChart, Knot.coords3_apply])).trans
        (hfi _ (Ioo_subset_Icc_self h1))
    · exact (congrArg f (by simp [slabChart, Knot.coords3_apply]; ring)).trans
        (hfi _ (Ioo_subset_Icc_self h2))

end Published2.Links.RibbonSkein
