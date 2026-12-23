/-
Pull-backs of forms on pairs of points by maps of a normed space.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Propagator

/-!
# Pull-backs of two-point forms

For maps `X` and `Y` of a normed space to a three-manifold, `pairPull η X Y` is the pull-back of
a two-form `η` on pairs of points by `(X, Y)`.

## Main definitions

* `Jacobi.PointClusters.pairPull`: the pull-back.
* `Jacobi.PointClusters.LiftsTo`: a lift of a pair to the parameters of a polar map.

## Main results

* `Jacobi.PointClusters.continuousAt_pairPull`: it is continuous where the form is smooth.
* `Jacobi.PointClusters.exists_continuousOn_of_hasBoundaryValue`: with a boundary value it
  extends continuously through a lift to the parameters of the polar map.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.PointClusters

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)

/-- The pull-back of `η` by `(X, Y)` at `q`. -/
def pairPull (X Y : W → M) (q : W) : W [⋀^Fin 2]→L[ℝ] ℝ :=
  (η (X q, Y q) : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ
    ).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, W) (𝓡 3) X q : W →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
      (mfderiv 𝓘(ℝ, W) (𝓡 3) Y q : W →L[ℝ] EuclideanSpace ℝ (Fin 3)))

variable {η}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Only the germs of the maps matter. -/
theorem pairPull_congr {X X' Y Y' : W → M} {q : W} (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    pairPull η X Y q = pairPull η X' Y' q := by
  unfold pairPull
  rw [hX.mfderiv_eq, hY.mfderiv_eq, hX.self_of_nhds, hY.self_of_nhds]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back by a composite. -/
theorem pairPull_comp {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {X Y : W → M}
    {φ : W' → W} {q : W'} (hX : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) X (φ q))
    (hY : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) Y (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    pairPull η (X ∘ φ) (Y ∘ φ) q =
      (pairPull η X Y (φ q)).compContinuousLinearMap (fderiv ℝ φ q) := by
  unfold pairPull
  rw [mfderiv_comp q hX hφ.mdifferentiableAt, mfderiv_comp q hY hφ.mdifferentiableAt,
    mfderiv_eq_fderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back along a map to pairs. -/
theorem pairPull_eq_mfderiv {X Y : W → M} {q : W} (hX : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) X q)
    (hY : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) Y q) :
    pairPull η X Y q = (η (X q, Y q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, W) ((𝓡 3).prod (𝓡 3)) (fun w => (X w, Y w)) q) := by
  rw [mfderiv_prodMk hX hY]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- An antisymmetric form pulls back antisymmetrically. -/
theorem pairPull_swap {X Y : W → M} {q : W}
    (h : ∀ a b a' b' : EuclideanSpace ℝ (Fin 3),
      η (Y q, X q) ![(b, a), (b', a')] = -η (X q, Y q) ![(a, b), (a', b')]) :
    pairPull η Y X q = -pairPull η X Y q := by
  ext v
  simp only [pairPull, ContinuousAlternatingMap.neg_apply]
  have e : ∀ L : W →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      ⇑L ∘ v = ![L (v 0), L (v 1)] := fun L => funext fun i => by fin_cases i <;> rfl
  let A : W →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, W) (𝓡 3) X q
  let B : W →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, W) (𝓡 3) Y q
  let ζ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ := η (Y q, X q)
  let θ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ := η (X q, Y q)
  show ζ (⇑(B.prod A) ∘ v) = -θ (⇑(A.prod B) ∘ v)
  rw [e, e]
  exact h _ _ _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A pull-back to a normed space is smooth where the form is smooth.** -/
theorem contDiffAt_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {k : ℕ}
    {α : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ} {g : W → N} {q₀ : W} {s : Set N}
    (hs : IsOpen s)
    (hα : ∀ p₀ : N, ContDiffOn ℝ ∞ (formInChartB I' p₀ α)
      ((extChartAt I' p₀).target ∩ (extChartAt I' p₀).symm ⁻¹' s))
    (hg : ∀ᶠ w in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, W) I' ∞ g w) (hmem : g q₀ ∈ s) :
    ContDiffAt ℝ ∞ (fun w => show W [⋀^Fin k]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, W) I' g α w) q₀ := by
  have ht : (extChartAt I' (g q₀)).target ∩ (extChartAt I' (g q₀)).symm ⁻¹' s ∈
      𝓝 (extChartAt I' (g q₀) (g q₀)) :=
    inter_mem ((isOpen_extChartAt_target (g q₀)).mem_nhds (mem_extChartAt_target (g q₀)))
      ((continuousAt_extChartAt_symm (I := I') (g q₀)).preimage_mem_nhds
        (hs.mem_nhds (by rwa [extChartAt_to_inv])))
  have h := contDiffWithinAt_formInChart_pullback hg
    (((hα (g q₀)).contDiffAt ht).contDiffWithinAt)
  rw [formInChart_modelSpace (I := 𝓘(ℝ, W))] at h
  simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq] at h
  exact h.contDiffAt univ_mem

/-- The pull-back by a pair of maps is continuous where the form is smooth. -/
theorem continuousAt_pairPull {X Y : W → M} {q₀ : W} {s : Set (M × M)} (hs : IsOpen s)
    (hη : ∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ η)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' s))
    (hX : ∀ᶠ w in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ X w)
    (hY : ∀ᶠ w in 𝓝 q₀, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ Y w)
    (hmem : (X q₀, Y q₀) ∈ s) : ContinuousAt (pairPull η X Y) q₀ := by
  refine (contDiffAt_pullback hs hη ((hX.and hY).mono fun w hw => hw.1.prodMk hw.2)
    hmem).continuousAt.congr
    ((hX.and hY).mono fun w hw => ?_)
  exact (pairPull_eq_mfderiv (hw.1.mdifferentiableAt (by simp))
    (hw.2.mdifferentiableAt (by simp))).symm

/-- A smooth lift of the pair `(X, Y)` near `p₀` within `K` to the domain of `Q`, the depths
positive on `s`. -/
def LiftsTo {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} (Q : P → M × M)
    (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ) (X Y : W → M) (K s : Set W) (p₀ : W) : Prop :=
  ∃ q : W → P, ContDiff ℝ ∞ q ∧ (∀ᶠ p in 𝓝[K] p₀, q p ∈ dom) ∧
    (∀ᶠ p in 𝓝[K] p₀, p ∈ s → ∀ i, 0 < depth i (q p)) ∧
    (∀ᶠ p in 𝓝 p₀, (X p, Y p) = Q (q p)) ∧
    ∀ᶠ p in 𝓝[K] p₀, p ∈ s → MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q (q p)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Through a lift to the parameters of a polar map the pull-back extends continuously.** -/
theorem exists_continuousOn_of_hasBoundaryValue {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {k : ℕ} {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
    {G : P → EuclideanSpace ℝ (Fin 3)} (h : HasBoundaryValue η Q dom depth G) {X Y : W → M}
    {K s : Set W} {p₀ : W} (hl : LiftsTo Q dom depth X Y K s p₀) :
    ∃ N ∈ 𝓝 p₀, ∃ h : W → W [⋀^Fin 2]→L[ℝ] ℝ, ContinuousOn h (N ∩ K) ∧
      EqOn (pairPull η X Y) h (N ∩ K ∩ s) := by
  obtain ⟨F, hF, hFη, -⟩ := h
  obtain ⟨q, hq, hdom, hpos, hfac, hQ⟩ := hl
  obtain ⟨u, hu, huK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hdom.and (hpos.and hQ))
  refine ⟨u ∩ interior {p | (X p, Y p) = Q (q p)}, inter_mem hu (interior_mem_nhds.2 hfac),
    fun p => (F (q p)).compContinuousLinearMap (fderiv ℝ q p), ?_, ?_⟩
  · exact (contDiff_alternating_compContinuousLinearMap.continuous).comp_continuousOn
      ((hF.continuousOn.comp hq.continuous.continuousOn fun p hp =>
        (huK ⟨hp.1.1, hp.2⟩).1).prodMk
        (hq.continuous_fderiv (by simp)).continuousOn)
  · rintro p ⟨⟨⟨hpu, hpi⟩, hpK⟩, hps⟩
    obtain ⟨hd, hp, hQp⟩ := huK ⟨hpu, hpK⟩
    have heq : (fun w => (X w, Y w)) =ᶠ[𝓝 p] Q ∘ q :=
      mem_interior_iff_mem_nhds.1 hpi
    have hqd : DifferentiableAt ℝ q p := (hq.differentiable (by simp)) p
    have hg : MDifferentiableAt 𝓘(ℝ, W) ((𝓡 3).prod (𝓡 3)) (fun w => (X w, Y w)) p :=
      ((hQp hps).comp p hqd.mdifferentiableAt).congr_of_eventuallyEq heq
    show pairPull η X Y p = (F (q p)).compContinuousLinearMap (fderiv ℝ q p)
    rw [hFη _ hd (hp hps), pairPull_eq_mfderiv hg.fst hg.snd, heq.mfderiv_eq,
      mfderiv_comp p (hQp hps) hqd.mdifferentiableAt, mfderiv_eq_fderiv]
    let η' : M × M → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        [⋀^Fin 2]→L[ℝ] ℝ := fun z => η z
    have e : η' (X p, Y p) = η' (Q (q p)) := congrArg η' heq.self_of_nhds
    ext v
    exact DFunLike.congr_fun e _

end Jacobi.PointClusters

end
