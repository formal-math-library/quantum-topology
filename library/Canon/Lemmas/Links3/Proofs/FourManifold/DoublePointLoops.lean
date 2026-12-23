import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Published3.DiscEmbedding.DoublePointLoop
import Mathlib.Analysis.Complex.Isometry

/-!
# Double point loops of plumbed discs

The double points of a family of plumbed discs are listed by pairs of preimages.  The condition
`DiscEmbedding.PlumbedDiscs.HasNullDoubleLoops` looks at the loops in a set `W` over the segments
between the points of a pair on one disc; the official condition is on all pairs of points of a disc
with the same image.

## Main results

* `Published3.Links.DoublePointLoops.hasNullDoubleLoops_iff`: the two conditions agree, for the
  parts of the discs in `W`.
* `Published3.Links.DoublePointLoops.hasNullDoubleLoops_iff_of_mem`: they agree for discs in `W`.
-/

open Metric Set
open scoped Manifold unitInterval

namespace Published3.Links.DoublePointLoops

open DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The plane with its complex coordinate. -/
private noncomputable abbrev coord : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Whether a loop is null-homotopic depends only on its values. -/
private theorem homotopic_refl_congr {X : Type*} [TopologicalSpace X] {x y : X} {γ : Path x x}
    {γ' : Path y y} (h : ∀ t, γ t = γ' t) (h0 : γ'.Homotopic (Path.refl y)) :
    γ.Homotopic (Path.refl x) := by
  obtain rfl : x = y := γ.source.symm.trans ((h 0).trans γ'.source)
  rwa [show γ = γ' from Path.ext (funext h)]

/-- **Double point loops of plumbed discs.** The loops in `W` over the segments between the points
of the pairs are null-homotopic in `W` exactly if all discs in `W` that are affine parts of the
plumbed discs, possibly thinned to segments, have null-homotopic double point loops in `W`. -/
theorem hasNullDoubleLoops_iff {ι : Type*} (D : PlumbedDiscs J M ι) {W : Set M} :
    D.HasNullDoubleLoops W ↔ ∀ (i : ι) (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℂ)
      (f : EuclideanSpace ℝ (Fin 2) → W), MapsTo A (closedBall 0 1) (closedBall 0 1) →
        (∀ z ∈ closedBall 0 1, (f z : M) = D.toFun i (A z, 0)) → HasNullDoublePointLoops f := by
  have hr : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  constructor
  · intro hD i A f hA hf x hx y hy hxy
    have hseg : ∀ t : I, AffineMap.lineMap x y (t : ℝ) ∈ closedBall (0 : EuclideanSpace ℝ _) 1 :=
      fun t => (convex_closedBall 0 1).lineMap_mem hx hy t.2
    have hAc : Continuous A := A.continuous_of_finiteDimensional
    let γ : Path (f x) (f x) := ⟨⟨fun t : I => f (AffineMap.lineMap x y (t : ℝ)), by
      refine continuous_induced_rng.2 (((D.contMDiffOn i).continuousOn.comp_continuous
        (f := fun t : I => (A (AffineMap.lineMap x y (t : ℝ)), 0)) (by fun_prop)
        fun t => ⟨closedBall_subset_ball one_lt_two (hA (hseg t)), by simpa using hr⟩).congr
        fun t => (hf _ (hseg t)).symm)⟩, by simp, by simp [hxy]⟩
    refine ⟨γ, fun t => rfl, ?_⟩
    have he := congrArg Subtype.val hxy
    rw [hf x hx, hf y hy] at he
    have hγM : ∀ t : I, (γ t : M) = D.toFun i ((1 - (t : ℝ)) • A x + (t : ℝ) • A y, 0) :=
      fun t => by
        change (f (AffineMap.lineMap x y (t : ℝ)) : M) = _
        rw [hf _ (hseg t), AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    obtain ⟨-, h, -⟩ | ⟨pq, hpq, ⟨hi, hj, h1, h2⟩ | ⟨hi, hj, h1, h2⟩⟩ :=
      PlumbedDiscs.eq_cases (hA hx) (hA hy) hr hr he
    · have : γ = Path.refl _ := Path.ext (funext fun t => Subtype.ext (by
        rw [hγM, ← h, ← add_smul, sub_add_cancel, one_smul]
        exact (hf x hx).symm))
      rw [this]
    · rw [sheetFlip_zero, add_zero] at h1 h2
      exact hD pq hpq (hi.trans hj.symm) _ γ fun t => by rw [hγM, hi, h1, h2]
    · rw [sheetFlip_zero, add_zero] at h1 h2
      have := hD pq hpq (hj.trans hi.symm) _ γ.symm fun t => by
        change (γ (unitInterval.symm t) : M) = _
        rw [hγM, hj, h1, h2, unitInterval.coe_symm_eq, sub_sub_cancel, add_comm]
      simpa using this.symm₂
  · intro hN pq hpq hij x γ hγ
    have h1 : pq.1.2 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
      linarith [D.radius_pos, (D.norm_pairs pq hpq).1])
    have h2 : pq.2.2 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
      linarith [D.radius_pos, (D.norm_pairs pq hpq).2])
    -- the disc, thinned to the segment
    let c : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      (AffineMap.lineMap (1 / 2 : ℝ) 1).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.toAffineMap
    have hc : ∀ z, c z = (1 + z 0) / 2 := fun z => by
      change AffineMap.lineMap (1 / 2 : ℝ) 1 (z 0) = _
      rw [AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      ring
    let A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℂ := (AffineMap.lineMap pq.1.2 pq.2.2).comp c
    have hcI : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, c z ∈ Icc (0 : ℝ) 1 :=
      fun z hz => by
        have := (PiLp.norm_apply_le z 0).trans (mem_closedBall_zero_iff.1 hz)
        rw [Real.norm_eq_abs, abs_le] at this
        rw [hc]
        constructor <;> linarith
    have hA : ∀ z, A z = (1 - c z) • pq.1.2 + c z • pq.2.2 := fun z =>
      AffineMap.lineMap_apply_module ..
    have hxy : ∀ s : ℝ, |s| ≤ 1 → EuclideanSpace.single (0 : Fin 2) s ∈ closedBall 0 1 :=
      fun s hs => by simpa using hs
    have hc0 : c (EuclideanSpace.single 0 (-1)) = 0 := by rw [hc]; simp
    have hc1 : c (EuclideanSpace.single 0 1) = 1 := by rw [hc]; norm_num
    obtain ⟨γ', hγ', h0⟩ := hN pq.1.1 A (fun z => γ.extend (c z))
      (fun z hz => (convex_closedBall 0 1).lineMap_mem h1 h2 (hcI z hz))
      (fun z hz => by rw [γ.extend_apply (hcI z hz), hγ, hA]) _ (hxy (-1) (by simp)) _
      (hxy 1 (by simp)) (by simp [hc0, hc1])
    refine homotopic_refl_congr (fun t => ?_) h0
    rw [hγ']
    change _ = γ.extend (c _)
    rw [AffineMap.apply_lineMap, hc0, hc1, AffineMap.lineMap_apply_module]
    simp

/-- **Double point loops of plumbed discs in `W`.** Let the plumbed discs lie in `W`.  The loops
over the segments between the points of the pairs are null-homotopic in `W` exactly if every disc,
as a map to `W`, has null-homotopic double point loops. -/
theorem hasNullDoubleLoops_iff_of_mem {ι : Type*} (D : PlumbedDiscs J M ι) {W : Set M}
    (f : ι → EuclideanSpace ℝ (Fin 2) → W)
    (hf : ∀ i, ∀ z ∈ closedBall 0 1, (f i z : M) = D.toFun i (coord z, 0)) :
    D.HasNullDoubleLoops W ↔ ∀ i, HasNullDoublePointLoops (f i) := by
  have hc : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ closedBall 0 1 ↔ coord z ∈ closedBall (0 : ℂ) 1 :=
    fun {z} => by rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, coord.norm_map]
  rw [hasNullDoubleLoops_iff]
  refine ⟨fun h i => h i coord.toLinearEquiv.toLinearMap.toAffineMap (f i) (fun z => hc.1) (hf i),
    fun h i A g hA hg x hx y hy hxy => ?_⟩
  have hA' : ∀ {z}, z ∈ closedBall 0 1 → coord.symm (A z) ∈ closedBall 0 1 := fun {z} hz =>
    hc.2 (by rw [coord.apply_symm_apply]; exact hA hz)
  have hgf : ∀ {z}, z ∈ closedBall 0 1 → g z = f i (coord.symm (A z)) := fun {z} hz =>
    Subtype.ext (by rw [hg z hz, hf i _ (hA' hz), coord.apply_symm_apply])
  obtain ⟨γ, hγ, h0⟩ := h i _ (hA' hx) _ (hA' hy) (by rw [← hgf hx, ← hgf hy, hxy])
  refine ⟨γ.cast (hgf hx) (hgf hx), fun t => ?_,
    homotopic_refl_congr (γ' := γ) (fun _ => rfl) h0⟩
  rw [Path.cast_coe, hγ, hgf ((convex_closedBall 0 1).lineMap_mem hx hy t.2),
    AffineMap.apply_lineMap]
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul]

end Published3.Links.DoublePointLoops
