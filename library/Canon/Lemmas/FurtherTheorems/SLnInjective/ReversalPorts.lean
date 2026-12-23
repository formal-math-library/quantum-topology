/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PortStrands
import Canon.Lemmas.FurtherTheorems.SLnInjective.Reversal

/-!
# The strands through the interior edges with given directions

For `n = 2` a strand that crosses an interior edge of a triangulation may be reversed near the
edge.  So every web in standard position at the interior edges has the class of one whose strands
cross each of these edges in a given direction.

## Main results

* `FurtherTheorems.SLnInjective.HasStrands.exists_reversed`: a strand through a wall reversed.
* `FurtherTheorems.SLnInjective.exists_directedInterior`: the strands through the interior edges in
  given directions.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.KRel Skein.SLnCut Skein.Fibred Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

section Ball

/-- Space turned around the third axis if `b` is `false`. -/
def turned (b : Bool) (p : Space) : Space :=
  !₂[dirSign b * p 0, dirSign b * p 1, p 2]

theorem contDiff_turned (b : Bool) : ContDiff ℝ ∞ (turned b) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const.mul (hp 0), contDiff_const.mul (hp 1), hp 2]

theorem turned_turned (b : Bool) (p : Space) : turned b (turned b p) = p := by
  have h (x : ℝ) : dirSign b * (dirSign b * x) = x := by
    rw [← mul_assoc, dirSign_mul_self, one_mul]
  ext i
  fin_cases i
  exacts [h _, h _, rfl]

variable (r : Space) (ρ : ℝ) (b : Bool)

/-- The coordinates of the ball with the radius `ρ` and the centre `r`, turned around if `b` is
`false`. -/
def ballCoord (p : Space) : Space :=
  r + ρ • turned b p

theorem contDiff_ballCoord : ContDiff ℝ ∞ (ballCoord r ρ b) :=
  contDiff_const.add ((contDiff_turned b).const_smul ρ)

theorem fderiv_ballCoord (p v : Space) : fderiv ℝ (ballCoord r ρ b) p v = ρ • turned b v := by
  have h : HasDerivAt (fun t : ℝ => ballCoord r ρ b (p + t • v)) (ρ • turned b v) 0 := by
    have hl (i : Fin 3) : HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    exact ((EuclideanSurface.hasDerivAt_vec3 ((hl 0).const_mul _) ((hl 1).const_mul _)
      (hl 2)).const_smul ρ).const_add r
  exact ((contDiff_ballCoord r ρ b).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v
    |>.unique h

variable {r ρ b} (hρ : 0 < ρ)
include hρ

/-- The coordinates preserve the orientation. -/
theorem preserves_ballCoord : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) (ballCoord r ρ b) := fun p => by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, fderiv_ballCoord]
  have h := dirSign_mul_self b
  simp [turned]
  nlinarith [pow_pos hρ 3]

theorem injective_smul_turned : Injective fun v : Space => ρ • turned b v := fun v w h => by
  have h1 := congrArg (turned b) (smul_right_injective Space hρ.ne' h)
  rwa [turned_turned, turned_turned] at h1

theorem injective_ballCoord : Injective (ballCoord r ρ b) := fun _ _ h =>
  injective_smul_turned hρ (add_left_cancel h)

theorem smul_turned_turned (v : Space) : ρ • turned b (turned b (ρ⁻¹ • v)) = v := by
  rw [turned_turned, smul_inv_smul₀ hρ.ne']

omit hρ in
theorem mfderiv_ballCoord (p v : Space) :
    @Eq Space (mfderiv (𝓡 3) (𝓡 3) (ballCoord r ρ b) p v) (ρ • turned b v) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_ballCoord r ρ b p v

/-- Every pair of tangent vectors has such coordinates, and only one. -/
theorem bijective_tangentPairMap_ballCoord :
    Bijective (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (ballCoord r ρ b)) := by
  constructor
  · rintro ⟨p, v, w⟩ ⟨q, v', w'⟩ h
    obtain rfl : p = q := injective_ballCoord hρ (congrArg Sigma.fst h)
    refine tangentPairMap_injective (fun v v' h => injective_smul_turned (b := b) hρ ?_) h
    exact ((mfderiv_ballCoord p v).symm.trans h).trans (mfderiv_ballCoord p v')
  · refine fun z => ⟨⟨turned b (ρ⁻¹ • (z.1 - r)),
      (turned b (ρ⁻¹ • (show Space from z.2.1)) : Space),
      (turned b (ρ⁻¹ • (show Space from z.2.2)) : Space)⟩, tangentPair_ext ?_ ?_ ?_⟩
    · show r + ρ • turned b (turned b (ρ⁻¹ • (z.1 - r))) = z.1
      rw [smul_turned_turned hρ, add_sub_cancel]
    · exact (mfderiv_ballCoord _ _).trans (smul_turned_turned hρ _)
    · exact (mfderiv_ballCoord _ _).trans (smul_turned_turned hρ _)

/-- The image of a ray. -/
theorem tangentPairMap_ballCoord (p : Space) (c : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (ballCoord r ρ b) '' upRay p (c • !₂[1, 0, 0]) =
      upRay (ballCoord r ρ b p) ((dirSign b * c) • !₂[1, 0, 0]) := by
  rw [tangentPairMap_image_upRay (b := ρ) (c := 0) hρ, fderiv_ballCoord, upRay_smul _ _ hρ]
  · congr 1
    ext i
    fin_cases i <;> simp [turned]
  · rw [fderiv_ballCoord]
    ext i
    fin_cases i <;> simp [turned]

/-- A strand through the centre in these coordinates. -/
theorem tangentPairMap_ballCoord_mem_iff {c : ℝ} {y : TangentPair (𝓡 3) Space} :
    tangentPairMap (J' := 𝓡 3) (ballCoord r ρ b) y ∈
        ⋃ t : ℝ, upRay !₂[t, r 1, r 2] ((dirSign b * c) • !₂[1, 0, 0]) ↔
      y ∈ upRay !₂[y.1 0, 0, 0] (c • !₂[1, 0, 0]) := by
  have h0 (x : ℝ) : ballCoord r ρ b !₂[x, 0, 0] = !₂[r 0 + ρ * (dirSign b * x), r 1, r 2] := by
    ext i
    fin_cases i <;> simp [ballCoord, turned]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    have h1 : y.1 = !₂[y.1 0, 0, 0] := by
      have h2 : ballCoord r ρ b y.1 = !₂[t, r 1, r 2] := fst_of_mem_upRay ht
      have h3 : t = r 0 + ρ * (dirSign b * y.1 0) := (congrArg (fun p : Space => p 0) h2).symm
      refine injective_ballCoord (b := b) hρ (h2.trans ?_)
      exact h3 ▸ (h0 (y.1 0)).symm
    rw [← show ballCoord r ρ b y.1 = !₂[t, r 1, r 2] from fst_of_mem_upRay ht,
      ← tangentPairMap_ballCoord hρ] at ht
    rw [← h1]
    exact (bijective_tangentPairMap_ballCoord hρ).1.mem_set_image.1 ht
  · intro h
    have h1 := mem_image_of_mem (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (ballCoord r ρ b)) h
    rw [tangentPairMap_ballCoord hρ, h0] at h1
    exact mem_iUnion.2 ⟨_, h1⟩

end Ball

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Space → S × ℝ}
  {W : FramedWeb (𝓡∂ 2) S 2}

/-- **A strand through a wall reversed.**  A web which crosses a wall in straight strands has the
same class as a web which is different only near one of them, where it crosses the wall in the other
direction. -/
theorem HasStrands.exists_reversed [T2Space S] (hψ : IsWallChart o A ch ψ) {ι : Type*} [Finite ι]
    [DecidableEq ι] {r : ι → Space} (hr : Injective r) (h0 : ∀ i, r i 0 = 0) {b : ι → Bool}
    (h : HasStrands A ψ r b W) (j : ι) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (L : Set (S × ℝ)), IsCompact L ∧ L ⊆ range ψ ∧
      FramedWeb.AgreeOutside L W W' ∧ W'.states = W.states ∧
      HasStrands A ψ r (update b j (!b j)) W' ∧
      StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' := by
  have hF := hψ.isFibreChart
  have hc := hF.contMDiff.continuous
  -- a ball in which the web is a straight strand
  have hG : ∀ᶠ q in 𝓝 (r j), (∀ z : TangentPair (𝓡 3) Space, z.1 = q →
      (tangentPairMap ψ z ∈ W.frames ↔ z ∈ crossLine (b j) (r j))) ∧ ψ q ∉ W.vertices ∧
        ∀ i, i ≠ j → q ≠ r i := by
    refine (h.frames j).and (Filter.Eventually.and ?_ ?_)
    · exact hc.continuousAt.eventually_mem (W.finite_vertices.isClosed.isOpen_compl.mem_nhds
        fun hv => h.vertices _ hv ((fst_mem_iff hψ _).2 (h0 j)))
    · refine eventually_all.2 fun i => ?_
      by_cases hi : i = j
      · exact Eventually.of_forall fun q h => absurd hi h
      · filter_upwards [isOpen_ne.mem_nhds fun h => hi (hr h.symm)] with q hq _ using hq
  obtain ⟨ε, hε, hG⟩ := Metric.eventually_nhds_iff_ball.1 hG
  obtain ⟨C, hC, hCb⟩ := isCompact_standardBall.isBounded.exists_pos_norm_le
  set ρ := ε / (2 * C)
  have hρ : 0 < ρ := by positivity
  set α := ballCoord (r j) ρ (b j) with hα
  have hαG : ∀ p ∈ standardBall, α p ∈ Metric.ball (r j) ε := fun p hp => by
    have h1 : turned (b j) p ∈ standardBall := fun i => by
      have h2 (x : ℝ) : |dirSign (b j) * x| = |x| := by
        cases b j <;> simp [dirSign]
      fin_cases i
      exacts [(h2 _).trans_le (hp 0), (h2 _).trans_le (hp 1), hp 2]
    rw [mem_ball_iff_norm, hα, ballCoord, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    calc ρ * ‖turned (b j) p‖ ≤ ρ * C := by gcongr; exact hCb _ h1
      _ = ε / 2 := by simp only [ρ]; field_simp
      _ < ε := half_lt_self hε
  have hαd := (contDiff_ballCoord (r j) ρ (b j)).contMDiff.mdifferentiable (by simp)
  have hψd := hF.contMDiff.mdifferentiable (by simp)
  have hcomp (y : TangentPair (𝓡 3) Space) : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ψ ∘ α) y =
      tangentPairMap ψ (tangentPairMap (J' := 𝓡 3) α y) :=
    tangentPairMap_comp_apply (hψd _) (hαd _)
  have hφ : IsOrientedBall (thickenedOrientation o) (ψ ∘ α) :=
    ⟨hF.contMDiff.comp (contDiff_ballCoord _ _ _).contMDiff, fun p => (hF.preserves _).comp
      (preserves_ballCoord hρ p) (hψd _) (hαd _),
      (hF.injective.comp (injective_ballCoord hρ)).injOn⟩
  have hsurj {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {p : Space} (hx : x.1 = ψ (α p)) :
      ∃ y : TangentPair (𝓡 3) Space, y.1 = p ∧ tangentPairMap (ψ ∘ α) y = x := by
    obtain ⟨z, hz, rfl⟩ := exists_tangentPairMap_eq hψ hx
    obtain ⟨y, rfl⟩ := (bijective_tangentPairMap_ballCoord (r := r j) (b := b j) hρ).2 z
    exact ⟨y, injective_ballCoord hρ hz, hcomp y⟩
  have hinj : Injective (tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ψ ∘ α)) := by
    rw [show tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ψ ∘ α) = _ from funext hcomp]
    exact (injective_tangentPairMap hψ).comp (bijective_tangentPairMap_ballCoord hρ).1
  have hcross {b' : Bool} {c : ℝ} (hb : dirSign b' = dirSign (b j) * c)
      (y : TangentPair (𝓡 3) Space) : tangentPairMap (J' := 𝓡 3) α y ∈ crossLine b' (r j) ↔
        y ∈ upRay !₂[y.1 0, 0, 0] (c • !₂[1, 0, 0]) := by
    rw [crossLine, hb]
    exact tangentPairMap_ballCoord_mem_iff hρ
  have hstr (y : TangentPair (𝓡 3) Space) : y ∈ straight ↔
      tangentPairMap (J' := 𝓡 3) α y ∈ crossLine (b j) (r j) := by
    rw [hcross (c := 1) (mul_one _).symm, one_smul, mem_straight_iff]
  have hrev (y : TangentPair (𝓡 3) Space) : y ∈ reverseDirection straight ↔
      tangentPairMap (J' := 𝓡 3) α y ∈ crossLine (!b j) (r j) := by
    rw [hcross (c := -1) (by cases b j <;> simp [dirSign]), mem_reverseDirection_straight_iff]
  have hW : W.HasPicture (ψ ∘ α) standardBall straight ∅ fun _ => ∅ := by
    refine ⟨?_, ?_, fun k => ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, p, hp, hpx⟩
        obtain ⟨y, rfl, rfl⟩ := hsurj hpx.symm
        rw [hcomp] at hx
        exact ⟨y, ⟨(hstr y).2 (((hG _ (hαG _ hp)).1 _ rfl).1 hx), hp⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
        refine ⟨?_, y.1, hp, rfl⟩
        rw [hcomp]
        exact ((hG _ (hαG _ hp)).1 _ rfl).2 ((hstr y).1 hy)
    · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨hv, p, hp, rfl⟩
      exact (hG _ (hαG _ hp)).2.1 hv
    · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨hv, p, hp, rfl⟩
      exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (fst_mem_interior hψ _)
        (W.states_subset hv).2
  obtain ⟨W', η, hη, hs, ha, hp, hm⟩ := FurtherTheorems.SLnInjective.exists_reversed hφ hW v
  have hL : IsCompact ((ψ ∘ α) '' standardBall) :=
    isCompact_standardBall.image hφ.1.continuous
  have hA0 {p : Space} (hpA : ((ψ ∘ α) p).1 ∈ A) : p 0 = 0 := by
    have h1 : r j 0 + ρ * (dirSign (b j) * p 0) = 0 := (fst_mem_iff hψ _).1 hpA
    rw [h0, zero_add] at h1
    have h2 : dirSign (b j) ≠ 0 := by cases b j <;> simp [dirSign]
    simpa [hρ.ne', h2] using h1
  have hcar {V : FramedWeb (𝓡∂ 2) S 2} {B : Set Space} {T : Set (TangentPair (𝓡 3) Space)} {c : ℝ}
      (hV : V.HasPicture (ψ ∘ α) B T ∅ fun _ => ∅)
      (hT : ∀ y, y ∈ T ↔ y ∈ upRay !₂[y.1 0, 0, 0] (c • !₂[1, 0, 0])) {p : Space} (hp : p ∈ B) :
      (ψ ∘ α) p ∈ V.carrier ↔ p = !₂[p 0, 0, 0] := by
    constructor
    · rintro ⟨x, hx, hxp⟩
      obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hV.1.subset ⟨hx, p, hp, hxp.symm⟩
      obtain rfl : y.1 = p := injective_ballCoord hρ (hF.injective hxp)
      exact fst_of_mem_upRay ((hT y).1 hy)
    · intro h
      obtain ⟨y, hy⟩ := upRay_nonempty !₂[p 0, 0, 0] (c • !₂[1, 0, 0])
      have hyp : y.1 = p := (fst_of_mem_upRay hy).trans h.symm
      exact ⟨_, (hV.1.superset ⟨y, ⟨(hT y).2 (by rwa [hyp]), show y.1 ∈ B from hyp ▸ hp⟩, rfl⟩).1,
        congrArg (ψ ∘ α) hyp⟩
  refine ⟨W', _, hL, by rw [image_comp]; exact image_subset_range _ _, ha, hs, ⟨?_, ?_, ?_⟩, hm⟩
  · intro p hv hpA
    by_cases hpL : p ∈ (ψ ∘ α) '' standardBall
    · obtain ⟨p, hpB, rfl⟩ := hpL
      have h1 := hp.2.1.subset ⟨hv, p, ⟨hpB, by rwa [hA0 hpA, abs_zero]⟩, rfl⟩
      rw [empty_inter, image_empty] at h1
      exact h1
    · exact h.vertices p (ha.symm.2.1.subset ⟨hv, hpL⟩).1 hpA
  · rw [← h.crossings]
    ext p
    refine and_congr_left fun hpA => ?_
    by_cases hpL : p ∈ (ψ ∘ α) '' standardBall
    · obtain ⟨p, hpB, rfl⟩ := hpL
      rw [hcar hp (c := -1) (fun y => mem_reverseDirection_straight_iff)
        ⟨hpB, by rwa [hA0 hpA, abs_zero]⟩, hcar hW (c := 1) (fun y => by
          rw [one_smul, mem_straight_iff]) hpB]
    · exact ⟨fun h => ha.symm.mem_carrier h hpL, fun h => ha.mem_carrier h hpL⟩
  · intro i
    by_cases hi : i = j
    · subst hi
      rw [update_self]
      have hβ (l : Fin 3) {c : ℝ} (hc : 0 < c) :
          ∀ᶠ q in 𝓝 (r i), |turned (b i) (ρ⁻¹ • (q - r i)) l| < c := by
        have h1 : Continuous fun q : Space => |turned (b i) (ρ⁻¹ • (q - r i)) l| :=
          (((EuclideanSpace.proj l : Space →L[ℝ] ℝ).continuous.comp
            (contDiff_turned (b i)).continuous).comp
              ((continuous_id.sub continuous_const).const_smul ρ⁻¹)).abs
        refine h1.continuousAt.eventually_lt continuousAt_const ?_
        have h2 : turned (b i) 0 l = 0 := by fin_cases l <;> simp [turned]
        rwa [sub_self, smul_zero, h2, abs_zero]
      filter_upwards [(eventually_all.2 fun l => hβ l (c := 3) (by norm_num)).and (hβ 0 hη)]
        with q hq z hz
      obtain ⟨y, rfl⟩ := (bijective_tangentPairMap_ballCoord (r := r i) (b := b i) hρ).2 z
      have hy : y.1 = turned (b i) (ρ⁻¹ • (q - r i)) := injective_ballCoord (b := b i) hρ (by
        refine (show ballCoord (r i) ρ (b i) y.1 = q from hz).trans ?_
        rw [ballCoord, smul_turned_turned hρ, add_sub_cancel])
      have hyB : y.1 ∈ {p | p ∈ standardBall ∧ |p 0| < η} := by
        rw [hy]
        exact ⟨fun l => (hq.1 l).le, hq.2⟩
      rw [← hrev, ← hcomp]
      constructor
      · intro h1
        obtain ⟨y', ⟨hy', -⟩, he⟩ := hp.1.subset ⟨h1, mem_image_of_mem _ hyB⟩
        exact hinj he ▸ hy'
      · exact fun h1 => (hp.1.superset ⟨y, ⟨h1, hyB⟩, rfl⟩).1
    · rw [update_of_ne hi]
      have hiL : ψ (r i) ∉ (ψ ∘ α) '' standardBall := by
        rintro ⟨p, hp, he⟩
        exact (hG _ (hαG _ hp)).2.2 i hi (hF.injective he)
      filter_upwards [h.frames i, (hL.isClosed.isOpen_compl.preimage hc).mem_nhds hiL]
        with q hq hqL z hz
      rw [← hq z hz]
      have hzL : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z ∉
          pairsOver ((ψ ∘ α) '' standardBall) := by
        rw [← hz] at hqL
        exact hqL
      exact ⟨fun hx => (ha.symm.1.subset ⟨hx, hzL⟩).1, fun hx => (ha.1.subset ⟨hx, hzL⟩).1⟩

/-- **The strands through a wall in one direction.** -/
theorem HasStrands.exists_directed [T2Space S] (hψ : IsWallChart o A ch ψ) {ι : Type*} [Finite ι]
    {r : ι → Space} (hr : Injective r) (h0 : ∀ i, r i 0 = 0) {b : ι → Bool}
    (h : HasStrands A ψ r b W) (c : Bool) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (L : Set (S × ℝ)), IsCompact L ∧ L ⊆ range ψ ∧
      FramedWeb.AgreeOutside L W W' ∧ W'.states = W.states ∧ HasStrands A ψ r (fun _ => c) W' ∧
      StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' := by
  classical
  have key : ∀ T : Finset ι, ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (L : Set (S × ℝ)), IsCompact L ∧
      L ⊆ range ψ ∧ FramedWeb.AgreeOutside L W W' ∧ W'.states = W.states ∧
      HasStrands A ψ r (fun i => if i ∈ T then c else b i) W' ∧
      StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨W, ∅, isCompact_empty, empty_subset _, ⟨rfl, rfl, fun _ => rfl⟩, rfl,
        by simpa using h, rfl⟩
    | @insert j T hj ih =>
      obtain ⟨W₁, L₁, hL₁, hL₁', ha₁, hs₁, h₁, hm₁⟩ := ih
      by_cases hbj : b j = c
      · refine ⟨W₁, L₁, hL₁, hL₁', ha₁, hs₁, ?_, hm₁⟩
        convert h₁ using 2 with i
        by_cases hi : i = j
        · simp [hi, hj, hbj]
        · simp [hi]
      · obtain ⟨W₂, L₂, hL₂, hL₂', ha₂, hs₂, h₂, hm₂⟩ := h₁.exists_reversed hψ hr h0 j v
        refine ⟨W₂, L₁ ∪ L₂, hL₁.union hL₂, union_subset hL₁' hL₂', ha₁.trans ha₂,
          hs₂.trans hs₁, ?_, hm₁.trans hm₂⟩
        convert h₂ using 2 with i
        by_cases hi : i = j
        · subst hi
          rw [update_self, if_pos (Finset.mem_insert_self _ _), if_neg hj]
          exact (Bool.not_eq_eq_eq_not.2 (Bool.eq_not_of_ne hbj)).symm
        · simp [hi]
  have := Fintype.ofFinite ι
  simpa using key Finset.univ

variable {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}

/-- **The strands through the interior edges in given directions.**  For `n = 2` a web in standard
position at the edges has the same class as one in standard position at the edges, with the same
number of strands, which cross every interior edge in a given direction. -/
theorem exists_directedInterior [T2Space S] (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    {R : Type*} [CommRing R] (v : Rˣ) {b : F → Fin 3 → Bool}
    (hb : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → b g l = !b f k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hB : HasBoundaryPorts lam κ ε w δ W)
    (hI : HasInteriorPorts lam κ ε w δ W) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (w' : F → Fin 3 → List Bool) (δ' : ℝ), 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' ∧ W'.states = W.states ∧
      HasBoundaryPorts lam κ ε w' δ' W' ∧ HasInteriorPorts lam κ ε w' δ' W' ∧
      (∀ f k, lam.IsBoundaryEdge (lam.side f k) → w' f k = w f k) ∧
      ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
        w' f k = List.replicate (w f k).length (b f k) := by
  classical
  obtain ⟨δ₀, hI₀, hδ₀⟩ := ((hI.eventually_congr hk hδ isOpen_univ rfl hδ' (subset_univ _)
    rfl).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  choose f k hfk using lam.side_surjective
  set s : {e // ¬ lam.IsBoundaryEdge e} → F × Fin 3 := fun e => (f e, k e)
  have hs : ∀ e, lam.side (s e).1 (s e).2 = e.1 := fun e => hfk e
  have hsb : ∀ e, ¬ lam.IsBoundaryEdge (lam.side (s e).1 (s e).2) := fun e => by
    rw [hs]; exact e.2
  -- the strands at one edge after the other
  have key : ∀ T : Finset {e // ¬ lam.IsBoundaryEdge e},
      ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (L : Set (S × ℝ)), IsCompact L ∧
        (∀ p ∈ L, p.1 ∈ (𝓡∂ 2).interior S) ∧ FramedWeb.AgreeOutside L W W' ∧
        W'.states = W.states ∧ StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' ∧
        ∀ e, HasStrands (lam.edgeSet e.1) (portChart (κ (s e).1) (s e).2)
          (portPoint (ε (s e).1) (s e).2 (w (s e).1 (s e).2).length)
          (fun i => if e ∈ T then b (s e).1 (s e).2 else (w (s e).1 (s e).2).get i) W' := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨W, ∅, isCompact_empty, by simp, ⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl, fun e => ?_⟩
      have h1 := hI.hasStrands hk hδ hδ' (hsb e)
      rw [hs] at h1
      simpa only [Finset.notMem_empty, if_false] using h1
    | @insert e T he ih =>
      obtain ⟨W₁, L₁, hL₁, hL₁', ha₁, hs₁, hm₁, h₁⟩ := ih
      obtain ⟨ch, hψ⟩ := hk.exists_isWallChart_portChart (hsb e)
      obtain ⟨hψe, hd⟩ := isWallChart_edgeSet hψ e.2 (hs e ▸ hk.toPort_mem_edgeSet rfl :
        (portChart (κ (s e).1) (s e).2 0).1 ∈ lam.edgeSet e)
      obtain ⟨W₂, L₂, hL₂, hL₂', ha₂, hs₂, h₂, hm₂⟩ := (h₁ e).exists_directed hψe
        (portPoint_injective _ _ _) (fun _ => rfl) (b (s e).1 (s e).2) v
      refine ⟨W₂, L₁ ∪ L₂, hL₁.union hL₂, ?_, ha₁.trans ha₂, hs₂.trans hs₁, hm₁.trans hm₂,
        fun e' => ?_⟩
      · rintro p (hp | hp)
        · exact hL₁' p hp
        · obtain ⟨q, rfl⟩ := hL₂' hp
          exact fst_mem_interior hψ q
      · by_cases hee : e' = e
        · subst hee
          simpa only [Finset.mem_insert_self, if_true] using h₂
        · obtain ⟨ch', hψ'⟩ := hk.exists_isWallChart_portChart (hsb e')
          have h3 := (h₁ e').congr hψ'.isFibreChart.contMDiff.continuous hL₂.isClosed ha₂
            fun p hp => hd e'.1 e'.2 (fun h => hee (Subtype.ext h)) p (hL₂' hp)
          simpa only [Finset.mem_insert, hee, false_or] using h3
  have := lam.finite_edges
  have := Fintype.ofFinite {e // ¬ lam.IsBoundaryEdge e}
  obtain ⟨W', L, hL, hLi, ha, hsW, hm, h⟩ := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  -- the new words
  set w' : F → Fin 3 → List Bool := fun f k =>
    if lam.IsBoundaryEdge (lam.side f k) then w f k else List.replicate (w f k).length (b f k)
  have hw₀ : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → w' f k = w f k := fun f k h => if_pos h
  have hw₁ : ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
      w' f k = List.replicate (w f k).length (b f k) := fun f k h => if_neg h
  have hI' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasInteriorPorts lam κ ε w' (squeeze δ) W' := by
    refine eventually_hasInteriorPorts hk hε (fun f k g l hne hs' hb' => ?_) hs fun e => ?_
    · have h1 := (hI₀.crossesSide hk hb' hδ₀.1 hδ₀.2).ncard_eq hk
      have h2 := (hI₀.crossesSide hk (hs' ▸ hb') hδ₀.1 hδ₀.2).ncard_eq hk
      rw [hw₁ _ _ hb', hw₁ _ _ (hs' ▸ hb'), List.map_replicate, List.reverse_replicate,
        hb f k g l hne hs', ← h1, ← h2, hs']
    · have h1 : ∀ (u : List Bool) {N : ℕ} {c : Bool}, u = List.replicate N c →
          HasStrands (lam.edgeSet e.1) (portChart (κ (s e).1) (s e).2)
            (portPoint (ε (s e).1) (s e).2 N) (fun _ => c) W' →
          HasStrands (lam.edgeSet e.1) (portChart (κ (s e).1) (s e).2)
            (portPoint (ε (s e).1) (s e).2 u.length) u.get W' := fun u N c hu h => by
        obtain rfl : u.length = N := by rw [hu, List.length_replicate]
        have h2 : u.get = fun _ => c := funext fun i => List.eq_of_mem_replicate (n := u.length) (by
          rw [← hu]
          exact u.get_mem i)
        rwa [h2]
      exact h1 _ (hw₁ _ _ (hsb e)) (h e)
  have hB' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasBoundaryPorts lam κ ε w δ W' := by
    refine hB.eventually_congr hk hδ (M := (Prod.fst '' L)ᶜ)
      (hL.image continuous_fst).isClosed.isOpen_compl (ext fun x => ?_) ?_
    · refine and_congr_left fun hx => ?_
      have hxL : x ∉ pairsOver L := fun h => hx (mem_image_of_mem _ h)
      exact ⟨fun h => (ha.symm.1.subset ⟨h, hxL⟩).1, fun h => (ha.1.subset ⟨h, hxL⟩).1⟩
    · rintro _ hx ⟨p, hp, rfl⟩
      exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (hLi p hp) hx
  have hsq : Tendsto squeeze (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(contDiff_squeeze.continuous.tendsto' 0 0
      squeeze_zero).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact squeeze_zero ▸ strictMono_squeeze hx
  obtain ⟨δ', ⟨h1, h2⟩, h3⟩ := ((hI'.and (hsq.eventually hB')).and self_mem_nhdsWithin).exists
  refine ⟨W', w', squeeze δ', squeeze_zero ▸ strictMono_squeeze h3, (squeeze_mem δ').2.le, hm, hsW,
    ⟨fun f k hfk => ?_, h2.ends⟩, h1, hw₀, hw₁⟩
  rw [hw₀ f k hfk]
  exact h2.picture f k hfk

end FurtherTheorems.SLnInjective
