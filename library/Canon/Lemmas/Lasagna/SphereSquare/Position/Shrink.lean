/-
The balls of a lasagna filling shrunk by an ambient isotopy.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Shrinking the balls of a filling

The balls of a filling can be shrunk, one after the other, into given neighbourhoods of their
centres by an ambient isotopy.  So a filling has the class of one with the same links and labels
whose balls miss any given closed set that misses the centres.

## Main results

* `Lasagna.exists_isFixingIsotopy_shrink`: one ball shrunk off a closed set.
* `Lasagna.exists_isFixingIsotopy_balls_disjoint`: all balls of a filling.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function

noncomputable section

namespace Lasagna

/-- A family supported in the open ball of radius `r > 1` ends with a map which carries the
closed unit ball into the ball of radius `ε`. -/
theorem exists_supportedFamily_shrink_closedBall {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      Manifold.IsSupportedFamily (ball 0 r) Θ ∧
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Θ 1 x ∈ ball 0 ε := by
  have hr0 : 0 < r := one_pos.trans hr
  have hint : interior (closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) = ball 0 r :=
    interior_closedBall _ hr0.ne'
  obtain ⟨T, hT, hTP⟩ := Manifold.exists_supportedFamily_radialPush
    (Q := closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) (N := (closedBall 0 1)ᶜ)
    (P := closedBall 0 r \ ball 0 (ε / 2)) (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [hint]; exact mem_ball_self hr0) isClosed_closedBall.isOpen_compl
    (fun y hy => by
      rw [frontier_closedBall _ hr0.ne', mem_sphere_zero_iff_norm] at hy
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, hy]
      exact not_le.2 hr)
    sdiff_subset le_rfl zero_lt_one (c := ε / 2 / r) (by positivity)
    (fun y hy => by
      rw [gauge_closedBall hr0.le]
      gcongr
      exact le_of_not_gt fun h => hy.2 (mem_ball_zero_iff.2 h))
  rw [hint] at hT
  have hT' := hT.mono inter_subset_left
  obtain ⟨Θ, hΘ, hinv⟩ := hT'.exists_inverse
  refine ⟨Θ, hΘ, fun x hx => ?_⟩
  have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r :=
    closedBall_subset_ball hr hx
  rw [mem_ball_zero_iff]
  by_contra h
  have hy : Θ 1 x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r \ ball 0 (ε / 2) :=
    ⟨ball_subset_closedBall (hΘ.mapsTo 1 hxr), fun h' => h (by
      have := mem_ball_zero_iff.1 h'; linarith)⟩
  have := (hTP (mem_image_of_mem _ hy)).1
  rw [(hinv 1 x).2] at this
  exact this hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- The centre of a ball. -/
def Ball.centre (φ : Ball o) : W := φ.toFun 0

omit [T2Space W] in
/-- A ball is a local diffeomorphism near the closed unit ball. -/
theorem Ball.exists_isLocalDiffeomorphAt (φ : Ball o) :
    ∃ U, IsOpen U ∧ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ U ∧ InjOn φ.toFun U ∧
      (∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ φ.toFun z) ∧
      ∀ z ∈ U, I.IsInteriorPoint (φ.toFun z) := by
  obtain ⟨U, hUo, hU1, hsm, hinj, hor, hint⟩ := φ.exists_open'
  refine ⟨U, hUo, hU1, hinj, fun z hz => ?_, hint⟩
  have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I φ.toFun z) := by
    obtain ⟨A, hA, -⟩ := hor z hz
    have : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I φ.toFun z : _ → _) = A :=
      funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ hbij
  filter_upwards [hUo.mem_nhds hz] with y hy using hsm.contMDiffAt (hUo.mem_nhds hy)

/-- **One ball shrunk.**  A ball whose centre misses a closed set is carried off that set by an
isotopy which moves only points of a prescribed neighbourhood of the ball. -/
theorem exists_isFixingIsotopy_shrink (φ : Ball o) {C O : Set W} (hC : IsClosed C)
    (hc : φ.centre ∉ C) (hO : IsOpen O) (hφO : φ.image ⊆ O) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W, IsFixingIsotopy ψ ∧ (∀ t, ∀ y ∉ O, ψ t y = y) ∧
      Disjoint (ψ 1 '' φ.image) C := by
  obtain ⟨U, hUo, hU1, hinj, hloc, hint⟩ := φ.exists_isLocalDiffeomorphAt
  have hcont : ContinuousOn φ.toFun U := fun z hz =>
    (hloc z hz).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    |>.exists_thickening_subset_open (hcont.isOpen_inter_preimage hUo hO)
    fun z hz => ⟨hU1 hz, hφO (mem_image_of_mem _ hz)⟩
  have hball : ball (0 : EuclideanSpace ℝ (Fin 4)) (1 + δ) ⊆ U ∩ φ.toFun ⁻¹' O := by
    refine Subset.trans ?_ hδU
    rw [thickening_closedBall hδ zero_le_one, add_comm]
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) ε,
      z ∈ U ∧ φ.toFun z ∉ C := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1
      (hcont.isOpen_inter_preimage hUo hC.isOpen_compl) 0
      ⟨hU1 (mem_closedBall_self zero_le_one), hc⟩
    exact ⟨ε, hε, fun z hz => h hz⟩
  obtain ⟨Θ, hΘ, hΘ1⟩ := exists_supportedFamily_shrink_closedBall (r := 1 + δ) (ε := ε) (by linarith) hε
  obtain ⟨ψ, hψ, hoff, hon⟩ := hΘ.exists_isFixingIsotopy isOpen_ball
    (q := φ.toFun) (fun z hz => hloc z (hball hz).1) (hinj.mono fun z hz => (hball hz).1)
    fun z hz => hint z (hball hz).1
  refine ⟨ψ, hψ, fun t y hy => hoff t y ?_, disjoint_left.2 ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hy (hball hz).2
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hon 1 z (closedBall_subset_ball (by linarith) hz)]
    exact (hεC _ (hΘ1 z hz)).2

/-- **All balls shrunk.**  Disjoint balls with centres off a closed set are carried off it by one
isotopy, which moves only points of a prescribed neighbourhood of the balls. -/
theorem exists_isFixingIsotopy_balls_disjoint {ι : Type*} [Finite ι] (b : ι → Ball o)
    (hd : Pairwise fun i j => Disjoint (b i).image (b j).image) {C O : Set W} (hC : IsClosed C)
    (hc : ∀ i, (b i).centre ∉ C) (hO : IsOpen O) (hbO : ∀ i, (b i).image ⊆ O) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W, IsFixingIsotopy ψ ∧ (∀ t, ∀ y ∉ O, ψ t y = y) ∧
      ∀ i, Disjoint (ψ 1 '' (b i).image) C := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have himg : ∀ i, IsCompact (b i).image := fun i => by
    obtain ⟨U, -, hU1, hsm, -⟩ := (b i).exists_open'
    exact (isCompact_closedBall _ _).image_of_continuousOn (hsm.continuousOn.mono hU1)
  suffices ∀ s : Finset ι, ∃ ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W, IsFixingIsotopy ψ ∧
      (∀ t, ∀ y ∉ O, ψ t y = y) ∧ (∀ i ∈ s, Disjoint (ψ 1 '' (b i).image) C) ∧
      ∀ i ∉ s, ∀ y ∈ (b i).image, ψ 1 y = y by
    obtain ⟨ψ, h1, h2, h3, -⟩ := this Finset.univ
    exact ⟨ψ, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Diffeomorph.refl I W ∞, IsFixingIsotopy.refl, fun _ _ _ => rfl,
      by simp, fun _ _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨ψ, h1, h2, h3, h4⟩ := ih
    -- the new move keeps clear of all the other balls as they are now
    set K : Set W := ⋃ i ∈ ({a}ᶜ : Set ι), ψ 1 '' (b i).image
    have hK : IsClosed K := (Set.toFinite _).isClosed_biUnion fun i _ =>
      ((himg i).image (ψ 1).continuous).isClosed
    have haK : (b a).image ⊆ O ∩ Kᶜ := fun y hy => by
      refine ⟨hbO a hy, fun hyK => ?_⟩
      obtain ⟨i, hi, z, hz, hzy⟩ := by simpa [K] using hyK
      have hyy : ψ 1 y = y := h4 a ha y hy
      have : z = y := (ψ 1).injective (hzy.trans hyy.symm)
      exact disjoint_left.1 (hd hi) hz (this ▸ hy)
    obtain ⟨θ, t1, t2, t3⟩ :=
      exists_isFixingIsotopy_shrink (b a) hC (hc a) (hO.inter hK.isOpen_compl) haK
    have hfix : ∀ i, i ≠ a → ∀ y ∈ (b i).image, θ 1 (ψ 1 y) = ψ 1 y := fun i hi y hy =>
      t2 1 _ fun h => h.2 (mem_biUnion (show i ∈ ({a}ᶜ : Set ι) from hi) (mem_image_of_mem _ hy))
    refine ⟨fun u => (ψ u).trans (θ u), h1.trans t1, fun t y hy => ?_, fun i hi => ?_,
      fun i hi y hy => ?_⟩
    · simp only [Diffeomorph.coe_trans, comp_apply, h2 t y hy]
      exact t2 t y fun h => hy h.1
    · rcases eq_or_ne i a with rfl | hne
      · convert t3 using 1
        rw [Diffeomorph.coe_trans, image_comp]
        congr 1
        exact (image_congr (h4 i ha)).trans (image_id' _)
      · have hi' : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hne
        convert h3 i hi' using 1
        rw [Diffeomorph.coe_trans, image_comp]
        exact (image_congr fun y hy => by
          obtain ⟨z, hz, rfl⟩ := hy; exact hfix i hne z hz).trans (image_id' _)
    · have hne : i ≠ a := fun e => hi (e ▸ Finset.mem_insert_self a s)
      have his : i ∉ s := fun e => hi (Finset.mem_insert_of_mem e)
      simp only [Diffeomorph.coe_trans, comp_apply]
      rw [hfix i hne y hy, h4 i his y hy]

end Lasagna

end
