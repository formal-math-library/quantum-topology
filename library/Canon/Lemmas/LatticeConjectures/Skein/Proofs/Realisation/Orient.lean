/-
Orientations of regular cell systems.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Regularise
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Orienting a cell system

A regular cell system whose chart keeps the orientation is a cell system once each ball is turned
round where it reverses the orientation: each slab keeps it along its annulus, hence everywhere.

## Main results

* `LatticeConjectures.Skein.IsRegularCellSystem.exists_isCellSystem`.
-/

open CombinatorialMapB Set Filter Function Topology RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A local diffeomorphism that keeps the orientation at one point of a preconnected open set
keeps it at all of them. -/
theorem preservesAt_of_isPreconnected {o : Manifold.Orientation (𝓡 3) M}
    {f : ℝ × ℝ × ℝ → M} {S : Set (ℝ × ℝ × ℝ)} (hS : IsPreconnected S)
    (hf : ∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f x) {x₀ : ℝ × ℝ × ℝ}
    (hx₀ : x₀ ∈ S) (h₀ : spaceManifoldOrientation.PreservesAt o f x₀) {x : ℝ × ℝ × ℝ} (hx : x ∈ S) :
    spaceManifoldOrientation.PreservesAt o f x := by
  have hbij : ∀ y ∈ S, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f y) := fun y hy =>
    ((hf y hy).mfderivToContinuousLinearEquiv (by simp)).bijective
  by_contra hne
  let A : Set (ℝ × ℝ × ℝ) := interior {y | spaceManifoldOrientation.PreservesAt o f y}
  let B : Set (ℝ × ℝ × ℝ) := interior {y | spaceManifoldOrientation.PreservesAt (-o) f y}
  have hA : ∀ y ∈ S, spaceManifoldOrientation.PreservesAt o f y → y ∈ A := fun y hy h =>
    mem_interior_iff_mem_nhds.2 (h.eventually ((hf y hy).contMDiffAt.of_le (by simp)))
  have hB : ∀ y ∈ S, spaceManifoldOrientation.PreservesAt (-o) f y → y ∈ B := fun y hy h =>
    mem_interior_iff_mem_nhds.2 (h.eventually ((hf y hy).contMDiffAt.of_le (by simp)))
  have hcov : S ⊆ A ∪ B := fun y hy =>
    (Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation o (hbij y hy)).imp (hA y hy)
      (hB y hy)
  have hx' : spaceManifoldOrientation.PreservesAt (-o) f x :=
    (Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation o (hbij x hx)).resolve_left
      hne
  obtain ⟨y, -, hyA, hyB⟩ := hS A B isOpen_interior isOpen_interior hcov ⟨x₀, hx₀, hA _ hx₀ h₀⟩
    ⟨x, hx, hB x hx hx'⟩
  have h1 : spaceManifoldOrientation.PreservesAt o f y :=
    (interior_subset (s := {y | spaceManifoldOrientation.PreservesAt o f y}) hyA :)
  exact h1.not_neg (interior_subset (s := {y | spaceManifoldOrientation.PreservesAt (-o) f y})
    hyB :)

/-- The slab is preconnected. -/
theorem isPreconnected_slabDom : IsPreconnected slabDom := by
  have hstar : StarConvex ℝ (0 : ℝ × ℝ × ℝ) slabDom := by
    refine starConvex_zero_iff.2 fun q hq a ha0 ha1 => ⟨?_, ?_⟩
    · change planarNorm (a * q.1, a * q.2.1, a * q.2.2) < 3
      rw [planarNorm_mul ha0]
      calc a * planarNorm q ≤ 1 * planarNorm q :=
            mul_le_mul_of_nonneg_right ha1 (planarNorm_nonneg q)
        _ < 3 := by rw [one_mul]; exact hq.1
    · obtain ⟨h₁, h₂⟩ : -1 < q.2.2 ∧ q.2.2 < 1 := hq.2
      change -1 < a * q.2.2 ∧ a * q.2.2 < 1
      constructor <;> nlinarith
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ slabDom := by
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [show planarNorm 0 = 0 by simp [planarNorm]]
    norm_num
  exact (hstar.isPathConnected h0).isConnected.isPreconnected

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {P ι : Type*}
  {Γ : CombinatorialMapB D V E F} {G : ThickGraph Γ} {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M} {slab : P → ℝ × ℝ × ℝ → M}
  {ball : ι → ℝ × ℝ × ℝ → M}

/-- **A regular cell system whose chart keeps the orientation** gives a cell system with the same
chart and slabs. -/
theorem IsRegularCellSystem.exists_isCellSystem
    (hr : IsRegularCellSystem G tube Ω chart slab ball) {o : Manifold.Orientation (𝓡 3) M}
    (hpos : ∀ x ∈ Ω, spaceManifoldOrientation.PreservesAt o chart x) :
    ∃ ball' : ι → ℝ × ℝ × ℝ → M, IsCellSystem o G tube Ω chart slab ball' := by
  classical
  have hmk : ∀ {f : ℝ × ℝ × ℝ → M} {S : Set (ℝ × ℝ × ℝ)}, IsOpen S → InjOn f S →
      (∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f x) →
      (∀ x ∈ S, spaceManifoldOrientation.PreservesAt o f x) →
      IsSpaceChart o f S := fun hS hi hl hp =>
    ⟨hS, fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt, hi, hp⟩
  have hslab : ∀ p, ∀ x ∈ slabDom, spaceManifoldOrientation.PreservesAt o (slab p) x := by
    intro p x hx
    have hAo : IsOpen {q ∈ slabDom | 1 < planarNorm q} :=
      isOpen_slabDom.inter (isOpen_lt continuous_const continuous_planarNorm)
    have hn : planarNorm ((2 : ℝ), (0 : ℝ), (0 : ℝ)) = 2 := by
      simp [planarNorm]
    have h2 : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ {q ∈ slabDom | 1 < planarNorm q} := by
      refine ⟨⟨?_, by norm_num, by norm_num⟩, ?_⟩ <;> rw [hn] <;> norm_num
    have hT := (hr.tube_positive p).isSpaceChart hAo
    have hmem := (hr.slab_annulus p _ h2.1 h2.2).1
    refine preservesAt_of_isPreconnected isPreconnected_slabDom (hr.slab_regular p) h2.1
      (((hpos _ hmem).comp (hT.preservesAt _ h2)
        ((hr.chart_regular _ hmem).mdifferentiableAt (by simp))
        (hT.mdifferentiableAt h2)).congr_of_eventuallyEq
        (eventually_of_mem (hAo.mem_nhds h2) fun y hy =>
          ((hr.slab_annulus p y hy.1 hy.2).2).symm)) hx
  -- a ball that reverses the orientation is turned round
  let turn : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ)))
  have hturnl : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ turn q :=
    turn.toDiffeomorph.isLocalDiffeomorph
  have hturn : ∀ q, spaceManifoldOrientation.PreservesAt (-spaceManifoldOrientation) turn q := by
    intro q
    refine (Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation
        spaceManifoldOrientation ?_).resolve_left
      (not_preservesAt_space_of_det3_neg ?_)
    · exact ((hturnl q).mfderivToContinuousLinearEquiv (by simp)).bijective
    · rw [turn.fderiv]
      simp [turn, det3]
  have hball : ∀ i, ∃ b : ℝ × ℝ × ℝ → M, Function.Injective b ∧
      (∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ b x) ∧
      (∀ x, spaceManifoldOrientation.PreservesAt o b x) ∧ range b = range (ball i) ∧
      b '' {q | spaceNorm q ≤ 1} = ball i '' {q | spaceNorm q ≤ 1} := by
    intro i
    rcases Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation o
      ((hr.ball_regular i 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨ball i, hr.ball_injective i, hr.ball_regular i, fun x => preservesAt_of_isPreconnected
        isPreconnected_univ (fun y _ => hr.ball_regular i y) (mem_univ _) h (mem_univ x), rfl, rfl⟩
    · have hall : ∀ x, spaceManifoldOrientation.PreservesAt (-o) (ball i) x := fun x =>
        preservesAt_of_isPreconnected isPreconnected_univ (fun y _ => hr.ball_regular i y)
          (mem_univ _) h (mem_univ x)
      have hl : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (ball i ∘ turn) x := fun x =>
        (hturnl x).comp (K := 𝓡 3) (P := M) (hr.ball_regular i _)
      refine ⟨ball i ∘ turn, (hr.ball_injective i).comp turn.injective, hl, fun x => ?_,
        turn.surjective.range_comp _, ?_⟩
      · have h' : (-spaceManifoldOrientation).PreservesAt o (ball i) (turn x) :=
          (hall (turn x)).of_neg_right
        exact h'.comp (hturn x) ((hr.ball_regular i _).mdifferentiableAt (by simp))
          turn.differentiableAt.mdifferentiableAt
      · ext y
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨turn q, by simpa [turn, spaceNorm] using hq, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨turn.symm q, by simpa [turn, spaceNorm] using hq, by simp⟩
  choose b hbi hbl hbo hbr hb1 using hball
  refine ⟨b, hmk hr.isOpen_kept hr.chart_injOn hr.chart_regular hpos, hr.subset_region,
    hr.core_subset, ⟨fun p => hmk isOpen_slabDom (hr.slab_injOn p) (hr.slab_regular p) (hslab p),
      hr.slab_disjoint⟩, hr.slab_annulus, hr.slab_inner, hr.tube_core,
    ⟨fun i => hmk isOpen_univ (hbi i).injOn (fun x _ => hbl i x) fun x _ => hbo i x,
      fun i i' hne => ?_⟩, fun i => hbr i ▸ hr.ball_core i, fun y => ?_⟩
  · change Disjoint (b i '' univ) (b i' '' univ)
    rw [image_univ, image_univ, hbr, hbr]
    exact hr.ball_disjoint hne
  · simpa only [hb1] using hr.covered y

end LatticeConjectures.Skein
