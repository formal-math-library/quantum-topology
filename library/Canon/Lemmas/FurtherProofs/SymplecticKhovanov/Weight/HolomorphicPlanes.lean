/-
Structures on the total space for which the coordinates of the planes are holomorphic.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneBox
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Holomorphic coordinates of the planes

The structures on the total space of the discs with poles may be sheared over all of the base.  What
bounds their discs in the planes is only that the coordinate of each plane is holomorphic for them
where it is large.  A structure has this property where it is not sheared, if the structures on the
fibres have it.

## Main results

* `SeidelSmith.IsHolomorphicFunction.differentiableAt_diskExtension`: the functions along discs.
* `SeidelSmith.IsSheared.isHolomorphicFunction_plane`: structures without shears.
* `SymplecticKhovanov.norm_plane_le_of_isHolomorphicFunction`: the bounds in the planes.
-/

open FloerAnalysis HeegaardFloer Metric SeidelSmith Set SymplecticKhovanov
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

/-- Along a holomorphic disc the function is holomorphic. -/
theorem IsHolomorphicFunction.differentiableAt_diskExtension {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {O : Set X} {f : X → ℂ} {u : C(closedBall (0 : ℂ) 1, X)} (hf : IsHolomorphicFunction J O f)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hO : diskExtension u z ∈ O) : DifferentiableAt ℂ (fun z => f (diskExtension u z)) z := by
  have h1 := (hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hO)).mdifferentiableAt (by simp)
  have h2 := (hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have h3 := (h1.hasMFDerivAt.comp z h2.hasMFDerivAt).hasFDerivAt
  refine (h3.complexOfReal_hasFDerivAt ?_).differentiableAt
  refine (congrArg (derivAt f (diskExtension u z)) (hu.2 z hz)).trans ?_
  exact hf.holomorphic _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hO _

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n N : ℕ} {P B : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] in
/-- The coordinate of a plane is smooth. -/
theorem contMDiff_plane (k : Fin N) :
    ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, ℂ) ∞ fun p : P × (Fin N → ℂ) => p.2 k :=
  contMDiff_pi_space.1 (contMDiff_snd.comp contMDiff_ofJoined) k

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] in
/-- The derivative of the coordinate of a plane. -/
theorem derivAt_plane (p : P × (Fin N → ℂ)) (k : Fin N) (v : Fin (d + N) → ℂ) :
    derivAt (fun p : P × (Fin N → ℂ) => p.2 k) p v = ((joinEquiv d N).symm v).2 k := by
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d N).surjective v
  refine (derivAt_comp_snd (f := fun x : Fin N → ℂ => x k) a t
    (differentiableAt_apply k _).mdifferentiableAt).trans ?_
  refine (congrArg (fun L : (Fin N → ℂ) →L[ℝ] ℂ => L t) (mfderiv_eq_fderiv.trans
    (hasFDerivAt_apply k p.2).fderiv)).trans ?_
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.proj_apply]

/-- Where a structure is not sheared, the coordinate of a plane is holomorphic for it, if it is so
for the structures on the fibres. -/
theorem IsSheared.isHolomorphicFunction_plane
    {J : B → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (P × (Fin N → ℂ))}
    {O : Set ((P × (Fin N → ℂ)) × B)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + n) → ℂ) ((P × (Fin N → ℂ)) × B)}
    (hA : IsSheared J O A) {S : Set ℂ} (hS : IsOpen S) (hJ : ∀ ζ, CoversPlanes S (J ζ)) {k : Fin N}
    (hO : ∀ p ∈ O, p.1.2 k ∉ S) :
    IsHolomorphicFunction (d := d + N + n) A {p | p.1.2 k ∈ S} fun p => p.1.2 k where
  isOpen := hS.preimage ((continuous_apply k).comp (continuous_snd.comp continuous_fst))
  contMDiffOn := ((contMDiff_plane k).comp (contMDiff_fst.comp contMDiff_ofJoined)).contMDiffOn
  holomorphic s hs p hp v := by
    have h1 (a : Fin (d + N) → ℂ) (t : Fin n → ℂ) : derivAt (fun p : (P × (Fin N → ℂ)) × B =>
        p.1.2 k) p (joinEquiv (d + N) n (a, t)) = ((joinEquiv d N).symm a).2 k :=
      (derivAt_comp_fst (f := fun q : P × (Fin N → ℂ) => q.2 k) a t
        ((contMDiff_plane k).mdifferentiableAt (by simp))).trans (derivAt_plane p.1 k a)
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv (d + N) n).surjective v
    refine (congrArg (derivAt (fun p : (P × (Fin N → ℂ)) × B => p.1.2 k) p)
      ((congrArg (fun T => T (joinEquiv (d + N) n (a, t))) (hA.eq_product s hs p fun h =>
        hO p h hp)).trans (shearedMap_joinEquiv _ 0 a t))).trans ?_
    rw [zero_apply, add_zero]
    exact (h1 _ _).trans ((hJ _ s hs _ k hp a).trans (congrArg (Complex.I * ·) (h1 a t).symm))

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P]
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((P × (Fin N → ℂ)) × PlanePair)}
  {L V : Set (P × (Fin N → ℂ))} {x y : (P × (Fin N → ℂ)) × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, (P × (Fin N → ℂ)) × PlanePair)} {ρ : ℝ}

/-- **The bounds in the planes** hold for all discs, whatever they do in the first factor and
wherever the structures are sheared, if the coordinates of the planes are holomorphic where they are
large. -/
theorem norm_plane_le_of_isHolomorphicFunction
    (hA : ∀ k, IsHolomorphicFunction (d := d + N + (1 + 1)) A {p | ρ < ‖p.1.2 k‖} fun p => p.1.2 k)
    (hρ : 5 ≤ ρ) (hL : ∀ p ∈ L, p.2 ∈ antidiagonal N)
    (hV : ∀ p ∈ V, ∀ k, p.2 k ∈ diagonalShift 1 '' cross)
    (hu : IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u)
    (z : closedBall (0 : ℂ) 1) (k : Fin N) : ‖(u z).1.2 k‖ ≤ ρ := by
  have he : diskExtension (fibrePart u) = fun z => (diskExtension u z).1 :=
    funext fun z => MaslovTransport.diskExtension_comp _ u z
  refine norm_plane_le (v := fibrePart u) (k := k) (fun z hz hk => ?_) hρ (fun w hw => ?_)
    ⟨⟨-Complex.I, by simp⟩, ?_⟩ z
  · rw [he] at hk ⊢
    exact (hA k).differentiableAt_diskExtension hu.isHolomorphicDisk hz hk
  · rcases le_total 0 (w : ℂ).re with h | h
    · exact .inl (hL _ (hu.isWhitneyDisk.2.2.1 w hw h).1 k)
    · obtain ⟨m, hm, hmu⟩ := (hu.isWhitneyDisk.2.2.2 w hw h).2.2
      exact .inr ⟨1, right_mem_Icc.2 zero_le_one, hV _ (hmu ▸ hm : (u w).1 ∈ V) k⟩
  · obtain ⟨m, hm, hmx⟩ := hu.left_mem.2.2.2
    change ‖(u _).1.2 k‖ ≤ ρ
    rw [hu.isWhitneyDisk.1 _ rfl]
    exact (norm_le_of_mem_cross (hL _ hu.left_mem.1.1 k) (hV _ (hmx ▸ hm) k)).trans
      ((by norm_num : (3 : ℝ) ≤ 5).trans hρ)

end SymplecticKhovanov
