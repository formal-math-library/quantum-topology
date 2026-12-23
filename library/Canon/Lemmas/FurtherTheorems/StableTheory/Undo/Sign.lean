/-
The orientations of the two balls at the ends of a tube.
-/
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Manifold.DiscreteProd
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Join

/-!
# The two ends of a tube

Two balls whose points off the centres are those of a tube `S³ × ℝ`, one of them on the positive
and the other one on the negative side, have opposite orientations.

## Main results

* `FurtherTheorems.StableTheory.preservesAt_neg_of_ends`: the statement for a tube.
* `FurtherTheorems.StableTheory.preservesAt_neg_joinRay`: the poles of the four-sphere.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- Euclidean space. -/
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The unit sphere. -/
private abbrev S (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The dimension of Euclidean space. -/
private instance (k : ℕ) : Fact (Module.finrank ℝ (E (k + 1)) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- **The two ends of a tube have opposite orientations**: if `t` and `t'` follow the tube `G` on
its two sides, and `t` preserves the orientation, then `t'` reverses it. -/
theorem preservesAt_neg_of_ends {o' : Manifold.Orientation I M} {G : S 3 × E 1 → M}
    (hG : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) I ∞ G) {t t' : E 4 → M} {P : E 4 → S 3 × E 1}
    {x : E 4} (hP : MDifferentiableAt (𝓡 4) ((𝓡 3).prod (𝓡 1)) P x) (ht : t =ᶠ[𝓝 x] G ∘ P)
    (ht' : t' =ᶠ[𝓝 x] fun y => G ((P y).1, -(P y).2)) {o : Manifold.Orientation (𝓡 4) (E 4)}
    (h : o.PreservesAt o' t x) : o.PreservesAt (-o') t' x := by
  have : ConnectedSpace (S 3) := Manifold.connectedSpace_sphere 3
  let N : S 3 × E 1 → S 3 × E 1 := Prod.map id fun y => -y
  have hNd : MDifferentiable ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) N :=
    mdifferentiable_id.prodMap (contDiff_neg.contMDiff.mdifferentiable one_ne_zero)
  let oS := (Manifold.sphereOrientation 3).prod (Manifold.Orientation.euclidean 1)
  have hN : oS.Preserves (-oS) N := fun p => by
    have h1 := Manifold.Orientation.euclidean_one_preservesAt_neg_affine_of_neg 0
      (b := -1) (by norm_num) p.2
    simp only [zero_add, neg_smul, one_smul] at h1
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) h1
      mdifferentiableAt_id (contDiff_neg.contMDiff.mdifferentiable one_ne_zero _)
  have key : ∀ oG : Manifold.Orientation ((𝓡 3).prod (𝓡 1)) (S 3 × E 1), oG.Preserves o' G →
      oG.Preserves (-oG) N → o.PreservesAt (-o') t' x := fun oG h1 h2 => by
    have hGd : ∀ p, MDifferentiableAt ((𝓡 3).prod (𝓡 1)) I G p := fun p =>
      (hG p).contMDiffAt.mdifferentiableAt (by simp)
    have h3 := Manifold.Orientation.PreservesAt.of_comp_left (h1 (P x))
      (h.congr_of_eventuallyEq ht) (hGd _) hP
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := G ∘ N ∘ P) ?_ ht'.symm
    exact ((h1 _).neg_neg).comp ((h2 _).comp h3 (hNd _) hP) (hGd _) ((hNd _).comp x hP)
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg oS o' (n := ∞) (by simp)
    isPreconnected_univ fun p _ => hG p with h1 | h1
  · exact key oS (fun p => h1 p (mem_univ p)) hN
  · exact key (-oS) (fun p => (h1 p (mem_univ p)).of_neg_right) fun p => (hN p).neg_neg

/-- The coordinates about a pole are a local diffeomorphism. -/
theorem isLocalDiffeomorph_joinRay_pole (L : (E 1 × E 4) ≃L[ℝ] E 5) (u : S 0) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fun x => joinRay L (u, x) := fun x => by
  have : DiscreteTopology (S 0) := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (Manifold.isLocalDiffeomorphAt_mk_discrete u x)
    ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph _))
    (isLocalDiffeomorph_joinRay (L := (ContinuousLinearEquiv.prodComm ℝ (E 4) (E 1)).trans L) _)

/-- The direction of a vector and a function of its length are differentiable. -/
theorem mdifferentiableAt_polar {x : E 4} (hx : x ≠ 0) {ρ : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ ‖x‖)
    (a : E 1) : MDifferentiableAt (𝓡 4) ((𝓡 3).prod (𝓡 1))
      (fun y : E 4 => (Schoenflies.sphereRetraction 3 y, ρ ‖y‖ • a)) x := by
  refine ((Manifold.contMDiffAt_sphereRetraction hx).mdifferentiableAt (by simp)).prodMk ?_
  exact ((hρ.comp x ((contDiffAt_norm ℝ hx (n := 1)).differentiableAt (by simp))).smul_const
    a).mdifferentiableAt

/-- **The two poles of the four-sphere**: the coordinates about them have opposite orientations. -/
theorem preservesAt_neg_joinRay {L : (E 1 × E 4) ≃L[ℝ] E 5} {a : S 0}
    {o : Manifold.Orientation (𝓡 4) (E 4)} {o' : Manifold.Orientation (𝓡 4) (S 4)}
    (h : o.Preserves o' fun x => joinRay L (a, x)) :
    o.Preserves (-o') fun x => joinRay L (-a, x) := by
  let x : E 4 := EuclideanSpace.single 0 1
  have hx : x ≠ 0 := by simp [x]
  refine Manifold.Orientation.preserves_of_connected (isLocalDiffeomorph_joinRay_pole L (-a))
    (x₀ := x) ?_
  have hG : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞
      fun p : S 3 × E 1 => joinRay L (p.2, p.1) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph p)
      (isLocalDiffeomorph_joinRay (L := L) _)
  have key : ∀ u : S 0, ∀ᶠ y in 𝓝 x, joinRay L (u, y) =
      joinRay L (‖y‖⁻¹ • (u : E 1), Schoenflies.sphereRetraction 3 y) := fun u => by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [Schoenflies.coe_sphereRetraction hy, joinRay_smul (inv_pos.2 (norm_pos_iff.2 hy))]
  refine preservesAt_neg_of_ends hG (mdifferentiableAt_polar hx (ρ := fun r => r⁻¹)
    (differentiableAt_inv (norm_ne_zero_iff.2 hx)) (a : E 1)) (key a) ?_ (h x)
  filter_upwards [key (-a)] with y hy
  rw [← smul_neg]
  exact hy

end FurtherTheorems.StableTheory

end
