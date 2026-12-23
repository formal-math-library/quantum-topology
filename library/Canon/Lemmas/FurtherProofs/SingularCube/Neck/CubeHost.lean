/-
The links of a cube as hosts of the changes in one of its balls.
-/
import Canon.Lemmas.Manifold.ComplementCurvesBalls
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ConeOrientation
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ArcTube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.SliceHost
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TongueEnd
import Canon.Lemmas.FurtherProofs.SingularCube.Realization
import Canon.Lemmas.Knot.SaddleCobordism.TurnedBall

/-!
# The links of a cube are hosts

A solid torus goes round the component of the links on which their arc ends.  It reaches each ball
of the cube by a tongue.  So the links of the cube are hosts of the changes in this ball.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.exists_isTongueEnd`: the place of the changes.
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isHost`: the links are hosts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold OrbifoldSpace SingularInstanton

variable {N : ℕ} (X : SaddleCube N)

/-- The links of a cube lie on finitely many curves. -/
theorem SaddleCube.iUnion_carrier_subset : (⋃ v, (X.link v).link.carrier) ⊆
    ⋃ i : Σ v, Fin (X.size v), (X.link i.1).link i.2 '' univ := fun y hy => by
  obtain ⟨v, hv⟩ := mem_iUnion.1 hy
  obtain ⟨i, t, h⟩ := Knot.Link.mem_carrier.1 hv
  exact mem_iUnion.2 ⟨⟨v, i⟩, t, mem_univ t, h⟩

variable {X} in
/-- In the shells round the changes the links lie off the axis of each turned ball. -/
theorem SaddleCube.sq_le_of_ball_mem {k : Fin N} {c : ZMod 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : 1 ≤ ‖q‖) (hq' : ‖q‖ ≤ 2)
    (h : X.ball k (Knot.saddleTurn c q) ∈ ⋃ v, (X.link v).link.carrier) :
    q 1 ^ 2 ≤ q 0 ^ 2 + q 2 ^ 2 := by
  obtain ⟨v, hv⟩ := mem_iUnion.1 h
  have h1 := (ballEquation_eq_zero_iff_ray (by
    simp only [LinearIsometryEquiv.norm_map]
    nlinarith)).1 ((X.isSaddleCube.mem_iff v k (by rwa [LinearIsometryEquiv.norm_map])).1 hv)
  rw [← isRayPoint_saddleTurn (v k), LinearIsometryEquiv.apply_symm_apply,
    isRayPoint_saddleTurn] at h1
  exact h1.1.le.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The turned balls are embedded. -/
theorem SaddleCube.injOn_ball_saddleTurn (k : Fin N) (c : ZMod 3) :
    InjOn (X.ball k ∘ Knot.saddleTurn c) (closedBall 0 2) :=
  (X.isSaddleCube.injOn k).comp (Knot.saddleTurn c).injective.injOn fun q hq => by
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]

/-- The turns do not change the images of round balls. -/
theorem SaddleCube.image_ball_saddleTurn (k : Fin N) (c : ZMod 3) (r : ℝ) :
    X.ball k ∘ Knot.saddleTurn c '' closedBall 0 r = X.ball k '' closedBall 0 r := by
  rw [image_comp, LinearIsometryEquiv.image_closedBall, map_zero]

/-- **The place of the changes** in the ball `k` of a cube.  It is the same for all links. -/
theorem SaddleCube.exists_isTongueEnd {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : X.IsRing G τ) (k : Fin N)
    (c : ZMod 3) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Ψ r, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧
      Injective Ψ ∧ ((Orientation.euclidean 3).Preserves (sphereOrientation 3)
        fun p => Ψ (tonguePoint 1 p)) ∧ (∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x = τ x) ∧
      IsTongueEnd (X.ball k ∘ Knot.saddleTurn c) ε m Ψ r ∧
      (∀ v, ∀ x ∈ place ε m, Ψ x ∈ (X.link v).link.carrier →
        x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m) ∧
      ∀ l ≠ k, Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2)) := by
  have hX := X.isSaddleCube
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hle : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  -- the arc and the other balls
  set A := (X.link 0).arc '' Icc 0 1
  set K := ⋃ l : {l // l ≠ k}, X.ball l '' closedBall 0 (3 / 2)
  have hA : IsClosed A := (isCompact_Icc.image (X.link 0).contMDiff_arc.continuous).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite fun l =>
    ((isCompact_closedBall 0 _).image (hX.isLocalDiffeomorph l).contMDiff.continuous).isClosed
  have hAK : Disjoint A K := disjoint_iUnion_right.2 fun l =>
    (X.disjoint_arc 0 l).mono_right (image_mono hle)
  have hτK : Disjoint (range τ) K := disjoint_iUnion_right.2 fun l =>
    (hτ.disjoint_ball l).mono_right (image_mono hle)
  have hτC (x : Circle × ℂ) : τ x ∈ A ∪ K ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r :=
    (or_iff_left (disjoint_left.1 hτK (mem_range_self x))).trans (hτ.mem_arc_iff 0 x)
  have hW : IsPreconnected (A ∪ K ∪ range fun a => τ (a, 0))ᶜ := by
    rw [union_right_comm]
    refine isPreconnected_compl_curves_balls (c := ![(X.link 0).arc, fun t => τ (Circle.exp t, 0)])
      (D := fun _ => univ) (fun _ => isOpen_univ) (fun i => ?_) ?_
      (fun l : {l // l ≠ k} => hX.isLocalDiffeomorph l) (fun l => hX.injOn l)
      (fun l l' h => hX.disjoint (Subtype.val_injective.ne h)) (by norm_num)
    · fin_cases i
      exacts [(X.link 0).contMDiff_arc.contMDiffOn, (hτ.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_circleExp.prodMk contMDiff_const)).contMDiffOn]
    · refine union_subset ((image_mono (subset_univ _)).trans
        (subset_iUnion_of_subset 0 subset_rfl)) (subset_iUnion_of_subset 1 ?_)
      rintro _ ⟨a, rfl⟩
      exact ⟨Complex.arg a, mem_univ _, by simp⟩
  -- the links
  have hτΓ (x : Circle × ℂ) : (τ x ∈ ⋃ v, (X.link v).link.carrier) ↔ x.2 = 0 :=
    mem_iUnion.trans ((exists_congr fun v => hτ.mem_carrier_iff v x).trans (exists_const _))
  -- the turned ball
  have hB := Skein.IsOrientedBall.comp_saddleTurn (X.isOrientedBall k) c
  have hBC : Disjoint (X.ball k ∘ Knot.saddleTurn c '' closedBall 0 2) (A ∪ K) := by
    rw [X.image_ball_saddleTurn]
    exact disjoint_union_right.2 ⟨(X.disjoint_arc 0 k).symm, disjoint_iUnion_right.2 fun l =>
      (hX.disjoint l.2.symm).mono_right (image_mono hle)⟩
  obtain ⟨ε₀, hε₀, H⟩ := SingularCube.exists_isTongueEnd (sphereOrientation 3)
    (isClosed_iUnion_of_finite fun v => (X.link v).link.isClosed_carrier)
    (c := fun i : Σ v, Fin (X.size v) => (X.link i.1).link i.2) (D := fun _ => univ)
    (fun _ => isOpen_univ) (fun i => ((X.link i.1).link.contMDiff i.2).contMDiffOn)
    X.iUnion_carrier_subset
    (hA.union hK) hτ.isLocalDiffeomorph hτ.injective hτ.preserves hτΓ hτC
    (Skein.isLocalDiffeomorph_of_preserves hB.1 hB.2.1)
    (X.injOn_ball_saddleTurn k c) hB.2.1 hBC
    (by rw [X.image_ball_saddleTurn]; exact (hτ.disjoint_ball k).symm)
    (fun _ => SaddleCube.sq_le_of_ball_mem) hW hm
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, r, hΨ, hΨi, hΨo, hΨτ, hΨC, hr, hΨΓ⟩ := H ε hε hε'
  refine ⟨Ψ, r, hΨ, hΨi, hΨo, hΨτ, hr, fun v x hx h => hΨΓ x hx (mem_iUnion.2 ⟨v, h⟩), fun l hl =>
    disjoint_iUnion_right.1 (disjoint_range_of_mem_iff hA hK hAK hΨ.contMDiff.continuous hτC hΨC ?_)
      ⟨l, hl⟩⟩
  rw [hΨτ.self_of_nhdsSet (1, 0) (by simp)]
  exact (hτ.mem_arc_iff 0 _).2 ⟨rfl, 0, le_rfl, by simp⟩

variable {n : ℕ} {X} (R : X.Realization n)

/-- **The links of a cube are hosts** of the changes in the ball `k`.  The place of the changes is
the same for all links, and its solid torus may be given. -/
theorem SaddleCube.Realization.exists_isHost
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : X.IsRing R.ground τ)
    (k : Fin N) (c : ZMod 3) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Ψ r,
      (∀ v, IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε m Ψ) ∧
        (∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x = τ x) ∧
        IsTongueEnd (X.ball k ∘ Knot.saddleTurn c) ε m Ψ r ∧
        ∀ l ≠ k, Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2)) := by
  obtain ⟨ε₀, hε₀, H⟩ := X.exists_isTongueEnd hτ k c hm
  obtain ⟨j, hj, hjτ, hjF⟩ := hτ.exists_isHopfAlong
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, r, hΨ, hΨi, hΨo, hΨτ, hr, hΨX, hΨB⟩ := H ε hε hε'
  have hτo {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
      (ho : (Orientation.euclidean 3).Preserves o (tonguePoint 1)) :
      o.Preserves (sphereOrientation 3) τ := fun x => by
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => hτ.isLocalDiffeomorph x) (mem_univ (tonguePoint 1 0))
      (.of_comp_right (ho 0) (hτ.preserves 0)
        (hτ.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
        (contMDiff_tonguePoint.mdifferentiable (by simp) _)) (mem_univ x)
  refine ⟨Ψ, r, fun v => ?_, hΨτ, hr, hΨB⟩
  rw [← R.base_ground]
  refine (R.isSlice v).isHost hΨ hΨi ⟨sphereOrientation 3, ?_, hΨo⟩ (hΨX v) (fun p hp h => ?_) ?_
    (fun x hx => ?_) fun o ho => hjF o (hτo ho)
  · rw [R.base_ground]
    exact ⟨finrank_euclideanSpace_fin, frameSign_quatFrame _⟩
  · refine disjoint_left.1 (R.disjoint_region k) (subset_closure (R.ground.core_subset h)) ?_
    rw [hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)]
    refine mem_image_of_mem (X.ball k) ?_
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    linarith [hr.norm_lt p]
  · filter_upwards [hΨτ] with x hx using ⟨hj ▸ mem_univ x, (hjτ x).trans hx.symm⟩
  · rw [hΨτ.self_of_nhdsSet x hx]
    exact hτ.mem_region hx

end FurtherProofs.SingularCube
