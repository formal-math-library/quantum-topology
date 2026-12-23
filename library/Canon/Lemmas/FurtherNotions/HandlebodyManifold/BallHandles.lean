/-
The ball with 2-handles is the 2-handlebody of a framed link.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HandleUnion

/-!
# 2-handles on the ball

If handles are glued to the closed ball of dimension four along a tube of a framed link in its
boundary, the union is the 2-handlebody of the framed link.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHandleUnion.isTwoHandlebody`: the union is the 2-handlebody.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.IsHandleUnion

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {g : B → X} {η : Fin n → ℂ × ℂ → X}
  {b : EuclideanSpace ℝ (Fin 4) → B}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {S : Knot.Tube K}

/-- The union is homeomorphic to the trace of the tube. -/
theorem exists_homeomorph [T2Space X] (hX : IsHandleUnion T g η)
    (hb : ContinuousOn b (closedBall 0 1)) (hbi : InjOn b (closedBall 0 1))
    (hbs : SurjOn b (closedBall 0 1) univ) (hST : ∀ i u (z : closedBall (0 : ℂ) 1),
      T i (u, floorPoint z) = b (Kirby.attachingMap S i (u, z))) :
    ∃ φ : Kirby.Trace (Kirby.attachingMap S) ≃ₜ X,
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        g (b p) = φ (Kirby.Trace.ball (Kirby.attachingMap S) p)) ∧
      ∀ i q, η i ((q.1 : ℂ), (q.2 : ℂ)) = φ (Kirby.Trace.handle (Kirby.attachingMap S) i q) := by
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → X :=
    Sum.elim (fun p => g (b p)) fun q => η q.1 ((q.2.1 : ℂ), (q.2.2 : ℂ))
  have hbd : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, ((q.1 : ℂ), (q.2 : ℂ)) ∈ bidisc :=
    fun q => ⟨q.1.2, q.2.2⟩
  let φ : Kirby.Trace (Kirby.attachingMap S) → X := Quot.lift F (by
    rintro _ _ ⟨i, a, z, rfl, rfl⟩
    exact (hX.eq_iff _ i _ (hbd (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, z))).2
      ⟨a, rfl, hST i a z⟩)
  have hc : Continuous φ := by
    refine (Kirby.Trace.isQuotientMap_mk _).continuous_iff.2 (Continuous.sumElim ?_ ?_)
    · exact hX.isClosedEmbedding.continuous.comp (hb.comp_continuous continuous_subtype_val
        fun p => p.2)
    · exact continuous_prod_of_discrete_left.2 fun i => (hX.continuousOn i).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) hbd
  have key : ∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) i
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1), g (b p) = η i ((q.1 : ℂ), (q.2 : ℂ)) →
        Kirby.Trace.ball (Kirby.attachingMap S) p =
          Kirby.Trace.handle (Kirby.attachingMap S) i q := by
    intro p i q e
    obtain ⟨u, hu, e'⟩ := (hX.eq_iff _ i _ (hbd q)).1 e
    change (u : ℂ) = q.1 at hu
    refine (Kirby.Trace.ball_eq_handle_iff_exists _).2 ⟨by rw [← hu, Circle.norm_coe], ?_⟩
    rw [hST] at e'
    rw [← hbi (sphere_subset_closedBall (Subtype.prop _)) p.2 e']
    exact congrArg (fun u : Circle => (Kirby.attachingMap S i (u, q.2) : EuclideanSpace ℝ (Fin 4)))
      (Circle.ext hu)
  have hi : Injective φ := by
    intro x y e
    obtain ⟨p, rfl⟩ | ⟨i, q, rfl⟩ := Kirby.Trace.exists_ball_or_handle _ x <;>
      obtain ⟨p', rfl⟩ | ⟨j, q', rfl⟩ := Kirby.Trace.exists_ball_or_handle _ y
    · exact congrArg _ (Subtype.ext (hbi p.2 p'.2 (hX.isClosedEmbedding.injective e)))
    · exact key p j q' e
    · exact (key p' i q e.symm).symm
    · obtain ⟨rfl, h⟩ := hX.handle_injective i j _ (hbd q) _ (hbd q') e
      exact congrArg _ (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
  have hs : Surjective φ := by
    intro x
    rcases hX.union_eq.ge (mem_univ x) with ⟨y, rfl⟩ | h
    · obtain ⟨p, hp, rfl⟩ := hbs (mem_univ y)
      exact ⟨Kirby.Trace.ball _ ⟨p, hp⟩, rfl⟩
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      exact ⟨Kirby.Trace.handle _ i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), rfl⟩
  have : CompactSpace (Kirby.Trace (Kirby.attachingMap S)) := ⟨by
    rw [← (Kirby.Trace.surjective_mk (Kirby.attachingMap S)).range_eq]
    exact isCompact_range (Kirby.Trace.continuous_mk _)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hi, hs⟩) hc, fun _ => rfl,
    fun _ _ => rfl⟩

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- The corners are at the boundary tori of the tube. -/
theorem notMem_cornerTori (hbi : InjOn b (closedBall 0 1))
    (hST : ∀ i u (z : closedBall (0 : ℂ) 1),
      T i (u, floorPoint z) = b (Kirby.attachingMap S i (u, z)))
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1)
    (hpt : p ∉ ⋃ i, Subtype.val '' S.boundaryTorus i) : b p ∉ cornerTori T := by
  rintro ⟨i, u, y, h0, h1, e⟩
  have hz : ‖(⟨y.1 1, y.1 2⟩ : ℂ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    have h2 := EuclideanSpace.real_norm_sq_eq y.1
    rw [h1, Fin.sum_univ_three, h0] at h2
    linarith
  have hy : floorPoint ⟨y.1 1, y.1 2⟩ = y := Subtype.ext (by
    ext j
    fin_cases j
    exacts [h0.symm, rfl, rfl])
  have e' := hST i u ⟨⟨y.1 1, y.1 2⟩, mem_closedBall_zero_iff.2 hz.le⟩
  rw [hy, e] at e'
  exact hpt (mem_iUnion.2 ⟨i, _, ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩,
    (hbi hp (sphere_subset_closedBall (Subtype.prop _)) e').symm⟩)

/-- **The ball with handles is a 2-handlebody**: if `B` is the closed ball and the half tubes lie
over a tube of the framed link `L` in its boundary, then `X` is the 2-handlebody of `L`. -/
theorem isTwoHandlebody [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) 1 B]
    [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) B}
    {oX : Manifold.Orientation (𝓡∂ 4) X} (hX : IsHandleUnion T g η)
    (ho : ∀ x ∉ cornerTori T, o.PreservesAt oX g x)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) b (closedBall 0 1) p)
    (hbi : InjOn b (closedBall 0 1)) (hbs : SurjOn b (closedBall 0 1) univ)
    (hbo : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o b p)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {S : Knot.Tube L.toLink} (hS : ∀ i, (S.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hST : ∀ i u (z : closedBall (0 : ℂ) 1),
      T i (u, floorPoint z) = b (Kirby.attachingMap S i (u, z))) :
    Kirby.IsTwoHandlebody L X oX := by
  obtain ⟨φ, hφ, hφ'⟩ := hX.exists_homeomorph (fun p hp => (hb p hp).1.continuousWithinAt) hbi hbs
    hST
  refine ⟨inferInstance, S, hS, φ, g ∘ b, η, hφ, hφ', fun p hp => ?_, fun i q hq =>
    hX.handle_isLocalDiffeomorphWithinAt i q hq.1 fun h => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, fun p hp => ?_⟩
  · obtain ⟨h1, A, hA, hAb⟩ := hb p hp.1
    have hc := notMem_cornerTori hbi hST hp.1 hp.2
    have hg := hX.contMDiffAt _ hc
    exact ⟨hg.comp_contMDiffWithinAt p h1, _,
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p hA,
      (hX.bijective_mfderiv _ hc).comp hAb⟩
  · have hc := notMem_cornerTori hbi hST (ball_subset_closedBall hp) fun h => by
      obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 h
      have := mem_ball_zero_iff.1 hp
      rw [← hx, mem_sphere_zero_iff_norm.1 x.2] at this
      exact lt_irrefl _ this
    exact (ho _ hc).comp (hbo p hp) ((hX.contMDiffAt _ hc).mdifferentiableAt (by simp))
      (((hb p (ball_subset_closedBall hp)).1.contMDiffAt (mem_of_superset
        (isOpen_ball.mem_nhds hp) ball_subset_closedBall)).mdifferentiableAt (by simp))

end FurtherNotions.RelativeHandlebody.IsHandleUnion

end
