/-
Every framed link in the 3-sphere has a 2-handlebody with smooth corners.
-/
import Canon.Lemmas.Kirby.DualHandles.TubeCollar
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Trace
import Canon.Lemmas.Kirby.TraceBoundary

/-!
# Existence of 2-handlebodies with smooth corners

Take a tube of the link with the given framings, and a collar of the handle along each of its
components: the manifold glued along the collars is a 2-handlebody of the framed link.

## Main results

* `Kirby.exists_isSmoothTwoHandlebody`: every framed link has a 2-handlebody with smooth corners.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

namespace DualHandles

/-- The collars along different components of a tube are disjoint. -/
theorem eq_of_tubeCollar_eq (T : Knot.Tube K) {i j : Fin n} {x y : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ tubeDomain) (hy : y ∈ tubeDomain) (e : tubeCollar T i x = tubeCollar T j y) :
    i = j := by
  obtain ⟨-, h2, -⟩ := norm_toHandle_ringCoord hx
  obtain ⟨-, h2', -⟩ := norm_toHandle_ringCoord hy
  have hn := congrArg norm e
  rw [tubeCollar, tubeCollar, norm_collarMap T i h2.le, norm_collarMap T j h2'.le] at hn
  rw [tubeCollar, tubeCollar, collarMap, collarMap, ← hn] at e
  exact (T.injective (Subtype.ext (smul_right_injective _ (by linarith) e))).1

/-- Up to reflections of its discs every tube of a link gives disjoint collars. -/
theorem exists_areDisjoint (T : Knot.Tube K) : ∃ (c : Fin n → Bool) (J : Fin n → RingCollar),
    AreDisjoint J ∧ ∀ i (t : ℝ) (p : ℂ),
      J i (lowPoint ((Circle.exp t : ℂ), p)) = T.conjOn c i (t, p) := by
  choose c J hJ using fun i => exists_ringCollar T i
  have h : ∀ i x, J i x = tubeCollar (T.conjOn c) i x := fun i x => hJ i x
  refine ⟨c, J, fun i j x hx y hy e => ?_, fun i t p => (h i _).trans (tubeCollar_lowPoint _ i t p)⟩
  rw [h, h] at e
  exact eq_of_tubeCollar_eq _ (nearRing_subset_tubeDomain hx) (nearRing_subset_tubeDomain hy) e

end DualHandles

open DualHandles in
/-- The ball is the 2-handlebody of the link without components. -/
theorem exists_isSmoothTwoHandlebodyData_of_isEmpty
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T : Knot.Tube K) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (h : Fin 0 → EuclideanSpace ℝ (Fin 4) → W), IsSmoothTwoHandlebodyData o T φ g h := by
  classical
  let J : Fin 0 → RingCollar := fun i => i.elim0
  have hmem : ∀ p, p ∈ farRegion J ↔ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p => by
    simp [farRegion, cuts]
  let g : EuclideanSpace ℝ (Fin 4) → farRegion J := fun p =>
    if h : p ∈ farRegion J then ⟨p, h⟩ else ⟨0, (hmem 0).2 (mem_closedBall_self zero_le_one)⟩
  have hg : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (g p : EuclideanSpace ℝ (Fin 4)) = p := fun p hp => by
    simp only [g, dif_pos ((hmem p).2 hp)]
  have hB := Manifold.DomainChart.contMDiff_val (exists_domainChart_farRegion J)
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves
    (Manifold.Orientation.euclidean 4) (hB.of_le (by simp))
    (Manifold.DomainChart.bijective_mfderiv_val (exists_domainChart_farRegion J) rfl)
  have hud : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
  have hd : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) p := fun p hp =>
    isLocalDiffeomorphWithinAt_of_factor (exists_domainChart_farRegion J)
      finrank_euclideanSpace_fin (ι := id)
      (fun x => (Diffeomorph.refl (𝓡∂ 4) (farRegion J) ∞).isLocalDiffeomorph x)
      (G := g) (F := id) (hud p hp) .rfl rfl (by
        filter_upwards [self_mem_nhdsWithin] with x hx using hg x hx) (hg p hp) contDiffAt_id (by
        rw [fderiv_id]
        exact fun v w e => e)
  refine ⟨farRegion J, inferInstance, inferInstance, inferInstance, o,
    (Trace.emptyHomeomorph (attachingMap T)).trans (Homeomorph.setCongr (Set.ext hmem).symm), g,
    fun i => i.elim0, ⟨fun p => Subtype.ext ?_, fun i => i.elim0, fun p hp => hd p hp.1,
      fun i => i.elim0, fun p hp => ?_⟩, hd, fun i => i.elim0⟩
  · rw [hg p p.2]
    exact congrArg Subtype.val (Trace.emptyHomeomorph_ball (attachingMap T) p).symm
  · have hn : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 p :=
      mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (ho _) ?_
      (hB.mdifferentiableAt (by simp))
      (((hd p (ball_subset_closedBall hp)).1.contMDiffAt hn).mdifferentiableAt (by simp))
    refine (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
    filter_upwards [hn] with x hx using (hg x hx).symm

/-- Up to reflections of its discs every tube of a link has a 2-handlebody with smooth corners. -/
theorem exists_isSmoothTwoHandlebodyData_conjOn (T : Knot.Tube K) :
    ∃ (c : Fin n → Bool) (W : Type) (_ : TopologicalSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W) (φ : Trace (attachingMap (T.conjOn c)) ≃ₜ W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (h : Fin n → EuclideanSpace ℝ (Fin 4) → W),
      IsSmoothTwoHandlebodyData o (T.conjOn c) φ g h := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨fun _ => false, exists_isSmoothTwoHandlebodyData_of_isEmpty _⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨c, J, hJ, hT⟩ := DualHandles.exists_areDisjoint T
  obtain ⟨o, φ, h⟩ := DualHandles.exists_isSmoothTwoHandlebodyData hJ (T.conjOn c)
    fun i t p _ => hT i t p
  exact ⟨c, _, inferInstance, inferInstance, inferInstance, o, φ, _, _, h⟩

/-- **Every framed link in the 3-sphere has a 2-handlebody with smooth corners.** -/
theorem exists_isSmoothTwoHandlebody
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W),
      IsSmoothTwoHandlebody L W o := by
  obtain ⟨T, -, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨c, W, _, _, _, o, φ, g, h, hd⟩ := exists_isSmoothTwoHandlebodyData_conjOn T
  exact ⟨W, _, _, ‹_›, o, ‹_›, T.conjOn c, fun i => by rw [T.corePair_conjOn]; exact hlk i, φ, g, h,
    hd⟩

end Kirby

end
