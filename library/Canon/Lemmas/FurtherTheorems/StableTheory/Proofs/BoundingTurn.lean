/-
Sums of a four-manifold in which a turn bounds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even

/-!
# Sums of a four-manifold in which a turn bounds

If a turn of a frame is contractible among the frames of a connected closed four-manifold, the
tube of a small circle is carried to its twist by an isotopy, so the two surgeries on the circle
agree: the sum with `S² × S²` is the one with the two projective planes.  Two such manifolds with
one sum with planes are therefore stably diffeomorphic, if the planes are equal in number.

## Main results

* `FurtherTheorems.StableTheory.turnBounds_of_isEmpty_spinStructure`: turns bound if the universal
  covering has no spin structure.
* `FurtherTheorems.StableTheory.planesSum_of_turnBounds`: the two sums agree.
* `FurtherTheorems.StableTheory.isStablyDiffeomorphic_of_turnBounds`: the stable diffeomorphism.
-/

open Set Function
open HandleCalculus HandleCalculus.Wall
open BordismB (IsInteriorSum IsSphereProductSum IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {Z W Z' W' : ClosedFour} {x : Z.carrier} {x' : Z'.carrier}

/-- Turns bound at all points of a connected manifold if they do at one. -/
theorem turnBounds_univ [ConnectedSpace Z.carrier] (h : TurnBounds univ x) (y : Z.carrier) :
    TurnBounds univ y := by
  obtain ⟨e, -, K, -⟩ := h
  obtain ⟨q, hq⟩ := Manifold.OrientedFrameBundle.exists_proj_eq Z.orientation (by simp) y
  obtain ⟨γ⟩ := Manifold.OrientedFrameBundle.joined q e
  have h₁ : (Manifold.OrientedFrameBundle.rotationLoop q ⟨0, by simp⟩ ⟨1, by simp⟩
      (by simp [Fin.ext_iff])).Homotopic (ContinuousMap.const Circle e) :=
    .trans ⟨⟨⟨fun y => Manifold.OrientedFrameBundle.rotationLoop (γ y.1) ⟨0, by simp⟩ ⟨1, by simp⟩
      (by simp [Fin.ext_iff]) y.2, continuous_rotationLoop γ.continuous _ _ _⟩,
      fun z => by simp, fun z => by simp⟩⟩ ⟨K⟩
  obtain ⟨K'⟩ := h₁.trans (ContinuousMap.homotopic_const_iff.2 ⟨γ.symm⟩)
  exact ⟨q, hq, K', fun _ => trivial⟩

/-- **Coverings without spin structure**: a turn bounds in a manifold if some simply connected
manifold without spin structure is mapped to it by an orientation-preserving map, such as its
universal covering. -/
theorem turnBounds_of_isEmpty_spinStructure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {U : Type} [TopologicalSpace U]
    [ChartedSpace H U] [IsManifold I 1 U] [SimplyConnectedSpace U] {o : Manifold.Orientation I U}
    (hE : Module.finrank ℝ E = 4) (e : Manifold.OrientedFrameBundle o)
    [IsEmpty (Manifold.SpinStructureB o e)] {p : U → Z.carrier} (hp : ContMDiff I (𝓡∂ 4) 1 p)
    (hpo : o.Preserves Z.orientation p) :
    TurnBounds univ (p (Manifold.OrientedFrameBundle.proj e)) := by
  have hE' : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp [hE]
  obtain ⟨K⟩ := rotationLoop_homotopic_const_of_isEmpty hE e
  let P := Manifold.OrientedFrameBundle.pushMap hpo hp hE'
  refine ⟨P e, rfl, ⟨⟨fun y => P (K y), P.continuous.comp K.continuous⟩, fun z => ?_,
    fun z => congrArg P (K.apply_one z)⟩, fun _ => trivial⟩
  show P (K (0, z)) = _
  rw [K.apply_zero]
  exact DFunLike.congr_fun (Manifold.OrientedFrameBundle.pushMap_comp_rotationLoop e _) z

/-- **The two sums agree**: where a turn bounds, a sum with `S² × S²` is one with two planes. -/
theorem planesSum_of_turnBounds [ConnectedSpace Z.carrier] (h : TurnBounds univ x)
    (hW : IsSphereProductSum Z W) : IsPlanesSum 1 1 Z W := by
  obtain ⟨B, Q, Q₂, hQ, hB⟩ := exists_planesPairModel
  obtain ⟨T, F, k, W', F', k', i, e, hW', e', hi, hTi⟩ := exists_smallTube_ball hW hQ
  have := simplyConnectedSpace_range hi.1 hi.2.1
  obtain ⟨Φ, ε, hΦ, hε, hend⟩ := exists_isotopy_twist isOpen_univ (turnBounds_univ h (i 0))
    e.circleTube (mem_range_self 0) (subset_univ _) hi.1.isOpen_range
    (isSpinOn_range hi.1 hi.2.1 hi.2.2) hTi
  obtain ⟨G, l, el⟩ := e.exists_of_eq_near (Φ 1) (hΦ.preserves 1) hε hend
  exact (hB hW').congr (BordismB.Equiv.refl Z) ((e'.thin hε).equiv_target el)

/-- Where a turn bounds, stabilisations are sums with equally many planes of each kind. -/
theorem planesSum_of_stabilisation [ConnectedSpace Z.carrier] (h : TurnBounds univ x) :
    ∀ {n : ℕ} {W : ClosedFour}, IsStabilisation n Z W → IsPlanesSum n n Z W
  | 0, _, hW => ⟨Z, BordismB.Equiv.refl Z, hW⟩
  | n + 1, _, ⟨X, hX, hs⟩ => by
    obtain ⟨A, hA⟩ := BordismB.exists_isSphereProductSum Z (isInteriorPoint x)
    rw [add_comm n]
    exact (planesSum_of_turnBounds h hA).add
      ((planesSum_of_stabilisation h hX).sphereProductSum hA hs)

/-- **Stable diffeomorphisms**: manifolds in which turns bound and which have one sum with `p`
planes and `q` opposite ones are stably diffeomorphic. -/
theorem isStablyDiffeomorphic_of_turnBounds [ConnectedSpace Z.carrier] [ConnectedSpace Z'.carrier]
    (h : TurnBounds univ x) (h' : TurnBounds univ x') {p q : ℕ} (hW : IsPlanesSum p q Z W)
    (hW' : IsPlanesSum p q Z' W) : Z.IsStablyDiffeomorphic Z' := by
  have := hW.connectedSpace
  obtain ⟨V, hV⟩ := exists_planesSum q p W
  have hZ := hW.add hV
  have hZ' := hW'.add hV
  rw [add_comm q p] at hZ hZ'
  obtain ⟨X, hX, -⟩ := exists_stabilisation (isInteriorPoint x) (p + q)
  obtain ⟨X', hX', -⟩ := exists_stabilisation (isInteriorPoint x') (p + q)
  exact ⟨p + q, X, X', hX, hX', ((planesSum_of_stabilisation h hX).unique hZ).trans
    (hZ'.unique (planesSum_of_stabilisation h' hX'))⟩

end FurtherTheorems.StableTheory

end
