/-
Frames over a disc and over its rim.
-/
import Canon.Lemmas.FundamentalGroup.RepresentsLoopHomotopic
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.Agreement
import Canon.Lemmas.Topology.DiscCone
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Contraction

/-!
# Frames over a disc and over its rim

Every closed curve of a connected oriented manifold carries frames.  Frames over the rim of a disc
in an oriented manifold of dimension at least three extend over the disc, perhaps after a full turn
of a plane of them along the rim.  So a disc whose rim lies in the boundary of a 4-manifold carries
frames that consist over the rim of a first vector and of frames of the boundary.

## Main definition and result

* `FurtherNotions.SpinSurface.StandsOn`: frames of a 4-manifold that consist of a first vector and of
  frames of the boundary.
* `FurtherNotions.SpinSurface.exists_disc_frames_standsOn`: the frames over the disc.
-/

open scoped Manifold ContDiff
open Metric Module Manifold Set Topology TopologicalSpace FundamentalGroup
open Circle (toClosedBall exists_extension_closedBall_of_nullhomotopic)

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle

section Disc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Every closed curve of a connected oriented manifold carries frames. -/
theorem exists_circle_frames (p : OrientedFrameBundle o) (κ : C(Circle, M)) :
    ∃ γ : C(Circle, OrientedFrameBundle o), ∀ z, (γ z).1.1 = κ z := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨u, hu⟩ := exists_representsLoop (proj p) κ
  obtain ⟨v, rfl⟩ := surjective_fundamentalGroup_map_proj p u
  obtain ⟨ℓ, hℓ⟩ := exists_representsLoop_self v
  obtain ⟨H⟩ := (hℓ.map proj).homotopic hu
  obtain ⟨K, -, hK⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (exists_isOpen_transport o) (H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩) ℓ
      fun z => (H.apply_zero z).symm
  exact ⟨⟨fun z => K (z, 1), by fun_prop⟩, fun z => (hK (z, 1)).trans (H.apply_one z)⟩

/-- A closed curve of matrices of positive determinant, of size at least three, is contractible or a
full turn. -/
theorem nullhomotopic_or_homotopic_rotationLoop {n : ℕ} (hn : 3 ≤ n) {i k : Fin n} (hik : i ≠ k)
    (A : C(Circle, ↥(Matrix.DetPos (Fin n)))) :
    A.Nullhomotopic ∨ A.Homotopic (Matrix.rotationLoop i k hik) := by
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin n)) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  obtain ⟨a, ha⟩ := exists_representsLoop 1 A
  rcases FieldTheoryResults.FramedCurves.eq_one_or_eq_rotationClass hik hn a with h | h
  · exact Or.inl (ha.eq_one_iff_nullhomotopic.1 h)
  · refine Or.inr (ha.homotopic ?_)
    rw [h]
    exact representsLoop_fromPath _ _ fun t => rfl

/-- Frames over the rim of a disc extend over the disc, up to a full turn of a plane. -/
theorem exists_disc_frames_of_circle (hn : 3 ≤ finrank ℝ E) (f : C(closedBall (0 : ℂ) 1, M))
    (δ : C(Circle, OrientedFrameBundle o)) (hδ : ∀ z, (δ z).1.1 = f (toClosedBall z))
    {i k : Fin (finrank ℝ E)} (hik : i ≠ k) :
    ∃ Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle o), (∀ w, (Δ w).1.1 = f w) ∧
      ((∀ z, Δ (toClosedBall z) = δ z) ∨
        ∀ z, Δ (toClosedBall z) = rotationLoop (δ z) i k hik z⁻¹) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Θ, hΘ⟩ := exists_disc_frames (δ 1) f
  have hp : ∀ z, proj (Θ (toClosedBall z)) = proj (δ z) := fun z => (hΘ _).trans (hδ z).symm
  let A : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :=
    ⟨fun z => coordinates ⟨(Θ (toClosedBall z), δ z), hp z⟩,
      continuous_coordinates.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hA : ∀ z, frameOfMatrix (Θ (toClosedBall z)) (A z) = δ z := fun z =>
    frameOfMatrix_coordinates ⟨(Θ (toClosedBall z), δ z), hp z⟩
  have key : ∀ B : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ E)))), B.Nullhomotopic →
      ∃ Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle o), (∀ w, (Δ w).1.1 = f w) ∧
        ∀ z, Δ (toClosedBall z) = frameOfMatrix (Θ (toClosedBall z)) (B z) := fun B hB => by
    obtain ⟨B', hB'⟩ := exists_extension_closedBall_of_nullhomotopic hB
    refine ⟨⟨fun w => frameOfMatrix (Θ w) (B' w), SpinReduction.continuous_frameOfMatrix.comp
      (f := fun w => (Θ w, B' w)) (by fun_prop)⟩, fun w => hΘ w, fun z => ?_⟩
    exact congrArg (frameOfMatrix _) (hB' z)
  rcases nullhomotopic_or_homotopic_rotationLoop hn hik A with h | h
  · obtain ⟨Δ, h1, h2⟩ := key A h
    exact ⟨Δ, h1, Or.inl fun z => (h2 z).trans (hA z)⟩
  · obtain ⟨H⟩ := h
    let R : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :=
      ⟨fun z => Matrix.rotationLoop i k hik z⁻¹, by fun_prop⟩
    let B : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ E)))) := ⟨fun z => A z * R z, by fun_prop⟩
    have hB : B.Nullhomotopic := by
      refine ⟨1, ⟨⟨⟨fun z => H z * R z.2, by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩⟩
      · exact congrArg (· * R z) (H.apply_zero z)
      · refine (congrArg (· * R z) (H.apply_one z)).trans (Subtype.ext ?_)
        show Matrix.planeRotation i k (z : ℂ) * Matrix.planeRotation i k ((z⁻¹ : Circle) : ℂ) = 1
        rw [Matrix.planeRotation_mul hik, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
          Matrix.planeRotation_one]
    obtain ⟨Δ, h1, h2⟩ := key B hB
    refine ⟨Δ, h1, Or.inr fun z => (h2 z).trans ?_⟩
    rw [← frameOfMatrix_rotationLoop, ← hA]
    exact frameOfMatrix_mul _ _ _

end Disc

section Rim

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] {j : M → W}

/-- The frame `q` of the 4-manifold stands on the frame `p` of the boundary, embedded by `j`: behind
its first vector come the images of the vectors of `p`. -/
def StandsOn [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} [IsManifold (𝓡∂ 4) 1 W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} (j : M → W) (p : OrientedFrameBundle o)
    (q : OrientedFrameBundle oW) : Prop :=
  ∃ hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)),
    ∀ l, q.1.2 (Fin.cast hd l.succ) = tangentMap (𝓡 3) (𝓡∂ 4) j (p.1.2 l)

section Basic

variable [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} [IsManifold (𝓡∂ 4) 1 W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {p : OrientedFrameBundle o} {q : OrientedFrameBundle oW}

/-- A frame stands on a frame at the same point. -/
theorem StandsOn.proj_eq (h : StandsOn j p q) : q.1.1 = j p.1.1 := by
  obtain ⟨hd, h⟩ := h
  have h1 := congrArg Bundle.TotalSpace.proj (h ⟨0, by simp⟩)
  rw [← totalSpaceMk_vec, ← totalSpaceMk_vec] at h1
  exact h1

/-- Two frames that stand on one frame have the same vectors behind the first. -/
theorem StandsOn.snd_eq {q' : OrientedFrameBundle oW} (h : StandsOn j p q) (h' : StandsOn j p q')
    {l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))} (hl : l ≠ ⟨0, by simp⟩) :
    q.1.2 l = q'.1.2 l := by
  obtain ⟨hd, h⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l' : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))), l = Fin.cast hd l'.succ := by
    have h0 : Fin.cast hd.symm l ≠ 0 := fun h => hl (Fin.ext (by simpa using congrArg Fin.val h))
    obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.2 h0
    exact ⟨l', by rw [hl']; rfl⟩
  exact (h l).trans (h'.2 l).symm

/-- When the plane of two vectors of a frame of the boundary turns, so does the frame that stands on
it. -/
theorem StandsOn.rotationLoop (h : StandsOn j p q)
    {i k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))} (hik : i ≠ k)
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)))
    (hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ) (z : Circle) :
    StandsOn j (rotationLoop p i k hik z) (rotationLoop q _ _ hik' z) := by
  refine ⟨hd, fun l => ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1
  let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) := vec p
  let u : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) := vec q
  have hu : ∀ l, u (Fin.cast hd l.succ) = L (v l) := fun l => by
    have h1 := h.2 l
    rw [← totalSpaceMk_vec p] at h1
    exact congrArg (fun t : TangentBundle (𝓡∂ 4) W => (t.2 : EuclideanSpace ℝ (Fin 4))) h1
  refine Bundle.TotalSpace.ext h.proj_eq (heq_of_eq ?_)
  have e : ∀ m : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      Fin.cast hd l.succ = Fin.cast hd m.succ ↔ l = m := by simp
  show (if Fin.cast hd l.succ = Fin.cast hd i.succ then
        (z : ℂ).re • u (Fin.cast hd i.succ) + (z : ℂ).im • u (Fin.cast hd k.succ)
      else if Fin.cast hd l.succ = Fin.cast hd k.succ then
        -(z : ℂ).im • u (Fin.cast hd i.succ) + (z : ℂ).re • u (Fin.cast hd k.succ)
      else u (Fin.cast hd l.succ)) =
    L (if l = i then (z : ℂ).re • v i + (z : ℂ).im • v k
      else if l = k then -(z : ℂ).im • v i + (z : ℂ).re • v k else v l)
  simp only [e, hu]
  split_ifs <;> simp

end Basic

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W}

/-- **Frames over a disc with rim in the boundary.**  A disc whose rim lies in the boundary carries
frames that stand over the rim on frames of the boundary. -/
theorem exists_disc_frames_standsOn [ConnectedSpace M] [CompactSpace M] [T2Space M]
    [ConnectedSpace W] (hj : o.IsBoundary j oW) (p : OrientedFrameBundle o)
    (f : C(closedBall (0 : ℂ) 1, W)) (κ : C(Circle, M)) (hκ : ∀ z, j (κ z) = f (toClosedBall z)) :
    ∃ (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)) (γ : C(Circle, OrientedFrameBundle o)),
      (∀ w, (Δ w).1.1 = f w) ∧ ∀ z, StandsOn j (γ z) (Δ (toClosedBall z)) := by
  obtain ⟨hd, F, hF⟩ := exists_outwardFrames hj
  have hF' : ∀ p, StandsOn j p (F p) := fun p => ⟨hd, fun l => ((hF p).2.2 l).trans (by
    rw [← totalSpaceMk_vec p]
    rfl)⟩
  obtain ⟨γ, hγ⟩ := exists_circle_frames p κ
  let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨0, by simp⟩
  let k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨1, by simp⟩
  have hik : i ≠ k := by simp [i, k]
  have hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ := by simpa using hik
  obtain ⟨Δ, hΔ, h | h⟩ := exists_disc_frames_of_circle (by simp) f (F.comp γ)
    (fun z => (hF (γ z)).1.trans ((congrArg j (hγ z)).trans (hκ z))) hik'
  · exact ⟨Δ, γ, hΔ, fun z => h z ▸ hF' (γ z)⟩
  · refine ⟨Δ, (rotationMap i k hik).comp ⟨fun z => (z⁻¹, γ z), by fun_prop⟩, hΔ, fun z => ?_⟩
    rw [h z]
    exact (hF' (γ z)).rotationLoop hik hd hik' z⁻¹

end Rim

section Frames

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Frames of the surgered manifold over a curve of the exterior are images of frames of the
sphere. -/
theorem exists_isImageLoop (hg : Kirby.IsSurgeryExterior L T M o g)
    {μ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hμ : ∀ z, μ z ∉ T.closedTube)
    {γ' : C(Circle, OrientedFrameBundle o)} (hγ' : ∀ z, (γ' z).1.1 = g (μ z)) :
    ∃ γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)),
      (∀ z, (γ z).1.1 = μ z) ∧ IsImageLoop g γ γ' := by
  let U : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨T.closedTubeᶜ, T.isClosed_closedTube.isOpen_compl⟩
  have hsub : ∀ x, x ∉ T.closedTube → x ∉ T.openTube := fun x hx h =>
    hx (interior_subset (T.interior_closedTube ▸ h))
  let e : U → M := fun x => g x
  have he : ContMDiff (𝓡 3) (𝓡 3) 1 e :=
    (hg.2.2.1.of_le (by simp)).comp_contMDiff contMDiff_subtype_val fun x => x.2
  have hgd : ∀ x : U, MDifferentiableAt (𝓡 3) (𝓡 3) g x := fun x =>
    (hg.2.2.1.contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
  have hv : ∀ x : U, MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → _) x := fun x =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hpres : ((sphereOrientation 3).restrictOpens U).Preserves o e := fun x =>
    (hg.2.2.2 x x.2).comp ((sphereOrientation 3).restrictOpens_preserves U x) (hgd x) (hv x)
  have hemb : IsEmbedding e := by
    obtain ⟨f, hf⟩ := hg.2.1
    have h1 : (fun x : U => (f (e x) : Kirby.Trace (Kirby.attachingMap T))) =
        Kirby.Trace.ball (Kirby.attachingMap T) ∘
          inclusion (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4)))) ∘
            (Subtype.val : U → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      funext fun x => hf x (hsub x x.2)
    refine IsEmbedding.of_comp he.continuous (continuous_subtype_val.comp f.continuous) ?_
    refine (congrArg IsEmbedding h1).mpr ?_
    exact (Kirby.Trace.isClosedEmbedding_ball (t := Kirby.attachingMap T)
      (Kirby.continuous_attachingMap T)).isEmbedding.comp
        ((IsEmbedding.inclusion sphere_subset_closedBall).comp IsEmbedding.subtypeVal)
  have hr : ∀ z, γ' z ∈ range (push hpres he) := fun z => by
    rw [range_push]
    exact ⟨⟨μ z, hμ z⟩, (hγ' z).symm⟩
  choose δ hδ using hr
  have hδc : Continuous δ := (isEmbedding_push hpres he hemb).isInducing.continuous_iff.2
    (γ'.continuous.congr fun z => (hδ z).symm)
  refine ⟨(openFrames (sphereOrientation 3) U).comp ⟨δ, hδc⟩, fun z => ?_,
    fun z => ⟨?_, fun i => ?_⟩⟩
  · have h1 : e (δ z).1.1 = e ⟨μ z, hμ z⟩ :=
      (congrArg (fun p : OrientedFrameBundle o => p.1.1) (hδ z)).trans (hγ' z)
    exact congrArg Subtype.val (hemb.injective h1)
  · exact (congrArg (fun p : OrientedFrameBundle o => p.1.1) (hδ z)).symm
  · rw [← hδ z]
    exact tangentMap_comp_at _ (hgd _) (hv _)

end Frames

end FurtherNotions.SpinSurface

end
