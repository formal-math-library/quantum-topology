/-
Surgery on framed links in the 3-sphere: a first example, and what every result of surgery is.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Kirby.ZeroFramedSurgery
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Examples and non-examples of surgery presentations

* `Kirby.isSurgery_sphere_of_fin_zero`: surgery on the framed link with no components gives the
  3-sphere with its standard orientation.
* `Kirby.IsSurgery.isManifold`, `Kirby.IsSurgery.nonempty`, `Kirby.IsSurgery.compactSpace`, `Kirby.IsSurgery.connectedSpace`,
  `Kirby.IsSurgery.finrank_eq`: a manifold obtained by surgery on a framed link is not empty,
  compact, connected and of dimension 3.
* `Kirby.not_isSurgery_of_isEmpty`, `Kirby.not_isSurgery_of_noncompactSpace`,
  `Kirby.not_isSurgery_of_finrank_ne`: hence an empty manifold, a manifold that is not compact
  and a manifold whose dimension is not 3 are not obtained by surgery on any framed link.
* `Kirby.IsSurgery.of_diffeomorphic`: an oriented manifold related to a result of surgery by an
  orientation-preserving diffeomorphism is a result of the same surgery.
* `Kirby.isSurgery_fin_zero_iff`: the results of surgery on the framed link with no components
  are exactly the oriented manifolds related to the 3-sphere by an orientation-preserving
  diffeomorphism.
* `Kirby.IsSurgery.framing_ne_zero_of_simplyConnectedSpace`,
  `Kirby.not_isSurgery_greatCircle_zero_sphere`: surgery on the great circle with framing zero
  gives no simply connected manifold; in particular it does not give the 3-sphere, which surgery
  with framing `±1` does give (`Kirby.isSurgery_greatCircle`).  The framing matters.
-/

open scoped Manifold ContDiff
open Metric Module

namespace Kirby

variable {n : ℕ}

/-- With no handles, the canonical map of the ball restricts to a homeomorphism of the sphere onto
the boundary of the trace. -/
theorem Trace.exists_homeomorph_boundary_of_fin_zero
    (t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ ↥(Trace.surgeredSphere t),
      ∀ x, (h x : Trace t) = Trace.ball t ⟨x, sphere_subset_closedBall x.2⟩ := by
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ Trace.exterior t :=
    fun x i => i.elim0
  have hE : IsClosed (Trace.exterior t) := by
    rw [Set.eq_univ_of_forall hmem]
    exact isClosed_univ
  let G : ↥(Trace.exterior t) ⊕ Fin 0 × closedBall (0 : ℂ) 1 × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Sum.elim (fun x => x.1) fun q => q.1.elim0
  have hG : Continuous G := continuous_sum_dom.2 ⟨continuous_subtype_val,
    continuous_iff_continuousAt.2 fun q => q.1.elim0⟩
  let e : ↥(Trace.surgeredSphere t) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Trace.boundaryHomeomorph t (fun i => i.elim0) hE (fun i => i.elim0) G hG
      (fun x => ⟨Sum.inl ⟨x, hmem x⟩, rfl⟩) (fun _ _ h => Subtype.ext h) (fun i => i.elim0)
      (fun _ i => i.elim0) (fun p => p.1.elim0)
  have he : ∀ x, e (Trace.boundaryMk t (Sum.inl ⟨x, hmem x⟩)) = x := fun x =>
    Trace.boundaryHomeomorph_apply t _ hE _ G hG _ _ _ _ _ (Sum.inl ⟨x, hmem x⟩)
  refine ⟨e.symm, fun x => ?_⟩
  rw [(Homeomorph.symm_apply_eq e).2 (he x).symm]
  rfl

/-- Surgery on the framed link with no components gives the 3-sphere with its standard
orientation, that of the boundary of the 4-ball: there are no handles, and the boundary of the
trace is the sphere itself. -/
theorem isSurgery_sphere_of_fin_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  have T : Knot.Tube L.toLink := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨h, hh⟩ := Trace.exists_homeomorph_boundary_of_fin_zero (attachingMap T)
  exact ⟨inferInstance, T, fun i => i.elim0, h, id, fun x _ => hh x, contMDiffOn_id,
    fun x _ => Manifold.Orientation.preservesAt_id _ x⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A manifold obtained by surgery on a framed link is smooth: its changes of charts are `C^∞`. -/
theorem IsSurgery.isManifold (h : IsSurgery L M o) : IsManifold I ∞ M :=
  h.1

/-- A manifold obtained by surgery on a framed link is not empty. -/
theorem IsSurgery.nonempty (h : IsSurgery L M o) : Nonempty M := by
  obtain ⟨-, T, -, e, -⟩ := h
  obtain ⟨x, hx⟩ := Trace.exterior_nonempty (attachingMap T) (attachingMap_injective T)
  exact ⟨e.symm (Trace.boundaryMk _ (Sum.inl ⟨x, hx⟩))⟩

/-- A manifold obtained by surgery on a framed link is compact. -/
theorem IsSurgery.compactSpace (h : IsSurgery L M o) : CompactSpace M := by
  obtain ⟨-, T, -, e, -⟩ := h
  have := Trace.compactSpace_boundary (attachingMap T) (isClosed_exterior_attachingMap T)
  exact e.symm.compactSpace

/-- A manifold obtained by surgery on a framed link is connected. -/
theorem IsSurgery.connectedSpace (h : IsSurgery L M o) : ConnectedSpace M := by
  obtain ⟨-, T, -, e, -⟩ := h
  have := Trace.connectedSpace_boundary (attachingMap T) (continuous_attachingMap T)
    (isClosed_exterior_attachingMap T) (attachingMap_injective T)
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- In a non-empty 3-manifold, the closed tubular neighbourhood given by a tube of a link is not
everything: with no components it is empty, and otherwise the collar of the first solid torus
leaves it. -/
theorem _root_.Knot.Tube.exists_notMem_closedTube {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [Nonempty N] {K : Knot.Link (𝓡 3) N n}
    (T : Knot.Tube K) : ∃ x, x ∉ T.closedTube := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x⟩ := ‹Nonempty N›
    refine ⟨x, fun hx => ?_⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  · refine ⟨T ⟨0, hn⟩ (0, 2), fun hx => ?_⟩
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := Set.mem_iUnion.1 hx
    have h2 : w = 2 := (T.injective h).2.1
    rw [h2, mem_closedBall_zero_iff] at hw
    norm_num at hw

/-- A manifold obtained by surgery on a framed link has dimension 3. -/
theorem IsSurgery.finrank_eq (h : IsSurgery L M o) : finrank ℝ E = 3 := by
  obtain ⟨-, T, -, -, g, -, -, h3⟩ := h
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)), by simp⟩
  obtain ⟨x, hx⟩ := T.exists_notMem_closedTube
  obtain ⟨A, -⟩ := h3 x hx
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ E := A.finrank_eq
  rw [← h4, finrank_euclideanSpace_fin]

/-- An empty manifold is not obtained by surgery on any framed link. -/
theorem not_isSurgery_of_isEmpty [IsEmpty M] : ¬ IsSurgery L M o := fun h =>
  h.nonempty.elim isEmptyElim

/-- A manifold that is not compact is not obtained by surgery on any framed link. -/
theorem not_isSurgery_of_noncompactSpace [NoncompactSpace M] : ¬ IsSurgery L M o := fun h =>
  have := h.compactSpace
  not_compactSpace_iff.2 ‹NoncompactSpace M› this

/-- A manifold whose dimension is not 3 is not obtained by surgery on any framed link. -/
theorem not_isSurgery_of_finrank_ne (hE : finrank ℝ E ≠ 3) : ¬ IsSurgery L M o := fun h =>
  hE h.finrank_eq

/-- Surgery presentations pass to diffeomorphic oriented manifolds: if `(M, o)` is obtained by
surgery on a framed link and a diffeomorphism of `M` onto `M'` carries the orientation `o` to
`o'`, then `(M', o')` is obtained by surgery on the same framed link. -/
theorem IsSurgery.of_diffeomorphic [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (h : IsSurgery L M o) (hd : o.Diffeomorphic o') :
    IsSurgery L M' o' := by
  obtain ⟨-, T, hT, e, g, h1, h2, h3⟩ := h
  obtain ⟨φ, hφ⟩ := hd
  have hopen : IsOpen T.closedTubeᶜ := T.isCompact_closedTube.isClosed.isOpen_compl
  refine ⟨inferInstance, T, hT, φ.toHomeomorph.symm.trans e, φ ∘ g, fun x hx => ?_,
    φ.contMDiff.comp_contMDiffOn h2, fun x hx => ?_⟩
  · rw [← h1 x hx]
    simp
  · exact (hφ (g x)).comp (h3 x hx) (φ.contMDiff.mdifferentiableAt (by simp))
      ((h2.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp))

/-- The results of surgery on the framed link with no components are exactly the oriented
3-manifolds related to the 3-sphere, with its standard orientation, by an orientation-preserving
diffeomorphism. -/
theorem isSurgery_fin_zero_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (o : Manifold.Orientation (𝓡 3) N) :
    IsSurgery K N o ↔ (Manifold.sphereOrientation 3).Diffeomorphic o := by
  refine ⟨fun h => ?_, fun h => (isSurgery_sphere_of_fin_zero K).of_diffeomorphic h⟩
  obtain ⟨-, T, -, e, g, h1, h2, h3⟩ := h
  have hopenTube : ∀ x, x ∉ T.openTube := fun x hx => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  have hclosedTube : ∀ x, x ∉ T.closedTube := fun x hx => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  obtain ⟨h0, hh0⟩ := Trace.exists_homeomorph_boundary_of_fin_zero (attachingMap T)
  have hg : g = e.symm ∘ h0 := by
    funext x
    change g x = e.symm (h0 x)
    exact (Homeomorph.eq_symm_apply e).2 (Subtype.ext (by rw [h1 x (hopenTube x), hh0 x]))
  have hsmooth : ContMDiff (𝓡 3) (𝓡 3) ∞ g := by
    rw [Set.eq_univ_of_forall (s := T.closedTubeᶜ) hclosedTube] at h2
    exact contMDiffOn_univ.1 h2
  have hbij : Function.Bijective g := by
    rw [hg]
    exact e.symm.bijective.comp h0.bijective
  have hd : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) g x) := fun x => by
    obtain ⟨A, hA, -⟩ := h3 x (hclosedTube x)
    have hcoe : ⇑(mfderiv (𝓡 3) (𝓡 3) g x) = ⇑A := funext fun v => (hA v).symm
    rw [hcoe]
    exact A.bijective
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp) hsmooth
    hbij hd
  refine ⟨φ, fun x => ?_⟩
  rw [hφ]
  exact h3 x (hclosedTube x)

/-- **Surgery with framing zero on the great circle gives no simply connected manifold.**  If a
simply connected manifold is obtained by surgery on the great circle `x₂ = x₃ = 0` of the
3-sphere with the framing `k`, then `k ≠ 0`: whatever the tube, the result of the surgery with
framing zero has a map to the circle without a continuous logarithm. -/
theorem IsSurgery.framing_ne_zero_of_simplyConnectedSpace {f : Fin 1 → ℤ}
    (h : IsSurgery
      (⟨Knot.SphereTube.greatCircle, f⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o)
    [SimplyConnectedSpace M] : f 0 ≠ 0 := by
  intro hf
  obtain ⟨-, T, hT, e, -⟩ := h
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  exact (isEmpty_homeomorph_boundary_of_sphereLinkingNumber_eq_zero T ((hT 0).trans hf) M).false e

/-- The 3-sphere, with any orientation, is not obtained by surgery on the great circle with
framing zero. -/
theorem not_isSurgery_greatCircle_zero_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgery
      (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := fun h =>
  haveI := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  h.framing_ne_zero_of_simplyConnectedSpace rfl

end Kirby
