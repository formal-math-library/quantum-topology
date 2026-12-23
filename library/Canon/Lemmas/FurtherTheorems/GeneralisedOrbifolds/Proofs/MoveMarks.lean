/-
Marked points of a surface moved to others by a diffeomorphism.
-/
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts

/-!
# Moving marked points

The diffeomorphisms of a closed oriented surface that preserve the orientation act transitively on
the families of finitely many marked points, with given components, signs and colours.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_framedBall`: an embedded positive plane with given
  centre and given direction of the first axis there.
* `FurtherTheorems.GeneralisedOrbifolds.exists_diffeomorph_map_eq`: the diffeomorphism.
-/

open BordismB DGGPR Filter Function Manifold Set Topology
open scoped ContDiff

noncomputable section

universe u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **Framed balls.**  A non-zero tangent vector at a point of an open set of an oriented surface is
the velocity of the first axis of an embedded positive plane in the set, at its centre. -/
theorem exists_framedBall {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] (o : Orientation (𝓡 2) M)
    {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ i : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i ∧ Injective i ∧
      (Orientation.euclidean 2).Preserves o i ∧ (∀ w, i w ∈ O) ∧ i 0 = x ∧
      (mfderiv (𝓡 2) (𝓡 2) i 0 !₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = v := by
  obtain ⟨j, hj, hjinj, hj0⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hj.contMDiff.continuous) 0
    (show j 0 ∈ O by rwa [hj0])
  set φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) δ
  have hφO : ∀ x, j (φ x) ∈ O := fun x => hball (by
    have h := φ.map_source (x := x) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hδ] at h)
  have hi : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (j ∘ φ) := fun x =>
    ((partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 2)) hδ).isLocalDiffeomorphAt _ _ _
      (by simp [partialDiffeomorphUnivBall])).comp _ _ (hj _)
  have hinj : Injective (j ∘ φ) := fun x y h =>
    φ.injOn (by simp [φ]) (by simp [φ]) (hjinj h)
  have hi0 : (j ∘ φ) 0 = x := by
    simp [φ, OpenPartialHomeomorph.univBall_apply_zero, hj0]
  -- the first axis is turned
  let B := (hi 0).mfderivToContinuousLinearEquiv (by simp)
  let u : EuclideanSpace ℝ (Fin 2) := B.symm v
  have hu : u ≠ 0 := fun h => hv (B.symm.map_eq_zero_iff.1 h)
  let L₀ : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := L₀ 1) (y := u) (L₀.map_eq_zero_iff.not.2 one_ne_zero) hu
  let F : ℂ → M := (j ∘ φ) ∘ L₀.trans A
  have hF : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ F := fun z =>
    ((L₀.trans A).toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hi _)
  obtain ⟨L, hL, hLo⟩ := FurtherNotions.PointAction.exists_preserves_comp o hF
  refine ⟨F ∘ L, fun z => (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hF (L z)),
    (hinj.comp (L₀.trans A).injective).comp L.injective, hLo, fun w => hφO _, ?_, ?_⟩
  · simpa [F] using hi0
  · have hL0 : L 0 = 0 := map_zero L
    have hG : (L.trans (L₀.trans A)) 0 = 0 := map_zero _
    have h : HasMFDerivAt (𝓡 2) (𝓡 2) (F ∘ L) 0
        ((mfderiv (𝓡 2) (𝓡 2) (j ∘ φ) ((L.trans (L₀.trans A)) 0)).comp
          (L.trans (L₀.trans A) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
      HasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) (g := j ∘ φ) (f := L.trans (L₀.trans A))
        ((hi _).mdifferentiableAt (by simp)).hasMFDerivAt
        (L.trans (L₀.trans A)).hasFDerivAt.hasMFDerivAt
    rw [h.mfderiv]
    show (mfderiv (𝓡 2) (𝓡 2) (j ∘ φ) ((L.trans (L₀.trans A)) 0)) (A (L₀ (L !₂[(1 : ℝ), 0]))) = v
    rw [hG, hL, Complex.ofReal_one, hA]
    exact B.apply_symm_apply v

/-- A marked point is moved to another one of its sign and colour in a connected open set, by a
diffeomorphism that is the identity near the points outside the set. -/
theorem exists_diffeomorph_map_eq_of_isPreconnected {V : Type u} {S : ClosedOrientedManifold 2}
    {W : Set S.carrier} (hWo : IsOpen W) (hW : IsPreconnected W) {p q : MarkedPoint V S}
    (hp : p.pt ∈ W) (hq : q.pt ∈ W) (hpos : p.positive = q.positive)
    (hcol : p.colour = q.colour) :
    ∃ g : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier, S.orientation.Preserves S.orientation g ∧
      MarkedPoint.map g p = q ∧ ∀ x ∉ W, g =ᶠ[𝓝 x] id := by
  obtain ⟨i, hi, hinj, hio, hiW, hi0, hiv⟩ := exists_framedBall S.orientation hWo hp p.vec_ne_zero
  obtain ⟨j, hj, hjnj, hjo, hjW, hj0, hjv⟩ := exists_framedBall S.orientation hWo hq q.vec_ne_zero
  obtain ⟨g, hg, ⟨K, hK, hKW, hgK⟩, hgi⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    S.orientation hWo hW (fun _ _ => BoundarylessManifold.isInteriorPoint) hi hinj hio hiW hj hjnj
    hjo hjW
  have hev : g ∘ i =ᶠ[𝓝 0] j := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with w hw
    exact hgi w hw
  refine ⟨g, hg _, MarkedPoint.ext_of ?_ hpos ?_ hcol, fun x hx => ?_⟩
  · exact (congrArg g hi0.symm).trans (hev.self_of_nhds.trans hj0)
  · let T : S.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x => mfderiv (𝓡 2) (𝓡 2) g x
    let v : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) i 0 !₂[(1 : ℝ), 0]
    have h : T (i 0) v = mfderiv (𝓡 2) (𝓡 2) j 0 !₂[(1 : ℝ), 0] := by
      rw [← hev.mfderiv_eq, mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2))
        (g.mdifferentiable (by simp) _) ((hi 0).mdifferentiableAt (by simp))]
      rfl
    rw [hi0] at h
    exact (congrArg (T p.pt) hiv).symm.trans (h.trans hjv)
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKW h)] with y hy
    exact hgK y hy

/-- **Marked points are moved to others.**  Finitely many marked points of a surface are moved to as
many others in the same components, with the same signs and colours, by a diffeomorphism that
preserves the orientation. -/
theorem exists_diffeomorph_map_eq {V : Type u} {S : ClosedOrientedManifold 2} {ι : Type*}
    [Finite ι] {p q : ι → MarkedPoint V S} (hp : Injective fun a => (p a).pt)
    (hq : Injective fun a => (q a).pt) (hpos : ∀ a, (p a).positive = (q a).positive)
    (hcol : ∀ a, (p a).colour = (q a).colour)
    (hc : ∀ a, (q a).pt ∈ connectedComponent (p a).pt) :
    ∃ g : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier, S.orientation.Preserves S.orientation g ∧
      ∀ a, MarkedPoint.map g (p a) = q a := by
  classical
  cases nonempty_fintype ι
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  suffices key : ∀ s : Finset ι, ∃ g : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      S.orientation.Preserves S.orientation g ∧ (∀ a ∈ s, MarkedPoint.map g (p a) = q a) ∧
        ∀ a, g (p a).pt ∈ connectedComponent (p a).pt by
    obtain ⟨g, hg, h, -⟩ := key Finset.univ
    exact ⟨g, hg, fun a => h a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 2) S.carrier ∞, Orientation.Preserves.id _, by simp,
      fun a => mem_connectedComponent⟩
  | @insert a s ha ih =>
    obtain ⟨g, hg, hgs, hgc⟩ := ih
    -- the component without the points that are in place already
    let W : Set S.carrier := connectedComponent (p a).pt \ ((fun b => (q b).pt) '' (s : Set ι))
    have hF : ((fun b => (q b).pt) '' (s : Set ι)).Finite := s.finite_toSet.image _
    have hWo : IsOpen W := isOpen_connectedComponent.sdiff hF.isClosed
    have hW : IsPreconnected W := isPreconnected_diff_finite (I := 𝓡 2)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) isOpen_connectedComponent
      isPreconnected_connectedComponent (fun _ _ => BoundarylessManifold.isInteriorPoint) hF
    have hpW : g (p a).pt ∈ W := ⟨hgc a, fun ⟨b, hb, e⟩ =>
      ha (hp (g.injective ((congrArg MarkedPoint.pt (hgs b hb)).trans e)) ▸ hb)⟩
    obtain ⟨h, hh, hm, hid⟩ := exists_diffeomorph_map_eq_of_isPreconnected hWo hW
      (p := MarkedPoint.map g (p a)) (q := q a) hpW ⟨hc a, fun ⟨b, hb, e⟩ => ha (hq e ▸ hb)⟩
      (hpos a) (hcol a)
    refine ⟨g.trans h, hh.comp hg (h.mdifferentiable (by simp)) (g.mdifferentiable (by simp)),
      fun b hb => ?_, fun b => ?_⟩
    · rw [MarkedPoint.map_trans]
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hm
      rw [hgs b hb]
      have hev := hid (q b).pt fun hq' => hq'.2 (mem_image_of_mem _ hb)
      refine MarkedPoint.ext_of hev.self_of_nhds rfl ?_ rfl
      show (mfderiv (𝓡 2) (𝓡 2) h (q b).pt (q b).vec : EuclideanSpace ℝ (Fin 2)) = (q b).vec
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    · show h (g (p b).pt) ∈ _
      by_cases hx : g (p b).pt ∈ W
      · have hx' : h (g (p b).pt) ∈ W := by
          by_contra hn
          have e := h.injective (hid _ hn).self_of_nhds
          exact hn (by rwa [e])
        rw [connectedComponent_eq (hgc b), ← connectedComponent_eq hx.1]
        exact hx'.1
      · rw [(hid _ hx).self_of_nhds]
        exact hgc b

end FurtherTheorems.GeneralisedOrbifolds
