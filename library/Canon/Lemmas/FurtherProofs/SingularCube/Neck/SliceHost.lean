/-
Slices on a ground which contain the place of the changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Slice
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host

/-!
# Slices on a ground are hosts

A closed three-orbifold stands on a ground.  Near the core of the ground its bundle is given, and
off the core it is made of functions and one-forms.  So it is a host of the changes of a crossing,
if the bundle round a component of the link is given by two complex coordinates.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsPositiveOver.det_pos`: orientations over a manifold.
* `FurtherProofs.Orbifold.Ground.IsSlice.isHost`: slices on a ground.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  {S : InstantonKnot.MetricFrame J M n} {T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n}
  {T' : MetricFrame I' X' n} {q : X' → M}

/-- Frames of the same orientation on another orbifold are positive as well. -/
theorem MetricFrame.IsPositiveOver.det_pos (hT : T.IsPositiveOver S)
    (h : ∀ x, ∃ j : OpenPartialHomeomorph X' (ConeManifold D), x ∈ j.source ∧ j =ᶠ[𝓝 x] q ∧
      T'.IsPositive T j) {y : Cover I' X'} (hy : y ∈ regular) :
    0 < (T'.cover.derivMatrix S (q ∘ proj) y).det := by
  let r : ConeManifold D ≃ₜ M := Homeomorph.refl M
  have hr (z : Cover 𝓘(ℝ, F) (ConeManifold D)) : ContMDiffAt 𝓘(ℝ, F) J ∞ (r ∘ proj) z :=
    ConeManifold.contMDiff_proj z
  obtain ⟨j, hx, hj, hj'⟩ := h (proj y)
  obtain ⟨e, he, -⟩ := hj' (proj y) hx
  have h2 := he.lift_mem_source
  have h3 : q ∘ proj =ᶠ[𝓝 (lift (proj y))] (r ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds h2, continuous_proj.continuousAt.eventually
      (by rwa [proj_lift])] with z hz hz'
    exact hz'.symm.trans (he.proj_apply hz).symm
  have h4 : ContMDiffAt I' J ∞ (q ∘ proj) (lift (proj y)) :=
    ((hr _).comp _ (he.contMDiffAt h2)).congr_of_eventuallyEq h3
  have hy' : y ∈ (move (base y)).target := by
    have h5 := (move (base y)).map_source (lift_mem_source y)
    rwa [move_base] at h5
  have h5 : (move (base y)).symm y = lift (proj y) := by
    nth_rw 2 [← move_base y]
    exact (move (base y)).left_inv (lift_mem_source y)
  have h6 : MDifferentiableAt I' J (q ∘ proj) (move (base y) (lift (proj y))) := by
    rw [move_base]
    refine (ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp (g := q ∘ proj) y (h5 ▸ h4)
      ((contMDiffOn_move_symm (base y)).contMDiffAt ((move (base y)).open_target.mem_nhds hy')))
        ?_).mdifferentiableAt (by simp)
    filter_upwards [(move (base y)).open_target.mem_nhds hy'] with z hz
    show q (proj z) = q (proj ((move (base y)).symm z))
    rw [← proj_move (base y) ((move (base y)).map_target hz), (move (base y)).right_inv hz]
  have h7 := T'.derivMatrix_move S (isMatched_base y) h6
  rw [move_base] at h7
  have h8 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S) (T'' := T'.cover) (T' := T.cover)
    ((hr _).mdifferentiableAt (by simp)) ((he.contMDiffAt h2).mdifferentiableAt (by simp))
  have h9 : 0 < (T.cover.derivMatrix S (r ∘ proj) (e (lift (proj y)))).det :=
    hT _ ((he.mem_regular_iff h2).2 (lift_mem_regular_iff.2 hy))
  rw [h7, InstantonKnot.MetricFrame.derivMatrix_congr h3, h8, Matrix.det_mul]
  exact mul_pos (hj'.det_pos he h2) h9

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {C : ConeStructure (𝓡 3) Y}
  {N : SliceDatum (𝓡 3)} {q : N.Slice ≃ₜ Y} {ε m : ℝ} {Ψ : Circle × ℂ → Y}

open SingularCube in
/-- **Slices on a ground are hosts.** -/
theorem Ground.IsSlice.isHost (h : G.IsSlice C N q)
    (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (ho : ∃ o : Manifold.Orientation (𝓡 3) Y, G.base.IsOriented o ∧
      (Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p))
    (hΨC : ∀ x ∈ place ε m, Ψ x ∈ C.zeros → x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m)
    (hΨG : ∀ p, ‖p‖ ≤ m → Ψ (tonguePoint ε p) ∉ G.core)
    {j : OpenPartialHomeomorph (Circle × ℂ) G.Space}
    (hj : ∀ᶠ x in 𝓝ˢ {x : Circle × ℂ | ‖x.2‖ ≤ 1}, x ∈ j.source ∧ G.point (j x) = Ψ x)
    (hΨR : ∀ x, ‖x.2‖ ≤ 1 → Ψ x ∈ G.region)
    (hF : ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      (Orientation.euclidean 3).Preserves o (tonguePoint 1) →
        G.bundle.IsHopfAlong o (fun x => (x.2, x.1)) j) :
    IsHost N.bundle G.base C q ε m Ψ := by
  obtain ⟨S, B, hB, hN⟩ := h
  let p : N.Slice ≃ₜ ConeManifold C := q
  have hN' (x) : N.frame.AgreesAt S p x ∧ N.bundle.AgreesAt B.toMetricBundle p x := hN x
  have hp (y : ConeManifold C) : B.AgreesAt N.bundle.toMetricBundle p.symm y := by
    have h1 := MetricBundle.AgreesAt.of_comp_eq (f := p.symm) (hN' (p.symm y)).2
      ((MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).agreesAt (mem_univ _))
      (.of_forall p.symm_apply_apply)
    rwa [p.apply_symm_apply] at h1
  refine
  { isLocalDiffeomorphAt := fun x => ?_
    det_pos := fun hy => hB.isPositiveOver.det_pos (fun x => ?_) hy
    isLocalDiffeomorph := hΨ
    injective := hΨi
    exists_orientation := ho
    eq_zero_or := fun {x} => hΨC x
    exists_isHopfAlong := ?_
    exists_agreesAlong := ?_ }
  · obtain ⟨i, hi, h1, h2⟩ := (hN' x).1
    obtain ⟨e, he⟩ := h2 x hi
    exact ⟨i, e, he.toIsLift, h1.symm⟩
  · obtain ⟨i, hi, h1, h2⟩ := (hN' x).1
    exact ⟨i, hi, h1, h2.isPositive⟩
  · obtain ⟨W, hW, hW', hWj⟩ := mem_nhdsSet_iff_exists.1 hj
    have hWs : W ⊆ j.source := fun x hx => (hWj hx).1
    have : Nonempty G.Space := ⟨j (1, 0)⟩
    obtain ⟨κ, hκ, hκ', hGκ⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
      (F' := G.bundle.toMetricBundle) (F := N.bundle.toMetricBundle)
      (f := fun z => q.symm (G.point z))
      ((G.isOpen_region.preimage G.point.continuous).inter (j.isOpen_image_of_subset_source hW hWs))
      (q.symm.injective.comp G.point.injective).injOn fun z hz =>
        (hp _).comp (hB.agreesAlong_part.agreesAt ⟨mem_univ z, hz.1⟩)
    refine ⟨j.trans κ, fun x hx => ⟨hWs (hW' hx), hκ.ge ⟨?_, x, hW' hx, rfl⟩⟩, fun x hx => ?_,
      fun o ho => (hF o ho).trans hGκ.isPositive (fun _ _ _ => rfl) hGκ.isCovered⟩
    · show G.point (j x) ∈ G.region
      exact (hWj (hW' hx)).2 ▸ hΨR x hx
    · obtain ⟨y, hy, hyx⟩ := (hκ.le hx.2).2
      obtain rfl := j.injOn (hWs hy) hx.1 hyx
      show q (κ (j y)) = Ψ y
      rw [hκ', q.apply_symm_apply, (hWj hy).2]
  · refine ⟨q ⁻¹' G.coreᶜ, G.isClosed_core.isOpen_compl.preimage q.continuous, fun p hp => ?_,
      .of_forall fun x hx => ?_⟩
    · show q (q.symm _) ∉ G.core
      rw [q.apply_symm_apply]
      exact hΨG p hp
    · obtain ⟨i, hi, h1, h2⟩ := (hN' x).1
      have h3 : N.frame.formAlgebra.AgreesAt S.formAlgebra.toMetricBundle p x :=
        ⟨i, hi, h1, h2.isPositive, h2.formAlgebra_isIdentification.isCovered⟩
      have h4 : S.formAlgebra.AgreesAt B.toMetricBundle id (p x) :=
        hB.agreesAlong.symm.agreesAt hx
      exact ((hp (p x)).comp (h4.comp h3)).congr (.of_forall fun y => (p.symm_apply_apply y).symm)

end FurtherProofs.Orbifold
