/-
A closure of the ball with a handle.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Exists
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Balanced
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.SuturedBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Turn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.CrossNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.SliceNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Marked

/-!
# A closure of the ball with a handle

In the cylinder over a closure of a sutured ball, the slice with a handle is a closure of the ball
with a handle, with the same auxiliary surface.

## Main definitions and results

* `FurtherProofs.InstantonKnot.Handle.IsBallOf.closure`: the closure.
* `FurtherProofs.InstantonKnot.Handle.exists_closure`
-/

open Set Filter Topology Function Manifold Sutured
open InstantonFloer.Admissible (IsStandardCurve IsTransverseCurve)
open FurtherProofs.PropertyP (IsCircleMap IsClosedCurve HasDegree)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {γ : SuturedManifold (ClosedBall.orientation 3)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {e : Ball Y}

theorem corners_sutures (hγ : γ.tori = ∅) : (sutures γ hγ).corners = toBall ⁻¹' γ.corners := by
  rw [SuturedManifold.corners, SuturedManifold.corners, preimage_iUnion]
  simp only [preimage_toBall_image_collar]
  rfl

namespace IsBallOf

variable (h : IsBallOf C e)
include h

theorem contMDiffAt_inclM {x : piece} (hx : toBall x ∉ γ.corners) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ h.inclM x := by
  have h1 : IsOpen (toBall ⁻¹' γ.cornersᶜ) :=
    (isClosed_corners γ).isOpen_compl.preimage contMDiff_toBall.continuous
  refine (Ball.contMDiffOn_of_comp_val (s := toBall ⁻¹' γ.cornersᶜ) ?_).contMDiffAt (h1.mem_nhds hx)
  exact (contDiff_fst.contMDiff.comp contMDiff_val).contMDiffOn.prodMk
    (C.contMDiffOn_inclM.comp contMDiff_toBall.contMDiffOn fun _ hx => hx)

/-- The map of the ball with a handle is an immersion of its interior. -/
theorem bijective_mfderiv_inclM {x : piece} (hx : x ∈ (𝓡∂ 3).interior piece) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) h.inclM x) := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun y : e.slice => (y.1.1, e.toFun y.1.2)) (h.inclM x) :=
    (Ball.contMDiffAt_prodMk (h.inclM_mem_iff.2 (toBall_mem_interior hx))).comp (h.inclM x)
      e.contMDiff_val.contMDiffAt
  have h2 : (fun y : e.slice => (y.1.1, e.toFun y.1.2)) ∘ h.inclM =ᶠ[𝓝 x] Subtype.val := by
    filter_upwards [((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hx] with y hy
    exact Prod.ext rfl (h.apply_inclM _ (toBall_mem_interior hy))
  have h3 := DomainChart.injective_mfderiv_val exists_mem_source x
  rw [← h2.mfderiv_eq, mfderiv_comp x (h1.mdifferentiableAt (by simp)) ((h.contMDiffAt_inclM
    (notMem_corners (toBall_mem_interior hx))).mdifferentiableAt (by simp))] at h3
  have h4 : Injective (mfderiv (𝓡∂ 3) (𝓡 3) h.inclM x) := fun v w hvw => h3 (congrArg
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × _) (fun y : e.slice => (y.1.1, e.toFun y.1.2)) (h.inclM x)) hvw)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡 3) h.inclM x
  exact ⟨h4, LinearMap.surjective_of_injective (f := A.toLinearMap) h4⟩

/-- The map of the ball with a handle preserves orientation. -/
theorem preservesAt_inclM {oK : Manifold.Orientation (𝓡 3) e.slice}
    (hK : ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt oY (fun y => y.1.2) y) {x : piece}
    (hx : toBall x ∉ γ.corners) : orientation.PreservesAt oK h.inclM x := by
  have h1 (x : piece) (hx : toBall x ∉ γ.corners) (hx' : 3 / 4 < ‖x.1.2‖) :
      orientation.PreservesAt oK h.inclM x := by
    refine (hK (h.inclM x) (mt h.inclM_mem_core_iff.1 hx'.not_ge)).of_comp_left
      ((InstantonKnot.preservesAt_inclM C hx).comp (preservesAt_toBall hx')
        ((InstantonKnot.contMDiffAt_inclM C hx).mdifferentiableAt (by simp))
        (contMDiff_toBall.mdifferentiable (by simp) x))
      ((contMDiff_snd.comp e.contMDiff_val).mdifferentiable (by simp) _)
      ((h.contMDiffAt_inclM hx).mdifferentiableAt (by simp))
  by_cases hx' : x ∈ (𝓡∂ 3).interior piece
  · have h2 : ‖EuclideanSpace.single (0 : Fin 3) (7 / 8 : ℝ)‖ = 7 / 8 := by
      rw [PiLp.norm_single]
      norm_num
    let b : piece := ofBall (.mk (EuclideanSpace.single 0 (7 / 8)) (by rw [h2]; norm_num))
      (by rw [ClosedBall.val_mk, h2]; norm_num)
    have hb : b ∈ (𝓡∂ 3).interior piece := isInteriorPoint_iff.2 (h2.trans_lt (by norm_num))
    exact (h1 b (notMem_corners (toBall_mem_interior hb))
      (h2.trans_gt (by norm_num))).of_isPreconnected isPreconnected_interior
        (fun x hx =>
          (h.contMDiffAt_inclM (notMem_corners (toBall_mem_interior hx))).of_le (by simp))
        (fun x hx => h.bijective_mfderiv_inclM hx) hb hx'
  · exact h1 x hx (lt_norm_of_mem_boundary
      (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx'))

/-- **The closure on the slice with a handle.** -/
def closure (hγ : γ.tori = ∅) {oK : Manifold.Orientation (𝓡 3) e.slice}
    (hK : ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt oY (fun y => y.1.2) y) :
    (sutures γ hγ).Closure oK where
  T := C.T
  genusT := C.genusT
  isOfType := C.isOfType
  edge := C.edge
  edge_isEmbedding := C.edge_isEmbedding
  edge_disjoint := C.edge_disjoint
  boundary_eq := C.boundary_eq
  inclM := h.inclM
  inclT := h.inclT
  glue i z t := Subtype.ext (Prod.ext rfl (C.glue i z t))
  cover := by
    have h1 := h.image_inclM univ
    have h2 := h.image_inclT univ
    rw [preimage_univ, image_univ, image_univ] at h1
    rw [image_univ, image_univ] at h2
    rw [h1, h2, ← preimage_union, C.cover, preimage_univ]
  injOn_inclM_plus x hx y hy hxy := Subtype.ext (Prod.ext (congrArg (fun y => y.1.1) hxy)
    (congrArg ClosedBall.val (C.injOn_inclM_plus hx hy (congrArg (fun y => y.1.2) hxy))))
  injOn_inclM_minus x hx y hy hxy := Subtype.ext (Prod.ext (congrArg (fun y => y.1.1) hxy)
    (congrArg ClosedBall.val (C.injOn_inclM_minus hx hy (congrArg (fun y => y.1.2) hxy))))
  injOn_inclT_plus p hp q hq hpq := C.injOn_inclT_plus hp hq (congrArg (fun y => y.1.2) hpq)
  injOn_inclT_minus p hp q hq hpq := C.injOn_inclT_minus hp hq (congrArg (fun y => y.1.2) hpq)
  meet_plus x hx t ht y hxy := by
    obtain ⟨i, z, h1, h2⟩ := C.meet_plus _ hx t ht y (congrArg (fun y => y.1.2) hxy)
    exact ⟨i, z, h1, Subtype.ext (Prod.ext (congrArg (fun y => y.1.1) hxy)
      (congrArg ClosedBall.val h2))⟩
  meet_minus x hx t ht y hxy := by
    obtain ⟨i, z, h1, h2⟩ := C.meet_minus _ hx t ht y (congrArg (fun y => y.1.2) hxy)
    exact ⟨i, z, h1, Subtype.ext (Prod.ext (congrArg (fun y => y.1.1) hxy)
      (congrArg ClosedBall.val h2))⟩
  top_eq_bottom := by
    refine (congrArg₂ _ (h.image_inclM _) (h.image_inclT _)).trans (Eq.trans ?_
      (congrArg₂ _ (h.image_inclM _) (h.image_inclT _)).symm)
    exact congrArg (preimage fun y : e.slice => y.1.2) C.top_eq_bottom
  contMDiffOn_inclM x hx := by
    rw [corners_sutures] at hx
    exact (h.contMDiffAt_inclM hx).contMDiffWithinAt
  positive x hx := by
    rw [corners_sutures] at hx
    have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by simp⟩⟩
    let w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) _ := orientation.toFun x
    obtain ⟨A, hA, hA'⟩ := h.preservesAt_inclM hK hx
    let T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
    let b := w.someBasis (Fintype.card_fin _)
    have hr (n : ℕ) (p : n = n) (v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin n)) :
        _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr p) v = v := by simp
    refine ⟨b, b.map T, w.someBasis_orientation _, Eq.trans ?_ hA', fun j => ?_⟩
    · exact ((b.orientation_map T).trans (congrArg (_root_.Orientation.map _ T)
        (w.someBasis_orientation _))).trans (hr _ _ _).symm
    · first
        | exact (b.map_apply T j).trans (hA (b j))
        | exact ((b.map_apply T j).trans (hA (b j))).symm
  dual y := C.dual y.1.2
  contMDiff_dual := C.contMDiff_dual.comp (contMDiff_snd.comp e.contMDiff_val)
  norm_dual y := C.norm_dual _
  dual_eq_one y := by
    change _ ↔ y ∈ h.inclM '' (toBall ⁻¹' γ.rPlus) ∪ h.inclT '' _
    rw [h.image_inclM, h.image_inclT]
    exact C.dual_eq_one _
  dual_regular y hy := by
    obtain ⟨A, hA, -⟩ := hK y fun h1 =>
      h.notMem_source ((C.dual_eq_one _).1 hy) (e.core_subset h1)
    exact GaugeAnalysis.KnotClosure.angularForm_comp_ne_zero
      (C.contMDiff_dual.mdifferentiable (by simp) _)
      ((contMDiff_snd.comp e.contMDiff_val).mdifferentiable (by simp) y)
      ((funext hA : ⇑A = _) ▸ A.surjective) (C.dual_regular _ hy)
  dual_outward x hx ν hν := by
    have hx' : toBall x ∉ γ.annuli := fun h' => hx.2 ((annuli_sutures hγ).superset h')
    have hc : toBall x ∉ γ.corners := fun h' => hx' (corners_subset_annuli h')
    have hb : (𝓡∂ 3).IsBoundaryPoint (toBall x) := γ.boundary_eq.superset (.inl (.inl (.inl hx.1)))
    have hd := contMDiff_toBall.mdifferentiable (by simp) x
    have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) toBall x) := by
      obtain ⟨A, hA, -⟩ := preservesAt_toBall (x := x)
        (lt_norm_of_mem_boundary (preimage_toBall_boundary.le hb))
      exact (funext hA : ⇑A = _) ▸ A.bijective
    have hp : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y : e.slice => y.1.2) (h.inclM x) :=
      (contMDiff_snd.comp e.contMDiff_val).mdifferentiable (by simp) _
    refine (C.dual_outward _ ⟨hx.1, hx'⟩ _ (hν.map_mfderiv hd hbij hb)).trans_eq ?_
    refine Eq.trans ?_ (GaugeAnalysis.KnotClosure.angularForm_comp
      (C.contMDiff_dual.mdifferentiable (by simp) _) hp _).symm
    refine congrArg (fun v => Manifold.angularForm (𝓡 3) C.dual (C.inclM (toBall x)) fun _ => v) ?_
    refine (mfderiv_comp_apply x
      ((InstantonKnot.contMDiffAt_inclM C hc).mdifferentiableAt (by simp)) hd ν).symm.trans ?_
    exact mfderiv_comp_apply x hp ((h.contMDiffAt_inclM hc).mdifferentiableAt (by simp)) ν

variable (hγ : γ.tori = ∅) {oK : Manifold.Orientation (𝓡 3) e.slice}
  (hK : ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt oY (fun y => y.1.2) y)

theorem surface_closure : (h.closure hγ hK).surface = (fun y => y.1.2) ⁻¹' C.surface :=
  congrArg₂ (· ∪ ·) (h.image_inclM _) (h.image_inclT _)

theorem genus_closure : (h.closure hγ hK).genus = C.genus := by
  rw [SuturedManifold.Closure.genus, SuturedManifold.Closure.genus, h.surface_closure,
    AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (Ball.preimageHomeomorph fun y => h.notMem_core (y := y))]

theorem hasNonseparatingCurve_closure (hC : C.HasNonseparatingCurve) :
    (h.closure hγ hK).HasNonseparatingCurve := by
  obtain ⟨c, hc, hc', h1, h2⟩ := hC
  have key {S : Set (Icc (-1 : ℝ) 1 × C.T)} (hS : IsConnected (C.surface \ C.inclT '' S)) :
      IsConnected ((h.closure hγ hK).surface \ h.inclT '' S) := by
    rw [h.surface_closure, h.image_inclT]
    exact Ball.isConnected_preimage (fun y hy => h.notMem_core hy.1) hS
  exact ⟨c, hc, hc', key h1, key h2⟩

/-- The standard curves stay. -/
theorem isStandardCurve_closure {w : Set Y} (hw : IsStandardCurve C w) :
    IsStandardCurve (h.closure hγ hK) ((fun y => y.1.2) ⁻¹' w) := by
  obtain ⟨hw, t₀, ht₀, h1, rfl⟩ := hw
  refine ⟨isTransverseCurve_preimage C.contMDiff_dual ?_ hw, t₀, ht₀,
    Subtype.ext (Prod.ext rfl h1), (h.image_inclT _).symm⟩
  rintro _ ⟨p, -, rfl⟩ h2
  exact h.inclT_notMem p (e.core_subset h2)

end IsBallOf

/-- **A closure of the ball with a handle** in the cylinder over a closure of the ball.  It has a
sphere that is crossed once by a closed curve off the surface and the standard curves. -/
theorem exists_closure [CompactSpace Y] (hγ : γ.tori = ∅) (C : γ.Closure oY) :
    ∃ (e : Ball Y) (oK : Manifold.Orientation (𝓡 3) e.slice) (C' : (sutures γ hγ).Closure oK),
      (∃ c t b, IsCrossNeck oK oY c t b ∧ ∀ y, c (0, y) = y) ∧
      (∀ y, C'.dual y = C.dual y.1.2) ∧ C'.genus = C.genus ∧
      (C.HasNonseparatingCurve → C'.HasNonseparatingCurve) ∧
      (∀ w, IsStandardCurve C w → IsStandardCurve C' ((fun y => y.1.2) ⁻¹' w)) ∧
      ∃ (E : e.slice → ℂ) (O : Set e.slice) (c : ℝ → e.slice), IsCircleMap E ∧
        (∀ y, E y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0) ∧ Surface.IsOfType {y | E y = 1} 0 0 0 ∧
        IsOpen O ∧ IsClosedCurve O c ∧ HasDegree E c (-1) ∧ (∀ y ∈ O, C'.dual y ≠ 1) ∧
        (∀ y ∉ O, E y = -1 ∧ oK.PreservesAt oY (fun y => y.1.2) y) ∧
        ∀ w, IsStandardCurve C w → ∀ y ∈ O, y.1.2 ∉ w := by
  obtain ⟨e, h⟩ := exists_isBallOf C
  obtain ⟨oK, hc, hK⟩ := e.exists_isCrossNeck oY
  obtain ⟨c, hcO, hcE⟩ := e.exists_loop
  refine ⟨e, oK, h.closure hγ hK, hc, fun _ => rfl, h.genus_closure hγ hK,
    h.hasNonseparatingCurve_closure hγ hK, fun _ => h.isStandardCurve_closure hγ hK, e.turn, _, c,
    Ball.isCircleMap_turn, fun _ => Ball.mfderiv_turn_ne_zero, Ball.isOfType_fibre,
    e.open_source.preimage (continuous_snd.comp continuous_subtype_val), hcO, hcE, fun y hy hy' =>
      h.notMem_source ((C.dual_eq_one _).1 hy') hy, fun y hy => ?_, ?_⟩
  · have h1 : y.1.2 ∉ e.core := fun h1 => hy (e.core_subset h1)
    exact ⟨Ball.turn_eq_neg_one ((Ball.mem_slice_iff_of_notMem_core h1).1 y.2), hK y h1⟩
  · rintro _ ⟨-, t, -, -, rfl⟩ y hy ⟨p, -, hp⟩
    exact h.inclT_notMem p (hp ▸ hy)

end FurtherProofs.InstantonKnot.Handle

end
