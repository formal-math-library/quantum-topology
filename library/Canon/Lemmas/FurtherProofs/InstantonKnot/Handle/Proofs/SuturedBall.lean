/-
The ball of a closure of a sutured ball.
-/
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Surface

/-!
# The ball of a closure

The interior of a sutured ball is a ball in each closure.  Over this ball the slice of the cylinder
over the closure gets a handle.  So the slice consists of the ball with a handle and of the other
piece of the closure.

## Main definitions and results

* `FurtherProofs.InstantonKnot.Handle.IsBallOf`
* `FurtherProofs.InstantonKnot.Handle.exists_isBallOf`
* `FurtherProofs.InstantonKnot.Handle.IsBallOf.inclM`
* `FurtherProofs.InstantonKnot.Handle.IsBallOf.inclT`
-/

open Set Filter Topology Function Manifold Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {γ : SuturedManifold (ClosedBall.orientation 3)} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {e : Ball Y}

/-- The ball `e` is the interior of the sutured ball in its closure `C`. -/
structure IsBallOf (C : γ.Closure oY) (e : Ball Y) : Prop where
  source_eq : e.source = C.inclM '' (𝓡∂ 3).interior (ClosedBall 3)
  apply_inclM : ∀ x ∈ (𝓡∂ 3).interior (ClosedBall 3), e.toFun (C.inclM x) = x.val

theorem notMem_rPlus {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).interior (ClosedBall 3)) :
    x ∉ γ.rPlus := fun h => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (γ.boundary_eq.superset (.inl (.inl (.inl h)))) hx

theorem notMem_rMinus {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).interior (ClosedBall 3)) :
    x ∉ γ.rMinus := fun h => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (γ.boundary_eq.superset (.inl (.inl (.inr h)))) hx

theorem toBall_mem_interior {x : piece} (hx : x ∈ (𝓡∂ 3).interior piece) :
    toBall x ∈ (𝓡∂ 3).interior (ClosedBall 3) := by
  rw [ClosedBall.interior_eq]
  exact isInteriorPoint_iff.1 hx

/-- The interior is embedded, away from the rest. -/
theorem eq_of_inclM_eq {x y : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).interior (ClosedBall 3))
    (h : C.inclM x = C.inclM y) : x = y := by
  by_cases hy : y ∈ γ.rMinus
  · exact C.injOn_inclM_minus (notMem_rPlus hx) (disjoint_right.1 γ.disjoint_rPlus_rMinus hy) h
  · exact C.injOn_inclM_plus (notMem_rMinus hx) hy h

theorem inclT_ne_inclM {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).interior (ClosedBall 3))
    (p : Icc (-1 : ℝ) 1 × C.T) : C.inclM x ≠ C.inclT p := fun h => by
  have h1 (i z) : x ≠ γ.collar i (z, (p.1 : ℝ)) := fun h1 =>
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1 (h1 ▸ γ.collar_subset i ⟨_, rfl⟩) hx
  by_cases hp : (p.1 : ℝ) = -1
  · obtain ⟨i, z, -, h2⟩ := C.meet_minus x (notMem_rPlus hx) p.1 (by rw [hp]; norm_num) p.2 h
    exact h1 i z h2
  · obtain ⟨i, z, -, h2⟩ := C.meet_plus x (notMem_rMinus hx) p.1 hp p.2 h
    exact h1 i z h2

theorem exists_isBallOf (C : γ.Closure oY) : ∃ e : Ball Y, IsBallOf C e := by
  have hU : IsOpen ((𝓡∂ 3).interior (ClosedBall 3)) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have : Nonempty (ClosedBall 3) := ⟨.mk 0 (by simp)⟩
  obtain ⟨P, hP, hP', hPf⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := 𝓡∂ 3) (J := 𝓡 3)
    (U := (𝓡∂ 3).interior (ClosedBall 3)) (fun x hx => isLocalDiffeomorphAt_inclM C hx)
    (fun x hx y _ h => eq_of_inclM_eq hx h) hU
  obtain ⟨Q, hQ, hQ', hQf⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := 𝓡∂ 3) (J := 𝓡 3)
    (n := ∞) (U := (𝓡∂ 3).interior (ClosedBall 3))
    (fun x hx => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
      (.of_forall fun y => ClosedBall.contMDiff_val y) (ClosedBall.bijective_mfderiv_val x))
    (fun x _ y _ h => ClosedBall.ext h) hU
  refine ⟨⟨P.symm.trans Q, ?_⟩, ?_, fun x hx => ?_⟩
  · refine (inter_eq_left.2 fun v hv => ?_).trans (hQ'.trans ?_)
    · exact hP.ge (hQ.le (Q.map_target hv))
    · rw [ClosedBall.interior_eq]
      ext v
      refine ⟨?_, fun hv => ⟨.mk v (mem_ball_zero_iff.1 hv).le, mem_ball_zero_iff.1 hv, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 hx
  · refine (inter_eq_left.2 fun y hy => ?_).trans hP'
    exact hQ.ge (hP.le (P.map_target hy))
  · have h1 : P.symm (C.inclM x) = x := by
      rw [← hPf]
      exact P.left_inv (hP.ge hx)
    exact (congrArg Q h1).trans (congrFun hQf x)

namespace IsBallOf

variable (h : IsBallOf C e)
include h

theorem inclT_notMem (p : Icc (-1 : ℝ) 1 × C.T) : C.inclT p ∉ e.source := by
  rw [h.source_eq]
  rintro ⟨x, hx, hp⟩
  exact inclT_ne_inclM hx p hp

theorem inclM_mem_iff {x : ClosedBall 3} :
    C.inclM x ∈ e.source ↔ x ∈ (𝓡∂ 3).interior (ClosedBall 3) := by
  rw [h.source_eq]
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨y, hy, hxy⟩
  exact eq_of_inclM_eq hy hxy ▸ hy

theorem height_inclM (t : ℝ) (x : ClosedBall 3) : e.height (t, C.inclM x) = level (t, x.val) := by
  by_cases hx : x ∈ (𝓡∂ 3).interior (ClosedBall 3)
  · rw [Ball.height_of_mem (h.inclM_mem_iff.2 hx), h.apply_inclM x hx]
  · have h1 : ‖x.val‖ = 1 := by
      rw [ClosedBall.interior_eq] at hx
      exact x.norm_val_le.antisymm (not_lt.1 hx)
    rw [Ball.height_of_notMem (mt h.inclM_mem_iff.1 hx),
      (level_eventuallyEq (p := (t, x.val)) (by rw [h1]; norm_num)).self_of_nhds]

theorem height_inclT (t : ℝ) (p : Icc (-1 : ℝ) 1 × C.T) : e.height (t, C.inclT p) = ramp t :=
  Ball.height_of_notMem (h.inclT_notMem p)

/-- The map of the ball with a handle to the slice. -/
def inclM : C(piece, e.slice) where
  toFun x := ⟨(x.1.1, C.inclM (toBall x)), Ball.mem_slice_iff.2 ((h.height_inclM _ _).trans x.2.1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (C.inclM.continuous.comp contMDiff_toBall.continuous)

/-- The map of the other piece to the slice. -/
def inclT : C(Icc (-1 : ℝ) 1 × C.T, e.slice) where
  toFun p := ⟨(0, C.inclT p),
    Ball.mem_slice_iff.2 ((h.height_inclT _ _).trans (ramp_eq_zero_iff.2 rfl))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.prodMk C.inclT.continuous

theorem image_inclM (S : Set (ClosedBall 3)) :
    h.inclM '' (toBall ⁻¹' S) = (fun y => y.1.2) ⁻¹' (C.inclM '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨x, hx, hy⟩
    have h1 : level (y.1.1, x.val) = 0 := by
      rw [← h.height_inclM, hy]
      exact Ball.mem_slice_iff.1 y.2
    have h2 : 0 ≤ 1 - ‖x.val‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) x.norm_val_le)
    exact ⟨⟨(y.1.1, x.val), h1, h2⟩, hx, Subtype.ext (Prod.ext rfl hy)⟩

theorem image_inclT (S : Set (Icc (-1 : ℝ) 1 × C.T)) :
    h.inclT '' S = (fun y => y.1.2) ⁻¹' (C.inclT '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨x, hx, hy⟩
    have h1 : ramp y.1.1 = 0 := by
      rw [← h.height_inclT _ x, hy]
      exact Ball.mem_slice_iff.1 y.2
    exact ⟨x, hx, Subtype.ext (Prod.ext (ramp_eq_zero_iff.1 h1).symm hy)⟩

theorem inclM_mem_core_iff {x : ClosedBall 3} : C.inclM x ∈ e.core ↔ ‖x.val‖ ≤ 3 / 4 := by
  by_cases hx : x ∈ (𝓡∂ 3).interior (ClosedBall 3)
  · rw [Ball.mem_core_iff (h.inclM_mem_iff.2 hx), h.apply_inclM x hx]
  · refine iff_of_false (fun h' => hx (h.inclM_mem_iff.1 (e.core_subset h'))) fun h' => hx ?_
    rw [ClosedBall.interior_eq]
    exact h'.trans_lt (by norm_num)

theorem notMem_source {y : Y} (hy : y ∈ C.surface) : y ∉ e.source := by
  rcases hy with ⟨x, hx, rfl⟩ | ⟨p, -, rfl⟩
  · exact fun h' => notMem_rPlus (h.inclM_mem_iff.1 h') hx
  · exact h.inclT_notMem p

theorem notMem_core {y : Y} (hy : y ∈ C.surface) : y ∉ e.core :=
  fun h' => h.notMem_source hy (e.core_subset h')

end IsBallOf

end FurtherProofs.InstantonKnot.Handle

end
