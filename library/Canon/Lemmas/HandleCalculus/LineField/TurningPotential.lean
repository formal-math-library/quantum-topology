/-
Functions with proportional turnings along loops.
-/
import Canon.Lemmas.HandleCalculus.LineField.TriangleTurning
import Canon.Lemmas.Topology.WindingHom
import Mathlib.Topology.Connected.PathConnected

/-!
# Potentials of turnings

If on a path connected set one function turns along every loop a fixed multiple of what another
turns, then along segments their turnings differ by this multiple up to the differences of one
function.

## Main results

* `Complex.exists_segTurn_potential`: the function.
-/

noncomputable section

open Set

namespace Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V]

/-- **Turnings proportional on loops are proportional on segments up to a difference.** -/
theorem exists_segTurn_potential {S : Set V} (hS : IsPathConnected S) {F G : V → ℂ}
    (hF : ContinuousOn F S) (hF0 : ∀ x ∈ S, F x ≠ 0) (hG : ContinuousOn G S)
    (hG0 : ∀ x ∈ S, G x ≠ 0) {κ : ℝ}
    (hloop : ∀ γ : unitInterval → V, Continuous γ → (∀ t, γ t ∈ S) → γ 1 = γ 0 →
      (logChange fun t => G (γ t)).im = κ * (logChange fun t => F (γ t)).im) :
    ∃ f : V → ℝ, ∀ x y, segment ℝ x y ⊆ S →
      segTurn G x y = κ * segTurn F x y + (f y - f x) := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  obtain ⟨x₀, hx₀, -⟩ := hS
  let F' : S → ℂ := fun x => F x
  let G' : S → ℂ := fun x => G x
  have hFc : Continuous F' := hF.domRestrict
  have hGc : Continuous G' := hG.domRestrict
  let D : ∀ {x y : S}, Path x y → ℝ := fun {x y} p =>
    (pathLogChange G' p).im - κ * (pathLogChange F' p).im
  have hD : ∀ {x y z : S} (p : Path x y) (q : Path y z), D (p.trans q) = D p + D q :=
    fun p q => by
      simp only [D, pathLogChange_trans hGc (fun x : S => hG0 x x.2),
        pathLogChange_trans hFc (fun x : S => hF0 x x.2), add_im]
      ring
  have hD' : ∀ {x y : S} (p : Path x y), D p.symm = -D p := fun p => by
    simp only [D, pathLogChange_symm hGc (fun x : S => hG0 x x.2),
      pathLogChange_symm hFc (fun x : S => hF0 x x.2), neg_im]
    ring
  have hzero : ∀ {x : S} (p : Path x x), D p = 0 := fun p =>
    sub_eq_zero.2 (hloop (fun t => (p t : V)) (continuous_subtype_val.comp p.continuous)
      (fun t => (p t).2) (by simp))
  refine ⟨fun x => if h : x ∈ S then D (PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : S) ⟨x, h⟩) else 0,
    fun x y hxy => ?_⟩
  have hx : x ∈ S := hxy (left_mem_segment ℝ x y)
  have hy : y ∈ S := hxy (right_mem_segment ℝ x y)
  let q : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨AffineMap.lineMap x y (t : ℝ),
        hxy (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2)⟩
      continuous_toFun := Continuous.subtype_mk
        (by simp only [AffineMap.lineMap_apply_module]; fun_prop) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have key := hzero (((PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : S) ⟨x, hx⟩).trans q).trans
    (PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : S) ⟨y, hy⟩).symm)
  rw [hD, hD, hD'] at key
  have hq : D q = segTurn G x y - κ * segTurn F x y := rfl
  rw [hq] at key
  simp only [dif_pos hx, dif_pos hy]
  linarith

end Complex
