/-
Motions of the open square read on the torus.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twists

/-!
# Motions of the square on the torus

A supported family of diffeomorphisms of the open square of side one about the origin fixes the
border of the square, so it is a path of homeomorphisms of the torus.

## Main results

* `FurtherTheory.SMoveTorus.continuous_family_of_surjective`: continuity of a family of maps from
  a compact space covering the source.
* `FurtherTheory.SMoveTorus.exists_torusMotion`: the path of homeomorphisms.
-/

open Set Function Metric Topology AlgebraicTopology
open scoped Manifold unitInterval
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- A family of maps is continuous when it is so on a compact space covering the source. -/
theorem continuous_family_of_surjective {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {q : K → X} (hq : Continuous q)
    (hs : Surjective q) {G : I × X → Y} (hG : Continuous fun p : I × K => G (p.1, q p.2)) :
    Continuous G :=
  ((continuous_id.prodMap hq).isClosedMap.isQuotientMap (continuous_id.prodMap hq)
    (surjective_id.prodMap hs)).continuous_iff.2 hG

/-- The closed square of side one about the origin. -/
def closedSquare : Set ℂ :=
  {y | |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2}

/-- The open square of side one about the origin. -/
def openSquare : Set ℂ :=
  {y | |y.re| < 1 / 2 ∧ |y.im| < 1 / 2}

theorem isCompact_closedSquare : IsCompact closedSquare := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le
    (f := fun y : ℂ => |y.re|) (by fun_prop) continuous_const).inter (isClosed_le
    (f := fun y : ℂ => |y.im|) (by fun_prop) continuous_const))
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun y hy =>
      mem_closedBall_zero_iff.2 ?_)
  exact (Complex.norm_le_abs_re_add_abs_im y).trans (by linarith [hy.1, hy.2])

theorem centredLift_mem_closedSquare (q : Manifold.FlatTorus 2) :
    centredLift q ∈ closedSquare := by
  obtain ⟨⟨a, b⟩, c, d⟩ := centredLift_mem q
  exact ⟨abs_le.2 ⟨a, b.le⟩, abs_le.2 ⟨c, d.le⟩⟩

section Motion

variable {Θ : ℝ → ℂ → ℂ} (h : Manifold.IsSupportedFamily openSquare Θ)

include h

theorem torusPoint_motion (t : ℝ) {y : ℂ} (hy : y ∈ closedSquare) :
    torusPoint (Θ t (centredLift (torusPoint y))) = torusPoint (Θ t y) := by
  rcases centredLift_eq_or hy with e | ⟨h1, h2⟩
  · rw [e]
  · have out : ∀ z : ℂ, (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2) → z ∉ openSquare := fun z hz k => by
      rcases hz with hz | hz <;> [linarith [k.1]; linarith [k.2]]
    rw [h.eq_of_notMem _ (out _ h1), h.eq_of_notMem _ (out _ h2), torusPoint_centredLift]

theorem motion_mem_closedSquare (t : ℝ) {y : ℂ} (hy : y ∈ closedSquare) :
    Θ t y ∈ closedSquare := by
  by_cases h' : y ∈ openSquare
  · exact ⟨(h.mapsTo t h').1.le, (h.mapsTo t h').2.le⟩
  · rwa [h.eq_of_notMem t h']

theorem continuous_motion : Continuous fun p : I × Manifold.FlatTorus 2 =>
    torusPoint (Θ p.1 (centredLift p.2)) := by
  have : CompactSpace closedSquare := isCompact_iff_compactSpace.1 isCompact_closedSquare
  refine continuous_family_of_surjective (q := fun y : closedSquare => torusPoint y)
    (continuous_torusPoint.comp continuous_subtype_val)
    (fun q => ⟨⟨centredLift q, centredLift_mem_closedSquare q⟩, torusPoint_centredLift q⟩) ?_
  have e : (fun p : I × closedSquare => torusPoint (Θ p.1 (centredLift (torusPoint p.2)))) =
      fun p => torusPoint (Θ p.1 p.2) := funext fun p => torusPoint_motion h _ p.2.2
  rw [e]
  exact continuous_torusPoint.comp (h.1.continuous.comp ((continuous_subtype_val.comp
    continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))

/-- A motion of the open square is a path of homeomorphisms of the torus. -/
theorem exists_torusMotion : ∃ F : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2,
    (Continuous fun p : I × Manifold.FlatTorus 2 => F p.1 p.2) ∧ F 0 = Homeomorph.refl _ ∧
      ∀ t : I, ∀ y ∈ closedSquare, F t (torusPoint y) = torusPoint (Θ t y) := by
  obtain ⟨Θ', h', hinv⟩ := h.exists_inverse
  have cancel : ∀ {Φ Ψ : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily openSquare Φ →
      Manifold.IsSupportedFamily openSquare Ψ → (∀ t y, Ψ t (Φ t y) = y) →
      ∀ (t : ℝ) (q : Manifold.FlatTorus 2), torusPoint (Ψ t (centredLift
        (torusPoint (Φ t (centredLift q))))) = q := fun hΦ hΨ hc t q => by
    rw [torusPoint_motion hΨ t (motion_mem_closedSquare hΦ t (centredLift_mem_closedSquare q)),
      hc, torusPoint_centredLift]
  refine ⟨fun t =>
    { toFun := fun q => torusPoint (Θ t (centredLift q))
      invFun := fun q => torusPoint (Θ' t (centredLift q))
      left_inv := cancel h h' (fun t y => (hinv t y).1) t
      right_inv := cancel h' h (fun t y => (hinv t y).2) t
      continuous_toFun := (continuous_motion h).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (continuous_motion h').comp (continuous_const.prodMk continuous_id) },
    continuous_motion h, Homeomorph.ext fun q => ?_, fun t y hy => torusPoint_motion h t hy⟩
  show torusPoint (Θ ((0 : I) : ℝ) (centredLift q)) = q
  rw [show ((0 : I) : ℝ) = 0 from rfl, h.2.1, torusPoint_centredLift]

end Motion

end FurtherTheory.SMoveTorus

end
