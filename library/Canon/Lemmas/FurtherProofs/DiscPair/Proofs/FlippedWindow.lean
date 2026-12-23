/-
Strands in windows that run upright.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.MiddleStrands

/-!
# Upright strands

The integer windows read strands that run along the first coordinate.  Strands along the second
coordinate are read on the polygon with the two coordinates exchanged.

## Main definitions

* `FurtherProofs.DiscPair.planeFlip`, `FurtherProofs.DiscPair.flippedPolygon`.

## Main results

* `FurtherProofs.DiscPair.hasStrands_of_placedLink`.
* `FurtherProofs.DiscPair.hasStrands_of_fits_flipped`.
-/

noncomputable section

open Diagram Diagram.IntPolygons Set
open FarFloer.HaydenSundberg TopologicalFour.BallSurfaces
open scoped Manifold

namespace FurtherProofs.DiscPair

variable {n : ℕ} {c z : ℝ} {e f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The coordinates of a placed point in a window are those of the point in the window moved
back. -/
theorem windowCoord_windowPlacement (x y : EuclideanSpace ℝ (Fin 3))
    (h : y = windowPlacement f 0 x) :
    windowCoord e (y 0, y 1) = windowCoord (e.trans f.symm) (x 0, x 1) := by
  subst h
  have h1 : (!₂[windowPlacement f 0 x 0, windowPlacement f 0 x 1] : EuclideanSpace ℝ (Fin 2)) =
      f (vertProj x) := by
    rw [← vertProj_windowPlacement f 0 x]
    rfl
  show e.symm _ = e.symm (f _)
  exact congrArg e.symm h1

/-- Strands of a placed link are strands of the link in the window moved back. -/
theorem hasStrands_of_placedLink
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : HasStrands (placedLink f 0 K) e z c ∅) : HasStrands K (e.trans f.symm) z c ∅ := by
  have hK : ∀ i t, placedLink f 0 K i t = windowPlacement f 0 (K i t) := fun _ _ => rfl
  have hmem : ∀ x, windowPlacement f 0 x ∈ (placedLink f 0 K).carrier ↔ x ∈ K.carrier := fun x => by
    rw [← symm_mem_carrier_iff hK, (windowPlacement f 0).symm_apply_apply]
  have h2 : ∀ x, windowPlacement f 0 x 2 = x 2 := fun x => by
    rw [windowPlacement_apply_two, add_zero]
  refine ⟨h.c_pos, h.c_lt, fun p hp h0 h1 => ?_, fun p h1 h0 hz => ?_, fun i θ h0 h1 hz => ?_⟩
  · rw [← windowCoord_windowPlacement p _ rfl] at h0 h1 ⊢
    have := h.window _ ((hmem p).2 hp) h0 h1
    rw [h2] at this
    exact .inr (this.resolve_left (notMem_empty _))
  · rw [← windowCoord_windowPlacement p _ rfl] at h0 h1
    exact (hmem p).1 (h.mem _ h1 h0 ((h2 p).trans hz))
  · rw [← windowCoord_windowPlacement _ _ rfl] at h0 h1 ⊢
    obtain ⟨a, ha, hd2, hd⟩ := h.velocity i θ h0 h1 ((h2 _).trans hz)
    have hdK : DifferentiableAt ℝ (K i) θ := ((K.contDiff i).differentiable (by simp)) θ
    have hdL : DifferentiableAt ℝ (placedLink f 0 K i) θ :=
      (((placedLink f 0 K).contDiff i).differentiable (by simp)) θ
    refine ⟨a, ha, ?_, ?_⟩
    · have hc : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t}, DifferentiableAt ℝ γ t →
          deriv (fun s => γ s 2) t = deriv γ t 2 := fun {γ t} hγ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hγ.hasDerivAt).deriv
      rw [← hc hdK, ← hd2, ← hc hdL]
      exact congrArg (deriv · θ) (funext fun s => (h2 _).symm)
    · have hp : DifferentiableAt ℝ (fun s => vertProj (K i s)) θ :=
        ((contDiff_vertProj_comp (K.contDiff i)).differentiable (by simp)) θ
      have hv : vertProj (deriv (placedLink f 0 K i) θ) = f.linear (vertProj (deriv (K i) θ)) := by
        rw [← deriv_vertProj_comp hdL, ← deriv_vertProj_comp hdK, ← deriv_affineEquiv_comp _ hp]
        exact congrArg (deriv · θ) (funext fun s => vertProj_windowPlacement f 0 _)
      refine f.linear.injective (hv.symm.trans (hd.trans ?_))
      rw [map_smul]
      exact congrArg (a • ·) (f.linear.apply_symm_apply _).symm

/-- The bijection of the plane that exchanges the coordinates. -/
def planeFlip : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 2) 1)).toLinearEquiv.toAffineEquiv

theorem planeFlip_apply (v : EuclideanSpace ℝ (Fin 2)) : planeFlip v = !₂[v 1, v 0] := by
  ext i
  fin_cases i <;> simp [planeFlip, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The map of space over the exchange of the coordinates. -/
def spaceFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)

theorem spaceFlip_apply (x : EuclideanSpace ℝ (Fin 3)) : spaceFlip x = !₂[x 1, x 0, x 2] := by
  ext i
  fin_cases i <;> simp [spaceFlip, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.swap_apply_def]

theorem windowPlacement_planeFlip (x : EuclideanSpace ℝ (Fin 3)) :
    windowPlacement planeFlip 0 x = spaceFlip x := by
  show pointOver (planeFlip (vertProj x)) (x 2 + 0) = _
  rw [planeFlip_apply, spaceFlip_apply]
  ext i
  fin_cases i <;> simp [pointOver, point, vertProj]

variable {k : ℕ} {m : Fin k → ℕ}

/-- The polygons with the first two coordinates exchanged. -/
def flippedPolygon (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (j : Fin k) (i : Fin (m j + 1)) :
    ℤ × ℤ × ℤ :=
  ((u j i).2.1, (u j i).1, (u j i).2.2)

variable {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}

theorem vertices_flippedPolygon (j : Fin k) (i : Fin (m j + 1)) :
    vertices 1 (flippedPolygon u) j i = spaceFlip (vertices 1 u j i) := by
  rw [spaceFlip_apply]
  ext l
  fin_cases l <;> simp [vertices, IntPolygon.vertices, flippedPolygon]

theorem edgeVector_flippedPolygon (p : Σ j : Fin k, Fin (m j + 1)) :
    edgeVector (flippedPolygon u) p = spaceFlip (edgeVector u p) := by
  simp only [edgeVector, vertices_flippedPolygon, map_sub]

theorem edgePoint_flippedPolygon (p : Σ j : Fin k, Fin (m j + 1)) (τ : ℝ) :
    edgePoint (flippedPolygon u) p τ = spaceFlip (edgePoint u p τ) := by
  obtain ⟨h0, h1, h2⟩ := IntWindow.edgePoint_coord (u := u) p τ
  obtain ⟨g0, g1, g2⟩ := IntWindow.edgePoint_coord (u := flippedPolygon u) p τ
  rw [spaceFlip_apply]
  ext l
  fin_cases l
  exacts [g0.trans h1.symm, g1.trans h0.symm, g2.trans h2.symm]

/-- **Upright strands.**  A link near polygons has upright strands where a window fits the
polygons with the coordinates exchanged. -/
theorem hasStrands_of_fits_flipped {W : IntWindow} (h : W.Fits (flippedPolygon u) (-1))
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {δ : ℝ}
    (hδ₁ : δ < 1) (hδ : ∀ p, δ * |((head u p).2.1 : ℝ) - (tail u p).2.1| ≤ 1)
    (hnear : ∀ i θ, (∃ p τ, τ ∈ Ioo (0 : ℝ) 1 ∧ K i θ = edgePoint u p τ ∧
        ∃ a : ℝ, 0 < a ∧ deriv (K i) θ = a • edgeVector u p) ∨
      ∃ p : Σ j : Fin k, Fin (m j + 1), ‖K i θ - vertices 1 u p.1 p.2‖ ≤ δ)
    (hmem : ∀ p τ, τ ∈ Icc δ (1 - δ) → edgePoint u p τ ∈ K.carrier) :
    HasStrands K ((IntWindow.placement h).trans planeFlip.symm) W.z ((W.cI : ℝ) / W.a) ∅ := by
  have hK : ∀ i t, placedLink planeFlip 0 K i t = spaceFlip (K i t) := fun _ _ =>
    windowPlacement_planeFlip _
  refine hasStrands_of_placedLink (h.hasStrands hδ₁ hδ (fun i θ => ?_) (fun p τ hτ => ?_)
    fun q hq _ => ?_)
  · rcases hnear i θ with ⟨p, τ, hτ, he, a, ha, hd⟩ | ⟨p, hp⟩
    · refine .inl ⟨p, τ, hτ, by rw [hK, he, edgePoint_flippedPolygon], a, ha, ?_⟩
      have hdK : DifferentiableAt ℝ (K i) θ := ((K.contDiff i).differentiable (by simp)) θ
      rw [edgeVector_flippedPolygon, ← map_smul, ← hd]
      refine Eq.trans (congrArg (deriv · θ) (funext (hK i))) ?_
      exact ((spaceFlip.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
        θ hdK.hasDerivAt).deriv
    · exact .inr ⟨p, by rwa [hK, vertices_flippedPolygon, ← map_sub, LinearIsometryEquiv.norm_map]⟩
  · rw [edgePoint_flippedPolygon, ← windowPlacement_planeFlip,
      ← symm_mem_carrier_iff (z := 0) (fun _ _ => rfl), Diffeomorph.symm_apply_apply]
    exact hmem p τ hτ
  · push_cast at hq
    exact absurd hq (by linarith [abs_nonneg (q.2 - W.y₀)])

end FurtherProofs.DiscPair

end
