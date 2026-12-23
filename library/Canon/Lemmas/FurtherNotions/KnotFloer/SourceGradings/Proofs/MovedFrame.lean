/-
The zero surgery of a marked diagram with the circles and the regions of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroSurgery

/-!
# Winding frames with moved basepoints

The basepoints of a winding frame can be moved inside their regions.  So a marked diagram has a zero
surgery as soon as a winding frame has its circles, as sets, and its two regions.

## Main results

* `FloerAnalysis.Surgery.exists_diffeomorph_pair`: two points moved inside their regions.
* `FloerAnalysis.Surgery.WindingFrame.exists_moved`: the frame.
* `FurtherNotions.KnotFloer.exists_isZeroSurgery_of_mem_region`: the zero surgery.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Two points moved inside their regions** by a diffeomorphism, isotopic to the identity, that
fixes all other regions. -/
theorem exists_diffeomorph_pair {U : Set S} (hU : IsOpen U) {w w' z z' : S} (h : w ≠ z)
    (h' : w' ≠ z') (hwU : w' ∈ U) (hzU : z' ∈ U) (hw : w ∈ connectedComponentIn U w')
    (hz : z ∈ connectedComponentIn U z') :
    ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, φ w = w' ∧ φ z = z' ∧ (∀ x ∉ U, φ x = x) ∧
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) ∧
        Manifold.IsSmoothlyIsotopicRefl φ := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨φ, hφ, hφfix, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) hU.connectedComponentIn isPreconnected_connectedComponentIn
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hw (mem_connectedComponentIn hwU)
  have hφz : φ z ∈ connectedComponentIn U z' := by
    by_cases hzw : z ∈ connectedComponentIn U w'
    · rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hzw]
      by_contra hn
      exact hn ((φ.injective (hφfix _ hn)).symm ▸ hzw)
    · rw [hφfix z hzw]
      exact hz
  obtain ⟨ψ, hψ, hψfix, hψw, hψo, hψi⟩ := Manifold.exists_diffeomorph_apply_eq_of_finite
    (I := 𝓘(ℝ, ℂ)) (by simp) hU.connectedComponentIn isPreconnected_connectedComponentIn
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w')
    ⟨hφz, fun e => h (φ.injective (hφ.trans (mem_singleton_iff.1 e).symm))⟩
    ⟨mem_connectedComponentIn hzU, fun e => h' (mem_singleton_iff.1 e).symm⟩
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation S
  refine ⟨φ.trans ψ, ?_, hψ, fun x hx => ?_, fun x => det_mfderiv_pos_of_preserves ho ho
    ((hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
      (φ.contMDiff.mdifferentiable (by simp)) x), hφi.trans hψi⟩
  · show ψ (φ w) = w'
    rw [hφ]
    exact hψw _ rfl
  · show ψ (φ x) = x
    rw [hφfix x fun h => hx (connectedComponentIn_subset _ _ h),
      hψfix x fun h => hx (connectedComponentIn_subset _ _ h)]

/-- **A frame with moved basepoints**: two points in the regions of the basepoints of a winding
frame are the basepoints of one with the same circles. -/
theorem WindingFrame.exists_moved {d : ℕ} (F : WindingFrame S d) {w z : S} (hwz : w ≠ z)
    (hw : F.wPoint ∈ connectedComponentIn (circleSet F.lower ∪ circleSet F.core)ᶜ w)
    (hz : F.zPoint ∈ connectedComponentIn (circleSet F.lower ∪ circleSet F.core)ᶜ z) :
    ∃ F' : WindingFrame S d, F'.lower = F.lower ∧ F'.core = F.core ∧ F'.wPoint = w ∧
      F'.zPoint = z := by
  have hU : IsOpen (circleSet F.lower ∪ circleSet F.core)ᶜ := by
    have hcl : ∀ {g : Fin d → Circle → S}, CurveFamily.IsCurveFamily g → IsClosed (circleSet g) :=
      fun h => isClosed_iUnion_of_finite fun i => (isCompact_range (h.continuous i)).isClosed
    exact ((hcl F.isCurveFamily_lower).union (hcl F.isCurveFamily_core)).isOpen_compl
  have hmem : ∀ {x y : S}, x ∈ connectedComponentIn (circleSet F.lower ∪ circleSet F.core)ᶜ y →
      y ∈ (circleSet F.lower ∪ circleSet F.core)ᶜ := fun h => by
    by_contra hy
    rw [connectedComponentIn_eq_empty hy] at h
    exact h
  obtain ⟨φ, hφw, hφz, hfix, hpos, -⟩ := exists_diffeomorph_pair hU (fun h => by
    obtain ⟨h2, -⟩ := (F.isBand F.μ).injective (F.s₀, -(1 / 4)) (F.s₀, 1 / 4) (by norm_num)
      (by norm_num) h
    norm_num at h2) hwz (hmem hw) (hmem hz) hw hz
  refine ⟨F.transport φ hpos, funext fun i => funext fun t => hfix _ fun h => h (Or.inl
    (mem_iUnion.2 ⟨i, t, rfl⟩)), ?_, hφw, hφz⟩
  rw [F.core_transport]
  exact funext fun i => funext fun t => hfix _ fun h => h (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))

end FloerAnalysis.Surgery

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **The zero surgery of a marked diagram** whose circles are those of a winding frame as sets and
whose basepoints are in the regions of the frame's. -/
theorem exists_isZeroSurgery_of_mem_region (D : AnalyticDiagram o)
    (F : WindingFrame D.Surface (D.genus + 1 - 1)) (hl : F.lower = D.lower)
    (hu : ∀ i, range (F.core i) = range (D.upper i)) {z : D.Surface} (hz : D.basepoint ≠ z)
    (hFw : F.wPoint ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ D.basepoint)
    (hFz : F.zPoint ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ z)
    (hA : D.IsAdmissible) :
    ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀) (_ : IsManifold (𝓡 3) ∞ Y₀)
      (o₀ : Manifold.Orientation (𝓡 3) Y₀) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
      (D₀ : AnalyticDiagram o₀) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ),
      D₀.IsAdmissible ∧ IsZeroSurgery D z c D₀ e P := by
  have hcs : circleSet F.core = circleSet D.upper := iUnion_congr hu
  rw [← hl, ← hcs] at hFw hFz
  obtain ⟨F', hl', hu', hw', rfl⟩ := F.exists_moved hz hFw hFz
  exact exists_isZeroSurgery_of_frame D F' (hl'.trans hl) (fun i => hu' ▸ hu i) hw' hA

end FurtherNotions.KnotFloer

end
