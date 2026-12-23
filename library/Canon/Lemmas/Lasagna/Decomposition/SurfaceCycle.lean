/-
Fundamental cycles of compact oriented surfaces with boundary.
-/
import Canon.Lemmas.Bordism.SurfaceBoundaryCollar
import Canon.Lemmas.Bordism.FundamentalCycleExists

/-!
# Fundamental cycles of compact surfaces with boundary

A compact oriented surface with boundary has a collar of its boundary
(`BordismB.exists_collar_of_compact`).  A chain which represents the orientation off the open
collar of width one, pushed by the collapse of the collar, is a fundamental cycle of the surface.

## Main results

* `Manifold.exists_isFundamentalCycle_of_boundary_collar`: a compact oriented manifold whose
  boundary has a collar has a fundamental cycle.
* `Manifold.exists_isFundamentalCycle_surface`: a compact oriented surface has one.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type} [TopologicalSpace P] [ChartedSpace G P] [CompactSpace P]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {c : EuclideanHalfSpace 1 × P → W}

/-- A compact oriented manifold whose boundary has a collar over a compact manifold has a
fundamental cycle. -/
theorem exists_isFundamentalCycle_of_boundary_collar (o : Orientation I W) {n : ℕ}
    (hn : finrank ℝ E = n)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    (hb : I.boundary W = c '' {p | p.1.1 0 = 0}) :
    ∃ w : singularChain W n, IsFundamentalCycle o w := by
  -- the collapse `Ψ` of the collar and the compact set `K` off the open collar of width one
  have hT : ContMDiff I I ∞ (collarTwist c smoothCollapse) :=
    contMDiff_collarTwist_smoothCollapse hc hinj
  let Ψ : C(W, W) := ⟨collarTwist c smoothCollapse, hT.continuous⟩
  let K : Set W := (c '' {q | halfLineCoord q.1 < 1})ᶜ
  have hK : IsCompact K :=
    (hc.isOpenMap _ (isOpen_setOf_halfLineCoord_lt 1)).isClosed_compl.isCompact
  have hKi : ∀ x ∈ K, I.IsInteriorPoint x := fun x hx => by
    by_contra hxi
    obtain ⟨q, hq, rfl⟩ := hb.subset ((I.isInteriorPoint_or_isBoundaryPoint x).resolve_left hxi)
    exact hx ⟨q, (show halfLineCoord q.1 = 0 from hq).trans_lt one_pos, rfl⟩
  obtain ⟨z, hz, hloc⟩ := exists_forall_isLocalCycleAt o hn hK hKi
  refine ⟨singularChainPush n Ψ z, isFundamentalCycle_iff.2 ⟨hn, ?_, fun p' hp' => ?_⟩⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ Ψ (fun x hx => ?_) hz
    rw [hb]
    obtain ⟨q, hq, rfl⟩ := not_not.1 hx
    exact collarTwist_smoothCollapse_mem hinj (le_of_lt hq)
  · have hp'b : p' ∉ c '' {q | halfLineCoord q.1 = 0} := fun h =>
      (I.isInteriorPoint_iff_not_isBoundaryPoint p').1 hp' (hb.symm.subset h)
    obtain ⟨w, hw, hwp, hwu⟩ := exists_collarTwist_smoothCollapse_eq hinj (w' := p') hp'b
    have hwK : w ∈ K := by
      rintro ⟨q, hq, rfl⟩
      exact hw ⟨q, (show halfLineCoord q.1 < 1 from hq).le, rfl⟩
    have hpush := IsLocalCycleAt.push (o := o) (o' := o) hn Ψ (hKi w hwK)
      (by rw [show Ψ w = p' from hwp]; exact hp')
      ((hT w).mdifferentiableAt (by simp)) (o.preservesAt_collarTwist_smoothCollapse hc hinj hw)
      (fun y hy => hwu y (hy.trans hwp)) (hloc w hwK)
    rwa [show Ψ w = p' from hwp] at hpush

/-- A compact oriented surface, possibly with boundary, has a fundamental cycle. -/
theorem exists_isFundamentalCycle_surface {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Orientation (𝓡∂ 2) S) : ∃ w : singularChain S 2, IsFundamentalCycle o w := by
  obtain ⟨M, c, hc, hinj, -, hbd⟩ := BordismB.exists_collar_of_compact o
  exact exists_isFundamentalCycle_of_boundary_collar o finrank_euclideanSpace_fin hc hinj hbd

end Manifold

end
