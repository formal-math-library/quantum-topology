/-
The standard bifold of a link is in normal coordinates.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Boxes
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# The standard bifold of a link is in normal coordinates

* `GaugeAnalysis.TwistedLinkAtlas.isConicalAt_linkAtlas`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel StatementNotions.ConicalBifold

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

/-- Squaring the complex coordinate of the last two of three axes is a square across them. -/
theorem isSquareAcross_sq : IsSquareAcross ({1, 2} : Finset (Fin 3)) WebAtlas.sq := by
  refine ⟨fun v => ?_, fun r _ v => ?_, fun v => ?_, fun _ => WebAtlas.contDiff_sq,
    fun h => absurd h (by decide)⟩
  · ext k; fin_cases k <;> simp [sq_eq_pt]
  · ext k; fin_cases k <;> simp [sq_eq_pt] <;> ring
  · have h (x : Coord 3) : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [h, h, Real.sq_sqrt (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)]
    simp [sq_eq_pt]
    ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}

/-- **The standard bifold of a link is in normal coordinates** along the link. -/
theorem isConicalAt_linkAtlas (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K,
    ∃ x ∈ boxDomain i, boxChart i x = p) {p : Y} (hp : p ∈ K) :
    (linkAtlas hcov).IsConicalAt p := by
  obtain ⟨b | b, x, hx, rfl⟩ := hcov p
  · have h0 := (boxChart_mem_iff (.inl b) hx).1 hp
    rw [show boxAxes (.inl b) = ({1, 2} : Finset (Fin 3)) from rfl, isFree_axes_iff, not_not] at h0
    have hs (v : Coord 3) : WebAtlas.sq (x + v) = x + WebAtlas.sq v := by
      ext k; fin_cases k <;> simp [sq_eq_pt, h0.1, h0.2]
    have hx0 : WebAtlas.sq x = x := by ext k; fin_cases k <;> simp [sq_eq_pt, h0.1, h0.2]
    have ht : x ∈ b.φ.target := hx0 ▸ boxMap_mem (.inl b) hx
    have hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b.φ.symm x :=
      ⟨{ b.φ.symm with
          contMDiffOn_toFun := b.isPos.smooth_symm
          contMDiffOn_invFun := b.isPos.smooth }, ht, fun _ _ => rfl⟩
    refine ⟨.inl b, fun v => x + v, fun v => b.φ.symm (x + v), WebAtlas.sq,
      show x + 0 ∈ boxDomain (.inl b) by rwa [add_zero],
      congrArg (boxChart (.inl b)) (add_zero x), isLocalDiffeomorphAt_add x 0,
      (isLocalDiffeomorphAt_add x 0).comp _ _ (by simpa using hb), ?_,
      Eventually.of_forall fun v => congrArg b.φ.symm (hs v)⟩
    convert isSquareAcross_sq using 1
    ext k
    show k ∈ Finset.filter _ {1, 2} ↔ _
    fin_cases k <;> simp [h0.1, h0.2]
  · exact absurd hp (b.notMem x hx)

end GaugeAnalysis.TwistedLinkAtlas
