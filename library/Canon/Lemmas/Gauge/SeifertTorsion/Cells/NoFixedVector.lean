/-
The cells of an irreducible connection have no vector fixed along the edges.
-/
import Canon.Lemmas.Gauge.CellTorsion.ParallelSection
import Canon.Lemmas.Gauge.Holonomy.Classification
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.CellTorsion

/-!
# No fixed vector

For the transitions of a flat irreducible connection between regular cells named by the capped
cells, a family of vectors on the nodes that every edge transport carries along its edge is zero:
it extends to all cells, so all loops at a centre fix its value there, and they do not commute.

* `Gauge.SeifertTorsion.eq_zero_of_forall_edgeTransport`: the vanishing.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

open Set Metric

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertTorsion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {C : Type} [Fintype C] [DecidableEq C] {R : Topology.RegularCells M C}
  {n : ℕ} {s : Fin 3 → Slope} {mid : Fin (n + 1)}

/-- **No fixed vector.** -/
theorem eq_zero_of_forall_edgeTransport {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
    (hA : A.IsFlat) (hirr : A.IsIrreducible)
    {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} (hτ : IsTransport A τ)
    (κ : ∀ q, CappedCells n n q ≃ {c // R.dim c = q}) (hmid : 2 * (mid : ℕ) = n + 1)
    (hbelow : ∀ q a b, integerBoundary s mid q a b ≠ 0 → R.Below (κ q a).1 (κ (q + 1) b).1)
    {u : C → C → Matrix (Fin 3) (Fin 3) ℝ} (horth : ∀ a c, R.Below a c → (u a c)ᵀ * u a c = 1)
    (hcoc : ∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c)
    (hpath : ∀ a c, a = c ∨ R.Below a c → ∀ p : Path (R.cell a 0) (R.cell c 0),
      (∀ t, p t ∈ R.cell c '' closedBall 0 1) →
        u a c = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ))
    (w : PantsNode n × Fin (n + 1) → Fin 3 → ℝ)
    (hw : ∀ e, edgeTransport κ u mid e *ᵥ w (edgeTail e) = w (edgeHead mid e))
    (x : PantsNode n × Fin (n + 1)) : w x = 0 := by
  have hn : n ≠ 0 := by omega
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  let W₀ : C → Fin 3 → ℝ := fun c =>
    if h : R.dim c = 0 then w ((κ 0).symm ⟨c, h⟩) else if h : R.dim c = 1 then
      u (κ 0 (edgeTail ((κ 1).symm ⟨c, h⟩))).1 c *ᵥ w (edgeTail ((κ 1).symm ⟨c, h⟩)) else 0
  have h0 : ∀ x, W₀ (κ 0 x).1 = w x := fun x => by simp [W₀, (κ 0 x).2]
  obtain ⟨W, hW, hWc⟩ := CellTorsion.exists_family_of_edges hcoc W₀ fun c hc f hfc => by
    obtain ⟨e, he⟩ : ∃ e, c = (κ 1 e).1 := ⟨(κ 1).symm ⟨c, hc⟩, by simp⟩
    subst he
    have h1 : W₀ (κ 1 e).1 = u (κ 0 (edgeTail e)).1 (κ 1 e).1 *ᵥ w (edgeTail e) := by
      simp [W₀, (κ 1 e).2]
    obtain ⟨hh, ht⟩ := below_edgeHead_edgeTail κ hmid hbelow e
    obtain ⟨-, hne⟩ := productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm (edgeHead mid e) e
    rcases R.eq_or_eq_of_below hc hfc hh ht
      (fun h => hne ((κ 0).injective (Subtype.ext h))) with rfl | rfl
    · rw [h0, h1, ← hw e, edgeTransport, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        mul_eq_one_comm.1 (horth _ _ hh), Matrix.one_mul]
    · rw [h0, h1]
  obtain ⟨γ, δ, hne⟩ := (hτ.isIrreducible_iff hA (R.cell (κ 0 x).1 0)).1 hirr
  rw [← h0 x, ← hW _ ((κ 0 x).2.le.trans zero_le_one)]
  exact CellTorsion.family_eq_zero_of_not_commute hpath hWc hne

end Gauge.SeifertTorsion
