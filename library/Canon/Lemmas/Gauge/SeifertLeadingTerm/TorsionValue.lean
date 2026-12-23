/-
The torsion of a flat connection on Seifert blocks from regular cells.
-/
import Canon.Lemmas.Gauge.CellTorsion.CellTransitions
import Canon.Lemmas.Gauge.CellTorsion.Value
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.SeifertLeadingTerm.RingRotation
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.CellTorsion
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Grid

/-!
# The torsion of a flat connection on Seifert blocks

Let regular cells of a manifold with Seifert blocks be named by the capped cells, with the
staircase boundaries on the cells below, and suppose that for the transitions of a flat connection
between them the transport around the fibre is trivial, the circles carry the rotations of the
ends up to conjugacy, and no vector is fixed.  Then the connection has, for every invariant inner
product, a torsion whose square root is the amplitude of its class.

* `Gauge.SeifertTorsion.IsAxis.transpose`: the inverse of a rotation.
* `Manifold3.SeifertBlocks.HasCellTransports`: the three conditions on the transitions.
* `Manifold3.SeifertBlocks.exists_isReidemeisterTorsion_of_cells`: the torsion.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertTorsion

/-- The inverse of a rotation is a rotation of the same order about the same axis. -/
theorem IsAxis.transpose {T : Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → ℝ} {q : ℕ}
    (h : IsAxis T a q) : IsAxis Tᵀ a q := by
  refine ⟨?_, by rw [Matrix.det_transpose, h.det_eq_one], ?_, h.dotProduct_self, fun v hv => ?_,
    by rw [← Matrix.transpose_pow, h.pow_eq_one, Matrix.transpose_one], h.ne_zero⟩
  · rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 h.orth
  · conv_lhs => rw [← h.mulVec_axis, Matrix.mulVec_mulVec, h.orth, Matrix.one_mulVec]
  · refine h.exists_eq_smul v ?_
    conv_lhs => rw [← hv, Matrix.mulVec_mulVec, mul_eq_one_comm.1 h.orth, Matrix.one_mulVec]

end Gauge.SeifertTorsion

namespace Manifold3.SeifertBlocks

open Gauge Gauge.SeifertTorsion Gauge.SeifertLeadingTerm Gauge.IsReidemeisterTorsion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {C : Type} [Fintype C] [DecidableEq C] {R : Topology.RegularCells M C} {n : ℕ}

/-- The transitions `u` on the cells are those of a transport around the loops of the blocks:
trivial around the fibre, the rotations of the ends around the boundary circles up to conjugacy,
and with no vector fixed along all edges. -/
structure HasCellTransports (B : SeifertBlocks o α β a b)
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ))
    (κ : ∀ q, CappedCells n n q ≃ {c // R.dim c = q}) (mid : Fin (n + 1))
    (u : C → C → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- The transport around the fibre over the root is trivial. -/
  fibre : fibreTransport (edgeTransport κ u mid) (0, 0) (n + 1) = 1
  /-- The circles carry the inverse rotations of the ends. -/
  circle : ∀ i, ∃ K : Matrix (Fin 3) (Fin 3) ℝ, Kᵀ * K = 1 ∧
    circleTransport (edgeTransport κ u mid) i =
      Kᵀ * (adjointMatrix (τ.toFun (B.ringLoop (endIndex i))))ᵀ * K
  /-- No vector is fixed along all edges. -/
  fixed : ∀ w : PantsNode n × Fin (n + 1) → Fin 3 → ℝ,
    (∀ e, edgeTransport κ u mid e *ᵥ w (edgeTail e) = w (edgeHead mid e)) → w ((0, 0), 0) = 0

/-- **The torsion of a flat connection on Seifert blocks from cells.** -/
theorem exists_isReidemeisterTorsion_of_cells (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} (hτ : IsTransport A τ)
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hring : ∀ i, Matrix.trace (τ.toFun (B.ringLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * halfTrace (fun i => (β i).toNat) (fun i => -α i) d.2 i : ℝ))
    {B' : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hB' : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B')
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q))
    {mid : Fin (n + 1)} (hmid : 2 * (mid : ℕ) = n + 1)
    (hs : ∀ i, (B.endSlope hβ i).β ≤ (mid : ℕ) ∧ |(B.endSlope hβ i).α| ≤ (mid : ℕ))
    (κ : ∀ q, CappedCells n n q ≃ {c // R.dim c = q})
    (hbelow : ∀ q x y, integerBoundary (B.endSlope hβ) mid q x y ≠ 0 →
      R.Below (κ q x).1 (κ (q + 1) y).1)
    (hloops : ∀ u : C → C → Matrix (Fin 3) (Fin 3) ℝ, (∀ c c', (u c c')ᵀ * u c c' = 1) →
      (∀ c₁ c₂ c₃, R.Below c₁ c₂ → R.Below c₂ c₃ → u c₂ c₃ * u c₁ c₂ = u c₁ c₃) →
      (∀ c c', c = c' ∨ R.Below c c' → ∀ p : Path (R.cell c 0) (R.cell c' 0),
        (∀ t, p t ∈ R.cell c' '' Metric.closedBall 0 1) →
          u c c' = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) →
      B.HasCellTransports τ κ mid u) :
    ∃ t, IsReidemeisterTorsion A B' h t ∧
      Real.sqrt t = amplitude (fun i => (β i).toNat) d := by
  classical
  obtain ⟨e, he⟩ := exists_numbering R.dim
  obtain ⟨fr, g, u, hFS, hone, horth, hcoc, hpath, hg⟩ :=
    hτ.exists_cellTransition hA hB' R e he
  obtain ⟨hfib, hcircle, hfix⟩ := hloops u horth hcoc hpath
  obtain ⟨hax, hne, hamp⟩ := B.exists_isAxis_and_sqrt_prod_eq hβ τ hd hring
  choose w hw using hax
  choose K hK hKeq using hcircle
  let P := fun i => adjointMatrix (τ.toFun (B.ringLoop i) : Matrix (Fin 2) (Fin 2) ℂ)
  have hT := fun i => ((hw (endIndex i)).transpose).conj (hK i)
  have htr : ∀ i l, (circleTransport (edgeTransport κ u mid) i ^ l).trace =
      (P (endIndex i) ^ l).trace := fun i l => by
    rw [hKeq, (hT i).2, Matrix.trace_mul_cycle, mul_eq_one_comm.1 (hK i), Matrix.one_mul,
      ← Matrix.transpose_pow, Matrix.trace_transpose]
  have hax' : ∀ i, IsAxis (circleTransport (edgeTransport κ u mid) i) ((K i)ᵀ *ᵥ w (endIndex i))
      (B.endSlope hβ i).β.toNat := fun i => by
    rw [hKeq]
    exact (hT i).1
  have hne' : ∀ i, circleTransport (edgeTransport κ u mid) i ^
      ((B.endSlope hβ i).b % (B.endSlope hβ i).β).toNat ≠ 1 := fun i h1 => by
    have h2 := htr i ((B.endSlope hβ i).b % (B.endSlope hβ i).β).toNat
    rw [h1] at h2
    have h3 : (3 : ℝ) - (P (endIndex i) ^ (b (endIndex i) % β (endIndex i)).toNat).trace = 0 := by
      show (3 : ℝ) - (P (endIndex i) ^
        ((B.endSlope hβ i).b % (B.endSlope hβ i).β).toNat).trace = 0
      rw [← h2, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_self]
    exact (((hw (endIndex i)).trace_pow_lt_three (hne (endIndex i))).ne (sub_eq_zero.1 h3).symm)
  have hM := cellBoundary_mul κ u hmid hs hbelow hcoc
  let e₁ : ∀ q, CappedCells n n q × Fin 3 ≃
      Fin (Fintype.card (CappedCells n n q × Fin 3)) := fun q => Fintype.equivFin _
  obtain ⟨hac, hval⟩ := acyclic_and_inv_abs_torsion_cells κ u hmid hs hbelow
    (fun c c' _ => horth c c') hcoc hfib hax' hfix hne' hM e₁
  refine ⟨_, isReidemeisterTorsion_of_cells (specialUnitaryGroup_le_unitaryGroup 2)
    (isCompact_specialUnitaryGroup 2) hB' hA h
    (isIncidence_integerBoundary κ hmid hs hbelow) he u hone hcoc fr g hFS
    (fun s s' hfl hfl' => hg s ((mem_faces_triangulation R e s).2 hfl) s'
      ((mem_faces_triangulation R e s').2 hfl'))
    κ (cellBoundary κ u (B.endSlope hβ) mid) (cellBoundary_apply κ u) hM e₁ hac, ?_⟩
  rw [hval, ← hamp]
  congr 1
  simp only [htr]
  exact Fintype.prod_bijective endIndex (by decide) _ _ fun i => rfl

end Manifold3.SeifertBlocks
