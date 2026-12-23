/-
The moves of nodes made by a birth on one side of the cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.NewNode

/-!
# Births on one side of a cut

A birth in a chart off the guard of a node, on the side of the cut on which both indices of the
pair belong, leaves the node as it is up to shrinking: some pseudo-gradient of the function with
the birth, equal to the old field off a ball of the chart and read as the model field near its
centre, has the shrunk node.

## Main results

* `HandleCalculus.Cerf.IsGuard.exists_move_of_side`: the pairs on one side.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open HandleCalculus.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Adding no tube and keeping the cut changes nothing. -/
theorem Node.extend_zero (N : Node M) (T : Fin 0 → ℝ × ℂ → M) : N.extend N.cut T = N := by
  obtain ⟨cut, m, tube⟩ := N
  simp only [Node.extend]
  congr 1
  funext i
  exact Fin.append_left tube T i

variable [T2Space M] {G G' : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {N : Node M} {c : Fin N.count → ℂ × ℂ → M} {T r a b : ℝ} {j : ℕ}
  {ψ : OpenPartialHomeomorph M (Space 3)}

/-- A birth off the guard on the side of the cut on which both new indices belong. -/
theorem IsGuard.exists_move_of_side (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hX : IsPseudoGradient G X) (hb : IsBirth G G' j a b ψ)
    (hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G')
    (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ c T r)
    (hside : (j = 0 ∧ ∀ x ∈ ψ.source, N.cut x < 0) ∨
      (j = 3 ∧ ∀ x ∈ ψ.source, 0 < N.cut x))
    (hflow : ∀ Y : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) →
      (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) → ∃ φ', IsFlowOf φ' Y) :
    ∃ (Y : M → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → M → M) (N' : Node M),
      IsPseudoGradient G' Y ∧ (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) ∧
      (∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
        differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign j) (ψ x)) ∧ IsFieldNode Y φ' N' ∧
      N'.cut = N.cut ∧ Relation.EqvGen Node.IsKeptMove N N' := by
  obtain ⟨Y, hY, hout, -, hread⟩ := hb.exists_flowField hG hG' hX
  obtain ⟨φ', hφ'⟩ := hflow Y hY.contMDiff_field hout
  have hout' : ∀ x ∉ ψ.source, Y x = X x := fun x hx =>
    hout x fun h => hx (hb.core_subset_source (by norm_num) h)
  have hh : IsFlowCut Y N.cut := ⟨hN.isFlowCut.contMDiff, fun x hx => by
    rw [hout' x fun hxs => hside.elim (fun h => (h.2 x hxs).ne hx) fun h => (h.2 x hxs).ne' hx]
    exact hN.isFlowCut.pos x hx⟩
  have hmem : ∀ u : ℝ, u ^ 2 = 1 → ψ.symm (axisPoint 3 u) ∈ ψ.source := fun u hu =>
    ψ.map_target (hb.axisPoint_mem_target hu)
  have h1 := hmem 1 (one_pow 2)
  have h1' := hmem (-1) (by norm_num)
  have key := hg.isFieldNode_extend (k := 0) (c₂ := Fin.elim0) (T₂ := Fin.elim0) hN hX hb hG' hY
    hφ' hout hread hoff hh (fun _ _ => rfl)
    (by rcases hside with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [iff_of_true (h _ h1) zero_le_one, iff_of_false (h _ h1).not_gt (by norm_num)])
    (by rcases hside with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [iff_of_true (h _ h1') le_rfl, iff_of_false (h _ h1').not_gt (by norm_num)])
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun p => iff_of_false (by rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)
      fun ⟨i, _⟩ => i.elim0)
    (fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (fun i => i.elim0)
  rw [show (N.shrink (r / 4)).extend N.cut _ = _ from Node.extend_zero (N.shrink (r / 4)) _] at key
  have hl : 0 < r / 4 := by linarith [hg.radius_pos]
  have hl1 : r / 4 ≤ 1 := by linarith [hg.radius_le]
  exact ⟨Y, φ', _, hY, hout, hread, key, rfl, .rel _ _
    ⟨hN.isRegular, (Node.isMove_shrink hN.isRegular hl hl1).2.1,
      .inr (.inl (Node.isTubeIsotopy_shrink hN.isRegular hl hl1))⟩⟩

end HandleCalculus.Cerf

end
