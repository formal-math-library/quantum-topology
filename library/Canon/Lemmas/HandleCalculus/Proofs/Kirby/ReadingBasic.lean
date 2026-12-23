/-
Readings of presentations, and readings carried by isotopies and diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Reading
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.ExistsNode

/-!
# Readings of nodes: existence and transport

A closed manifold presented by a diagram has a node of a Morse function on which the diagram is
read.  A reading stays one when the diagram is changed by an isotopy, and an orientation preserving
diffeomorphism carries it to the image of the node.

## Main results

* `HandleCalculus.IsReading.of_isIsotopic`: readings follow isotopies.
* `HandleCalculus.IsReading.map`: readings follow diffeomorphisms.
* `HandleCalculus.exists_reading_of_presents`: presentations are read.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  {o : Manifold.Orientation (𝓡 4) M} {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {D D' : KirbyDiagram}

/-- **A reading of a diagram is a reading of every isotopic diagram.** -/
theorem IsReading.of_isIsotopic (h : IsReading N o D) (hi : D.IsIsotopic D') :
    IsReading N o D' := by
  obtain ⟨Y, j, T, F, G, e₀, hFG, b, q, hj, hT, hp, hF, ⟨hiso, hfr⟩, hdot⟩ := h
  obtain ⟨e, ε, he, hef, hed⟩ := hi
  refine ⟨Y, j, T, F, G, e₀, hFG, fun i => xor (ε i) (b (e i)), e.trans q, hj, hT, hp, hF,
    ⟨?_, fun i => (hef i).trans (hfr (e i))⟩, fun i => (hed i).trans (hdot (e i))⟩
  refine ((he.symm.reorient _).trans (Knot.Link.IsotopicB.of_eq ?_)).trans
    ((hiso.sublink e.toEmbedding).trans (Knot.Link.IsotopicB.of_eq ?_))
  · refine Knot.Link.ext fun i t => ?_
    simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding]
    cases ε i <;> cases b (e i) <;> simp [Knot.Link.flip]
  · exact Knot.Link.ext fun i t => rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- A diffeomorphism carries the band of a tube to the band of the image tube. -/
theorem tangentMap_nodeBand (F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') (i : Fin N.count) (t : ℝ) :
    tangentMap (𝓡 4) (𝓡 4) F (nodeBand N i t) =
      nodeBand (⟨fun x => N.cut (F.symm x), N.count, fun i p => F (N.tube i p)⟩ : Cerf.Node M')
        i t := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  set p : ℝ × ℂ := (2 * Real.pi * t, 0)
  show mfderiv (𝓡 4) (𝓡 4) F (N.tube i p)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube i) p ((0 : ℝ), (1 : ℂ))) =
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (F ∘ N.tube i) p ((0 : ℝ), (1 : ℂ))
  by_cases hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube i) p
  · rw [mfderiv_comp p (F.mdifferentiable (by simp) _) hd]
    rfl
  · have hd' : ¬MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (F ∘ N.tube i) p := fun hFd => by
      refine hd ?_
      have := (F.symm.mdifferentiable (by simp) _).comp p hFd
      rwa [← comp_assoc, show (F.symm : M' → M) ∘ F = id from funext F.symm_apply_apply,
        id_comp] at this
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
    exact map_zero _

/-- **An orientation preserving diffeomorphism carries a reading to a reading.** -/
theorem IsReading.map (h : IsReading N o D) (F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') (hF : o.Preserves o' F) :
    IsReading ⟨fun x => N.cut (F.symm x), N.count, fun i p => F (N.tube i p)⟩ o' D := by
  obtain ⟨Y, j, T, L, G, e, hLG, b, q, ⟨hjs, hje, hjr, hji, hdim, hori⟩, hT, hrest⟩ := h
  have hjd : MDifferentiable (𝓡 3) (𝓡 4) j := hjs.mdifferentiable (by simp)
  have hFd : MDifferentiable (𝓡 4) (𝓡 4) F := F.mdifferentiable (by simp)
  refine ⟨Y, F ∘ j, T, L, G, e, hLG, b, q, ⟨F.contMDiff.comp hjs,
    F.toHomeomorph.isEmbedding.comp hje, ?_, fun y => ?_, hdim, fun y b c hc hbc => ?_⟩,
    fun i t => ?_, hrest⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      show N.cut (F.symm (F (j y))) = 0
      rw [F.symm_apply_apply]
      exact hjr.subset ⟨y, rfl⟩
    · intro hx
      obtain ⟨y, hy⟩ := hjr.superset (hx : N.cut (F.symm x) = 0)
      exact ⟨y, by rw [comp_apply, hy, F.apply_symm_apply]⟩
  · rw [mfderiv_comp y (hFd _) (hjd y)]
    exact (F.mfderivToContinuousLinearEquiv (by simp) (j y)).injective.comp (hji y)
  · obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff o o' F).1 hF (j y)
    set c₀ := c.map A.symm with hc₀
    have hAc : ∀ l, A (c₀ l) = c l := fun l => by simp [hc₀]
    have hcut : (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y) (c₀ (Fin.cast hdim 0)) := by
      by_cases hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun x => N.cut (F.symm x)) (F (j y))
      swap
      · rw [comp_apply, mfderiv_zero_of_not_mdifferentiableAt hd] at hc
        exact absurd hc (lt_irrefl (0 : ℝ))
      have e₁ := DFunLike.congr_fun (mfderiv_comp (j y) hd (hFd (j y))) (c₀ (Fin.cast hdim 0))
      rw [show (fun x => N.cut (F.symm x)) ∘ F = N.cut from
        funext fun x => congrArg N.cut (F.symm_apply_apply x)] at e₁
      refine lt_of_lt_of_eq hc ?_
      rw [e₁, ← hAc (Fin.cast hdim 0), hA]
      rfl
    have hsucc : ∀ l, c₀ (Fin.cast hdim l.succ) = mfderiv (𝓡 3) (𝓡 4) j y (b l) := fun l => by
      refine A.injective ?_
      rw [hAc, hA, hbc, mfderiv_comp y (hFd _) (hjd y)]
      rfl
    rw [hori y b c₀ hcut hsucc, hc₀, Basis.orientation_map]
    show _ ↔ c.orientation = o'.toFun (F (j y))
    rw [← hAo, ← Orientation.map_symm, Equiv.symm_apply_eq]
  · rw [tangentMap_comp_at (f := j) (g := F) (T i t) (hFd _) (hjd _), hT]
    exact tangentMap_nodeBand F i t

/-- **A presentation of a closed manifold is read on a node of a Morse function.** -/
theorem exists_reading_of_presents [T2Space M] (h : D.Presents M o) :
    ∃ f N, Canon.IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧ IsReading N o D := by
  have : CompactSpace M := h.compactSpace
  obtain ⟨D', hi, hD'⟩ := h
  obtain ⟨f, N, Y, j, T, F, K, e, hFK, b, q, hf, hN, hrest⟩ :=
    exists_node_of_isDottedPresentation hD'
  exact ⟨f, N, hf, hN, IsReading.of_isIsotopic ⟨Y, j, T, F, K, e, hFK, b, q, hrest⟩ hi.symm⟩

end HandleCalculus

end
