/-
Levels which correspond have matched tubes after isotopies.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Matched
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SameBand
import Canon.Lemmas.HandleCalculus.Proofs.LevelCopy.Diffeomorph

/-!
# From a map of levels to matched tubes

A map of levels carries the framed cores of one node to those of the other.  Tubes with the same
framed cores have joined germs up to conjugations, so the tubes of the first node move by isotopies
and changes of parameters onto those of the second, seen in one parametrised level.

## Main results

* `HandleCalculus.IsLevelMap.exists_matched`: the tubes become matched.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {N' : Cerf.Node M'}

/-- **Corresponding levels have matched tubes**: after isotopies and changes of parameters of the
tubes of the first node, the tubes of both agree in one parametrised level. -/
theorem IsLevelMap.exists_matched (hN : N.IsRegular) (hN' : N'.IsRegular)
    (h : IsLevelMap N o N' o') :
    ∃ (A : Cerf.Node M) (Y : ClosedOrientedManifold 3) (j : Y.carrier → M)
      (j' : Y.carrier → M'), A.IsRegular ∧ A.cut = N.cut ∧ HaveSameHandles N A ∧
        IsLevelCopy A o Y j ∧ IsLevelCopy N' o' Y j' ∧ AreTubesMatched j j' A N' := by
  obtain ⟨Y, Y', j, j', φ, e, T, hj, hj', hφ, hT, hT'⟩ := h
  have hk : IsLevelCopy N' o' Y (j' ∘ φ) := hj'.comp_diffeomorph φ hφ
  obtain ⟨S, hS, hjS⟩ := hj.exists_tubeLift hN
  obtain ⟨S', hS', hkS'⟩ := hk.exists_tubeLift hN'
  let R : Fin N.count → ℝ × ℂ → Y.carrier := fun i => S' (e i)
  have hR : Cerf.IsTubes R :=
    ⟨fun i => hS'.contMDiff _, fun i => hS'.periodic _, fun i => hS'.mfderiv_bijective _,
      fun i l s t w w' h => ⟨e.injective (hS'.injective _ _ s t w w' h).1,
        (hS'.injective _ _ s t w w' h).2⟩⟩
  have hcb : ∀ i t, coreBand S i t = coreBand S' (e i) t := fun i t => by
    rw [← hj.band_eq hS hjS (hT i t)]
    refine hk.band_eq hS' hkS' ?_
    rw [tangentMap_comp_at _ (hj'.1.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))]
    exact hT' i t
  have hs : ∀ s : ℝ, 2 * Real.pi * (s / (2 * Real.pi)) = s := fun s => by
    field_simp
  have hc : ∀ i s, S i (s, 0) = R i (s, 0) := fun i s => by
    have h1 := congrArg Bundle.TotalSpace.proj (hcb i (s / (2 * Real.pi)))
    rwa [show (coreBand S i (s / (2 * Real.pi))).proj = S i (2 * Real.pi * _, 0) from rfl,
      show (coreBand S' (e i) (s / (2 * Real.pi))).proj = S' (e i) (2 * Real.pi * _, 0) from rfl,
      hs] at h1
  have hd : ∀ i s, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (s, 0) ((0 : ℝ), (1 : ℂ)) :
        EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (R i) (s, 0) ((0 : ℝ), (1 : ℂ)) := fun i s => by
    have h1 := eq_of_heq (Bundle.TotalSpace.mk.inj (hcb i (s / (2 * Real.pi)))).2
    rwa [hs] at h1
  obtain ⟨σ, hσ, hjoin⟩ := exists_isGermJoined_of_core_eq (τ := fun a : Fin 0 => a.elim0)
    ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩ hS hR hc hd
    fun _ a => a.elim0
  have hR' := hj.haveSameHandles_reparam hN hR (fun _ => 0) (ε := fun _ => 1)
    (fun _ => .inl rfl) hσ
  simp only [zero_add, one_mul] at hR'
  have hsame := Relation.EqvGen.trans _ _ _
    (hj.haveSameHandles_of_isGermJoined hN hS hR'.1 hjoin) (hR'.2.symm _ _)
  rw [show (N.withTube fun i p => j (S i p)) = N by rw [hjS]; rfl] at hsame
  refine ⟨N.withTube fun i p => j (R i p), Y, j, j' ∘ φ, hN.withTube (hj.isTubeSystem hR), rfl,
    hsame, hj, hk, e, fun i => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w _ => ?_⟩⟩
  refine ⟨S' (e i) (s, w), ?_, congrFun (congrFun hkS' (e i)) (s, w)⟩
  simp [Cerf.Node.withTube, R]

end HandleCalculus

end
