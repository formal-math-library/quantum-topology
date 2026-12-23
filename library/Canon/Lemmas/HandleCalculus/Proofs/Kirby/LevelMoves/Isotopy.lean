/-
Readings by isotopic diagrams give corresponding levels.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Relevel

/-!
# Isotopic diagrams on levels

When isotopic diagrams are read on two nodes, the levels correspond with the framed cores once
the tubes of the first node are moved by isotopies and changes of parameters.

## Main results

* `HandleCalculus.exists_isLevelMap_of_isIsotopic`
* `HandleCalculus.areSlideRelated_of_isIsotopic`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {N' : Cerf.Node M'} {D D' : KirbyDiagram}

/-- **Isotopic diagrams read on two nodes** give a map of levels, after the tubes of the first
node move by isotopies and changes of parameters. -/
theorem exists_isLevelMap_of_isIsotopic (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hD : IsReading N o D) (hD' : IsReading N' o' D') (h : D.IsIsotopic D') :
    ∃ N₃ : Cerf.Node M, N₃.IsRegular ∧ HaveSameHandles N N₃ ∧ IsLevelMap N₃ o N' o' := by
  obtain ⟨Y', j', T', F', G', e', hFG', b', q', hj', hT', ⟨-, τ', ψ', σ', hτ', g', hG'⟩, -, hm',
    hdot'⟩ := hD'
  obtain ⟨j'', eN, hj'', hmain⟩ := hD.exists_relevel hN h hFG' ⟨b', hm'⟩ hdot' hτ' g'
  obtain ⟨S', hS', hjS'⟩ := hj'.exists_tubeLift hN'
  let k : Fin N.count ≃ Fin N'.count := eN.trans e'.symm
  let S : Fin N.count → ℝ × ℂ → Y'.carrier := fun i => S' (k i)
  have hS : Cerf.IsTubes S := ⟨fun i => hS'.contMDiff _, fun i => hS'.periodic _,
    fun i => hS'.mfderiv_bijective _, fun i l s t w w' e => ⟨k.injective
      (hS'.injective _ _ s t w w' e).1, (hS'.injective _ _ s t w w' e).2⟩⟩
  have hcore : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ Canon.toSphereThree)
      (⟨G'.curve (eN i) t, G'.framing (eN i) t⟩ : TangentBundle (𝓡 3) _) = coreBand S i t :=
    fun i t => by
      show _ = coreBand S' (k i) t
      rw [← hj'.band_eq hS' hjS' (hT' (k i) t), ← hG']
      simp [k, Canon.SpatialFramedLink.toFramedLink]
  refine ⟨N.withTube fun i p => j'' (S i p), hN.withTube (hj''.isTubeSystem hS),
    hmain S G'.framing G'.isFraming hS (fun _ => rfl) hcore, Y', Y', j'', j', .refl _ _ _, k,
    fun i => coreBand S i, hj'', hj', fun y => ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩,
    fun i t => tangentMap_coreBand hS hj''.1 i t, fun i t => ?_⟩
  · show v = mfderiv (𝓡 3) (𝓡 3) id y v
    rw [mfderiv_id]
    rfl
  · let oy : _root_.Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
      (Manifold.Orientation.ofOther Y'.orientation).toFun y
    show _root_.Orientation.reindex ℝ E3 (finCongr rfl)
      (_root_.Orientation.map _ (LinearEquiv.refl ℝ E3) oy) = oy
    simp
  · show tangentMap (𝓡 3) (𝓡 4) j' (tangentMap (𝓡 3) (𝓡 3) id (coreBand S' (k i) t)) = _
    rw [tangentMap_id, id, tangentMap_coreBand hS' hj'.1 (k i) t, nodeBand, ← hjS']
    rfl

/-- **Isotopic diagrams give levels which correspond.** -/
theorem areSlideRelated_of_isIsotopic (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hD : IsReading N o D) (hD' : IsReading N' o' D') (h : D.IsIsotopic D') :
    AreSlideRelated N o N' o' := by
  obtain ⟨N₃, hr, hs, hm⟩ := exists_isLevelMap_of_isIsotopic hN hN' hD hD' h
  exact ⟨N₃, N₃, N₃, hs, hr, hr, .inl rfl, .refl _, hm⟩

end HandleCalculus

end
