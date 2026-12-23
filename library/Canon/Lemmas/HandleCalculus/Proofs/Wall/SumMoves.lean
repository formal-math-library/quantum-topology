/-
Diffeomorphisms of either summand, acting on the homology of a sum.
-/
import Canon.Lemmas.Bordism.SumSwap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumDiffeo
import Canon.Lemmas.Manifold.MovePoints

/-!
# Diffeomorphisms of the summands of a sum

In a connected closed four-manifold a point is moved to any other by a positive diffeomorphism
homotopic to the identity, and the data of a sum may be read with the summands exchanged.  So
every positive diffeomorphism of either summand gives one of the sum with the same action on its
part of the second homology and none on the other part.

## Main results

* `HandleCalculus.Wall.exists_movePoint`: moving a point.
* `HandleCalculus.Wall.sumData_swap`: the summands exchanged.
* `HandleCalculus.Wall.exists_rightDiffeo`, `HandleCalculus.Wall.exists_leftDiffeo`: the actions.
-/

open Set Function Filter Topology Metric Manifold BordismB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {S W W' : ClosedFour}

/-- A closed four-manifold has only interior points. -/
theorem isInteriorPoint (x : W.carrier) : (𝓡∂ 4).IsInteriorPoint x :=
  BoundarylessManifold.isInteriorPoint

/-- **Moving a point** by a positive diffeomorphism homotopic to the identity. -/
theorem exists_movePoint [ConnectedSpace W.carrier] (a b : W.carrier) :
    ∃ τ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier, W.orientation.Preserves W.orientation τ ∧
      τ a = b ∧ ContinuousMap.Homotopic (⟨τ, τ.continuous⟩ : C(W.carrier, W.carrier))
        (ContinuousMap.id W.carrier) := by
  obtain ⟨τ, hτ, -, hτo, hτi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    isOpen_univ isPreconnected_univ (fun x _ => isInteriorPoint x) (mem_univ a) (mem_univ b)
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hτi.exists_family
  refine ⟨τ, hτo _, hτ, ContinuousMap.Homotopic.symm ⟨⟨⟨fun p : I × W.carrier => Ψ (p.1 : ℝ) p.2,
    hΨ.continuous.comp (f := fun p : I × W.carrier => ((p.1 : ℝ), p.2)) (by fun_prop)⟩,
    fun x => ?_, fun x => ?_⟩⟩⟩
  · show Ψ ((0 : I) : ℝ) x = x
    rw [Set.Icc.coe_zero, h0]
  · show Ψ ((1 : I) : ℝ) x = τ x
    rw [Set.Icc.coe_one, h1]

/-- A diffeomorphism is changed to one which fixes a point, without changing the action on second
homology. -/
theorem exists_fixing [ConnectedSpace W.carrier] (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier)
    (hψ : W.orientation.Preserves W.orientation ψ) (a : W.carrier) :
    ∃ ψ' : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier, W.orientation.Preserves W.orientation ψ' ∧
      ψ' a = a ∧ push₂ (⟨ψ', ψ'.continuous⟩ : C(W.carrier, W.carrier)) =
        push₂ (⟨ψ, ψ.continuous⟩ : C(W.carrier, W.carrier)) := by
  obtain ⟨τ, hτ, hτa, hτi⟩ := exists_movePoint (ψ a) a
  refine ⟨ψ.trans τ, fun x => (hψ.diffeomorph_trans hτ) x, hτa,
    push₂_congr (f := (⟨τ, τ.continuous⟩ : C(W.carrier, W.carrier)).comp
      ⟨ψ, ψ.continuous⟩) ?_⟩
  simpa using ContinuousMap.Homotopic.comp hτi
    (ContinuousMap.Homotopic.refl (⟨ψ, ψ.continuous⟩ : C(W.carrier, W.carrier)))

variable {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → W.carrier}
  {i₂ : R4 → S.carrier} {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}

/-- **The summands exchanged.** -/
theorem sumData_swap (hd : IsSumData o S W W' i₁ i₂ j₁ j₂) :
    IsSumData (-o) W S W' i₂ i₁ j₂ j₁ :=
  hd.swap

/-- **A diffeomorphism of the second summand acts on its part of the homology of the sum.** -/
theorem exists_rightDiffeo [ConnectedSpace S.carrier] (hd : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (Φ : H₂ W'.carrier ≃ₗ[ℤ] H₂ W.carrier × H₂ S.carrier)
    (hΦ₁ : ∀ u, Φ (push₂ (isNeck_of_sumData hd).glueLeft u) = (push₂ (inclCompl (i₁ 0)) u, 0))
    (hΦ₂ : ∀ v, Φ (push₂ (isNeck_of_sumData hd).symm.glueLeft v) =
      (0, push₂ (inclCompl (i₂ 0)) v))
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier) (hψ : S.orientation.Preserves S.orientation ψ) :
    ∃ φ : W'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier, W'.orientation.Preserves W'.orientation φ ∧
      ∀ z, Φ (push₂ (⟨φ, φ.continuous⟩ : C(W'.carrier, W'.carrier)) z) =
        ((Φ z).1, push₂ (⟨ψ, ψ.continuous⟩ : C(S.carrier, S.carrier)) (Φ z).2) := by
  obtain ⟨ψ', hψ', hfix, hact⟩ := exists_fixing ψ hψ (i₂ 0)
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := exists_sumDiffeo hd ψ' hψ' hfix
  refine ⟨φ, hφ, fun z => ?_⟩
  obtain ⟨u, v, rfl⟩ := (isNeck_of_sumData hd).exists_add z
  obtain ⟨v', hv', hv''⟩ := hφ₂ v
  rw [map_add, map_add, hφ₁ u, hv', map_add, hΦ₁, hΦ₂, hΦ₂, hv'', hact]
  simp

/-- **A diffeomorphism of the first summand acts on its part of the homology of the sum.** -/
theorem exists_leftDiffeo [ConnectedSpace W.carrier] (hd : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (Φ : H₂ W'.carrier ≃ₗ[ℤ] H₂ W.carrier × H₂ S.carrier)
    (hΦ₁ : ∀ u, Φ (push₂ (isNeck_of_sumData hd).glueLeft u) = (push₂ (inclCompl (i₁ 0)) u, 0))
    (hΦ₂ : ∀ v, Φ (push₂ (isNeck_of_sumData hd).symm.glueLeft v) =
      (0, push₂ (inclCompl (i₂ 0)) v))
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier) (hψ : W.orientation.Preserves W.orientation ψ) :
    ∃ φ : W'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier, W'.orientation.Preserves W'.orientation φ ∧
      ∀ z, Φ (push₂ (⟨φ, φ.continuous⟩ : C(W'.carrier, W'.carrier)) z) =
        (push₂ (⟨ψ, ψ.continuous⟩ : C(W.carrier, W.carrier)) (Φ z).1, (Φ z).2) := by
  let Φ' : H₂ W'.carrier ≃ₗ[ℤ] H₂ S.carrier × H₂ W.carrier :=
    (Φ.toAddEquiv.trans AddEquiv.prodComm).toIntLinearEquiv
  obtain ⟨φ, hφ, hφz⟩ := exists_rightDiffeo (sumData_swap hd) Φ'
    (fun v => congrArg Prod.swap (hΦ₂ v)) (fun u => congrArg Prod.swap (hΦ₁ u)) ψ hψ
  exact ⟨φ, hφ, fun z => congrArg Prod.swap (hφz z)⟩

end HandleCalculus.Wall
