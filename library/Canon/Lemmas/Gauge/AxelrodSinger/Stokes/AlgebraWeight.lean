/-
The weight of a graph in colours depends only on the Lie algebra with its inner product.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.LoopSum
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.FaceSum

/-!
# Weights read in an abstract Lie algebra

If the Lie algebra of a group with an inner product is that of an abstract Lie algebra with a
form, an orthonormal basis of the abstract one gives one of the group, in which the weight of a
graph is the weight read in the abstract algebra.

## Main results

* `Gauge.AxelrodSinger.exists_algebraWeight`: the weights that serve all such groups at once.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set
open scoped Manifold ContDiff Classical

noncomputable section

namespace Gauge.AxelrodSinger

variable {m : ℕ}

/-- The weight of a pairing does not see the names of the colours. -/
theorem pairedWeight_reindex {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (φ : κ ≃ κ') (σ : κ' → κ' → κ' → ℝ)
    (p : Fin m × Fin 3 → Fin m × Fin 3) :
    pairedWeight (fun i j k => σ (φ i) (φ j) (φ k)) p = pairedWeight σ p := by
  unfold pairedWeight
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr φ) _ _ fun c => ?_
  have hc : ((Equiv.refl (Fin m × Fin 3)).arrowCongr φ) c = fun a => φ (c a) := rfl
  rw [hc]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

/-- **The weights of graphs serve all groups with that Lie algebra.**  For a Lie algebra with a
form there are weights of graphs such that every group with this Lie algebra and a positive
definite form has an orthonormal basis in which the weights of the graphs are these. -/
theorem exists_algebraWeight {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Module.Finite ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (m : ℕ) :
    ∃ a : Jacobi.Diagram (Fin m) Empty → ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (G : Type) [TopologicalSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) → B₀.IsSymm → (∀ x, x ≠ 0 → 0 < B₀ x x) →
      ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B₀ (b i) (b j) = if i = j then 1 else 0) ∧
        ∀ D, colourWeight 𝓘(ℝ, E) G D B₀ b = a D := by
  let P : Basis (Fin (finrank ℝ 𝔤)) ℝ 𝔤 → Prop := fun v =>
    ∀ i j, B (v i) (v j) = if i = j then 1 else 0
  refine ⟨fun D => if h : ∃ v, P v then
    pairedWeight (fun i j k => B (h.choose i) ⁅h.choose j, h.choose k⁆) D.slotPair else 0, ?_⟩
  intro E _ _ _ G _ _ _ _ e B₀ hB₀ hs hpos
  let L : E ≃ₗ[ℝ] 𝔤 := e.toLinearEquiv
  have hn : finrank ℝ E = finrank ℝ 𝔤 := L.finrank_eq
  have hex : ∃ v, P v := by
    obtain ⟨b, hb⟩ := exists_bilinForm_orthonormal_basis hs hpos
    refine ⟨(b.map L).reindex (finCongr hn), fun i j => ?_⟩
    simp only [Basis.reindex_apply, Basis.map_apply]
    rw [show B (L (b _)) (L (b _)) = B₀ (b _) (b _) from (hB₀ _ _).symm, hb]
    simp
  refine ⟨(hex.choose.map L.symm).reindex (finCongr hn.symm), fun i j => ?_, fun D => ?_⟩
  · have hv : ∀ i : Fin (finrank ℝ E),
        L (((hex.choose.map L.symm).reindex (finCongr hn.symm)) i) =
          hex.choose (finCongr hn i) := fun i => by simp
    refine (hB₀ _ _).trans ((congrArg₂ (fun x y => B x y) (hv i) (hv j)).trans
      ((hex.choose_spec _ _).trans ?_))
    simp
  · have hσ : structureConstant 𝓘(ℝ, E) (G := G) B₀
        ((hex.choose.map L.symm).reindex (finCongr hn.symm)) = fun i j k =>
          B (hex.choose ((finCongr hn) i))
            ⁅hex.choose ((finCongr hn) j), hex.choose ((finCongr hn) k)⁆ := by
      funext i j k
      have hv : ∀ i : Fin (finrank ℝ E),
          L (((hex.choose.map L.symm).reindex (finCongr hn.symm)) i) =
            hex.choose (finCongr hn i) := fun i => by simp
      exact (hB₀ _ _).trans (congrArg₂ (fun x y => B x y) (hv i)
        ((e.map_lie _ _).trans (congrArg₂ (fun x y => ⁅x, y⁆) (hv j) (hv k))))
    rw [← pairedWeight_structureConstant, hσ]
    simp only [dif_pos hex]
    exact pairedWeight_reindex (finCongr hn)
      (fun i j k => B (hex.choose i) ⁅hex.choose j, hex.choose k⁆) _

end Gauge.AxelrodSinger

end
