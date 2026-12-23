import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The relative state sum of a closed manifold with holonomies

Without ends the relative state sum, with colours of the degrees given by holonomies, is the state
sum of Turaev and Virelizier of the closed manifold.

## Main statements

* `FurtherTheory.relativeStateSum_eq_gradedStateSum`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT

universe u w w' v₁ u₁

noncomputable section

namespace FurtherTheory

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : G → ℕ}
  (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y})

/-- Without ends the state sum over the colourings of the degrees inverse to the holonomies is the
state sum of the closed manifold. -/
theorem relativeStateSum_eq_gradedStateSum {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (β : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0)) (A₀ : K₀.OrdEdge → Finset (Σ a, Fin (n a)))
    (A₁ : K₁.OrdEdge → Finset (Σ a, Fin (n a))) (ι₀ ι₁ : Fin 0 → Fin T.numVertices)
    (c₀ : Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₀ A₀)
    (c₁ : Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₁ A₁) :
    relativeStateSum k (fun j : Σ a, Fin (n a) => S j.1 j.2)
        ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
        T.complex.toPreAbstractSimplicialComplex
        (fun e => (Finset.univ : Finset (Fin (n (β e)⁻¹))).map
          ⟨Sigma.mk (β e)⁻¹, sigma_mk_injective⟩)
        oT.negSigns.positiveOrderings K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      HQFT.gradedStateSum k n (fun a i => (S a i : C)) (fun a i => (S a i).2) T oT β := by
  let toA : ∀ e, Fin (n (β e)⁻¹) ≃ {j : Σ a, Fin (n a) //
      j ∈ (Finset.univ : Finset (Fin (n (β e)⁻¹))).map ⟨Sigma.mk (β e)⁻¹, sigma_mk_injective⟩} :=
    fun e => Equiv.ofBijective (fun i => ⟨⟨(β e)⁻¹, i⟩, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i i' h => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2, fun ⟨j, hj⟩ =>
        let ⟨i, _, hi⟩ := Finset.mem_map.1 hj
        ⟨i, Subtype.ext hi⟩⟩
  rw [relativeStateSum_closed_allowed _ hK (oT.negSigns.isOrientation_positiveOrderings hK)]
  unfold HQFT.gradedStateSum
  rw [colourDim_map]
  refine congrArg _ ?_
  rw [← finsum_comp_equiv (Equiv.piCongrRight toA)]
  rfl

end FurtherTheory

end
