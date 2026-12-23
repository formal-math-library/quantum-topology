import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.SurfaceBoundary

/-!
# The boundary circle gives the quantum moment map

A disc that goes once round the boundary of the surface of genus `g` with one disk removed gives a
map of the coend algebra of `Rep_q(G)` to the moduli algebra.  There is exactly one such map; it is
a quantum moment map, and its values are the entries of the boundary matrices.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_isBoundaryMap`: the map that the boundary gives.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
  Canon

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  [BalancedBraided (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D) {g : ℕ}
  (F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))

/-- **The boundary circle gives the quantum moment map**: exactly one map of the coend algebra to
the moduli algebra is the one that a disc going once round the boundary gives.  It is a quantum
moment map, and at `f ⊗ v` in `Vᘁ ⊗ V` its value is the coefficient of the boundary matrix on `V`
for `f` and `v`. -/
theorem exists_isBoundaryMap (hg : 0 < g) (hθ : IsTwistOf D) :
    ∃ m : F.X ⟶ moduliObject D g, (∀ m', IsBoundaryMap hβ F m' ↔ m' = m) ∧
      F.IsQuantumMomentMap m ∧ ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
        (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
        lin (F.ι V ≫ m) (f ⊗ₜ[ℂ] v) =
          toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f)) := by
  obtain ⟨m, h, hm⟩ := exists_isQuantumMomentMap g hβ F
  obtain ⟨_, _, hu⟩ := F.universal _ (fun V _ => F.ι V ≫ m) fun V W _ _ f => by
    rw [← Category.assoc, F.dinatural, Category.assoc]
  refine ⟨m, fun m' => ⟨fun h' => (hu m' fun V _ => ?_).trans (hu m fun _ _ => rfl).symm, ?_⟩,
    h, hm⟩
  · exact lin_ext (TensorProduct.ext' fun f v =>
      ((isBoundaryMap_iff hβ F hg hθ).1 h' V f v).trans (hm V f v).symm)
  · rintro rfl
    exact (isBoundaryMap_iff hβ F hg hθ).2 hm

end FurtherNotions.ModuliAlgebra

end
