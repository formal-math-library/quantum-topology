/-
The product structure of the open standard handlebody, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Handlebody.OpenHandlebody
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CollarConnected

/-!
# The product structure of the open handlebody

The official open handlebody of genus `g` consists of the points over an open disc with `g` holes
at heights between zero and one.  The homeomorphism `Canon.BHMVPlanar.regionHomeomorph` says this of
the handlebody of the proofs, whose disc has larger holes further apart.

## Main results

* `Published2.Links.BHMV.exists_homeomorph_regionHomeomorph`: homeomorphisms of the discs with holes
  and of the open handlebodies for which the product structures agree.
-/

open Set TopologicalSpace Canon Canon.BHMVPlanar

noncomputable section

namespace Published2.Links.BHMV

open Published2.Handlebody (openHandlebody)
open Published2.Links.OpenHandlebody (openDisc mem_openHandlebody)

/-- The homeomorphism of the proofs puts a point of the planar region at a height. -/
theorem regionHomeomorph_apply {g : ℕ} (p : planarRegion g × openUnitInterval) :
    (regionHomeomorph g p : EuclideanSpace ℝ (Fin 3)) = !₂[p.1.1.1, p.1.1.2, (p.2 : ℝ)] :=
  rfl

/-- The planar region of the proofs is the interior of their disc with holes. -/
private theorem mem_planarRegion_iff {g : ℕ} {q : ℝ × ℝ} :
    q ∈ planarRegion g ↔ (⟨q.1, q.2⟩ : ℂ) ∈ interior (discWithHoles g) := by
  have h := mem_union_singleton (g := g) (p := !₂[q.1, q.2, 1 / 2])
  have h' : (!₂[q.1, q.2, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g] ↔
      (⟨q.1, q.2⟩ : ℂ) ∈ interior (discWithHoles g) := by
    show _ ∈ ⋃ k : Fin 1, _ ↔ _
    simp only [mem_iUnion, Fin.exists_fin_one, mem_preimage]
    show spaceToPlaneTimesLine _ ∈ interior (discWithHoles g ×ˢ Icc (0 : ℝ) 1) ↔ _
    rw [interior_prod_eq, interior_Icc]
    simp [spaceToPlaneTimesLine]
    norm_num
  rw [← h', h]
  simp
  norm_num

/-- **The product structures agree.**  There are homeomorphisms `φ` of the open discs with holes and
`Ψ` of the open handlebodies, from those of the proofs to the official ones, for which the point of
the handlebody of the proofs over `p` at height `t` goes to the point over `φ p` at height `t`. -/
theorem exists_homeomorph_regionHomeomorph (g : ℕ) :
    ∃ (φ : planarRegion g ≃ₜ openDisc g) (Ψ : standardHandlebodyUnion [g] ≃ₜ openHandlebody g),
      ∀ p t, (Ψ (regionHomeomorph g (p, t)) : ℂ × ℝ) = (↑(φ p), ↑t) := by
  obtain ⟨F, hF⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  have hF' : F ⁻¹' interior (discWithHoles g) = interior (Manifold3.discWithHoles g) :=
    (F.preimage_interior _).trans (congrArg interior (Set.ext hF))
  let φ : planarRegion g ≃ₜ openDisc g :=
    (Complex.equivRealProdCLM.symm.toHomeomorph.trans F.symm).subtype fun q => by
      refine mem_planarRegion_iff.trans ?_
      show _ ↔ F.symm ⟨q.1, q.2⟩ ∈ interior (Manifold3.discWithHoles g)
      rw [← hF', mem_preimage, F.apply_symm_apply]
  let P : openDisc g × openUnitInterval ≃ₜ openHandlebody g :=
    { toFun := fun p => ⟨(p.1, p.2), mem_openHandlebody.2 ⟨p.1.2, p.2.2⟩⟩
      invFun := fun x =>
        (⟨x.1.1, (mem_openHandlebody.1 x.2).1⟩, ⟨x.1.2, (mem_openHandlebody.1 x.2).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨φ, (regionHomeomorph g).symm.trans ((φ.prodCongr (.refl _)).trans P), fun p t => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

end Published2.Links.BHMV

end
