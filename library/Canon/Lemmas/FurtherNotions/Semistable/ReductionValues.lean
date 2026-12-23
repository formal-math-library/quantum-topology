/-
Values of sections of the adjoint bundle of a reduction at a point.
-/
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SectionRowsMaps
import Canon.Lemmas.FurtherNotions.Semistable.Reduction

/-!
# Values of sections of the adjoint bundle of a reduction

At a point of a reduction of a torsor over a field the sections of the adjoint bundle of the
reduction have values in the Lie algebra of the subgroup.

## Main results

* `FurtherNotions.Semistable.sum_bundleRows_mem_range`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral
open BeilinsonDrinfeldGrassmannian ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart
open ClassicalLanglands hiding associatedBundle
open scoped TensorProduct

namespace FurtherNotions.Semistable

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FinitePresentation k H] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {Y : Over (Spec (CommRingCat.of k))}
  {R : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  (w : TorsorMapAlong π R P) {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (hq : IsBaseChange T.torsor P j q)
  {U : Y.left.Opens} (hU : ∀ x, j.left x ∈ U) {n : ℕ}
  (b : Module.Basis (Fin n) k (PointDerivation k H)) {F : Type u} [CommRing F] [Algebra k F]
  {χ : T.A →ₐ[k] F} {z : (Spec (.of F)).asOver (Spec (.of k)) ⟶ R.tot}
  (hz : z ≫ w.hom = algHomEquivSpec χ ≫ q)

include hz in
/-- **Values of sections of the adjoint bundle of a reduction** lie in the Lie algebra of the
subgroup. -/
theorem sum_bundleRows_mem_range {s : Γ(P.adjointBundle, U)} {s' : Γ(R.adjointBundle, U)}
    (hs : Subtype.val (p := fun x => x ∈ equivariantSections Y.hom R.proj.left R.schemeAct
            R.schemeAct_proj (restrictRep π (adjointComodule k H)) U)
          ((w.bundleRestrict (adjointComodule k H)).app U s) =
        (PointDerivation.map π).toLinearMap.lTensor _
          (Subtype.val (p := fun x => x ∈ equivariantSections Y.hom R.proj.left R.schemeAct
            R.schemeAct_proj (adjointComodule k H') U) s')) :
    ∑ i, χ ((bundleRows hq hU (V := adjointComodule k H) b s : Fin n → T.A) i) ⊗ₜ[k] b i ∈
      LinearMap.range ((PointDerivation.map π).toLinearMap.baseChange F) := by
  let t : totalSections Y.hom P.proj.left U →ₐ[k] totalSections Y.hom R.proj.left U :=
    totalPullback Y.hom Y.hom P.proj.left R.proj.left (𝟙 Y.left) (Category.id_comp _)
      w.hom.left w.left_proj U
  have hp : z ≫ R.proj = algHomEquivSpec χ ≫ q ≫ P.proj := by
    rw [← w.hom_proj, reassoc_of% hz]
  let ζ : totalSections Y.hom R.proj.left U →ₐ[k] F :=
    specPullback z.left ((congrArg (z.left ≫ ·) (Over.w R.proj)).trans (Over.w z)) fun x _ ↦ by
      have h : R.proj.left (z.left x) = P.proj.left (q.left ((algHomEquivSpec χ).left x)) :=
        congrArg (fun f ↦ f.left x) hp
      exact (congrArg (· ∈ U) h).mpr (top_le_preimage hq hU trivial)
  have ht a : ζ (t a) = χ (funMap hq hU a) := by
    refine (specPullback_overMap (A := F) (Z := R.tot.left) (Z' := P.tot.left)
      (z := R.proj.left ≫ Y.hom) (z' := P.proj.left ≫ Y.hom) a).trans ?_
    exact specPullback_comp (A := T) (B := F) χ (congrArg (fun g ↦ g.left) hz).symm a
  have key (x : totalSections Y.hom P.proj.left U ⊗[k] PointDerivation k H) :
      ∑ i, χ (funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b x i)) ⊗ₜ[k] b i =
        ζ.toLinearMap.rTensor _ (t.toLinearMap.rTensor _ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
    | tmul a ξ =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ht,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul,
        TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr]
  refine ⟨ζ.toLinearMap.rTensor _ (Subtype.val (p := fun x => x ∈ equivariantSections Y.hom
    R.proj.left R.schemeAct R.schemeAct_proj (adjointComodule k H') U) s'), ?_⟩
  exact (LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor ..).trans
    (LinearMap.rTensor_comp_lTensor ..).symm) _).trans
      ((congrArg (ζ.toLinearMap.rTensor _) hs).symm.trans (key _).symm)

end FurtherNotions.Semistable

end
