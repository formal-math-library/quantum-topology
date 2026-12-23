import Canon.Lemmas.LanglandsSpectral.LS.BetaPairing
import Canon.Lemmas.LanglandsSpectral.LS.GroupClasses
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.DeformationImage
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionPairing

/-!
# Pairings along maps of stacks from maps of groups

Let deformations of `σ'` and of its image `σ` have classes, and let the class of an image be the
image under a linear map `j` of the class.  If two dualities of sections with classes correspond
under a restriction `r` of sections and `j`, the pairings of sections with deformations correspond
along images and `r`.

## Main definitions

* `LanglandsSpectral.IsClassesPush`: `j` maps the classes of a reduction to those of the bundle.

## Main results

* `LanglandsSpectral.rTensor_componentClasses`: classes from components commute with maps.
* `LanglandsSpectral.exists_isDeformationPairing_of_isImage`.
* `LanglandsSpectral.exists_reductionClassesPush`: `j` and the correspondence of the dualities at
  a reduction of a local system.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack TensorProduct
open SSet (hoObj)

noncomputable section

namespace LanglandsSpectral

section Classes

variable {K : Type u} [CommRing K] {Q Q' : Type u} [AddCommGroup Q] [Module K Q] [AddCommGroup Q']
  [Module K Q']

/-- A coordinate of the image of a class is the image of the coordinate. -/
theorem classCoordinate_rTensor {m : ℕ} (i : Fin m) (j : Q' →ₗ[K] Q)
    (t : Q' ⊗[K] (Fin m → K)) :
    classCoordinate i (j.rTensor (Fin m → K) t) = j (classCoordinate i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul q v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Classes read through bijections with components commute with a map of components. -/
theorem rTensor_componentClasses {V T T' : Type*} [AddCommGroup V] [Module K V] {P P' : Type*}
    {e : Q ⊗[K] V ≃ T} {e' : Q' ⊗[K] V ≃ T'} {ν : T' → T} {j : Q' →ₗ[K] Q}
    (he : ∀ t, ν (e' t) = e (j.rTensor V t)) {br : P → T} {br' : P' → T'} {R : P' → P → Prop}
    (hbr : ∀ d' d, R d' d → ν (br' d') = br d) {d' : P'} {d : P} (hd : R d' d) :
    e.symm (br d) = j.rTensor V (e'.symm (br' d')) :=
  e.symm_apply_eq.2 (((hbr d' d hd).symm.trans (congrArg ν (e'.apply_symm_apply _).symm)).trans
    (he _))

end Classes

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k} {F : Y' ⟶ Y}
  {K : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
  {m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ} {Q Q' S S' : Type u} [AddCommGroup Q]
  [Module K Q] [AddCommGroup Q'] [Module K Q'] [AddCommGroup S] [Module K S] [AddCommGroup S']
  [Module K S']
  {cls : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ → Q ⊗[K] (Fin n → K)}
  {cls' : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ' → Q' ⊗[K] (Fin n → K)}
  {j : Q' →ₗ[K] Q} {r : S →ₗ[K] S'} {Ψ : S ≃ₗ[K] Module.Dual K Q}
  {Ψ' : S' ≃ₗ[K] Module.Dual K Q'}
  (hΨ : ∀ s q, Ψ s (j q) = Ψ' (r s) q)
  (hcls : ∀ d' d, ShiftDeformation.IsImage F m d' d →
    cls 1 d = j.rTensor (Fin 1 → K) (cls' 1 d'))

include hΨ hcls in
/-- **The pairings correspond along images of deformations and restrictions of sections.** -/
theorem deformationPairing_eq_of_isImage {d' : ShiftDeformation K (Fin 1 → K) σ'}
    {d : ShiftDeformation K (Fin 1 → K) σ} (hd : d'.IsImage F m d) (s : S) :
    deformationPairing Ψ cls 1 d s = deformationPairing Ψ' cls' 1 d' (r s) := by
  funext i
  refine (deformationPairing_apply Ψ cls 1 d s i).trans
    (Eq.trans ?_ (deformationPairing_apply Ψ' cls' 1 d' (r s) i).symm)
  rw [hcls d' d hd, classCoordinate_rTensor, hΨ]

include hΨ hcls in
/-- **Classes of deformations of `σ'` give a pairing that the pairing at `σ` follows along
images.** -/
theorem exists_isDeformationPairing_of_isImage (hK : IsField K) [Module.Finite K S']
    (hcls' : IsShiftClass cls') :
    ∃ β' : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ' → S' →ₗ[K] (Fin n → K),
      IsDeformationPairing β' ∧ ∀ d' d, ShiftDeformation.IsImage F m d' d → ∀ s,
        deformationPairing Ψ cls 1 d s = β' 1 d' (r s) :=
  ⟨_, hcls'.isDeformationPairing hK Ψ',
    fun _ _ hd s => deformationPairing_eq_of_isImage hΨ hcls hd s⟩

section Reduction

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst HopfAlgebra MonoidalCategory
open ClassicalLanglands hiding associatedBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H]
  [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- To each form `x'` of the reduction there is a form `x` of the bundle with the same image in the
forms of the reduction with values in the larger Lie algebra, and `j` takes the class of `x'` to
that of `x`. -/
structure IsClassesPush (C : Picard.TwoChartCover X.hom)
    {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
    (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor)
    (j : (overlapForms C (adjointComodule k H') (reductionPoint A c') ⧸
          overlapRelations C (adjointComodule k H') (reductionPoint A c')) →ₗ[A.toBunPoint.algebra]
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)) :
    Prop where
  exists_eq (x' : overlapForms C (adjointComodule k H') (reductionPoint A c')) :
    ∃ x : overlapForms C (adjointComodule k H) A,
      (((scalars (X := X) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).map
          (w.formsRestrict (adjointComodule k H))).hom.app
        (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom x =
        (((scalars (X := X) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).map
          (formsMap Q (adjointRestrict π))).hom.app
          (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom x' ∧
      j (Submodule.Quotient.mk x') = Submodule.Quotient.mk x

/-- **The classes of a reduction go to those of the local system compatibly with the residue
dualities**, along the differential. -/
theorem exists_reductionClassesPush (C : Picard.TwoChartCover X.hom)
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra)
    {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
    (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor)
    (hc : w.IsCompatible c' A.connection) :
    ∃ j : (overlapForms C (adjointComodule k H') (reductionPoint A c') ⧸
          overlapRelations C (adjointComodule k H') (reductionPoint A c')) →ₗ[A.toBunPoint.algebra]
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A),
      IsClassesPush C c' w j ∧
      ∀ (s : A.horizontalSections (coadjointComodule k H)) q,
        localSystemDuality C (adjointComodule k H).dualEvalPairing
            (adjointComodule k H).pairTensor_dual (adjointComodule k H).bijective_dualEvalPairing
            A hA s (j q) =
          localSystemDuality C (adjointComodule k H').dualEvalPairing
            (adjointComodule k H').pairTensor_dual
            (adjointComodule k H').bijective_dualEvalPairing
            (reductionPoint A c') hA (reductionSections A c' w hc s) q := by
  obtain ⟨j, hj⟩ := exists_overlapClassesPush C A c' w hc (adjointRestrict π)
  refine ⟨j, ⟨?_⟩, fun s q => ?_⟩
  · -- at default transparency the comparison unfolds the modules of forms
    with_reducible exact hj
  obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h := hj x'
  obtain ⟨x, hx, hjx⟩ := h
  have h2 := localSystemDuality_reductionSections C A c' w hc hA s x x' hx
  rw [hjx]
  with_reducible exact h2

end Reduction

end LanglandsSpectral

end
