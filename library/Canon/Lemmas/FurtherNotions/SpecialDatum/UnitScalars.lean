import Canon.Lemmas.DefectTQFT.Orbifold.RelationModel
import Canon.Lemmas.FurtherTheory.Orbifold.DegreeMat
import Canon.Lemmas.TensorCat.PointedLinear

/-!
# Scalars that are the endomorphisms of the unit object

Where every endomorphism of the unit object of a linear monoidal category is one scalar, the monoid
of scalars is that of these endomorphisms.  The categories of matrices, of graded matrices and of
the lines of a bicharacter are of this kind.
-/

universe w v u

namespace FurtherNotions.UnitScalars

open CategoryTheory MonoidalCategory FurtherTheory TensorCat

/-- Where every endomorphism of the unit object is one scalar, the scalars are these
endomorphisms. -/
theorem exists_mulEquiv_end {C : Type u} [Category.{v} C] [MonoidalCategory C] {k : Type w}
    [CommRing k] [Preadditive C] [Linear k C]
    (h : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) :
    ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1 :=
  have e : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
    funext Algebra.algebraMap_eq_smul_one
  ⟨(RingEquiv.ofBijective _ (e ▸ h)).toMulEquiv, Algebra.algebraMap_eq_smul_one⟩

open DefectTQFT.RelationModel SLnSkein in
/-- The endomorphisms of the unit object of the finite complex matrices. -/
theorem exists_mulEquiv_matrix : ∃ e : ℂ ≃* End (𝟙_ HMat), ∀ c, e c = c • 1 := by
  refine exists_mulEquiv_end ⟨fun a b h => ?_, fun f => ⟨f PUnit.unit PUnit.unit, ?_⟩⟩
  · simpa [RMat.id_apply] using congrFun (congrFun h PUnit.unit) PUnit.unit
  · ext ⟨⟩ ⟨⟩
    simp [RMat.id_apply]

open SLnSkein in
/-- The endomorphisms of the unit object of the graded matrices. -/
theorem exists_mulEquiv_degreeMat {G R : Type} [AddCommGroup G] [CommRing R] (b : Bicharacter G R) :
    ∃ e : R ≃* End (𝟙_ (DegreeMat b)), ∀ c, e c = c • 1 := by
  refine exists_mulEquiv_end ⟨fun a b h => ?_, fun f =>
    ⟨DegreeMat.toMat f PUnit.unit PUnit.unit, DegreeMat.hom_ext ?_⟩⟩
  · simpa [RMat.id_apply] using
      congrFun (congrFun (congrArg DegreeMat.toMat h) PUnit.unit) PUnit.unit
  · ext ⟨⟩ ⟨⟩
    simp [RMat.id_apply]

/-- The endomorphisms of the unit object of the lines of a bicharacter. -/
theorem exists_mulEquiv_pointed {G : Type u} [AddCommGroup G] {R : Type v} [CommRing R]
    (b : Bicharacter G R) : ∃ e : R ≃* End (𝟙_ (Pointed b)), ∀ c, e c = c • 1 :=
  exists_mulEquiv_end ⟨fun a c h => by simpa using congrArg Pointed.scalar h, fun f =>
    ⟨Pointed.scalar f, (Pointed.eq_scalar_smul_id f).symm⟩⟩

end FurtherNotions.UnitScalars
