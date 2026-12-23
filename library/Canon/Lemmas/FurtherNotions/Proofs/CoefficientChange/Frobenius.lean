/-
The quantum Frobenius on the factorisation homology of a surface with boundary.
-/
import Canon.Lemmas.FurtherNotions.Proofs.ClassicalPattern.PatternAlgebra
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.FrobeniusTwist
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.FrobeniusValues
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.PatternSurface
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.SurfaceBoundary
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Frobenius
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Tensor

/-!
# The quantum Frobenius on factorisation homology

Let `S°` be the surface of genus `g` with one disk removed.  Its factorisation homology with
coefficients in `Rep(G)` is the category of modules over the functions on `G ^ (2 g)`, and with
coefficients in `Rep_q(G)` it is that of modules over the moduli algebra.  The functor `Fr^*` from
`Rep(G)` to `Rep_q(G)` induces a functor from the first category to the second: the one that takes
the value of discs with labels in `Rep(G)` to the value of these discs with the images of the
labels.  In particular it takes the distinguished object, the value of no discs, to the
distinguished object, and so it gives a map of their internal endomorphism algebras, from the
functions on `G ^ (2 g)` to the moduli algebra.  This is the map with the values that
`ChainFactorization.IsFrobeniusMap` asks for.

The braiding of `Rep_q(G)` depends on a root of `q`.  The functor `Fr^*` is braided when the `ℓ`-th
power of this root is `1`, for the order `ℓ` of `q`.

## Main definitions

* `FurtherNotions.CoefficientChange.classicalCocone`: the values of discs with coefficients in `Rep(G)`.
* `FurtherNotions.CoefficientChange.frobeniusCocone`: those of discs with the images of labels.
* `FurtherNotions.CoefficientChange.frobeniusHom`: the map of algebras that the induced functor gives.

## Main results

* `FurtherNotions.CoefficientChange.exists_frobeniusFunctor`: the induced functor.
* `FurtherNotions.CoefficientChange.isFrobeniusMap_iff`,
  `FurtherNotions.CoefficientChange.exists_isFrobeniusMap`: it gives the map with these values.
-/

open CategoryTheory MonoidalCategory TensorProduct Limits QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety ShortProofs.CharacterVariety.Model
open Canon Canon.GluingPattern FactorizationHomology.Bridge
open FurtherNotions.ModuliAlgebra FurtherNotions.ClassicalPattern QuantumGroup.ReductiveDatum

noncomputable section

namespace FurtherNotions.CoefficientChange

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

section Cocones

instance : IsLocallyFinitelyPresentable.{0} (ClassicalRep G ℂ) :=
  ClassicalRep.isLocallyFinitelyPresentable G ℂ

instance : IsLocallyPresentable.{0} (ClassicalRep G ℂ) :=
  ⟨⟨_, Cardinal.fact_isRegular_aleph0, ClassicalRep.isLocallyFinitelyPresentable G ℂ⟩⟩

instance (V : ClassicalRep G ℂ) : PreservesColimitsOfSize.{0, 0} (tensorLeft V) :=
  ClassicalRep.preservesColimits_tensorLeft V

/-- The compact objects of `Rep(G)` have duals. -/
theorem nonempty_hasLeftDual_classicalRep (V : ClassicalRep G ℂ)
    (hV : IsFinitelyPresentable.{0} V) : Nonempty (HasLeftDual V) :=
  have := (ClassicalRep.isFinitelyPresentable_iff_finite V).1 hV
  ⟨@HasLeftDual.mk _ _ _ V V.dual (ClassicalRep.exactPairing' V)⟩

variable (G) in
/-- There is a coend algebra of `Rep(G)`. -/
theorem nonempty_coendAlgebra_classicalRep : Nonempty (Canon.CoendAlgebra (ClassicalRep G ℂ)) :=
  Canon.nonempty_coendAlgebra ((ClassicalRep.isFinitelyPresentable_iff_finite _).2
    (inferInstanceAs (Module.Finite ℂ ℂ)))

variable (g : ℕ) (F₀ : Canon.CoendAlgebra (ClassicalRep G ℂ)) (hq : G.IsFrobeniusOrder q)
  (hD : D.qRoot ^ orderOf q = 1)
  (F : letI := braided D; BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))

/-- The values of discs on the surface of genus `g` with one disk removed, for coefficients in
`Rep(G)`: a disc has the free module on its label over the functions on `G ^ (2 g)`. -/
abbrev classicalCocone : DiscCocone ℂ (ClassicalRep G ℂ)
    (modPresentable (Mon.mk (framedObject G g)) ℂ) (ofPattern (AGS.graphPattern g 0)).orientation :=
  jumpCocone ℂ nonempty_hasLeftDual_classicalRep (isPatternAlgebra_framedObject F₀)

/-- The modules over the functions on `G ^ (2 g)` are the factorisation homology of the surface with
coefficients in `Rep(G)`. -/
theorem isFactorizationHomology_classicalCocone :
    (classicalCocone g F₀).IsFactorizationHomology :=
  (isUniversal_jumpCocone ℂ nonempty_hasLeftDual_classicalRep
    (isPatternAlgebra_framedObject F₀)).isFactorizationHomology

/-- The values of discs with the images under `Fr^*` of labels in `Rep(G)`, in the factorisation
homology of the surface with coefficients in `Rep_q(G)`. -/
def frobeniusCocone : DiscCocone ℂ (ClassicalRep G ℂ)
    (modPresentable (Mon.mk (moduliObject D g)) ℂ) (ofPattern (AGS.graphPattern g 0)).orientation :=
  letI := braided D
  letI := lusztigBalanced D
  letI := frobeniusPullbackBraided hq hD
  restrict (map_twist_frobeniusPullback hq hD) (surfaceCocone (isRBraiding_braided D) g F)

/-- **The functor that `Fr^*` induces on factorisation homology**: there is one functor, up to
isomorphism, that takes the values of discs to those of the discs with the images of the labels. -/
theorem exists_frobeniusFunctor : ∃ Φ : modPresentable (Mon.mk (framedObject G g)) ℂ ⟶
      modPresentable (Mon.mk (moduliObject D g)) ℂ,
    Nonempty (((classicalCocone g F₀).postcompFunctor _).obj Φ ≅ frobeniusCocone g hq hD F) ∧
      ∀ Φ', Nonempty (((classicalCocone g F₀).postcompFunctor _).obj Φ' ≅
        frobeniusCocone g hq hD F) → Nonempty (Φ' ≅ Φ) := by
  let T := (classicalCocone g F₀).postcompFunctor (modPresentable (Mon.mk (moduliObject D g)) ℂ)
  have : T.IsEquivalence := isFactorizationHomology_classicalCocone g F₀ _
  exact ⟨_, ⟨T.objObjPreimageIso _⟩, fun Φ' ⟨i⟩ =>
    ⟨T.preimageIso (i ≪≫ (T.objObjPreimageIso _).symm)⟩⟩

end Cocones

variable {g : ℕ} {F₀ : Canon.CoendAlgebra (ClassicalRep G ℂ)} {hq : G.IsFrobeniusOrder q}
  {hD : D.qRoot ^ orderOf q = 1}
  {F : letI := braided D; BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}
  {Φ : modPresentable (Mon.mk (framedObject G g)) ℂ ⟶ modPresentable (Mon.mk (moduliObject D g)) ℂ}
  (ω : ((classicalCocone g F₀).postcompFunctor _).obj Φ ⟶ frobeniusCocone g hq hD F)
  (e : DiscEmbeddings (ofPattern (AGS.graphPattern g 0)).orientation 1)

/-- **The map of algebras that the induced functor gives** on the distinguished objects, from the
functions on `G ^ (2 g)` to the moduli algebra. -/
def frobeniusHom : (frobeniusPullback hq).obj (framedObject G g) ⟶ moduliObject D g :=
  letI := braided D
  letI := lusztigBalanced D
  letI := frobeniusPullbackBraided hq hD
  patternMap (a := Mon.mk (framedObject G g)) (map_twist_frobeniusPullback hq hD) ω e

/-- The map of algebras as a linear map. -/
def frobeniusLin : FramedRing (ClassicalFunctions G) g →ₗ[ℂ] moduliAlgebra D g :=
  (toRep D g).symm.toLinearMap ∘ₗ lin (frobeniusHom ω e)

/-- The map takes the unit to the unit. -/
theorem frobeniusLin_one : frobeniusLin ω e 1 = 1 := by
  let _ := braided D
  let _ := lusztigBalanced D
  let _ := frobeniusPullbackBraided hq hD
  have h : lin (frobeniusHom ω e) (algebraMap ℂ (FramedRing (ClassicalFunctions G) g) 1) =
      carrierEquiv D g 1 :=
    (congrArg (fun f => f.hom.1 (1 : ℂ)) (one_patternMap (a := Mon.mk (framedObject G g))
      (map_twist_frobeniusPullback hq hD) ω e)).trans (map_one (carrierEquiv D g)).symm
  rw [map_one] at h
  exact (congrArg (toRep D g).symm h).trans ((toRep D g).symm_apply_apply 1)

/-- The map takes the product with a coefficient at the point of a loop to the product with the
entry of the matrix of this loop on the pull-back. -/
theorem frobeniusLin_mul (p : Fin (2 * g)) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) (y : FramedRing (ClassicalFunctions G) g) :
    frobeniusLin ω e ((loopPoint G (orderedLoop p)).hom (ClassicalFunctions.coeff V v φ) * y) =
      coef (loopMatrix D g (orderedLoop p) (IsFrobeniusMap.pullFree hq V)) v φ *
        frobeniusLin ω e y := by
  let _ := braided D
  let _ := lusztigBalanced D
  let _ := frobeniusPullbackBraided hq hD
  let _ := ClassicalRep.standardDual V
  let _ := (frobeniusPullback hq).mapExactPairing V Vᘁ
  let _ : HasRightDual ((frobeniusPullback hq).obj V) := ⟨(frobeniusPullback hq).obj Vᘁ⟩
  have h := congrArg (fun f => f.hom.1 (φ ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] y))) (map_mul_patternMap
    (a := Mon.mk (framedObject G g)) (map_twist_frobeniusPullback hq hD) ω e p V Vᘁ
      (𝟙 (framedObject G g)))
  have hV : lin ((coendToOther F).ι ((frobeniusPullback hq).obj V) ≫
      (loopHom (isRBraiding_braided D) F p).hom) (φ ⊗ₜ[ℂ] v) = carrierEquiv D g
        (coef (loopMatrix D g (orderedLoop p) (IsFrobeniusMap.pullFree hq V)) v φ) :=
    (congrArg (fun f => f.hom.1 (φ ⊗ₜ[ℂ] v))
      (ι_loopMap D (orderedLoop p) F ((frobeniusPullback hq).obj V))).trans
        (loopLeg_tmul D (orderedLoop p) ((frobeniusPullback hq).obj V) φ v)
  refine (carrierEquiv D g).injective (((toRep D g).apply_symm_apply _).trans ?_)
  rw [map_mul]
  refine (congrArg (fun x : FramedRing (ClassicalFunctions G) g => lin (frobeniusHom ω e) (x * y))
    (ι_pointHom_tmul F₀ p V φ v).symm).trans (h.trans ?_)
  exact congrArg₂ (fun x y : Carrier (moduliObject D g) => x * y) hV
    ((toRep D g).apply_symm_apply _).symm

/-- **The functor that `Fr^*` induces on factorisation homology gives the map with the values of
`IsFrobeniusMap`**: an algebra map from the functions on `G ^ (2 g)` to the moduli algebra has these
values exactly when it is the one that the functor gives on the distinguished objects. -/
theorem isFrobeniusMap_iff_frobeniusHom
    (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g) :
    IsFrobeniusMap D g Fr ↔ ∀ f, toRep D g (Fr f) = lin (frobeniusHom ω e) f := by
  have key {l : SurfaceLoop g} (hl : l ∈ ModuliGenerators.positiveLoops g) (V : ClassicalRep G ℂ)
      [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V)
      (y : FramedRing (ClassicalFunctions G) g) :
      frobeniusLin ω e ((loopPoint G l).hom (ClassicalFunctions.coeff V v φ) * y) =
        coef (loopMatrix D g l (IsFrobeniusMap.pullFree hq V)) v φ * frobeniusLin ω e y := by
    have h := frobeniusLin_mul ω e (loopPosition l) V v φ y
    rwa [FurtherTheory.CharacterVariety.orderedLoop_loopPosition hl] at h
  exact (isFrobeniusMap_iff_of_loops hq (frobeniusLin ω e) (frobeniusLin_one ω e)
    (fun V _ n v φ y => key ⟨n, .inr rfl⟩ V v φ y) (fun V _ n v φ y => key ⟨n, .inl rfl⟩ V v φ y)
      Fr).trans (forall_congr' fun f => (toRep D g).eq_symm_apply)

/-- **The map of algebras that the functor induced by `Fr^*` gives** is the quantum Frobenius map of
`IsFrobeniusMap`. -/
theorem exists_isFrobeniusMap : ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
    IsFrobeniusMap D g Fr ∧ ∀ f, toRep D g (Fr f) = lin (frobeniusHom ω e) f :=
  let ⟨Fr, h, _⟩ := exists_isFrobeniusMap_range_le_center hq hD
  ⟨Fr, h, (isFrobeniusMap_iff_frobeniusHom ω e Fr).1 h⟩

variable (g) in
/-- **`IsFrobeniusMap` is the map that the quantum Frobenius gives on factorisation homology.**
There is a functor `Φ` that `Fr^*` induces, from the factorisation homology with coefficients in
`Rep(G)` to that with coefficients in `Rep_q(G)`, and an algebra map is an `IsFrobeniusMap` exactly
when it is the one that `Φ` gives on the distinguished objects. -/
theorem isFrobeniusMap_iff (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1) :
    ∃ (F₀ : Canon.CoendAlgebra (ClassicalRep G ℂ))
      (F : @BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q) _ _ (braided D))
      (Φ : modPresentable (Mon.mk (framedObject G g)) ℂ ⟶
        modPresentable (Mon.mk (moduliObject D g)) ℂ)
      (ω : ((classicalCocone g F₀).postcompFunctor _).obj Φ ≅ frobeniusCocone g hq hD F),
      ∀ (e : DiscEmbeddings (ofPattern (AGS.graphPattern g 0)).orientation 1)
        (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g),
        IsFrobeniusMap D g Fr ↔ ∀ f, toRep D g (Fr f) = lin (frobeniusHom ω.hom e) f := by
  let _ := braided D
  obtain ⟨F₀⟩ := nonempty_coendAlgebra_classicalRep G
  obtain ⟨F⟩ := ModuliAlgebra.nonempty_coendAlgebra G q
  obtain ⟨Φ, ⟨ω⟩, -⟩ := exists_frobeniusFunctor g F₀ hq hD F
  exact ⟨F₀, F, Φ, ω, fun e Fr => isFrobeniusMap_iff_frobeniusHom ω.hom e Fr⟩

end FurtherNotions.CoefficientChange

end
