/-
The product of the crossings of a braid on the reduced space, and its pullback.
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Twist
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnshiftedCrossings
import Canon.Lemmas.OblomkovRozansky.HyperTensorIso
import Canon.Lemmas.OblomkovRozansky.ReducedConvolution
import Canon.Lemmas.OblomkovRozansky.ReducedProduct
import Canon.Lemmas.OblomkovRozansky.ReducedTriple
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerEquivalence
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.SheafComplex
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord
import Canon.OblomkovRozansky.NormalisedHomology

/-!
# The crossings of a braid on the reduced space

Factorizations on the reduced space `𝒳̄_2 = 𝔟 × G × 𝔫` have a product, the push-forward along
`π̄₁₃` of a kernel on `𝒳̄_3`, which is `π̄₁₂^* E ⊗ π̄₂₃^* E'` with an action of `B³`.  The Knörrer
functor takes it to the convolution.  The crossings of a word of a braid have a product `C̄_β`, and
the complex `S_β` of the braid is its pullback `j_e^*` along `(X, Y, v) ↦ (X, 1, Y)`, as in the
definition of Oblomkov and Rozansky.

## Main definitions

* `FurtherNotions.OblomkovRozansky.reducedProduct E E'`: the product on the reduced space.
* `FurtherNotions.OblomkovRozansky.reducedWord v`: the product of the crossings of a word.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_reducedWord`: the complex of a braid is
  the pullback of the product of its crossings.
* `FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology_reducedWord`: its hypercohomology.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization EquivariantFactorization
open OblomkovRozansky OblomkovRozansky.ReducedTriple FurtherTheory FurtherNotions.KnorrerMatrix
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

variable (n) in
/-- The homotopy category of the factorizations on the reduced space. -/
abbrev ReducedCategory : Type 1 :=
  LargeHomotopyCategory (split := false) (reducedSpace n) fun r => -reducedPotential n r

/-- The pullback `j_e^*` of factorizations on the reduced space along `(X, Y, v) ↦ (X, 1, Y)`, as a
complex on the free flag Hilbert scheme. -/
def unitRestriction (n : ℕ) : ReducedCategory n ⥤ DerivedCategory n :=
  EquivariantHomotopyCategory.restrictGroup (closingCopies 0) ⋙
    (closureMorphism n).pullbackHomotopy ⋙
      EquivariantHomotopyCategory.ofPotentialEq potential_closureMorphism ⋙ derivedDescent n

/-- The Knörrer functor, with the action of `T_sc` for which it takes the straight strands `i_* 𝒪`
on the reduced space to the unit of the convolution. -/
def unitalKnorrer (n : ℕ) : ReducedCategory n ⥤ ConvolutionCategory n :=
  knorrerFunctor n ⋙ twistHomotopyFunctor (scalingCharacter _ n 2 (-(n * (n - 1))) 0)

theorem isTripleProjection_reducedProjection (n : ℕ) :
    IsTripleProjection (reducedProjection n) (Equiv.refl _) where
  copy_eq := rfl
  smul _ _ := rfl
  regular _ := Iff.rfl

/-- The projection `π̄₁₂ (X, g₁₂, g₂₃, Y) = (X, g₁₂, Y')`, where `Y'` is the part of `Ad_{g₂₃} Y`
above the diagonal. -/
def firstProjection (p : TriplePoint n) : ReducedPoint n :=
  .mk p.1.X p.1.g
    (Matrix.of fun i j => if i < j then (p.2.val * p.1.Y * (p.2⁻¹).val) i j else 0)
    p.1.upper fun _ _ h => if_neg h.not_gt

/-- The projection `π̄₂₃ (X, g₁₂, g₂₃, Y) = (X', g₂₃, Y)`, where `X'` is `Ad_{g₁₂}⁻¹ X` without the
entries below the diagonal. -/
def lastProjection (p : TriplePoint n) : ReducedPoint n :=
  .mk (Matrix.of fun i j => if j < i then 0 else ((p.1.g⁻¹).val * p.1.X * p.1.g.val) i j) p.2
    p.1.Y (fun _ _ h => if_pos h) p.1.strictlyUpper

/-- Without the parity and the action of `B³`, the factorization `K` on `𝒳̄_3` is
`π̄₁₂^* E ⊗ π̄₂₃^* E'` up to homotopy: regular maps `p` and `j` between the two respect the
differentials, `p j` is the identity, and so is `j p` up to the homotopy `h`. -/
def IsProductOfPullbacks
    (K : MixedFactorization (tripleSpace n) (kernelPotential (reducedProjection n)))
    (E E' : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) : Prop :=
  let D z := (E.diff ∅ (firstProjection z)).rTensor E'.carrier +
    TensorProduct.map E.sign (E'.diff ∅ (lastProjection z))
  ∃ (p : TriplePoint n → K.carrier →ₗ[ℂ] E.carrier ⊗[ℂ] E'.carrier)
    (j : TriplePoint n → E.carrier ⊗[ℂ] E'.carrier →ₗ[ℂ] K.carrier)
    (h : TriplePoint n → Module.End ℂ K.carrier),
    (∀ v, (fun z => p z v) ∈ regularMaps (tripleSpace n).ring (E.carrier ⊗[ℂ] E'.carrier)) ∧
    (∀ v, (fun z => j z v) ∈ regularMaps (tripleSpace n).ring K.carrier) ∧
    (∀ v, (fun z => h z v) ∈ regularMaps (tripleSpace n).ring K.carrier) ∧
    ∀ z, p z ∘ₗ K.diff ∅ z = D z ∘ₗ p z ∧ j z ∘ₗ D z = K.diff ∅ z ∘ₗ j z ∧
      p z ∘ₗ j z = LinearMap.id ∧
      LinearMap.id - j z ∘ₗ p z = K.diff ∅ z ∘ₗ h z + h z ∘ₗ K.diff ∅ z

/-- A factorization in the class of `Φ E`. -/
def knorrerValue (E : ReducedCategory n) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  (exists_knorrerFunctor_koszulForm E.as).choose

/-- The kernel on `𝒳̄_3` of the product of `E` and `E'`: the factorization `π₁₂^* Φ E ⊗ π₂₃^* Φ E'`
on `𝒳_3`, restricted to the points where `Ad_{g₁}⁻¹ X` is upper triangular, and pushed forward. -/
def productKernel (E E' : ReducedCategory n) :
    MixedFactorization (tripleSpace n) (kernelPotential (reducedProjection n)) :=
  reducedKernel (convolutionKernel (knorrerValue E) (knorrerValue E'))
    (isTripleProjection_reducedProjection n)

/-- The product `E ⋆̄ E'` on the reduced space: the push-forward along `π̄₁₃` of its kernel, with
the shift for which the straight strands are a unit. -/
def reducedProduct (E E' : ReducedCategory n) : ReducedCategory n :=
  (Quotient.functor _).obj ((degreeShift (n * (n - 1)) 0).obj
    ((reducedProjection n).pushObj (F := fun r => -reducedPotential n r) (productKernel E E')))

theorem isProductOfPullbacks_productKernel (E E' : ReducedCategory n) :
    IsProductOfPullbacks (productKernel E E') E.as E'.as := by
  obtain ⟨f⟩ := (exists_knorrerFunctor_koszulForm E.as).choose_spec.2
  obtain ⟨f'⟩ := (exists_knorrerFunctor_koszulForm E'.as).choose_spec.2
  obtain ⟨p, j, h, r, -⟩ :=
    exists_isRetraction_reducedKernel (isTripleProjection_reducedProjection n) f f'
  have e (z : TriplePoint n) :
      tripleProj23 (reducedProjection n) (Equiv.refl _) z = lastProjection z :=
    ReducedPoint.ext rfl (inv_mul_cancel_left _ _) rfl
  have e' (z : TriplePoint n) :
      tripleProj12 (reducedProjection n) (Equiv.refl _) z = firstProjection z := by
    have h := congrArg (fun r => triplePair (reducedProjection n) (Equiv.refl _) z (zeroFibre r))
      (e z)
    exact h
  have D : productDiff E.as E'.as (reducedProjection n) (Equiv.refl _) = fun z =>
      (E.as.diff ∅ (firstProjection z)).rTensor E'.as.carrier +
        TensorProduct.map E.as.sign (E'.as.diff ∅ (lastProjection z)) :=
    funext fun z => congrArg₂ (fun r r' => (E.as.diff ∅ r).rTensor E'.as.carrier +
      TensorProduct.map E.as.sign (E'.as.diff ∅ r')) (e' z) (e z)
  rw [D] at r
  exact ⟨p, j, h, r.proj_mem, r.incl_mem, r.homotopy_mem, fun z =>
    ⟨LinearMap.ext (r.proj_diff z), LinearMap.ext (r.incl_diff z), LinearMap.ext (r.proj_incl z),
      LinearMap.ext (r.contract z)⟩⟩

/-- The Knörrer functor takes this product to the convolution. -/
theorem reducedProduct_value (E E' : ReducedCategory n) :
    Nonempty ((unitalKnorrer n).obj (reducedProduct E E') ≅
      (convolution n).obj ((unitalKnorrer n).obj E, (unitalKnorrer n).obj E')) := by
  let X := knorrerValue E
  let Y := knorrerValue E'
  have hQ := isTripleProjection_reducedProjection n
  obtain ⟨x⟩ := (exists_knorrerFunctor_koszulForm E.as).choose_spec.1
  obtain ⟨y⟩ := (exists_knorrerFunctor_koszulForm E'.as).choose_spec.1
  obtain ⟨a⟩ := nonempty_knorrerFunctor_reducedKernel hQ X Y
  obtain ⟨b⟩ := nonempty_knorrer_twist (n := n)
    (scalingCharacter unitFunctions n 2 (-(n * (n - 1))) 0).regular
    (scalingCharacter _ n 2 (-(n * (n - 1))) 0).regular (fun _ => rfl) ((Quotient.functor _).obj
      ((reducedProjection n).pushObj (F := fun r => -reducedPotential n r)
        (reducedKernel (convolutionKernel X Y) hQ)))
  have c := twistIso (-(n * (n - 1))) 0 (b ≪≫ (twistHomotopyFunctor _).mapIso a)
  have t := (homotopyClass n).mapIso
    (convolutionTwist X Y (-(n * (n - 1))) 0 (-(n * (n - 1))) 0).iso
  rw [reducedProduct, degreeShift_obj, neg_zero]
  exact ⟨c ≪≫ eqToIso (congrArg (homotopyClass n).obj (twist_twist (convolutionObj X Y) _ _ _ _)) ≪≫
    t.symm ≪≫ (convolution n).mapIso ((twistIso _ _ x.symm).prod (twistIso _ _ y.symm))⟩

/-- With the former action of `T_sc` it is the Knörrer functor. -/
theorem nonempty_unitalKnorrer_twist (E : ReducedCategory n) :
    Nonempty ((twistHomotopyFunctor (scalingCharacter _ n 2 (n * (n - 1)) 0)).obj
      ((unitalKnorrer n).obj E) ≅ (knorrerFunctor n).obj E) := by
  have h := twist_twist ((knorrerFunctor n).obj E).as (-(n * (n - 1))) 0 (n * (n - 1)) 0
  rw [add_neg_cancel, add_zero] at h
  exact ⟨eqToIso (congrArg (homotopyClass n).obj h) ≪≫
    ((homotopyClass n).mapIso (twistZero _).iso).symm⟩

theorem isEquivalence_knorrerFunctor (n : ℕ) : (knorrerFunctor n).IsEquivalence := by
  obtain ⟨e, h, -⟩ := exists_equivalence_knorrerFunctor n
  exact h ▸ e.isEquivalence_functor

theorem nonempty_iso_of_unitalKnorrer {E E' : ReducedCategory n}
    (a : (unitalKnorrer n).obj E ≅ (unitalKnorrer n).obj E') : Nonempty (E ≅ E') := by
  have := isEquivalence_knorrerFunctor n
  obtain ⟨b⟩ := nonempty_unitalKnorrer_twist E
  obtain ⟨b'⟩ := nonempty_unitalKnorrer_twist E'
  exact ⟨(knorrerFunctor n).preimageIso (b.symm ≪≫ (twistHomotopyFunctor _).mapIso a ≪≫ b')⟩

/-- The crossing of a letter on the reduced space: `Ind (C̄_+)` for `σ_i`, and `Ind (C̄_-)` for
`σ_i⁻¹`, with `C̄_- = (q t)^(-2) C̄_+⟨-χ₁, χ₂⟩`. -/
def letterCrossing (a : Fin (n - 1) × Bool) : ReducedCategory n :=
  (inclusionFunctor (strands_le a.1)).obj ((Quotient.functor _).obj
    (if a.2 then reducedCrossing else (degreeShift 2 2).obj
      ((characterTwist ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
        (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing)))

/-- The product `C̄_β` of the crossings of a word on the reduced space.  The empty word has the
straight strands `i_* 𝒪`. -/
def reducedWord : List (Fin (n - 1) × Bool) → ReducedCategory n
  | [] => (Quotient.functor _).obj (reducedStrands n)
  | [a] => letterCrossing a
  | a :: b :: w => reducedProduct (letterCrossing a) (reducedWord (b :: w))

/-- The straight strands on the reduced space are a unit of the product. -/
theorem nonempty_reducedProduct_nil (E : ReducedCategory n) :
    Nonempty (reducedProduct (reducedWord []) E ≅ E) ∧
      Nonempty (reducedProduct E (reducedWord []) ≅ E) := by
  have hu := isUnitFactorization_unitMatrixFactorization n
  obtain ⟨u⟩ : Nonempty ((unitalKnorrer n).obj (reducedWord []) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) := by
    obtain ⟨a⟩ := nonempty_straightStrands_iso n
    have b := twistIso (-(n * (n - 1))) 0 a
    rw [twist_twist, neg_add_cancel, add_zero] at b
    exact ⟨b ≪≫ ((homotopyClass n).mapIso (twistZero _).iso).symm⟩
  obtain ⟨a⟩ := reducedProduct_value (reducedWord []) E
  obtain ⟨b⟩ := reducedProduct_value E (reducedWord [])
  obtain ⟨l⟩ := hu.nonempty_leftUnitor
  obtain ⟨r⟩ := hu.nonempty_rightUnitor
  exact ⟨nonempty_iso_of_unitalKnorrer (a ≪≫ (convolution n).mapIso (u.prod (Iso.refl _)) ≪≫
      l.app _), nonempty_iso_of_unitalKnorrer (b ≪≫
        (convolution n).mapIso ((Iso.refl _).prod u) ≪≫ r.app _)⟩

theorem letterCrossing_value (a : Fin (n - 1) × Bool) :
    Nonempty ((unitalKnorrer n).obj (letterCrossing a) ≅ (homotopyClass n).obj
      ((strandCrossing a.1 a.2).twist
        (scalingCharacter _ n 2 (wordExponent [a]) (wordExponent [a])))) := by
  obtain ⟨i, s⟩ := a
  let K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z :=
    if s then reducedCrossing else (characterTwist ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing
  have h (K) : (unitalKnorrer n).obj ((inclusionFunctor (strands_le i)).obj
      ((Quotient.functor _).obj K)) = (homotopyClass n).obj (strandImage i K) := by
    rw [strandImage, degreeShift_obj, neg_zero]
    rfl
  have h' (w : ℤ) : (strandCrossing i s).twist (scalingCharacter _ n 2 w w) =
      (strandImage i K).twist (scalingCharacter _ n 2 (w - 1) (w - 1)) := by
    rw [strandCrossing, strandImage, degreeShift_obj, degreeShift_obj, twist_twist, twist_twist]
    congr 2 <;> ring
  have e (s : Bool) : wordExponent [(i, s)] = if s then 1 else -1 := by
    cases s <;> simp [wordExponent, BraidGroup.toAdd_exponentSum_mk]
  rw [letterCrossing, h, h', e]
  cases s with
  | true => exact ⟨(homotopyClass n).mapIso (twistZero _).iso⟩
  | false => exact nonempty_strandImage_degreeShift i _ 2 2

theorem reducedWord_value : ∀ v : List (Fin (n - 1) × Bool),
    Nonempty ((unitalKnorrer n).obj (reducedWord v) ≅ (homotopyClass n).obj
      ((crossingProduct v).twist (scalingCharacter _ n 2 (wordExponent v) (wordExponent v))))
  | [] => by
    have h : wordExponent ([] : List (Fin (n - 1) × Bool)) = 0 := by
      simp [wordExponent, BraidGroup.toAdd_exponentSum_mk]
    rw [h, crossingProduct, degreeShift_obj, neg_zero]
    exact ⟨(homotopyClass n).mapIso (twistZero _).iso⟩
  | [a] => letterCrossing_value a
  | a :: b :: w => by
    obtain ⟨i⟩ := letterCrossing_value a
    obtain ⟨j⟩ := reducedWord_value (b :: w)
    obtain ⟨k⟩ := reducedProduct_value (letterCrossing a) (reducedWord (b :: w))
    rw [wordExponent_cons]
    exact ⟨k ≪≫ (convolution n).mapIso (i.prod j) ≪≫
      (homotopyClass n).mapIso (convolutionTwist _ _ _ _ _ _).iso⟩

/-- The product of the crossings depends on the braid only: the crossings satisfy the braid
relations, and those of `σ_i` and `σ_i⁻¹` are inverse to each other. -/
theorem nonempty_reducedWord_congr {v v' : List (Fin (n - 1) × Bool)}
    (hv : BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk v')) :
    Nonempty (reducedWord v ≅ reducedWord v') := by
  obtain ⟨a⟩ := reducedWord_value v
  obtain ⟨a'⟩ := reducedWord_value v'
  obtain ⟨b⟩ := nonempty_crossingProduct_iso v
  obtain ⟨b'⟩ := nonempty_crossingProduct_iso v'
  obtain ⟨e⟩ := nonempty_wordFactorization_congr hv
  have h : wordExponent v = wordExponent v' := by unfold wordExponent; rw [hv]
  rw [← h] at a'
  exact nonempty_iso_of_unitalKnorrer (a ≪≫ twistIso _ _ (b ≪≫ e ≪≫ b'.symm) ≪≫ a'.symm)

/-- **The reduced space.**  The complex is `j_e^* (C̄_β)`, the pullback of the product `C̄_β` of the
crossings on the reduced space. -/
theorem nonempty_braidSheafComplex_reducedWord (v : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (unitRestriction n).obj (reducedWord v)) := by
  obtain ⟨a⟩ := nonempty_braidSheafComplex_mk v
  obtain ⟨b⟩ := reducedWord_value v
  obtain ⟨d⟩ := nonempty_unitalKnorrer_twist (reducedWord v)
  have c := (twistHomotopyFunctor (scalingCharacter _ n 2 (n * (n - 1)) 0)).mapIso b
  rw [show (twistHomotopyFunctor _).obj ((homotopyClass n).obj _) = _ from
    congrArg (homotopyClass n).obj (twist_twist _ _ _ _ _), zero_add] at c
  have := isEquivalence_knorrerFunctor n
  let u := asIso (Adjunction.ofIsLeftAdjoint (knorrerFunctor n)).unit
  exact ⟨a ≪≫ (closureFunctor n).mapIso (c.symm ≪≫ d) ≪≫
    (unitRestriction n).mapIso (u.app (reducedWord v)).symm⟩

theorem nonempty_reducedWord_append (v w : List (Fin (n - 1) × Bool)) :
    Nonempty (reducedWord (v ++ w) ≅ reducedProduct (reducedWord v) (reducedWord w)) := by
  obtain ⟨a⟩ := reducedWord_value (v ++ w)
  obtain ⟨b⟩ := reducedWord_value v
  obtain ⟨c⟩ := reducedWord_value w
  obtain ⟨a'⟩ := nonempty_crossingProduct_iso (v ++ w)
  obtain ⟨b'⟩ := nonempty_crossingProduct_iso v
  obtain ⟨c'⟩ := nonempty_crossingProduct_iso w
  obtain ⟨k⟩ := reducedProduct_value (reducedWord v) (reducedWord w)
  obtain ⟨e⟩ := nonempty_wordFactorization_append v w
  have h : wordExponent (v ++ w) = wordExponent v + wordExponent w :=
    BraidGroup.toAdd_exponentSum_mul (BraidGroup.mk n (FreeGroup.mk v)) (.mk n (FreeGroup.mk w))
  have i : (homotopyClass n).obj (crossingProduct (v ++ w)) ≅
      (homotopyClass n).obj (convolutionObj (crossingProduct v) (crossingProduct w)) :=
    a' ≪≫ e ≪≫ (convolution n).mapIso (b'.symm.prod c'.symm)
  rw [h] at a
  have t := (homotopyClass n).mapIso (convolutionTwist (crossingProduct v) (crossingProduct w)
    (wordExponent v) (wordExponent v) (wordExponent w) (wordExponent w)).iso
  exact nonempty_iso_of_unitalKnorrer (a ≪≫ twistIso _ _ i ≪≫ t.symm ≪≫
    (convolution n).mapIso (b.symm.prod c.symm) ≪≫ k.symm)

/-- **Products of braids.**  The complex of `β γ` is `j_e^*` of the product of `C̄_β` and `C̄_γ`,
whose kernel on `𝒳̄_3` is `π̄₁₂^* C̄_β ⊗ π̄₂₃^* C̄_γ` with an action of `B³`. -/
theorem nonempty_braidSheafComplex_mul (v w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex
        (BraidGroup.mk n (FreeGroup.mk v) * BraidGroup.mk n (FreeGroup.mk w))) ≅
      (unitRestriction n).obj (reducedProduct (reducedWord v) (reducedWord w))) ∧
    IsProductOfPullbacks (productKernel (reducedWord v) (reducedWord w)) (reducedWord v).as
      (reducedWord w).as := by
  obtain ⟨a⟩ := nonempty_braidSheafComplex_reducedWord (v ++ w)
  obtain ⟨b⟩ := nonempty_reducedWord_append v w
  exact ⟨⟨a ≪≫ (unitRestriction n).mapIso b⟩, isProductOfPullbacks_productKernel _ _⟩

/-- **The hypercohomology of the source.**  The parts of `ℍ^m(β)` are those of the hypercohomology
of `S ⊗ Λ^m ℬ`, for any complex `S` that is `j_e^* (C̄_β)` in the derived category. -/
theorem nonempty_unshiftedHypercohomology_reducedWord (v : List (Fin (n - 1) × Bool))
    {S : PeriodicComplex n}
    (s : (stableQuasiIsos n).Q.obj S ≅ (unitRestriction n).obj (reducedWord v)) (m : ℕ) (ε : ZMod 2)
    (i : ℤ × ℤ) : Nonempty (unshiftedHypercohomology (BraidGroup.mk n (FreeGroup.mk v)) m ε i ≃ₗ[ℂ]
      (S.tensorExteriorDual m).Hypercohomology (-i.1) (m - i.2) ε) := by
  obtain ⟨a⟩ := nonempty_braidSheafComplex_reducedWord v
  exact nonempty_hypercohomology_of_iso (a ≪≫ s.symm) m (-i.1) (m - i.2) ε

end FurtherNotions.OblomkovRozansky

end
