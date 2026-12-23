/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalPentagon
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldCech
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordProduct

/-!
# Crossings with other factors

The negative crossing is a Koszul matrix times `(qt)⁻¹`, and the positive one is its inverse.
Without this factor the product of the crossings of a word changes by one character of the two
scalings, to the power of the exponent sum, and the homology of the closure only moves in its two
degrees.

## Main results

* `FurtherTheory.convolutionTwist`: the convolution of two twists by characters of the scalings.
* `FurtherTheory.nonempty_closureHomology_twist`: the homology of the closure of such a twist.
* `FurtherTheory.nonempty_unshiftedWord`: the homology of a braid by crossings without the factor.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky Braid
open scoped TensorProduct

namespace FurtherTheory

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

/-- The character `λ^p μ^r` of the scalings. -/
def scalingCharacter (R₀ : Subalgebra ℂ (G → ℂ)) (n ℓ : ℕ) (p r : ℤ) : TwistCharacter R₀ n ℓ :=
  twistCharacter ((scaleCharacter G n ℓ ^ p * muCharacter G n ℓ ^ r).comp (strongProj G n ℓ))
    (mul_mem (zpow_mem scaleCharacter_mem p) (zpow_mem muCharacter_mem r)).2.1

/-- The value of the character on an element with the scalings `λ` and `μ`. -/
theorem scalingCharacter_char (p r : ℤ) (h : EquivGroup G n ℓ) :
    (scalingCharacter R₀ n ℓ p r).char h = h.2.2.1 ^ p * h.2.2.2 ^ r :=
  rfl

/-- The exponents add up in a product of these characters. -/
theorem scalingCharacter_add (p r p' r' : ℤ) (h : EquivGroup G n ℓ) :
    ((scalingCharacter R₀ n ℓ (p + p') (r + r')).char h : ℂ) =
      (scalingCharacter R₀ n ℓ p r).char h * (scalingCharacter R₀ n ℓ p' r').char h := by
  rw [scalingCharacter_char, scalingCharacter_char, scalingCharacter_char, zpow_add, zpow_add,
    mul_mul_mul_comm, Units.val_mul]

/-- The twist by the trivial character. -/
def twistZero (X : MixedFactorization S F) :
    ConstantIso X (X.twist (scalingCharacter R₀ n ℓ 0 0)) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    { map_rep := fun h v => by
        show X.rep h v = ((scalingCharacter R₀ n ℓ 0 0).char h : ℂ) • X.rep h v
        rw [scalingCharacter_char, zpow_zero, zpow_zero, one_mul, Units.val_one, one_smul]
      map_sign := fun _ => rfl
      map_total := fun v T z => congrFun (congrFun (twist_total _ (Forms.single ∅ fun _ => v)).symm
        T) z }

/-- The pullback of a twist. -/
def pullbackTwist {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S) (p r : ℤ)
    (X : MixedFactorization S F) :
    ConstantIso (φ.pullbackObj (X.twist (scalingCharacter R₀ n ℓ p r)))
      ((φ.pullbackObj X).twist (scalingCharacter R₀ n ℓ' p r)) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The tensor product of two twisted representations is twisted by the product of the characters.
-/
theorem tprod_twistRep {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (θ : Representation ℂ (EquivGroup G n ℓ) V)
    (p r p' r' : ℤ) :
    (twistRep (scalingCharacter R₀ n ℓ p r) ρ).tprod (twistRep (scalingCharacter R₀ n ℓ p' r') θ) =
      twistRep (scalingCharacter R₀ n ℓ (p + p') (r + r')) (ρ.tprod θ) :=
  MonoidHom.ext fun h => TensorProduct.ext' fun x y => by
    rw [twistRep_apply, scalingCharacter_add, Representation.tprod_apply, TensorProduct.map_tmul,
      twistRep_apply, twistRep_apply, TensorProduct.smul_tmul_smul, Representation.tprod_apply,
      TensorProduct.map_tmul]

/-- The tensor product of two twists. -/
def tensorTwist (X : MixedFactorization S F) (Y : MixedFactorization S F')
    (p r p' r' : ℤ) :
    ConstantIso (tensorObj (X.twist (scalingCharacter R₀ n ℓ p r))
        (Y.twist (scalingCharacter R₀ n ℓ p' r')))
      ((tensorObj X Y).twist (scalingCharacter R₀ n ℓ (p + p') (r + r'))) where
  toEquiv := LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)
  isConstant :=
    { map_rep := fun h v => LinearMap.congr_fun
        (DFunLike.congr_fun (tprod_twistRep X.rep Y.rep p r p' r') h) v
      map_sign := fun _ => rfl
      map_total := fun v T z => congrArg (fun ρ => S.totalOp ρ (tensorSign X Y) (tensorDiff X Y)
        (Forms.single ∅ fun _ => v) T z) (tprod_twistRep X.rep Y.rep p r p' r') }

/-! ### The push-forward -/

section Push

variable {S' : BorelSpace G R₀ n (ℓ + 1)} (P : BorelSpace.Projection S' S)

/-- The torus of the forgotten copy does not see the scalings. -/
theorem fibreModule_twistRep {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W) (p r : ℤ) :
    P.fibreModule (twistRep (scalingCharacter R₀ n (ℓ + 1) p r) ρ) = P.fibreModule ρ := by
  have h : ∀ c w, P.torusAction (twistRep (scalingCharacter R₀ n (ℓ + 1) p r) ρ) c w =
      P.torusAction ρ c w := fun c w => by
    have hc : (scalingCharacter R₀ n (ℓ + 1) p r).char
        (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) = 1 := by
      show (1 : ℂˣ) ^ p * (1 : ℂˣ) ^ r = 1
      rw [one_zpow, one_zpow, one_mul]
    funext V y
    rw [BorelSpace.Projection.torusAction, twistRep_apply, hc, Units.val_one, one_smul]
    rfl
  ext w
  simp only [BorelSpace.Projection.mem_fibreModule, h]

/-- The push-forward of a twist. -/
def pushTwist (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) (p r : ℤ) :
    ConstantIso (P.pushObj (X.twist (scalingCharacter R₀ n (ℓ + 1) p r)))
      ((P.pushObj X).twist (scalingCharacter R₀ n ℓ p r)) where
  toEquiv := LinearEquiv.ofEq _ _ (fibreModule_twistRep P X.rep p r)
  isConstant :=
    { map_rep := fun h (w : P.fibreModule (twistRep (scalingCharacter R₀ n (ℓ + 1) p r) X.rep)) =>
        Subtype.ext (funext fun V => funext fun y => by
          show (h.2.2.2 : ℂ)⁻¹ ^ V.card • ((scalingCharacter R₀ n ℓ p r).char h : ℂ) •
              X.rep (extendHom G n P.copy h) (w.1 V ((extendHom G n P.copy h)⁻¹ • y)) =
            ((scalingCharacter R₀ n ℓ p r).char h : ℂ) • (h.2.2.2 : ℂ)⁻¹ ^ V.card •
              X.rep (extendHom G n P.copy h) (w.1 V ((extendHom G n P.copy h)⁻¹ • y))
          rw [smul_comm])
      map_sign := fun _ => rfl
      map_total := fun (w : P.fibreModule (twistRep (scalingCharacter R₀ n (ℓ + 1) p r) X.rep))
          U x => by
        let χ := scalingCharacter R₀ n (ℓ + 1) p r
        let e := LinearEquiv.ofEq _ _ (fibreModule_twistRep P X.rep p r)
        have hw := BorelSpace.const_mem_cochains (S := S) (W := P.fibreModule (twistRep χ X.rep)) w
        have he := BorelSpace.const_mem_cochains (S := S) (W := P.fibreModule X.rep) (e w)
        suffices h : (fun U x => e ((P.pushObj (X.twist χ)).total (Forms.single ∅ fun _ => w) U
            x)) = (P.pushObj X).total (Forms.single ∅ fun _ => e w) from
          (congrFun (congrFun h U) x).trans (congrFun (congrFun (twist_total _ _).symm U) x)
        refine P.flattenFibre_injective X.rep ?_
        refine (P.flatten_total (X.twist χ) hw).trans ((twist_total χ _).trans ?_)
        refine Eq.trans (congrArg X.total ?_) (P.flatten_total X he).symm
        refine congrArg P.flatten (funext fun U => funext fun x => ?_)
        by_cases hU : U = ∅
        · subst hU
          rw [Forms.single_apply_self, Forms.single_apply_self]
          rfl
        · rw [Forms.single_apply_ne hU, Forms.single_apply_ne hU]
          rfl }

end Push

/-! ### The Čech homology -/

/-- The characters of the scalings are trivial on `G`, so a twist by them does not change the
cochains that `G` fixes. -/
theorem fixedCochains_twistRep {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (p r : ℤ) :
    S.fixedCochains (twistRep (scalingCharacter R₀ n ℓ p r) ρ) = S.fixedCochains ρ := by
  have h : ∀ (g : G) (m : Finset (Root n ℓ) → S.Point → W),
      S.formRep (twistRep (scalingCharacter R₀ n ℓ p r) ρ) (g, 1, 1) m =
        S.formRep ρ (g, 1, 1) m := fun g m => by
    funext T z
    simp only [BorelSpace.formRep, Pi.smul_apply, BorelSpace.mapRep_apply, twistRep_apply,
      scalingCharacter_char]
    simp [strongIncl]
  ext m
  exact and_congr_right fun _ => forall_congr' fun g => by rw [h]

/-- The twist by `λ^p μ^r` lowers the degrees of the Čech homology by `p` and `r`. -/
theorem nonempty_cechHomology_twist {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : MixedFactorization S F) (φ : S.CoverFamily ι) (p r q t : ℤ) (ε : ZMod 2) :
    Nonempty ((X.cechModule φ).Homology Finset.univ (cochainDegree n ℓ q t ε) ≃ₗ[ℂ]
      ((X.twist (scalingCharacter R₀ n ℓ p r)).cechModule φ).Homology Finset.univ
        (cochainDegree n ℓ (q - p) (t - r) ε)) := by
  let χ := scalingCharacter R₀ n ℓ p r
  have e := fixedCochains_twistRep (S := S) X.rep p r
  have hc : cochainDegree n ℓ (q - p) (t - r) ε = (cochainDegree n ℓ q t ε).comp
      (signedTorusMap (MonoidHom.id _)) * MatrixFactorization.twistCharacter
        (χ.char.comp (torusIncl G n ℓ)) 0 := MonoidHom.ext fun ⟨s, u⟩ => by
    have h : χ.char (torusIncl G n ℓ s) = s.2.1 ^ p * s.2.2 ^ r := rfl
    show s.2.1 ^ (-(q - p)) * s.2.2 ^ (-1 - (t - r)) * _ ^ (ε.val + 1) =
      s.2.1 ^ (-q) * s.2.2 ^ (-1 - t) * _ ^ (ε.val + 1) * (χ.char (torusIncl G n ℓ s) * _ ^ 0)
    rw [h, show -(q - p) = -q + p by ring, show -1 - (t - r) = -1 - t + r by ring, zpow_add,
      zpow_add, pow_zero, mul_one]
    ac_rfl
  rw [hc]
  refine X.nonempty_cechHomology_equiv (X.twist χ) φ φ (MonoidHom.id _) Function.surjective_id
    (fun _ => rfl) (fun _ _ => rfl) (Submodule.inclusion e.ge) (Submodule.inclusion_injective _)
    (fun _ _ _ h => h) (fun _ _ h => h.trans (twist_total _ _).symm) _ 0 (fun s m m' h => ?_)
    (fun m m' h => ?_) (fun w m' _ => ⟨⟨m'.1, e ▸ m'.2⟩, rfl⟩) _
  · funext T z
    rw [Submodule.coe_inclusion, Submodule.coe_inclusion, h]
    exact smul_comm _ _ _
  · rw [Submodule.coe_inclusion, Submodule.coe_inclusion, h, pow_zero, one_smul]

end Twist

/-! ### Convolution and closure -/

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- The convolution of two twists by characters of the scalings. -/
def convolutionTwist (p r p' r' : ℤ) :
    ConstantIso (convolutionObj (X.twist (scalingCharacter _ n 2 p r))
        (Y.twist (scalingCharacter _ n 2 p' r')))
      ((convolutionObj X Y).twist (scalingCharacter _ n 2 (p + p') (r + r'))) :=
  let K : ConstantIso (convolutionKernel (X.twist (scalingCharacter _ n 2 p r))
        (Y.twist (scalingCharacter _ n 2 p' r')))
      ((convolutionKernel X Y).twist (scalingCharacter _ n 3 (p + p') (r + r'))) :=
    (ConstantIso.ofPotentialEq _ (potential_proj_add n)).trans
      (((pullbackTwist (proj12 n) p r X).tensor (pullbackTwist (proj23 n) p' r' Y)).trans
        ((tensorTwist _ _ p r p' r').trans
          { toEquiv := LinearEquiv.refl ℂ _
            isConstant := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ }))
  ((proj13 n).pushConstantIso (F := potential n) (F₁ := potential n) K).trans
    (pushTwist (F := potential n) (proj13 n) (convolutionKernel X Y) (p + p') (r + r'))

/-- The restriction of a twist to the closure. -/
def restrictTwist (p r : ℤ) :
    ConstantIso (restrictToClosureObj (X.twist (scalingCharacter _ n 2 p r)))
      ((restrictToClosureObj X).twist (scalingCharacter _ n 1 p r)) :=
  have h : closureRep (X.twist (scalingCharacter _ n 2 p r)) =
      twistRep (scalingCharacter unitFunctions n 1 p r) (closureRep X) :=
    MonoidHom.ext fun _ => LinearMap.ext fun _ => smul_comm _ _ _
  { toEquiv := LinearEquiv.refl ℂ X.carrier
    isConstant :=
      { map_rep := fun g v => LinearMap.congr_fun (DFunLike.congr_fun h g) v
        map_sign := fun _ => rfl
        map_total := fun v T z => congrArg (fun ρ => (restrictedSpace n).totalOp ρ (closureSign X)
          (restrictField X.diff) (Forms.single ∅ fun _ => v) T z) h } }

/-- The twist by `λ^p μ^r` lowers the degrees of the homology of the closure by `p` and `r`. -/
theorem nonempty_closureHomology_twist (p r : ℤ) (j : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((closureComplex X).tensorExteriorDual j).Hypercohomology q t ε ≃ₗ[ℂ]
      ((closureComplex (X.twist (scalingCharacter _ n 2 p r))).tensorExteriorDual
        j).Hypercohomology (q - p) (t - r) ε) := by
  let E := constantObj (restrictedSpace n) (exteriorDualRep n j) (isRationalRep_exteriorDualRep j)
  obtain ⟨a⟩ := nonempty_hypercohomology_tensorExteriorDual_equiv (restrictToClosureObj X) q t ε j
  obtain ⟨b⟩ := nonempty_cechHomology_twist (tensorObj (restrictToClosureObj X) E) (closureCover n)
    (p + 0) (r + 0) q t ε
  obtain ⟨c⟩ := nonempty_cechHomology_constantIso
    (((restrictTwist X p r).tensor (twistZero E)).trans
      (tensorTwist (restrictToClosureObj X) E p r 0 0)) (closureCover n)
    (cochainDegree n 1 (q - (p + 0)) (t - (r + 0)) ε)
  obtain ⟨d⟩ := nonempty_hypercohomology_tensorExteriorDual_equiv
    (restrictToClosureObj (X.twist (scalingCharacter _ n 2 p r))) (q - (p + 0)) (t - (r + 0)) ε j
  have e := ((a.trans b).trans c.symm).trans d.symm
  rw [add_zero p, add_zero r] at e
  exact ⟨e⟩

/-! ### Words -/

/-- The crossing of a letter, with the factor `λ^p μ^r` for `σ i` and `λ^(-p) μ^(-r)` for its
inverse.  For `p = r = 1` the factor `(qt)⁻¹` of the negative crossing is gone. -/
def unshiftedLetter (p r : ℤ) (a : Fin (n - 1) × Bool) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  if a.2 then (positiveCrossingFactorization a.1).twist (scalingCharacter _ n 2 p r)
  else (negativeCrossingFactorization a.1).twist (scalingCharacter _ n 2 (-p) (-r))

/-- Without its factor the negative crossing is its Koszul matrix. -/
theorem hasCrossingMatrix_unshiftedLetter (i : Fin (n - 1)) :
    HasCrossingMatrix i (unshiftedLetter 1 1 (i, false)) := by
  obtain ⟨X, hX, e⟩ := exists_shift_eq_negativeCrossingFactorization i
  have h : (negativeCrossingFactorization i).twist (scalingCharacter _ n 2 (-1) (-1)) = X := by
    rw [← e, characterTwist_obj]
    refine twist_twist_of_mul_eq_one X fun g => ?_
    show g.2.2.1 ^ (-1 : ℤ) * g.2.2.2 ^ (-1 : ℤ) * (g.2.2.1 * g.2.2.2) = 1
    rw [mul_mul_mul_comm, zpow_neg_one, zpow_neg_one, inv_mul_cancel, inv_mul_cancel, mul_one]
  rwa [unshiftedLetter, if_neg Bool.false_ne_true, h]

/-- The convolution of these crossings for the letters of a word. -/
def unshiftedWord (p r : ℤ) :
    List (Fin (n - 1) × Bool) → MixedFactorization (configurationSpace n 2) (potential n)
  | [] => unitMatrixFactorization n
  | [a] => unshiftedLetter p r a
  | a :: b :: w => convolutionObj (unshiftedLetter p r a) (unshiftedWord p r (b :: w))

/-- The exponent sum of the braid of a word. -/
abbrev wordExponent (w : List (Fin (n - 1) × Bool)) : ℤ :=
  Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))

/-- The exponent sum of a word is the sum over its letters. -/
theorem wordExponent_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    wordExponent (a :: w) = wordExponent [a] + wordExponent w := by
  simp only [wordExponent, BraidGroup.toAdd_exponentSum_mk, List.countP_cons, List.countP_nil]
  push_cast
  ring

/-- The new factor of the crossing of a letter is a power of the character, with the exponent of the
letter. -/
theorem unshiftedLetter_eq (p r : ℤ) (a : Fin (n - 1) × Bool) :
    unshiftedLetter p r a = (letterFactorization a).twist
      (scalingCharacter _ n 2 (p * wordExponent [a]) (r * wordExponent [a])) := by
  obtain ⟨i, s⟩ := a
  cases s <;> simp [unshiftedLetter, letterFactorization, wordExponent,
    BraidGroup.toAdd_exponentSum_mk]

/-- The product of the crossings is the one with the factors, twisted by a power of the
character. -/
theorem nonempty_unshiftedWord_iso (p r : ℤ) : ∀ w : List (Fin (n - 1) × Bool),
    Nonempty (ConstantIso (unshiftedWord p r w) ((wordFactorization w).twist
      (scalingCharacter _ n 2 (p * wordExponent w) (r * wordExponent w))))
  | [] => by
    have h : wordExponent ([] : List (Fin (n - 1) × Bool)) = 0 := by
      simp [wordExponent, BraidGroup.toAdd_exponentSum_mk]
    rw [h, mul_zero, mul_zero]
    exact ⟨twistZero (unitMatrixFactorization n)⟩
  | [a] => ⟨unshiftedLetter_eq p r a ▸ ConstantIso.refl _⟩
  | a :: b :: w => by
    obtain ⟨e⟩ := nonempty_unshiftedWord_iso p r (b :: w)
    rw [wordExponent_cons, mul_add, mul_add, unshiftedWord, unshiftedLetter_eq]
    exact ⟨(convolutionConstant (ConstantIso.refl _) e).trans (convolutionTwist _ _ _ _ _ _)⟩

/-- The negative crossing stays the inverse of the positive one. -/
theorem nonempty_unshiftedLetter_inverse (p r : ℤ) (i : Fin (n - 1)) :
    Nonempty ((homotopyClass n).obj (convolutionObj (unshiftedLetter p r (i, true))
      (unshiftedLetter p r (i, false))) ≅ (homotopyClass n).obj (unitMatrixFactorization n)) := by
  obtain ⟨a⟩ := nonempty_unshiftedWord_iso p r [(i, true), (i, false)]
  have h : FreeGroup.mk [(i, true), (i, false)] = FreeGroup.mk [] :=
    Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
  have e : wordExponent [(i, true), (i, false)] = 0 := by
    simp [wordExponent, BraidGroup.toAdd_exponentSum_mk]
  rw [e, mul_zero, mul_zero] at a
  obtain ⟨b⟩ := nonempty_wordFactorization_congr (congrArg (BraidGroup.mk n) h)
  exact ⟨(homotopyClass n).mapIso (a.trans (twistZero _).symm).iso ≪≫ b⟩

/-- **The homology of a braid by crossings with other factors.**  For `p = r = 1` the crossings have
no factor `(qt)^∓1`, and the homology of the closure of their product has its degrees lowered by the
exponent sum of the braid. -/
theorem nonempty_unshiftedWord (p r : ℤ) (w : List (Fin (n - 1) × Bool)) (j : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (((closureComplex (unshiftedWord p r w)).tensorExteriorDual j).Hypercohomology
        (q - p * wordExponent w) (t - r * wordExponent w) ε ≃ₗ[ℂ]
      braidHypercohomology (BraidGroup.mk n (FreeGroup.mk w)) j q t ε) := by
  obtain ⟨e⟩ := nonempty_unshiftedWord_iso p r w
  obtain ⟨a⟩ := nonempty_closureHomology_of_iso ((homotopyClass n).mapIso e.iso) j
    (q - p * wordExponent w) (t - r * wordExponent w) ε
  obtain ⟨b⟩ := nonempty_closureHomology_twist (wordFactorization w) (p * wordExponent w)
    (r * wordExponent w) j q t ε
  obtain ⟨c⟩ := nonempty_wordFactorization_congr
    (exists_braidWord (BraidGroup.mk n (FreeGroup.mk w))).choose_spec
  obtain ⟨i⟩ := nonempty_braidComplex_iso (BraidGroup.mk n (FreeGroup.mk w))
  obtain ⟨i'⟩ := nonempty_closureComplex_iso c
  obtain ⟨d⟩ := nonempty_hypercohomology_of_iso (i ≪≫ i') j q t ε
  exact ⟨(a.trans b.symm).trans d.symm⟩

end FurtherTheory
