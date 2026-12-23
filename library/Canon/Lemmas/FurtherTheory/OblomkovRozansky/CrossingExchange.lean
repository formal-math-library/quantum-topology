/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FewStrands
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence

/-!
# The exchange of a crossing on two strands

A character of the middle copy of `B` passes from one factor of a convolution to the other, and one
of the first copy leaves the convolution.  On the closure the last coordinate of the vector
trivialises its own character.  Together with the trace property this shows what the characters of
the positive crossing do to the homology of a product on two strands: they divide the complex of its
closure by the determinant of the dual of the tautological bundle.

## Main definitions

* `FurtherTheory.CrossingExchange.middleTwist`, `outerTwist`: characters in a convolution.

## Main results

* `FurtherTheory.CrossingExchange.nonempty_vectorTwist`: the character of the last coordinate.
* `FurtherTheory.CrossingExchange.nonempty_exchange`: the exchange of a crossing.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky
open FurtherTheory.CrossingTwist FurtherTheory.FewStrands
open LinearAlgebraicGroup (regularFunctions)
open OblomkovRozansky.FreeTriple (functions vecEntry)
open scoped TensorProduct

namespace FurtherTheory.CrossingExchange

/-! ### Twists of products, pullbacks and push-forwards -/

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ ℓ' : ℕ} {S : BorelSpace G R₀ n ℓ}
  {S' : BorelSpace G R₀ n ℓ'} {F F' : S.Point → ℂ} (X : MixedFactorization S F)
  (Y : MixedFactorization S F') {χ ψ φ : TwistCharacter R₀ n ℓ}

/-- Two twists in succession are one. -/
def twistTwist (h : ∀ g, ψ.char g * χ.char g = φ.char g) :
    ConstantIso ((X.twist χ).twist ψ) (X.twist φ) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    have hrep : ∀ g (w : X.carrier), twistRep ψ (twistRep χ X.rep) g w = twistRep φ X.rep g w :=
      fun g w => by
        rw [twistRep_apply, twistRep_apply, twistRep_apply, ← h, Units.val_mul, smul_smul]
    IsStrictMap.isConstantMap ⟨fun _ _ => hrep _, fun _ => rfl, fun _ _ _ => rfl⟩ hrep

/-- Two inverse twists cancel. -/
def twistCancel (h : ∀ g, ψ.char g * χ.char g = 1) : ConstantIso ((X.twist χ).twist ψ) X where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    have hrep : ∀ g (w : X.carrier), twistRep ψ (twistRep χ X.rep) g w = X.rep g w := fun g w => by
      rw [twistRep_apply, twistRep_apply, smul_smul, ← Units.val_mul, h, Units.val_one, one_smul]
    IsStrictMap.isConstantMap ⟨fun _ _ => hrep _, fun _ => rfl, fun _ _ _ => rfl⟩ hrep

/-- The pullback of a twist. -/
def pullbackTwist (p : BorelSpace.Morphism S' S) {χ' : TwistCharacter R₀ n ℓ'}
    (h : ∀ g, χ.char (restrictHom G n p.copies g) = χ'.char g) :
    ConstantIso (p.pullbackObj (X.twist χ)) ((p.pullbackObj X).twist χ') where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    have hrep : ∀ g (w : X.carrier), (χ.char (restrictHom G n p.copies g) : ℂ) •
        X.rep (restrictHom G n p.copies g) w = twistRep χ' (p.pullRep X.rep) g w := fun g w => by
      rw [h]
      rfl
    IsStrictMap.isConstantMap ⟨fun _ _ => hrep _, fun _ => rfl, fun _ _ _ => rfl⟩ hrep

/-- A twist of the left factor of a tensor product. -/
def tensorTwistLeft : ConstantIso (tensorObj (X.twist χ) Y) ((tensorObj X Y).twist χ) where
  toEquiv := LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)
  isConstant :=
    have hrep : ∀ g (w : X.carrier ⊗[ℂ] Y.carrier), ((twistRep χ X.rep).tprod Y.rep) g w =
        twistRep χ (X.rep.tprod Y.rep) g w := fun _ => LinearMap.congr_fun
      (TensorProduct.ext' fun _ _ => (TensorProduct.smul_tmul' _ _ _).symm)
    IsStrictMap.isConstantMap ⟨fun _ _ => hrep _, fun _ => rfl, fun _ _ _ => rfl⟩ hrep

/-- A twist of the right factor of a tensor product. -/
def tensorTwistRight : ConstantIso (tensorObj X (Y.twist χ)) ((tensorObj X Y).twist χ) where
  toEquiv := LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)
  isConstant :=
    have hrep : ∀ g (w : X.carrier ⊗[ℂ] Y.carrier), (X.rep.tprod (twistRep χ Y.rep)) g w =
        twistRep χ (X.rep.tprod Y.rep) g w := fun _ => LinearMap.congr_fun
      (TensorProduct.ext' fun _ _ => TensorProduct.tmul_smul _ _ _)
    IsStrictMap.isConstantMap ⟨fun _ _ => hrep _, fun _ => rfl, fun _ _ _ => rfl⟩ hrep

/-- The product with a line without a differential is the twist by its character. -/
def tensorLine {F₀ : S.Point → ℂ} {L : MixedFactorization S F₀} (e : L.carrier ≃ₗ[ℂ] ℂ)
    (hs : ∀ v, L.sign v = v) (hd : L.diff = 0) (h : ∀ g v, L.rep g v = (χ.char g : ℂ) • v) :
    ConstantIso (tensorObj X L) (X.twist χ) where
  toEquiv := (TensorProduct.congr (LinearEquiv.refl ℂ X.carrier) e).trans
    (TensorProduct.rid ℂ X.carrier)
  isConstant := by
    let f := ((TensorProduct.congr (LinearEquiv.refl ℂ X.carrier) e).trans
      (TensorProduct.rid ℂ X.carrier)).toLinearMap
    have hrep : ∀ g w, f ((X.rep.tprod L.rep) g w) = twistRep χ X.rep g (f w) := fun g =>
      LinearMap.congr_fun (f := f ∘ₗ (X.rep.tprod L.rep) g) (g := twistRep χ X.rep g ∘ₗ f)
        (TensorProduct.ext' fun x y => by
          simp [f, h, twistRep_apply, Representation.tprod_apply, smul_smul, mul_comm])
    refine IsStrictMap.isConstantMap ⟨fun _ _ => hrep _, ?_, fun T z => ?_⟩ hrep
    · exact LinearMap.congr_fun (f := f ∘ₗ TensorProduct.map X.sign L.sign) (g := X.sign ∘ₗ f)
        (TensorProduct.ext' fun x y => by simp [f, hs])
    · exact LinearMap.congr_fun (f := f ∘ₗ tensorDiff X L T z) (g := X.diff T z ∘ₗ f)
        (TensorProduct.ext' fun x y => by
          simp [f, tensorDiff, BorelSpace.leftField, BorelSpace.rightField, hd])

/-- The push-forward of a twist by a character of the remaining copies of `B`. -/
def pushTwist {S' : BorelSpace G R₀ n (ℓ + 1)} (P : BorelSpace.Projection S' S)
    (A : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    {χ' : TwistCharacter R₀ n (ℓ + 1)}
    (h : ∀ g, χ.char (restrictHom G n P.toMorphism.copies g) = χ'.char g) :
    ConstantIso (P.pushObj (A.twist χ')) ((P.pushObj A).twist χ) :=
  let L : MixedFactorization S (0 : S.Point → ℂ) := constantObj S
    (twistRep χ (1 : Representation ℂ (EquivGroup G n ℓ) ℂ))
    (isRationalRep_twistRep isRationalRep_trivial)
  let K : ConstantIso (P.tensorPull A L) (A.twist χ') :=
    (ConstantIso.ofPotentialEq _ _).trans (tensorLine A (L := P.toMorphism.pullbackObj L)
      (LinearEquiv.refl ℂ ℂ) (fun _ => rfl) P.toMorphism.comap_zero fun g v => by
        rw [← h]
        rfl)
  (P.pushConstantIso (F := F) (F₁ := F + 0) K.symm).trans ((P.tensorPushIso A L).symm.trans
    (tensorLine (P.pushObj A) (L := L) (LinearEquiv.refl ℂ ℂ) (fun _ => rfl) rfl fun _ _ => rfl))

end Twist

/-! ### Convolution -/

section Convolution

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))
  {χ ψ : TwistCharacter (regularFunctions (Fin n) ℂ) n 2}
  {κ : TwistCharacter (regularFunctions (Fin n) ℂ) n 3}

/-- A character of the first factor of a convolution twists the kernel. -/
def kernelTwistLeft (h : ∀ g, χ.char (restrictHom _ n (proj12 n).copies g) = κ.char g) :
    ConstantIso (convolutionKernel (X.twist χ) Y) ((convolutionKernel X Y).twist κ) :=
  (ConstantIso.ofPotentialEq _ (potential_proj_add n)).trans
    (((pullbackTwist X (proj12 n) h).tensor (ConstantIso.refl ((proj23 n).pullbackObj Y))).trans
      ((tensorTwistLeft _ _).trans
        { toEquiv := LinearEquiv.refl ℂ _
          isConstant := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ }))

/-- A character of the second factor of a convolution twists the kernel. -/
def kernelTwistRight (h : ∀ g, χ.char (restrictHom _ n (proj23 n).copies g) = κ.char g) :
    ConstantIso (convolutionKernel X (Y.twist χ)) ((convolutionKernel X Y).twist κ) :=
  (ConstantIso.ofPotentialEq _ (potential_proj_add n)).trans
    (((ConstantIso.refl ((proj12 n).pullbackObj X)).tensor (pullbackTwist Y (proj23 n) h)).trans
      ((tensorTwistRight _ _).trans
        { toEquiv := LinearEquiv.refl ℂ _
          isConstant := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ }))

/-- A character of the middle copy of `B` passes from one factor of a convolution to the other. -/
def middleTwist (h₁ : ∀ g, χ.char (restrictHom _ n (proj12 n).copies g) = κ.char g)
    (h₂ : ∀ g, ψ.char (restrictHom _ n (proj23 n).copies g) = κ.char g) :
    ConstantIso (convolutionObj (X.twist χ) Y) (convolutionObj X (Y.twist ψ)) :=
  (proj13 n).pushConstantIso (F := potential n) (F₁ := potential n)
    ((kernelTwistLeft X Y h₁).trans (kernelTwistRight X Y h₂).symm)

/-- A character of the first copy of `B` leaves the convolution. -/
def outerTwist (h₁ : ∀ g, χ.char (restrictHom _ n (proj12 n).copies g) = κ.char g)
    (h₂ : ∀ g, χ.char (restrictHom _ n (proj13 n).toMorphism.copies g) = κ.char g) :
    ConstantIso (convolutionObj (X.twist χ) Y) ((convolutionObj X Y).twist χ) :=
  ((proj13 n).pushConstantIso (F := potential n) (F₁ := potential n)
    (kernelTwistLeft X Y h₁)).trans
    (pushTwist (F := potential n) (proj13 n) (convolutionKernel X Y) h₂)

end Convolution

/-! ### The character of the last coordinate -/

section Closure

/-- The character `λ b_ii` of the copy `k` of `B`. -/
def entryCharacter (ℓ : ℕ) (k : Fin ℓ) (i : Fin 2) :
    TwistCharacter (regularFunctions (Fin 2) ℂ) 2 ℓ :=
  twistCharacter ((scaleCharacter _ 2 ℓ * torusEntry _ k i).comp (strongProj _ 2 ℓ))
    (mul_mem scaleCharacter_mem (torusEntry_mem k i)).2.1

/-- The inverse of that character. -/
def entryCharacterInv (ℓ : ℕ) (k : Fin ℓ) (i : Fin 2) :
    TwistCharacter (regularFunctions (Fin 2) ℂ) 2 ℓ :=
  twistCharacter ((scaleCharacter _ 2 ℓ * torusEntry _ k i)⁻¹.comp (strongProj _ 2 ℓ))
    (inv_mem (mul_mem scaleCharacter_mem (torusEntry_mem k i))).2.1

/-- The character `λ b₁₁` by which `B × T_sc` acts on the last coordinate of the vector. -/
def vectorCharacter : EquivGroup Unit 2 1 →* ℂˣ :=
  (scaleCharacter Unit 2 1).comp (strongProj Unit 2 1) * copyEntry Unit 0 1

theorem vectorCharacter_rootSubgroup (a : Root 2 1) (t : ℂ) :
    vectorCharacter (rootSubgroup a t) = 1 := by
  rw [vectorCharacter, MonoidHom.mul_apply, copyEntry_rootSubgroup]
  simp [rootSubgroup, strongProj]

/-- The last coordinate of the vector, on the points `(b, ((X, Y, v), Y'))`. -/
def lastCoordinate (z : (closureSpace 2).Point) : ℂ :=
  z.point.triple.v 1

/-- The function `b₁₁` on these points. -/
def lastEntry (z : (closureSpace 2).Point) : ℂ :=
  (MatrixFactorization.borelEntry 1 z.b : ℂˣ)

theorem lastCoordinate_smul (h : EquivGroup Unit 2 1) (z : (closureSpace 2).Point) :
    lastCoordinate (h • z) = (vectorCharacter h : ℂ) * lastCoordinate z :=
  v_smul_last h z.point.triple

theorem lastEntry_smul (h : EquivGroup Unit 2 1) (z : (closureSpace 2).Point) :
    lastEntry (h • z) = (((vectorCharacter h)⁻¹ * h.2.2.1 : ℂˣ) : ℂ) * lastEntry z := by
  show ((MatrixFactorization.borelEntry 1 (z.b * (h.2.1 0)⁻¹) : ℂˣ) : ℂ) = _
  rw [lastEntry, ← Units.val_mul, map_mul, map_inv, show vectorCharacter h =
    h.2.2.1 * MatrixFactorization.borelEntry 1 (h.2.1 0) from rfl]
  congr 1
  simp [mul_comm]

theorem isTwistFunction_lastCoordinate :
    IsTwistFunction (fun h => (vectorCharacter h : ℂ)) lastCoordinate where
  regular := point_mem_closureRing (triple_mem_restrictedRing (vecEntry (1 : Fin 2)).2)
  root a t z := by
    rw [lastCoordinate_smul, vectorCharacter_rootSubgroup, Units.val_one, one_mul]
  torus t z := by
    rw [lastCoordinate_smul, map_inv, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]

theorem isTwistFunction_lastEntry :
    IsTwistFunction (fun h => ((vectorCharacter h)⁻¹ : ℂˣ)) lastEntry where
  regular := b_mem_closureRing (n := 2) 1 1
  root a t z := by
    rw [lastEntry_smul, vectorCharacter_rootSubgroup]
    simp [rootSubgroup]
  torus t z := by
    rw [lastEntry_smul, map_inv, inv_inv, ← mul_assoc, ← Units.val_mul]
    simp [strongIncl]

/-- The product of the two functions is the last coordinate of the moved vector. -/
theorem lastCoordinate_mul_lastEntry (z : (closureSpace 2).Point) :
    lastCoordinate z * lastEntry z = (moved z).v 1 := by
  rw [moved, v_smul_last]
  simp [lastCoordinate, lastEntry, pointElement, mul_comm]

theorem lastCoordinate_actPoint (h : EquivGroup Unit 2 1) (z : (closureSpace 2).Point) :
    (vectorCharacter (scalingPart 2 h) : ℂ) *
        lastCoordinate (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart 2 h)⁻¹ • z)) =
      lastCoordinate z := by
  rw [show ∀ b w, lastCoordinate (OblomkovRozansky.leftTranslate b w) = lastCoordinate w from
    fun _ _ => rfl, lastCoordinate_smul, map_inv, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul]

variable (X : MixedFactorization (configurationSpace 2 2) (potential 2)) (k : Fin 2)

theorem rep_restrict_twist (h : EquivGroup Unit 2 1) (w : X.carrier) :
    (elementPullback (restrictToClosureObj (X.twist (entryCharacter 2 k 1)))).rep h w =
      (vectorCharacter h : ℂ) • (elementPullback (restrictToClosureObj X)).rep h w :=
  smul_comm (closureCharacter 2 h : ℂ) (vectorCharacter h : ℂ) (X.rep (closureHom 2 h) w)

theorem isTwistMap_twist : IsTwistMap (P := restrictToClosureObj X)
    (Q := restrictToClosureObj (X.twist (entryCharacter 2 k 1))) LinearMap.id
      fun h => (vectorCharacter h : ℂ) where
  rep := rep_restrict_twist X k
  root a t := by rw [vectorCharacter_rootSubgroup, Units.val_one]
  sign _ := rfl
  diff _ _ _ := rfl

theorem isTwistMap_untwist :
    IsTwistMap (P := restrictToClosureObj (X.twist (entryCharacter 2 k 1)))
      (Q := restrictToClosureObj X) LinearMap.id fun h => ((vectorCharacter h)⁻¹ : ℂˣ) where
  rep h w := by
    refine Eq.trans ?_ (congrArg _ (rep_restrict_twist X k h w)).symm
    show _ = (((vectorCharacter h)⁻¹ : ℂˣ) : ℂ) • (vectorCharacter h : ℂ) • _
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rfl
  root a t := by rw [vectorCharacter_rootSubgroup, inv_one, Units.val_one]
  sign _ := rfl
  diff _ _ _ := rfl

/-- The multiplication with a function that has the character of the whole group. -/
theorem scaleSections_rep_one {n : ℕ}
    {P Q : MixedFactorization (restrictedSpace n) fun _ => 0}
    {L : (elementPullback P).carrier →ₗ[ℂ] (elementPullback Q).carrier}
    {ψ : EquivGroup Unit n 1 → ℂ} {c : (closureSpace n).Point → ℂ} (hL : IsTwistMap L ψ)
    (hc : IsTwistFunction ψ c) (h : EquivGroup Unit n 1) (hκ : ∀ z, ψ (scalingPart n h) *
      c (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • z)) = c z)
    (m : invariantSections P) : scaleSections hL hc ((invariantComplex P).rep h m) =
      (invariantComplex Q).rep h (scaleSections hL hc m) :=
  ((scaleSections_rep (κ := 1) hL hc h (fun z => (hκ z).trans (one_mul _).symm) m).trans
    (one_smul ℂ (scaleSections hL hc ((invariantComplex P).rep h m)))).symm

/-- The multiplication with the last coordinate of the vector. -/
def vectorMap : closureComplex X ⟶ closureComplex (X.twist (entryCharacter 2 k 1)) where
  linear := scaleSections (isTwistMap_twist X k) isTwistFunction_lastCoordinate
  map_rep h m := scaleSections_rep_one (P := restrictToClosureObj X)
    (Q := restrictToClosureObj (X.twist (entryCharacter 2 k 1))) (isTwistMap_twist X k)
    isTwistFunction_lastCoordinate h (lastCoordinate_actPoint h) m
  map_sign := scaleSections_sign _ _
  map_differential := scaleSections_differential _ _

/-- The multiplication with the last entry of the element of `B`. -/
def entryMap : (closureComplex (X.twist (entryCharacter 2 k 1))).carrier →ₗ[functions 2]
    (closureComplex X).carrier :=
  scaleSections (isTwistMap_untwist X k) isTwistFunction_lastEntry

theorem vectorMap_entryMap (m : (closureComplex (X.twist (entryCharacter 2 k 1))).carrier) :
    (vectorMap X k).linear (entryMap X k m) = (vecEntry 1 : functions 2) • m :=
  Subtype.ext (funext fun T => funext fun z => by
    show lastCoordinate z • lastEntry z • m.1 T z = (moved z).v 1 • m.1 T z
    rw [smul_smul, lastCoordinate_mul_lastEntry])

theorem entryMap_vectorMap (m : (closureComplex X).carrier) :
    entryMap X k ((vectorMap X k).linear m) = (vecEntry 1 : functions 2) • m :=
  Subtype.ext (funext fun T => funext fun z => by
    show lastEntry z • lastCoordinate z • m.1 T z = (moved z).v 1 • m.1 T z
    rw [smul_smul, mul_comm, lastCoordinate_mul_lastEntry])

/-- **The last coordinate of the vector** trivialises the twist by its character. -/
theorem nonempty_vectorTwist : Nonempty ((stableQuasiIsos 2).Q.obj (closureComplex X) ≅
    (stableQuasiIsos 2).Q.obj (closureComplex (X.twist (entryCharacter 2 k 1)))) := by
  have hf : stableQuasiIsos 2 (vectorMap X k) := stableQuasiIsos_of_function _ (c := vecEntry 1)
    (fun p hp => v_last_ne_zero hp) (entryMap X k) (scaleSections_differential _ _)
    (vectorMap_entryMap X k) (entryMap_vectorMap X k)
  have := (stableQuasiIsos 2).Q_inverts _ hf
  exact ⟨asIso ((stableQuasiIsos 2).Q.map (vectorMap X k))⟩

/-- An isomorphism with constant coefficients gives one of the closures. -/
def closureIso {n : ℕ} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (e : ConstantIso X Y) : (stableQuasiIsos n).Q.obj (closureComplex X) ≅
      (stableQuasiIsos n).Q.obj (closureComplex Y) :=
  (nonempty_closureComplex_iso ((homotopyClass n).mapIso e.iso)).some

/-- So the twist by the inverse character is trivial as well. -/
theorem nonempty_vectorTwist_inv : Nonempty ((stableQuasiIsos 2).Q.obj
    (closureComplex (X.twist (entryCharacterInv 2 k 1))) ≅
      (stableQuasiIsos 2).Q.obj (closureComplex X)) := by
  obtain ⟨e⟩ := nonempty_vectorTwist (X.twist (entryCharacterInv 2 k 1)) k
  exact ⟨e ≪≫ closureIso (twistCancel X fun g => mul_inv_cancel ((entryCharacter 2 k 1).char g))⟩

end Closure

/-! ### The exchange -/

section Exchange

variable (P X : MixedFactorization (configurationSpace 2 2) (potential 2))

/-- The characters of the positive crossing, without that of the middle copy of `B`, divide the
closure of a convolution by the determinant of the dual `ℬ` of the tautological bundle. -/
theorem nonempty_closure_det : Nonempty ((stableQuasiIsos 2).Q.obj ((closureComplex
    (convolutionObj (P.twist (positiveCharacter (n := 2) 0)) X)).tensorExteriorDual 2) ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (convolutionObj
        (P.twist (entryCharacterInv 2 1 1)) X))) := by
  let Z := convolutionObj (P.twist (entryCharacterInv 2 1 1)) X
  have hχ : ∀ g, (entryCharacter 2 0 0).char g * (entryCharacterInv 2 1 1).char g =
      (positiveCharacter (n := 2) 0).char g := fun g => by
    show (g.2.2.1 * torusEntry _ 0 0 (strongProj _ 2 2 g)) *
        (g.2.2.1 * torusEntry _ 1 1 (strongProj _ 2 2 g))⁻¹ =
      copyEntry _ 0 0 g * (copyEntry _ 1 1 g)⁻¹
    rw [torusEntry_apply, torusEntry_apply, mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
    rfl
  let a : ConstantIso (convolutionObj (P.twist (positiveCharacter (n := 2) 0)) X)
      (Z.twist (entryCharacter 2 0 0)) :=
    (convolutionConstant (twistTwist P hχ).symm (ConstantIso.refl X)).trans
      (outerTwist (P.twist (entryCharacterInv 2 1 1)) X (κ := entryCharacter 3 0 0)
        (fun _ => rfl) fun _ => rfl)
  obtain ⟨b⟩ := nonempty_vectorTwist_inv (Z.twist (entryCharacter 2 0 0)) 1
  let c : ConstantIso ((Z.twist (entryCharacter 2 0 0)).twist (entryCharacterInv 2 1 1))
      (Z.twist (positiveCharacter (n := 2) 0)) := twistTwist Z fun g => (mul_comm _ _).trans (hχ g)
  obtain ⟨d⟩ := nonempty_tensorRep_of_iso (exteriorDualRep 2 2) (isRationalRep_exteriorDualRep 2)
    (closureIso a ≪≫ b.symm ≪≫ closureIso c)
  obtain ⟨t⟩ := nonempty_closureComplex_twist Z
  exact ⟨d ≪≫ t⟩

/-- **The exchange of a crossing.**  On two strands the characters of the positive crossing divide
the closure of a convolution by the determinant of `ℬ`, as far as its homology with the exterior
powers of `ℬ` sees it. -/
theorem nonempty_exchange (k : ℕ) (q t : ℤ) (ε : ZMod 2) : Nonempty
    ((((closureComplex (convolutionObj (P.twist (positiveCharacter (n := 2) 0))
        X)).tensorExteriorDual 2).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      ((closureComplex (convolutionObj P X)).tensorExteriorDual k).Hypercohomology q t ε) := by
  let X' := X.twist (entryCharacterInv 2 0 1)
  obtain ⟨a⟩ := nonempty_closure_det P X
  let b : ConstantIso (convolutionObj (P.twist (entryCharacterInv 2 1 1)) X)
      (convolutionObj P X') :=
    middleTwist P X (κ := entryCharacterInv 3 1 1) (fun _ => rfl) fun _ => rfl
  obtain ⟨c⟩ := nonempty_hypercohomology_of_iso (a ≪≫ closureIso b) k q t ε
  obtain ⟨d⟩ := nonempty_closureHomology_convolution_comm P X' k q t ε
  let e : ConstantIso (convolutionObj X' P)
      ((convolutionObj X P).twist (entryCharacterInv 2 0 1)) :=
    outerTwist X P (κ := entryCharacterInv 3 0 1) (fun _ => rfl) fun _ => rfl
  obtain ⟨f⟩ := nonempty_vectorTwist_inv (convolutionObj X P) 0
  obtain ⟨g⟩ := nonempty_hypercohomology_of_iso (closureIso e ≪≫ f) k q t ε
  obtain ⟨h⟩ := nonempty_closureHomology_convolution_comm X P k q t ε
  exact ⟨((c.trans d).trans g).trans h⟩

end Exchange

end FurtherTheory.CrossingExchange
