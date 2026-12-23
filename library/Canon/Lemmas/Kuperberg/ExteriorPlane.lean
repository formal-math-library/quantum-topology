/-
The exterior algebra of a plane as a Hopf object of super vector spaces.
-/
import Canon.TensorCat.SuperVec
import Canon.Kuperberg.HopfObject
import Canon.Lemmas.Kuperberg.ObjectCode

/-!
# The exterior algebra of a plane as a Hopf object of super vector spaces

The exterior algebra over the rational numbers on two odd generators `x`, `y`, with the basis
`1, x, y, x y`, both generators primitive, is a Hopf object of the symmetric category of super
vector spaces: the product of two Hopf superalgebras with one odd generator each. Its integrals
and cointegrals are even: the coefficient of `x y`, and the vector `x y`. The coproduct respects
products only with the sign which the symmetry puts on two odd vectors.

The morphisms of this file are matrices with integer entries, so the laws are identities of
finitely many integers.

## Main definitions

* `Kuperberg.ExteriorPlane.plane`: the object, over the rational numbers.
* `Kuperberg.ExteriorPlane.hopfObj`: its structure of a Hopf object.
* `Kuperberg.ExteriorPlane.integrals`: its system of integrals.

## Main results

* `Kuperberg.ExteriorPlane.smul_id_eq_iff`: a scalar is determined by its action on the unit
  object.
* `Kuperberg.ExteriorPlane.noCrossing`, `Kuperberg.ExteriorPlane.oneCrossing`,
  `Kuperberg.ExteriorPlane.twoCrossings`, `Kuperberg.ExteriorPlane.twoCrossingsSwap`: the
  composites which enter Kuperberg's rule for the smallest codes.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonObj ComonObj HopfObj

universe u

namespace Kuperberg.ExteriorPlane

/-- The category of super vector spaces in the matrix model, with its type of objects written
out. -/
abbrev Super (k : Type u) [Field k] : Type 1 :=
  VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))

/-- The symmetric structure of `TensorCat.SuperVec`. -/
abbrev symmetric (k : Type u) [Field k] : SymmetricCategory (Super k) :=
  (SuperVec k).2.2.2.2.2

attribute [local instance] symmetric

variable {k : Type u} [Field k]

section IntMat

/-- The morphism `f` has the matrix of integers `M`. -/
def IntMat {X Y : Super k} (f : X ⟶ Y) (M : X.ι → Y.ι → ℤ) : Prop :=
  ∀ i j, VecG.mat f i j = (M i j : k)

/-- The morphism `f` sends the basis vector `i` to the integer `s i` times the basis vector
`e i`. -/
def IntMono {X Y : Super k} (f : X ⟶ Y) (e : X.ι → Y.ι) (s : X.ι → ℤ) : Prop :=
  IntMat f fun i j => if e i = j then s i else 0

variable {X Y Z X' Y' : Super k}

/-- Two morphisms with the same matrix of integers are equal. -/
theorem IntMat.eq {f g : X ⟶ Y} {M N} (hf : IntMat f M) (hg : IntMat g N)
    (h : ∀ i j, M i j = N i j) : f = g :=
  VecG.hom_ext fun i j => by rw [hf, hg, h]

/-- The matrix of a composite is the product of the matrices. -/
theorem IntMat.comp {f : X ⟶ Y} {g : Y ⟶ Z} {M N} (hf : IntMat f M) (hg : IntMat g N) :
    IntMat (f ≫ g) fun i l => ∑ j, M i j * N j l := by
  intro i l
  refine (VecG.mat_comp_apply f g i l).trans ?_
  simp [hf i, fun j => hg j l]

/-- A morphism which sends basis vectors to multiples of basis vectors, followed by another. -/
theorem IntMono.comp_intMat {f : X ⟶ Y} {g : Y ⟶ Z} {e s N} (hf : IntMono f e s)
    (hg : IntMat g N) : IntMat (f ≫ g) fun i l => s i * N (e i) l := by
  intro i l
  rw [IntMat.comp hf hg i l]
  simp

/-- Two morphisms which send basis vectors to multiples of basis vectors compose to a third. -/
theorem IntMono.comp {f : X ⟶ Y} {g : Y ⟶ Z} {e s e' s'} (hf : IntMono f e s)
    (hg : IntMono g e' s') : IntMono (f ≫ g) (e' ∘ e) fun i => s i * s' (e i) := by
  intro i l
  rw [hf.comp_intMat hg i l]
  by_cases h : e' (e i) = l <;> simp [h]

/-- The identity fixes the basis vectors. -/
theorem intMono_id (X : Super k) : IntMono (𝟙 X) id fun _ => 1 := by
  intro i j
  refine (Matrix.one_apply).trans ?_
  show (if i = j then (1 : k) else 0) = _
  by_cases h : i = j <;> simp [h]

/-- The matrix of a tensor product of morphisms. -/
theorem IntMat.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {M N} (hf : IntMat f M) (hg : IntMat g N) :
    IntMat (f ⊗ₘ g)
      fun (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) => M p.1 q.1 * N p.2 q.2 := by
  intro p q
  show VecG.mat f p.1 q.1 * VecG.mat g p.2 q.2 = _
  rw [hf, hg]
  push_cast
  rfl

/-- The matrix of a morphism beside an identity on the left. -/
theorem IntMat.whiskerLeft (W : Super k) {f : X ⟶ Y} {M} (hf : IntMat f M) :
    IntMat (W ◁ f)
      fun (p : W.ι × X.ι) (q : W.ι × Y.ι) => (if p.1 = q.1 then 1 else 0) * M p.2 q.2 :=
  (intMono_id W).tensor hf

/-- The matrix of a morphism beside an identity on the right. -/
theorem IntMat.whiskerRight {f : X ⟶ Y} {M} (hf : IntMat f M) (W : Super k) :
    IntMat (f ▷ W)
      fun (p : X.ι × W.ι) (q : Y.ι × W.ι) => M p.1 q.1 * (if p.2 = q.2 then 1 else 0) :=
  hf.tensor (intMono_id W)

/-- A morphism beside an identity on the left sends basis vectors to multiples of basis
vectors when it does so. -/
theorem IntMono.whiskerLeft (W : Super k) {f : X ⟶ Y} {e s} (hf : IntMono f e s) :
    IntMono (W ◁ f) (fun p : W.ι × X.ι => (p.1, e p.2)) fun p => s p.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [IntMat.whiskerLeft W hf (a, b) (c, d)]
  show _ = (((if (a, e b) = (c, d) then s b else 0 : ℤ)) : k)
  by_cases h : a = c <;> by_cases h' : e b = d <;> simp [h, h', Prod.ext_iff]

/-- A morphism beside an identity on the right sends basis vectors to multiples of basis
vectors when it does so. -/
theorem IntMono.whiskerRight {f : X ⟶ Y} {e s} (hf : IntMono f e s) (W : Super k) :
    IntMono (f ▷ W) (fun p : X.ι × W.ι => (e p.1, p.2)) fun p => s p.1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [IntMat.whiskerRight hf W (a, b) (c, d)]
  show _ = (((if (e a, b) = (c, d) then s a else 0 : ℤ)) : k)
  by_cases h : b = d <;> by_cases h' : e a = c <;> simp [h, h', Prod.ext_iff]

/-- The symmetry exchanges two basis vectors, with a sign when both are odd. -/
theorem intMono_braiding (X Y : Super k) :
    IntMono (β_ X Y).hom (fun p : X.ι × Y.ι => (p.2, p.1))
      fun p => if (X.deg p.1).toAdd * (Y.deg p.2).toAdd = 0 then 1 else -1 := by
  intro p q
  show (if (p.2, p.1) = q then ((VecG.sVecCocycle k).1.2 (X.deg p.1) (Y.deg p.2) : k) else 0) = _
  rw [VecG.sVecCocycle_braid, VecG.zsign]
  by_cases h : (p.2, p.1) = q <;>
    by_cases h' : (X.deg p.1).toAdd * (Y.deg p.2).toAdd = 0 <;> simp [h, h']

/-- The associator only moves brackets. -/
theorem intMono_associator (X Y Z : Super k) :
    IntMono (α_ X Y Z).hom (fun p : (X.ι × Y.ι) × Z.ι => (p.1.1, p.1.2, p.2)) fun _ => 1 := by
  intro p q
  show (if (p.1.1, p.1.2, p.2) = q then ((1 : kˣ) : k) else 0) = _
  by_cases h : (p.1.1, p.1.2, p.2) = q <;> simp [h]

/-- The inverse associator only moves brackets. -/
theorem intMono_associator_inv (X Y Z : Super k) :
    IntMono (α_ X Y Z).inv (fun p : X.ι × Y.ι × Z.ι => ((p.1, p.2.1), p.2.2)) fun _ => 1 := by
  intro p q
  show (if ((p.1, p.2.1), p.2.2) = q then (((1 : kˣ)⁻¹ : kˣ) : k) else 0) = _
  by_cases h : ((p.1, p.2.1), p.2.2) = q <;> simp [h]

/-- The left unitor forgets the unit object. -/
theorem intMono_leftUnitor (X : Super k) :
    IntMono (λ_ X).hom (fun p : PUnit × X.ι => p.2) fun _ => 1 := by
  intro p q
  show (if p.2 = q then (((1 : kˣ)⁻¹ : kˣ) : k) else 0) = _
  by_cases h : p.2 = q <;> simp [h]

/-- The inverse left unitor adds the unit object. -/
theorem intMono_leftUnitor_inv (X : Super k) :
    IntMono (λ_ X).inv (fun i : X.ι => (PUnit.unit, i)) fun _ => 1 := by
  intro i q
  refine (VecG.mat_leftUnitor_inv X i q).trans ?_
  show (if (PUnit.unit, i) = q then ((1 : kˣ) : k) else 0) = _
  by_cases h : (PUnit.unit, i) = q <;> simp [h]

/-- The right unitor forgets the unit object. -/
theorem intMono_rightUnitor (X : Super k) :
    IntMono (ρ_ X).hom (fun p : X.ι × PUnit => p.1) fun _ => 1 := by
  intro p q
  show (if p.1 = q then ((1 : kˣ) : k) else 0) = _
  by_cases h : p.1 = q <;> simp [h]

/-- The inverse right unitor adds the unit object. -/
theorem intMono_rightUnitor_inv (X : Super k) :
    IntMono (ρ_ X).inv (fun i : X.ι => (i, PUnit.unit)) fun _ => 1 := by
  intro i q
  refine (VecG.mat_rightUnitor_inv X i q).trans ?_
  show (if (i, PUnit.unit) = q then (((1 : kˣ)⁻¹ : kˣ) : k) else 0) = _
  by_cases h : (i, PUnit.unit) = q <;> simp [h]

/-- The exchange of the two middle factors of four. -/
theorem intMono_tensorμ (X₁ X₂ Y₁ Y₂ : Super k) :
    IntMono (tensorμ X₁ X₂ Y₁ Y₂)
      (fun p : (X₁.ι × X₂.ι) × Y₁.ι × Y₂.ι => ((p.1.1, p.2.1), p.1.2, p.2.2))
      fun p => if (X₂.deg p.1.2).toAdd * (Y₁.deg p.2.1).toAdd = 0 then 1 else -1 := by
  intro p q
  refine (((intMono_associator X₁ X₂ (Y₁ ⊗ Y₂)).comp
    (((intMono_associator_inv X₂ Y₁ Y₂).whiskerLeft X₁).comp
      ((((intMono_braiding X₂ Y₁).whiskerRight Y₂).whiskerLeft X₁).comp
        (((intMono_associator Y₁ X₂ Y₂).whiskerLeft X₁).comp
          (intMono_associator_inv X₁ Y₁ (X₂ ⊗ Y₂)))))) p q).trans ?_
  simp only [Function.comp_apply, one_mul, mul_one]

end IntMat

section Plane

/-- The exterior algebra of the plane as an object: the basis vector `(a, b)` stands for
`xᵃ yᵇ` and has the parity of `a + b`. -/
abbrev plane : Super ℚ :=
  VecG.Obj.of ℚ _ (Bool × Bool)
    fun p => Multiplicative.ofAdd ((p.1.toNat + p.2.toNat : ℕ) : ZMod 2)

/-- The coefficient of `l` in the product of the monomials of `p`: zero when a generator stands
twice, and otherwise `-1` exactly when `y` stands before `x`. -/
def wedge (p : (Bool × Bool) × Bool × Bool) (l : Bool × Bool) : ℤ :=
  if (p.1.1 && p.2.1) || (p.1.2 && p.2.2) then 0
  else if l = (p.1.1 || p.2.1, p.1.2 || p.2.2) then
    if p.1.2 && p.2.1 then -1 else 1
  else 0

/-- The indicator of a monomial. -/
def indicator (a i : Bool × Bool) : ℤ :=
  if i = a then 1 else 0

/-- The action of the antipode: the sign of the parity. -/
def parity (p : Bool × Bool) : ℤ :=
  if p.1 = p.2 then 1 else -1

/-- The morphism with a given matrix of integers which respects parities. -/
def ofInt (X Y : Super ℚ) (M : X.ι → Y.ι → ℤ) (h : ∀ i j, X.deg i ≠ Y.deg j → M i j = 0) :
    X ⟶ Y :=
  VecG.ofMat (Matrix.of fun i j => (M i j : ℚ)) fun i j hij => by simp [h i j hij]

/-- The morphism `ofInt` has the matrix given. -/
theorem intMat_ofInt (X Y : Super ℚ) (M : X.ι → Y.ι → ℤ) (h) : IntMat (ofInt X Y M h) M :=
  fun _ _ => rfl

/-- The product. -/
def mulHom : plane ⊗ plane ⟶ plane := ofInt _ _ wedge (by decide +kernel)

/-- The coproduct: the transpose of the product. -/
def comulHom : plane ⟶ plane ⊗ plane := ofInt _ _ (fun i p => wedge p i) (by decide +kernel)

/-- The unit `1`. -/
def oneHom : 𝟙_ (Super ℚ) ⟶ plane :=
  ofInt _ _ (fun _ i => indicator (false, false) i) (by decide +kernel)

/-- The counit: the coefficient of `1`. -/
def counitHom : plane ⟶ 𝟙_ (Super ℚ) :=
  ofInt _ _ (fun i _ => indicator (false, false) i) (by decide +kernel)

/-- The vector `x y`. -/
def topVector : 𝟙_ (Super ℚ) ⟶ plane :=
  ofInt _ _ (fun _ i => indicator (true, true) i) (by decide +kernel)

/-- The coefficient of `x y`. -/
def topForm : plane ⟶ 𝟙_ (Super ℚ) :=
  ofInt _ _ (fun i _ => indicator (true, true) i) (by decide +kernel)

/-- The antipode, the parity automorphism. -/
def antipodeHom : plane ⟶ plane :=
  ofInt _ _ (fun i j => if i = j then parity i else 0) (by decide +kernel)

/-- The matrix of the product. -/
theorem intMat_mulHom : IntMat mulHom wedge := intMat_ofInt _ _ _ _

/-- The matrix of the coproduct. -/
theorem intMat_comulHom : IntMat comulHom fun i p => wedge p i := intMat_ofInt _ _ _ _

/-- The matrix of the unit. -/
theorem intMat_oneHom : IntMat oneHom fun _ i => indicator (false, false) i := intMat_ofInt _ _ _ _

/-- The matrix of the counit. -/
theorem intMat_counitHom : IntMat counitHom fun i _ => indicator (false, false) i :=
  intMat_ofInt _ _ _ _

/-- The matrix of the vector `x y`. -/
theorem intMat_topVector : IntMat topVector fun _ i => indicator (true, true) i :=
  intMat_ofInt _ _ _ _

/-- The matrix of the coefficient of `x y`. -/
theorem intMat_topForm : IntMat topForm fun i _ => indicator (true, true) i :=
  intMat_ofInt _ _ _ _

/-- The matrix of the antipode. -/
theorem intMono_antipodeHom : IntMono antipodeHom id parity :=
  intMat_ofInt _ _ _ _

/-- The monoid, the comonoid and the antipode of the exterior algebra of the plane form a Hopf
object of super vector spaces. -/
@[reducible]
def hopfObj :
    @HopfObj (Super ℚ) _ _ (symmetric ℚ).toBraidedCategory plane where
  one := oneHom
  mul := mulHom
  counit := counitHom
  comul := comulHom
  antipode := antipodeHom
  one_mul := (intMat_oneHom.whiskerRight plane).comp intMat_mulHom |>.eq
    (intMono_leftUnitor plane) (by decide +kernel)
  mul_one := (intMat_oneHom.whiskerLeft plane).comp intMat_mulHom |>.eq
    (intMono_rightUnitor plane) (by decide +kernel)
  mul_assoc := (intMat_mulHom.whiskerRight plane).comp intMat_mulHom |>.eq
    ((intMono_associator plane plane plane).comp_intMat
      ((intMat_mulHom.whiskerLeft plane).comp intMat_mulHom)) (by decide +kernel)
  counit_comul := intMat_comulHom.comp (intMat_counitHom.whiskerRight plane) |>.eq
    (intMono_leftUnitor_inv plane) (by decide +kernel)
  comul_counit := intMat_comulHom.comp (intMat_counitHom.whiskerLeft plane) |>.eq
    (intMono_rightUnitor_inv plane) (by decide +kernel)
  comul_assoc := intMat_comulHom.comp (intMat_comulHom.whiskerLeft plane) |>.eq
    (intMat_comulHom.comp ((intMat_comulHom.whiskerRight plane).comp
      (intMono_associator plane plane plane))) (by decide +kernel)
  mul_comul := intMat_mulHom.comp intMat_comulHom |>.eq
    ((intMat_comulHom.tensor intMat_comulHom).comp
      ((intMono_tensorμ plane plane plane plane).comp_intMat
        (intMat_mulHom.tensor intMat_mulHom))) (by decide +kernel)
  one_comul := intMat_oneHom.comp intMat_comulHom |>.eq
    ((intMono_leftUnitor_inv (𝟙_ (Super ℚ))).comp_intMat
      (intMat_oneHom.tensor intMat_oneHom)) (by decide +kernel)
  mul_counit := intMat_mulHom.comp intMat_counitHom |>.eq
    ((intMat_counitHom.tensor intMat_counitHom).comp
      (intMono_leftUnitor (𝟙_ (Super ℚ)))) (by decide +kernel)
  one_counit := intMat_oneHom.comp intMat_counitHom |>.eq
    (intMono_id (𝟙_ (Super ℚ))) (by decide +kernel)
  antipode_left := intMat_comulHom.comp
      ((intMono_antipodeHom.whiskerRight plane).comp_intMat intMat_mulHom) |>.eq
    (intMat_counitHom.comp intMat_oneHom) (by decide +kernel)
  antipode_right := intMat_comulHom.comp
      ((intMono_antipodeHom.whiskerLeft plane).comp_intMat intMat_mulHom) |>.eq
    (intMat_counitHom.comp intMat_oneHom) (by decide +kernel)

attribute [local instance] hopfObj

/-- The system of integrals: the coefficient of `x y` is a right and a left integral, and the
vector `x y` a right and a left cointegral. -/
def integrals : Integrals plane where
  rightIntegral := topForm
  leftIntegral := topForm
  rightCointegral := topVector
  leftCointegral := topVector
  comul_rightIntegral := intMat_comulHom.comp
      ((intMat_topForm.whiskerRight plane).comp (intMono_leftUnitor plane)) |>.eq
    (intMat_topForm.comp intMat_oneHom) (by decide +kernel)
  comul_leftIntegral := intMat_comulHom.comp
      ((intMat_topForm.whiskerLeft plane).comp (intMono_rightUnitor plane)) |>.eq
    (intMat_topForm.comp intMat_oneHom) (by decide +kernel)
  rightCointegral_mul := (intMono_leftUnitor_inv plane).comp_intMat
      ((intMat_topVector.whiskerRight plane).comp intMat_mulHom) |>.eq
    (intMat_counitHom.comp intMat_topVector) (by decide +kernel)
  leftCointegral_mul := (intMono_rightUnitor_inv plane).comp_intMat
      ((intMat_topVector.whiskerLeft plane).comp intMat_mulHom) |>.eq
    (intMat_counitHom.comp intMat_topVector) (by decide +kernel)
  rightCointegral_rightIntegral := intMat_topVector.comp intMat_topForm |>.eq
    (intMono_id (𝟙_ (Super ℚ))) (by decide +kernel)
  leftCointegral_rightIntegral := intMat_topVector.comp intMat_topForm |>.eq
    (intMono_id (𝟙_ (Super ℚ))) (by decide +kernel)
  rightCointegral_leftIntegral := intMat_topVector.comp intMat_topForm |>.eq
    (intMono_id (𝟙_ (Super ℚ))) (by decide +kernel)

/-- The dual phase element is the counit. -/
theorem dualPhase_eq : integrals.dualPhase = counitHom :=
  ((intMono_rightUnitor_inv plane).comp_intMat ((intMat_topVector.whiskerLeft plane).comp
    (intMat_mulHom.comp intMat_topForm))).eq intMat_counitHom (by decide +kernel)

/-- The twisted cointegral of index `1` is the vector `x y`, as the dual phase is the counit. -/
theorem twistedCointegral_one : integrals.twistedCointegral 1 = topVector := by
  rw [integrals.twistedCointegral_one_eq, dualPhase_eq]
  show topVector ≫ comulHom ≫ plane ◁ counitHom ≫ (ρ_ plane).hom = _
  have h : comulHom ≫ plane ◁ counitHom = (ρ_ plane).inv := ComonObj.comul_counit plane
  rw [← Category.assoc comulHom]
  erw [h]
  rw [Iso.inv_hom_id, Category.comp_id]

/-- A scalar multiple of the identity of the unit object is the endomorphism with the matrix
entry given exactly when the scalar is that entry. -/
theorem smul_id_eq_iff {f : 𝟙_ (Super ℚ) ⟶ 𝟙_ (Super ℚ)} {M} (hf : IntMat f M) (z : ℚ) :
    z • 𝟙 (𝟙_ (Super ℚ)) = f ↔ z = (M PUnit.unit PUnit.unit : ℚ) := by
  have e : VecG.mat (z • 𝟙 (𝟙_ (Super ℚ))) PUnit.unit PUnit.unit = z := by
    show z * (1 : Matrix PUnit PUnit ℚ) PUnit.unit PUnit.unit = z
    simp
  refine ⟨fun h => e.symm.trans ((congrArg (fun g => VecG.mat g PUnit.unit PUnit.unit) h).trans
    (hf _ _)), fun h => VecG.hom_ext fun i j => ?_⟩
  obtain rfl : i = PUnit.unit := rfl
  obtain rfl : j = PUnit.unit := rfl
  rw [e, hf, h]

/-- No crossing: the counit of the cointegral times the integral of the unit is `0`. -/
theorem noCrossing :
    IntMat ((topVector ≫ counitHom) ≫ oneHom ≫ topForm) fun _ _ => 0 := by
  intro i j
  rw [((intMat_topVector.comp intMat_counitHom).comp
    (intMat_oneHom.comp intMat_topForm)) i j]
  refine congrArg Int.cast ?_
  revert i j
  decide +kernel

/-- One crossing without exponents or with the antipode: the cointegral, the map and the
integral give `1`. -/
theorem oneCrossing (b : Bool) :
    IntMat (topVector ≫ (if b then antipodeHom else 𝟙 plane) ≫ topForm)
      fun _ _ => 1 := by
  intro i j
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [(intMat_topVector.comp ((intMono_id plane).comp_intMat intMat_topForm)) i j]
    refine congrArg Int.cast ?_
    revert i j
    decide +kernel
  · simp only [if_true]
    rw [(intMat_topVector.comp (intMono_antipodeHom.comp_intMat intMat_topForm)) i j]
    refine congrArg Int.cast ?_
    revert i j
    decide +kernel

/-- The signs which the map of a crossing puts on the basis: the identity or the antipode. -/
def crossingSign (b : Bool) (p : Bool × Bool) : ℤ :=
  if b then parity p else 1

/-- The map of a crossing has these signs. -/
theorem intMono_crossing (b : Bool) :
    IntMono (if b then antipodeHom else 𝟙 plane) id (crossingSign b) := by
  cases b
  · exact intMono_id plane
  · exact intMono_antipodeHom

/-- Two crossings: `4` when both carry the same map, `0` when one of them carries the antipode
and the other the identity. -/
theorem twoCrossings (b c : Bool) :
    IntMat (topVector ≫ comulHom ≫
      ((if b then antipodeHom else 𝟙 plane) ⊗ₘ
        (if c then antipodeHom else 𝟙 plane)) ≫ mulHom ≫ topForm)
      fun _ _ => if b = c then 4 else 0 := by
  intro i j
  rw [(intMat_topVector.comp (intMat_comulHom.comp
    (((intMono_crossing b).tensor (intMono_crossing c)).comp
      (intMat_mulHom.comp intMat_topForm)))) i j]
  refine congrArg Int.cast ?_
  revert i j b c
  decide +kernel

/-- Two crossings with the symmetry between coproduct and product: the same values, by the
sign on two odd vectors. -/
theorem twoCrossingsSwap (b c : Bool) :
    IntMat (topVector ≫ comulHom ≫
      ((if b then antipodeHom else 𝟙 plane) ⊗ₘ
        (if c then antipodeHom else 𝟙 plane)) ≫ (β_ plane plane).hom ≫
        mulHom ≫ topForm)
      fun _ _ => if b = c then 4 else 0 := by
  intro i j
  rw [(intMat_topVector.comp (intMat_comulHom.comp
    (((intMono_crossing b).tensor (intMono_crossing c)).comp
      ((intMono_braiding plane plane).comp_intMat
        (intMat_mulHom.comp intMat_topForm))))) i j]
  refine congrArg Int.cast ?_
  revert i j b c
  decide +kernel

end Plane

end Kuperberg.ExteriorPlane
