/-
The exterior algebra of a line as a Hopf object of super vector spaces.
-/
import Canon.Lemmas.Kuperberg.ExteriorPlane
import Canon.Lemmas.Kuperberg.TypedCode

/-!
# The exterior algebra of a line as a Hopf object of super vector spaces

The exterior algebra over the rational numbers on one odd generator `x`, with the basis `1, x` and
`x` primitive, is a Hopf object of the symmetric category of super vector spaces. It has no
normalised integral with values in the unit object. Its integrals and cointegrals are odd: the
coefficient of `x` is a morphism to the odd line, and the vector `x` a morphism from the odd line.

The morphisms are matrices with integer entries, as in `Canon.Lemmas.Kuperberg.ExteriorPlane`.

## Main definitions

* `Kuperberg.ExteriorLine.line`: the exterior algebra, over the rational numbers.
* `Kuperberg.ExteriorLine.hopfObj`: its structure of a Hopf object.
* `Kuperberg.ExteriorLine.oddLine`: the odd line.
* `Kuperberg.ExteriorLine.topForm`, `Kuperberg.ExteriorLine.topVector`: the integral and the
  cointegral.

## Main results

* `Kuperberg.ExteriorLine.isEmpty_integrals`: there is no system of integrals with values in the
  unit object.
* `Kuperberg.ExteriorLine.oneCrossing`: the composite for two circles which meet once.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonObj ComonObj HopfObj

namespace Kuperberg.ExteriorLine

open ExteriorPlane

attribute [local instance] ExteriorPlane.symmetric

/-- The exterior algebra of the line as an object: the basis vector `a` stands for `xᵃ` and has the
parity of `a`. -/
abbrev line : Super ℚ :=
  VecG.Obj.of ℚ _ Bool fun a => Multiplicative.ofAdd ((a.toNat : ℕ) : ZMod 2)

/-- The odd line. -/
abbrev oddLine : Super ℚ :=
  VecG.Obj.of ℚ _ Unit fun _ => Multiplicative.ofAdd (1 : ZMod 2)

/-- The coefficient of `l` in the product of the powers of `x` of `p`. -/
def wedge (p : Bool × Bool) (l : Bool) : ℤ :=
  if p.1 && p.2 then 0 else if l = (p.1 || p.2) then 1 else 0

/-- The indicator of a power of `x`. -/
def indicator (a i : Bool) : ℤ :=
  if i = a then 1 else 0

/-- The action of the antipode: the sign of the parity. -/
def parity (a : Bool) : ℤ :=
  if a then -1 else 1

/-- The product. -/
def mulHom : line ⊗ line ⟶ line := ofInt _ _ wedge (by decide +kernel)

/-- The coproduct: the transpose of the product. -/
def comulHom : line ⟶ line ⊗ line := ofInt _ _ (fun i p => wedge p i) (by decide +kernel)

/-- The unit `1`. -/
def oneHom : 𝟙_ (Super ℚ) ⟶ line := ofInt _ _ (fun _ i => indicator false i) (by decide +kernel)

/-- The counit: the coefficient of `1`. -/
def counitHom : line ⟶ 𝟙_ (Super ℚ) := ofInt _ _ (fun i _ => indicator false i) (by decide +kernel)

/-- The vector `x`, an odd one. -/
def topVector : oddLine ⟶ line := ofInt _ _ (fun _ i => indicator true i) (by decide +kernel)

/-- The coefficient of `x`, an odd form. -/
def topForm : line ⟶ oddLine := ofInt _ _ (fun i _ => indicator true i) (by decide +kernel)

/-- The antipode, the parity automorphism. -/
def antipodeHom : line ⟶ line :=
  ofInt _ _ (fun i j => if i = j then parity i else 0) (by decide +kernel)

/-- The matrix of the product. -/
theorem intMat_mulHom : IntMat mulHom wedge := intMat_ofInt _ _ _ _

/-- The matrix of the coproduct. -/
theorem intMat_comulHom : IntMat comulHom fun i p => wedge p i := intMat_ofInt _ _ _ _

/-- The matrix of the unit. -/
theorem intMat_oneHom : IntMat oneHom fun _ i => indicator false i := intMat_ofInt _ _ _ _

/-- The matrix of the counit. -/
theorem intMat_counitHom : IntMat counitHom fun i _ => indicator false i := intMat_ofInt _ _ _ _

/-- The matrix of the vector `x`. -/
theorem intMat_topVector : IntMat topVector fun _ i => indicator true i := intMat_ofInt _ _ _ _

/-- The matrix of the coefficient of `x`. -/
theorem intMat_topForm : IntMat topForm fun i _ => indicator true i := intMat_ofInt _ _ _ _

/-- The matrix of the antipode. -/
theorem intMono_antipodeHom : IntMono antipodeHom id parity := intMat_ofInt _ _ _ _

/-- The monoid, the comonoid and the antipode of the exterior algebra of the line form a Hopf
object of super vector spaces. -/
@[reducible]
def hopfObj : @HopfObj (Super ℚ) _ _ (symmetric ℚ).toBraidedCategory line where
  one := oneHom
  mul := mulHom
  counit := counitHom
  comul := comulHom
  antipode := antipodeHom
  one_mul := (intMat_oneHom.whiskerRight line).comp intMat_mulHom |>.eq
    (intMono_leftUnitor line) (by decide +kernel)
  mul_one := (intMat_oneHom.whiskerLeft line).comp intMat_mulHom |>.eq
    (intMono_rightUnitor line) (by decide +kernel)
  mul_assoc := (intMat_mulHom.whiskerRight line).comp intMat_mulHom |>.eq
    ((intMono_associator line line line).comp_intMat
      ((intMat_mulHom.whiskerLeft line).comp intMat_mulHom)) (by decide +kernel)
  counit_comul := intMat_comulHom.comp (intMat_counitHom.whiskerRight line) |>.eq
    (intMono_leftUnitor_inv line) (by decide +kernel)
  comul_counit := intMat_comulHom.comp (intMat_counitHom.whiskerLeft line) |>.eq
    (intMono_rightUnitor_inv line) (by decide +kernel)
  comul_assoc := intMat_comulHom.comp (intMat_comulHom.whiskerLeft line) |>.eq
    (intMat_comulHom.comp ((intMat_comulHom.whiskerRight line).comp
      (intMono_associator line line line))) (by decide +kernel)
  mul_comul := intMat_mulHom.comp intMat_comulHom |>.eq
    ((intMat_comulHom.tensor intMat_comulHom).comp
      ((intMono_tensorμ line line line line).comp_intMat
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
      ((intMono_antipodeHom.whiskerRight line).comp_intMat intMat_mulHom) |>.eq
    (intMat_counitHom.comp intMat_oneHom) (by decide +kernel)
  antipode_right := intMat_comulHom.comp
      ((intMono_antipodeHom.whiskerLeft line).comp_intMat intMat_mulHom) |>.eq
    (intMat_counitHom.comp intMat_oneHom) (by decide +kernel)

attribute [local instance] hopfObj

/-- The symmetry of the odd line with itself is `-1`: the source's scalar `σ`. -/
theorem braiding_oddLine : IntMono (β_ oddLine oddLine).hom id fun _ => -1 := by
  intro i j
  rw [intMono_braiding oddLine oddLine i j]
  refine congrArg Int.cast ?_
  revert i j
  decide +kernel

/-- The coefficient of `x` is a right integral: `(μ_R ⊗ id) ∘ Δ = μ_R ⊗ η`. -/
theorem comulHom_topForm :
    comulHom ≫ topForm ▷ line = topForm ≫ (ρ_ oddLine).inv ≫ oddLine ◁ oneHom :=
  (intMat_comulHom.comp (intMat_topForm.whiskerRight line)).eq (intMat_topForm.comp
    ((intMono_rightUnitor_inv oddLine).comp_intMat (intMat_oneHom.whiskerLeft oddLine)))
    (by decide +kernel)

/-- The normalisation `μ_R ∘ e_R = 1`, on the odd line. -/
theorem topVector_topForm : topVector ≫ topForm = 𝟙 oddLine :=
  (intMat_topVector.comp intMat_topForm).eq (intMono_id oddLine) (by decide +kernel)

/-- The coefficient of `x` is a left integral: `(id ⊗ μ_L) ∘ Δ = η ⊗ μ_L`. -/
theorem comulHom_topForm_left :
    comulHom ≫ line ◁ topForm = topForm ≫ (λ_ oddLine).inv ≫ oneHom ▷ oddLine :=
  (intMat_comulHom.comp (intMat_topForm.whiskerLeft line)).eq (intMat_topForm.comp
    ((intMono_leftUnitor_inv oddLine).comp_intMat (intMat_oneHom.whiskerRight oddLine)))
    (by decide +kernel)

/-- The odd line is its own inverse for the tensor product. -/
theorem exists_inverse_oddLine :
    ∃ L : Super ℚ, Nonempty (oddLine ⊗ L ≅ 𝟙_ (Super ℚ)) := by
  let f : oddLine ⊗ oddLine ⟶ 𝟙_ (Super ℚ) := ofInt _ _ (fun _ _ => 1) (by decide +kernel)
  let g : 𝟙_ (Super ℚ) ⟶ oddLine ⊗ oddLine := ofInt _ _ (fun _ _ => 1) (by decide +kernel)
  have hf : IntMat f fun _ _ => 1 := intMat_ofInt _ _ _ _
  have hg : IntMat g fun _ _ => 1 := intMat_ofInt _ _ _ _
  exact ⟨oddLine, ⟨f, g, (hf.comp hg).eq (intMono_id _) (by decide +kernel),
    (hg.comp hf).eq (intMono_id _) (by decide +kernel)⟩⟩

/-- The system of integrals of the exterior algebra of the line, with values in the odd line. -/
def oddSystem : TypedIntegrals line oddLine where
  rightIntegral := topForm
  leftIntegral := topForm
  rightCointegral := topVector
  leftCointegral := topVector
  exists_inverse := exists_inverse_oddLine
  comul_rightIntegral := comulHom_topForm
  comul_leftIntegral := comulHom_topForm_left
  rightCointegral_mul := (intMat_topVector.whiskerRight line).comp intMat_mulHom |>.eq
    ((intMat_counitHom.whiskerLeft oddLine).comp
      ((intMono_rightUnitor oddLine).comp_intMat intMat_topVector)) (by decide +kernel)
  leftCointegral_mul := (intMat_topVector.whiskerLeft line).comp intMat_mulHom |>.eq
    ((intMat_counitHom.whiskerRight oddLine).comp
      ((intMono_leftUnitor oddLine).comp_intMat intMat_topVector)) (by decide +kernel)
  rightCointegral_rightIntegral := topVector_topForm
  leftCointegral_rightIntegral := topVector_topForm
  rightCointegral_leftIntegral := topVector_topForm

/-- The phase element is the unit. -/
theorem isPhase_oneHom : oddSystem.IsPhase oneHom :=
  (intMat_topVector.comp (intMat_comulHom.comp (intMat_topForm.whiskerLeft line))).eq
    ((intMono_leftUnitor_inv oddLine).comp_intMat (intMat_oneHom.whiskerRight oddLine))
    (by decide +kernel)

/-- The dual phase element is the counit. -/
theorem isDualPhase_counitHom : oddSystem.IsDualPhase counitHom :=
  ((intMat_topVector.whiskerLeft line).comp (intMat_mulHom.comp intMat_topForm)).eq
    ((intMat_counitHom.whiskerRight oddLine).comp (intMono_leftUnitor oddLine))
    (by decide +kernel)

/-- All twisted integrals are the coefficient of `x`. -/
theorem twistedIntegral_eq (m : ℤ) : oddSystem.twistedIntegral oneHom m = topForm :=
  oddSystem.twistedIntegral_one_eq m

/-- All twisted cointegrals are the vector `x`. -/
theorem twistedCointegral_eq (m : ℤ) : oddSystem.twistedCointegral counitHom m = topVector :=
  oddSystem.twistedCointegral_counit_eq m

/-- A scalar multiple of the identity of the odd line is the endomorphism with the matrix entry
given exactly when the scalar is that entry. -/
theorem eq_smul_id_oddLine_iff {f : oddLine ⟶ oddLine} {M} (hf : IntMat f M) (z : ℚ) :
    f ▷ 𝟙_ (Super ℚ) = z • 𝟙 (oddLine ⊗ 𝟙_ (Super ℚ)) ↔ z = (M () () : ℚ) := by
  have e : VecG.mat (z • 𝟙 (oddLine ⊗ 𝟙_ (Super ℚ))) ((), PUnit.unit) ((), PUnit.unit) = z := by
    rw [VecG.mat_smul, Matrix.smul_apply, intMono_id (oddLine ⊗ 𝟙_ (Super ℚ))]
    simp
  have e' := hf.whiskerRight (𝟙_ (Super ℚ)) ((), PUnit.unit) ((), PUnit.unit)
  refine ⟨fun h => ?_, fun h => VecG.hom_ext fun i j => ?_⟩
  · rw [h, e] at e'
    simpa using e'
  · obtain rfl : i = ((), PUnit.unit) := rfl
    obtain rfl : j = ((), PUnit.unit) := rfl
    rw [e, e', h]
    simp

/-- One crossing which carries the antipode: `-1`. -/
theorem oneCrossing : IntMat (topVector ≫ antipodeHom ≫ topForm) fun _ _ => -1 :=
  fun i j => (intMat_topVector.comp (intMono_antipodeHom.comp_intMat intMat_topForm) i j).trans
    (congrArg Int.cast (by revert i j; decide +kernel))

/-- There is no system of integrals with values in the unit object: a morphism from the unit object
is a multiple of `1`, a right cointegral is a multiple of `x`, so it is zero. -/
theorem isEmpty_integrals : IsEmpty (Integrals line) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℚ, P.rightCointegral = a • oneHom := by
    refine ⟨VecG.mat P.rightCointegral PUnit.unit false, VecG.hom_ext fun i j => ?_⟩
    rw [VecG.mat_smul, Matrix.smul_apply, intMat_oneHom]
    obtain rfl : i = PUnit.unit := rfl
    cases j
    · simp [indicator]
    · rw [VecG.mat_eq_zero P.rightCointegral (by decide +kernel)]
      simp [indicator]
  have h := P.rightCointegral_mul
  have h1 : (λ_ line).inv ≫ oneHom ▷ line ≫ mulHom = 𝟙 line := by
    have h : oneHom ▷ line ≫ mulHom = (λ_ line).hom := MonObj.one_mul line
    rw [h, Iso.inv_hom_id]
  have h2 : a • 𝟙 line = a • counitHom ≫ oneHom := by
    have h3 : (λ_ line).inv ≫ P.rightCointegral ▷ line ≫ mulHom = counitHom ≫ P.rightCointegral := h
    rw [ha] at h3
    rw [VecG.smul_whiskerRight', VecG.smul_comp', VecG.comp_smul', VecG.comp_smul', h1] at h3
    exact h3
  have h3 : a = 0 := by
    have h3 : a * VecG.mat (𝟙 line) true true = a * VecG.mat (counitHom ≫ oneHom) true true :=
      congrArg (fun f : line ⟶ line => VecG.mat f true true) h2
    rw [intMono_id line true true, intMat_counitHom.comp intMat_oneHom true true] at h3
    simpa [indicator] using h3
  have h4 : VecG.mat (P.rightCointegral ≫ P.rightIntegral) PUnit.unit PUnit.unit =
      VecG.mat (𝟙 (𝟙_ (Super ℚ))) PUnit.unit PUnit.unit := by
    rw [P.rightCointegral_rightIntegral]
  rw [VecG.mat_comp_apply, ha, h3, intMono_id (𝟙_ (Super ℚ)) PUnit.unit PUnit.unit] at h4
  simp at h4

end Kuperberg.ExteriorLine
