/-
A non-zero class in degree four of the nerve of braided autoequivalences.
-/
import Canon.Lemmas.GroupCohomology.SignClasses
import Canon.Lemmas.FurtherTheory.FourthInvariant.Inflation
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# A non-zero class in `H⁴` of the nerve of `Aut^br` of some lines

On the lines of `ℤ/21`, braided by `c(a, b) = ζ^(ab)`, a braided autoequivalence multiplies the
degrees by a unit.  Its residues modulo three and seven give a homomorphism from the classes of
braided autoequivalences onto the Klein group, which a lift splits.  A class of the Klein group
then pulls up to the nerve and back along the lift.

* `FurtherTheory.FourthInvariant.SignLines.exists_kInvariantPullback_ne_zero`: the class that does
  not vanish.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory IsCategoricalGroup groupCohomology Simplicial TensorCat
  Functor.LaxMonoidal

namespace SignLines

/-- A primitive twenty-first root of unity. -/
def root : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 21 (by norm_num)).isUnit (by norm_num)).unit

theorem isPrimitiveRoot_root : IsPrimitiveRoot root 21 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 21 (by norm_num))

/-- The character `a ↦ ζ^a` of `ℤ/21`. -/
def character : AddChar (ZMod 21) ℂˣ :=
  AddChar.zmodChar 21 isPrimitiveRoot_root.pow_eq_one

/-- The group of degrees. -/
abbrev Deg : Type := Multiplicative (ZMod 21)

/-- The braiding `c(a, b) = ζ^(ab)`. -/
def cocycle : mulAbelianCocycles₃ Deg ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => character (a.toAdd * b.toAdd))
    (fun a b d => by rw [toAdd_mul, add_mul, AddChar.map_add_eq_mul])
    (fun a b d => by rw [toAdd_mul, mul_add, AddChar.map_add_eq_mul])

/-- Its pairing is non-degenerate. -/
theorem cocycle_nondegenerate (g : Deg) (h : ∀ a, cocycle.1.2 g a * cocycle.1.2 a g = 1) :
    g = 1 := by
  have e := h (Multiplicative.ofAdd 1)
  change character (g.toAdd * 1) * character (1 * g.toAdd) = 1 at e
  rw [mul_one, one_mul, ← AddChar.map_add_eq_mul, character, AddChar.zmodChar_apply,
    isPrimitiveRoot_root.pow_eq_one_iff_dvd] at e
  clear h
  revert e g
  decide

/-- The underlying cocycle. -/
abbrev lineCocycle : mulCocycles₃ Deg ℂˣ := mulAbelianCocycles₃.toCocycle cocycle

/-- The category of lines. -/
abbrev lines : FinTensorCat.{0, 0, 1} ℂ := FinTensorCat.vecG ℂ lineCocycle

/-- Its braiding. -/
@[implicit_reducible] def linesBraided : BraidedCategory lines.carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)))

theorem lines_isFusion : IsFusion ℂ lines.carrier :=
  VecG.isFusion

theorem lines_isSemisimple : IsSemisimple lines.carrier :=
  lines_isFusion.toIsMultifusion.toIsSemisimple

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple commGroupAutUnit
  groupSkeleton

theorem lines_hasTrivialMugerCenter : HasTrivialMugerCenter lines.carrier :=
  VecG.hasTrivialMugerCenter cocycle_nondegenerate

/-- Multiplication of the degrees by `u`. -/
def mulDeg (u : ZMod 21) : Deg →* Deg :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u)

theorem mulDeg_toAdd (u : ZMod 21) (a : Deg) : (mulDeg u a).toAdd = u * a.toAdd := rfl

theorem mulDeg_mul (u v : ZMod 21) (a : Deg) : mulDeg (u * v) a = mulDeg u (mulDeg v a) := by
  apply Multiplicative.toAdd.injective
  rw [mulDeg_toAdd, mulDeg_toAdd, mulDeg_toAdd, mul_assoc]

theorem mulDeg_one (a : Deg) : mulDeg 1 a = a := by
  apply Multiplicative.toAdd.injective
  rw [mulDeg_toAdd, one_mul]

/-- The Klein group, in the universe of the autoequivalences. -/
abbrev Klein : Type 1 := Multiplicative (ULift.{1} (ZMod 2 × ZMod 2))

/-- The four square roots of one in `ℤ/21`. -/
def signs (g : Klein) : ZMod 21 :=
  8 ^ g.toAdd.down.1.val * 13 ^ g.toAdd.down.2.val

theorem signs_mul : ∀ g h : Klein, signs (g * h) = signs g * signs h := by decide

theorem signs_sq : ∀ g : Klein, signs g * signs g = 1 := by decide

/-- Multiplication by a square root of one respects the braiding. -/
def signHom (g : Klein) : VecG.AbelianCocycleHom cocycle cocycle where
  toMonoidHom := mulDeg (signs g)
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change character (signs g * a.toAdd * (signs g * b.toAdd)) = character (a.toAdd * b.toAdd)
    rw [mul_mul_mul_comm, signs_sq, one_mul]

/-- The functor of that multiplication. -/
abbrev signFunctor (g : Klein) : lines.carrier ⥤ lines.carrier :=
  VecG.pushforward (signHom g).toCocycleHom

/-- The braided autoequivalence of that multiplication. -/
def signAut (g : Klein) : BraidedAutGroupoid ℂ lines.carrier :=
  letI : (signFunctor g).Monoidal := VecG.pushforward_monoidal (signHom g).toCocycleHom
  ⟨⟨LaxMonoidalFunctor.of (signFunctor g), by
    have hs : (signFunctor g).EssSurj := ⟨fun X =>
      (VecG.essImage_pushforward_iff _ X).2 fun i => ⟨mulDeg (signs g) (X.deg i), by
        change mulDeg (signs g) (mulDeg (signs g) (X.deg i)) = X.deg i
        rw [← mulDeg_mul, signs_sq, mulDeg_one]⟩⟩
    have hinj : Function.Injective (mulDeg (signs g)) := fun a b e => by
      have := congrArg (mulDeg (signs g)) e
      rwa [← mulDeg_mul, ← mulDeg_mul, signs_sq, mulDeg_one, mulDeg_one] at this
    have hfaith : (signFunctor g).Faithful := VecG.pushforward_faithful _
    have hf : (signFunctor g).Full := VecG.pushforward_full _ hinj
    exact ⟨⟨inferInstanceAs (IsIso (ε (signFunctor g))),
        fun X Y => inferInstanceAs (IsIso (μ (signFunctor g) X Y))⟩,
      ⟨VecG.pushforward_additive _, VecG.pushforward_linear _⟩,
      ({} : (signFunctor g).IsEquivalence), fun X Y => VecG.push_braided (signHom g) X Y⟩⟩⟩

/-- The autoequivalences form a subgroup of the classes. -/
def signClass : Klein →* Skeleton (BraidedAutGroupoid ℂ lines.carrier) where
  toFun g := toSkeleton (signAut g)
  map_one' := by
    let χ := (signHom 1).toCocycleHom
    let _ : (VecG.pushforward χ).Monoidal := VecG.pushforward_monoidal χ
    exact (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk
      (F := signAut 1) (G := 𝟙_ (BraidedAutGroupoid ℂ lines.carrier))
      (VecG.pushforwardIdIso χ mulDeg_one)
      (VecG.isMonoidal_pushforwardIdIso χ mulDeg_one))).trans Skeleton.one_eq.symm
  map_mul' g h := by
    let φ := (signHom h).toCocycleHom
    let ψ := (signHom g).toCocycleHom
    let χ := (signHom (g * h)).toCocycleHom
    let _ : (VecG.pushforward φ).Monoidal := VecG.pushforward_monoidal φ
    let _ : (VecG.pushforward ψ).Monoidal := VecG.pushforward_monoidal ψ
    let _ : (VecG.pushforward χ).Monoidal := VecG.pushforward_monoidal χ
    have he : ∀ a : Deg, mulDeg (signs (g * h)) a = mulDeg (signs g) (mulDeg (signs h) a) :=
      fun a => by rw [signs_mul, mulDeg_mul]
    rw [← Skeleton.toSkeleton_tensorObj]
    exact (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.isoMk
      (F := signAut g ⊗ signAut h) (G := signAut (g * h))
      (VecG.pushforwardCompIso φ ψ χ he)
      (VecG.isMonoidal_pushforwardCompIso φ ψ χ he))).symm

/-- The line of degree `a`. -/
abbrev line (a : Deg) : lines.carrier := VecG.single ℂ lineCocycle a

theorem toSkeleton_line_mul (a b : Deg) :
    toSkeleton (line a) * toSkeleton (line b) = toSkeleton (line (a * b)) := by
  rw [← Skeleton.toSkeleton_tensorObj]
  exact congr_toSkeleton_of_iso (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1))

theorem toSkeleton_line_inj {a b : Deg} (h : toSkeleton (line a) = toSkeleton (line b)) :
    a = b := by
  obtain ⟨e⟩ := _root_.Quotient.exact h
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  exact hi

theorem toSkeleton_line_one : toSkeleton (line 1) = 1 := Skeleton.one_eq.symm

/-- An invertible object is a line. -/
theorem exists_toSkeleton_line_eq (a : (Skeleton lines.carrier)ˣ) :
    ∃ g : Deg, toSkeleton (line g) = a.1 := by
  let x : lines.carrier := (fromSkeleton lines.carrier).obj a.1
  have ha : toSkeleton x = a.1 := toSkeleton_fromSkeleton_obj _
  have hx : IsInvertible x :=
    (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 (ha ▸ a.isUnit))
  have : Simple (𝟙_ lines.carrier) := IsFusion.simple_unit ℂ lines.carrier
  let _ : RigidCategory lines.carrier := IsMultitensor.rigidCategory ℂ lines.carrier
  have := hx.simple_tensor_left ℂ (𝟙_ lines.carrier)
  have : Simple x := Simple.of_iso (ρ_ x).symm
  obtain ⟨i, hi⟩ := @VecG.exists_iso_single_of_simple ℂ _ _ _ lineCocycle
    (show VecG ℂ lineCocycle from x) (by assumption)
  let e : (VecG.single ℂ lineCocycle (VecG.Obj.deg (show VecG ℂ lineCocycle from x) i) :
      lines.carrier) ≅ x := @asIso _ _ _ _ _ hi
  exact ⟨_, (congr_toSkeleton_of_iso e).trans ha⟩

theorem line_pow (n : ℕ) (a : Deg) : toSkeleton (line a) ^ n = toSkeleton (line (a ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toSkeleton_line_one]
  | succ n ih => rw [pow_succ, ih, toSkeleton_line_mul, ← pow_succ]

/-- The classes of invertible lines have order dividing `21`. -/
theorem units_pow (a : (Skeleton lines.carrier)ˣ) : a ^ 21 = 1 := by
  obtain ⟨g, hg⟩ := exists_toSkeleton_line_eq a
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← hg, line_pow,
    show g ^ 21 = 1 from (by decide : ∀ q : Deg, q ^ 21 = 1) g, toSkeleton_line_one]

/-- An autoequivalence sends products of objects to products of classes. -/
theorem toSkeleton_obj_tensor (F : BraidedAutGroupoid ℂ lines.carrier) (x y : lines.carrier) :
    toSkeleton (F.of.obj.toFunctor.obj (x ⊗ y)) =
      toSkeleton (F.of.obj.toFunctor.obj x) * toSkeleton (F.of.obj.toFunctor.obj y) := by
  have := F.of.property.1.2 x y
  rw [← Skeleton.toSkeleton_tensorObj]
  exact (congr_toSkeleton_of_iso (asIso (Functor.LaxMonoidal.μ F.of.obj.toFunctor x y))).symm

/-- An autoequivalence sends the unit to the class of the unit. -/
theorem toSkeleton_obj_unit (F : BraidedAutGroupoid ℂ lines.carrier) :
    toSkeleton (F.of.obj.toFunctor.obj (line 1)) = 1 := by
  have := F.of.property.1.1
  exact (congr_toSkeleton_of_iso (asIso (Functor.LaxMonoidal.ε F.of.obj.toFunctor))).symm.trans
    Skeleton.one_eq.symm

theorem toSkeleton_obj_line_mul (F : BraidedAutGroupoid ℂ lines.carrier) (a b : Deg) :
    toSkeleton (F.of.obj.toFunctor.obj (line (a * b))) =
      toSkeleton (F.of.obj.toFunctor.obj (line a)) *
        toSkeleton (F.of.obj.toFunctor.obj (line b)) := by
  rw [← toSkeleton_obj_tensor]
  exact congr_toSkeleton_of_iso (F.of.obj.toFunctor.mapIso
    (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)).symm)

theorem toSkeleton_obj_line_pow (F : BraidedAutGroupoid ℂ lines.carrier) (a : Deg) (n : ℕ) :
    toSkeleton (F.of.obj.toFunctor.obj (line (a ^ n))) =
      toSkeleton (F.of.obj.toFunctor.obj (line a)) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toSkeleton_obj_unit]
  | succ n ih => rw [pow_succ, toSkeleton_obj_line_mul, ih, pow_succ]

/-- The degree to which an autoequivalence sends the generator. -/
theorem exists_degree (F : BraidedAutGroupoid ℂ lines.carrier) :
    ∃ u : ZMod 21, toSkeleton (F.of.obj.toFunctor.obj (line (Multiplicative.ofAdd 1))) =
      toSkeleton (line (Multiplicative.ofAdd u)) := by
  have h : IsUnit (toSkeleton (F.of.obj.toFunctor.obj (line (Multiplicative.ofAdd 1)))) := by
    refine isUnit_iff_exists.2
      ⟨toSkeleton (F.of.obj.toFunctor.obj (line (Multiplicative.ofAdd 1)⁻¹)), ?_, ?_⟩
    · rw [← toSkeleton_obj_line_mul, mul_inv_cancel, toSkeleton_obj_unit]
    · rw [← toSkeleton_obj_line_mul, inv_mul_cancel, toSkeleton_obj_unit]
  obtain ⟨g, hg⟩ := exists_toSkeleton_line_eq h.unit
  exact ⟨g.toAdd, hg.symm⟩

/-- That degree. -/
def degree (F : BraidedAutGroupoid ℂ lines.carrier) : ZMod 21 :=
  (exists_degree F).choose

theorem degree_eq {F : BraidedAutGroupoid ℂ lines.carrier} {u : ZMod 21}
    (h : toSkeleton (F.of.obj.toFunctor.obj (line (Multiplicative.ofAdd 1))) =
      toSkeleton (line (Multiplicative.ofAdd u))) : degree F = u :=
  Multiplicative.ofAdd.injective
    (toSkeleton_line_inj ((exists_degree F).choose_spec.symm.trans h))

/-- An autoequivalence multiplies every degree by its degree. -/
theorem toSkeleton_obj_line (F : BraidedAutGroupoid ℂ lines.carrier) (a : Deg) :
    toSkeleton (F.of.obj.toFunctor.obj (line a)) = toSkeleton (line (mulDeg (degree F) a)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = Multiplicative.ofAdd (1 : ZMod 21) ^ n :=
    ⟨a.toAdd.val, Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val])⟩
  rw [toSkeleton_obj_line_pow, (exists_degree F).choose_spec, line_pow]
  refine congrArg (fun g => toSkeleton (line g)) (Multiplicative.toAdd.injective ?_)
  rw [mulDeg_toAdd, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, nsmul_one,
    mul_comm]
  rfl

theorem degree_congr {F F' : BraidedAutGroupoid ℂ lines.carrier} (e : F ≅ F') :
    degree F = degree F' := by
  have j := (ObjectProperty.ι _).mapIso e.hom.iso
  refine degree_eq (Eq.trans ?_ (exists_degree F').choose_spec)
  exact congr_toSkeleton_of_iso
    ((⟨j.hom.hom, j.inv.hom, congrArg (fun t => t.hom) j.hom_inv_id,
      congrArg (fun t => t.hom) j.inv_hom_id⟩ :
        F.of.obj.toFunctor ≅ F'.of.obj.toFunctor).app _)

theorem degree_unit : degree (𝟙_ (BraidedAutGroupoid ℂ lines.carrier)) = 1 :=
  degree_eq rfl

theorem degree_tensor (F F' : BraidedAutGroupoid ℂ lines.carrier) :
    degree (F ⊗ F') = degree F * degree F' := by
  refine degree_eq ?_
  obtain ⟨e⟩ := _root_.Quotient.exact (exists_degree F').choose_spec
  change toSkeleton (F.of.obj.toFunctor.obj (F'.of.obj.toFunctor.obj _)) = _
  exact (congr_toSkeleton_of_iso (F.of.obj.toFunctor.mapIso e)).trans
    (toSkeleton_obj_line F _)

/-- The degree of a class of autoequivalences. -/
def degreeHom : Skeleton (BraidedAutGroupoid ℂ lines.carrier) →* ZMod 21 where
  toFun x := degree ((fromSkeleton _).obj x)
  map_one' := by
    refine Eq.trans ?_ degree_unit
    obtain ⟨e⟩ := _root_.Quotient.exact
      ((toSkeleton_fromSkeleton_obj (1 : Skeleton (BraidedAutGroupoid ℂ lines.carrier))).trans
        Skeleton.one_eq)
    exact degree_congr e
  map_mul' x y := by
    refine Eq.trans ?_ (degree_tensor _ _)
    obtain ⟨e⟩ := _root_.Quotient.exact ((toSkeleton_fromSkeleton_obj (x * y)).trans
      ((congrArg₂ (· * ·) (toSkeleton_fromSkeleton_obj x).symm
        (toSkeleton_fromSkeleton_obj y).symm).trans (Skeleton.toSkeleton_tensorObj _ _).symm))
    exact degree_congr e

theorem degreeHom_toSkeleton (F : BraidedAutGroupoid ℂ lines.carrier) :
    degreeHom (toSkeleton F) = degree F := by
  obtain ⟨e⟩ := _root_.Quotient.exact (toSkeleton_fromSkeleton_obj (toSkeleton F))
  exact degree_congr e

/-- The residues of a unit modulo three and seven, as signs. -/
def residue (a : ZMod 21) : Klein :=
  Multiplicative.ofAdd (ULift.up
    (if a.val % 3 = 1 then (0 : ZMod 2) else 1,
      if a.val % 7 = 1 ∨ a.val % 7 = 2 ∨ a.val % 7 = 4 then (0 : ZMod 2) else 1))

theorem residue_signs : ∀ g : Klein, residue (signs g) = g := by decide

theorem units_pow_six : ∀ u : ZMod 21, ∀ v : ZMod 21, u * v = 1 → u ^ 6 = 1 := by decide

theorem residue_mul : ∀ a : ZMod 21, a ^ 6 = 1 → ∀ b : ZMod 21, b ^ 6 = 1 →
    residue (a * b) = residue a * residue b := by decide

/-- The signs of a class of autoequivalences. -/
def signOfClass : Skeleton (BraidedAutGroupoid ℂ lines.carrier) →* Klein where
  toFun x := residue (degreeHom x)
  map_one' := (congrArg residue (map_one degreeHom)).trans (by decide)
  map_mul' x y := by
    have hu : ∀ x, degreeHom x ^ 6 = 1 := fun x =>
      units_pow_six _ (degreeHom x⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
    rw [map_mul, residue_mul _ (hu x) _ (hu y)]

theorem signOfClass_signClass (g : Klein) : signOfClass (signClass g) = g := by
  change residue (degreeHom (toSkeleton (signAut g))) = g
  rw [degreeHom_toSkeleton]
  have h : degree (signAut g) = signs g := degree_eq (by
    change toSkeleton ((signFunctor g).obj (line (Multiplicative.ofAdd 1))) = _
    rw [show (signFunctor g).obj (line (Multiplicative.ofAdd 1)) =
      line (mulDeg (signs g) (Multiplicative.ofAdd 1)) from rfl]
    exact congrArg (fun a => toSkeleton (line a)) (Multiplicative.toAdd.injective
      (by rw [mulDeg_toAdd, toAdd_ofAdd, toAdd_ofAdd, mul_one])))
  rw [h, residue_signs]

/-- A lift of the signs. -/
theorem exists_lift : ∃ L : MonoidalFunctor (Discrete Klein) (BraidedAutGroupoid ℂ lines.carrier),
    ∀ g : Klein, signOfClass (toSkeleton (L.obj ⟨g⟩)) = g := by
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) lines_hasTrivialMugerCenter
  have hA : ∀ a : Additive (Aut (𝟙_ (BraidedAutGroupoid ℂ lines.carrier))), 21 • a = 0 :=
    fun a => by
      refine Additive.toMul.injective ?_
      rw [toMul_nsmul, toMul_zero, ← Φ.apply_symm_apply (Additive.toMul a), ← map_pow,
        units_pow, map_one]
  obtain ⟨F⟩ := (nonempty_lift_iff_obstructionClass_eq_zero signClass).2
    (groupCohomology.three_eq_zero_of_coprime hA (by decide) _)
  exact ⟨F.1, fun g => (congrArg signOfClass (F.2 g)).trans (signOfClass_signClass g)⟩

/-- The Klein group in the universe of the autoequivalences has a non-zero class of degree four. -/
theorem exists_class_ne_zero :
    ∃ z : cocycles (trivialUnitsModule.{0, 1} ℂ Klein) 4, π _ 4 z ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_class_four_ne_zero
  induction x using groupCohomology_induction_on with | _ z => ?_
  let p (g : Klein) : KleinGroup := Multiplicative.ofAdd g.toAdd.down
  let i (g : KleinGroup) : Klein := Multiplicative.ofAdd (ULift.up g.toAdd)
  let f : Klein → Klein → Klein → Klein → ℂˣ := fun a b c d =>
    unitsOfCocycle₄ z (p a) (p b) (p c) (p d)
  have hd : inhomogeneousCochains.d (trivialUnitsModule.{0, 1} ℂ Klein) 4
      (trivialUnitsCochain₄ f) = 0 := funext fun v => by
    have h := congrFun (TrivialCup.d_iCocycles z) fun j => p (v j)
    rw [← trivialUnitsCochain₄_unitsOfCocycle₄, d_trivialUnitsCochain₄] at h
    rw [d_trivialUnitsCochain₄]
    exact congrArg ULift.up (congrArg ULift.down h)
  let z' := cocyclesMk (trivialUnitsCochain₄ f) hd
  have hz : unitsOfCocycle₄ z' = f := funext fun g => funext fun h => funext fun l =>
    funext fun n => by
      rw [unitsOfCocycle₄, iCocycles_mk]
      rfl
  refine ⟨z', fun h0 => hx ?_⟩
  obtain ⟨γ, hγ⟩ := (π_eq_zero_iff_exists_units z').1 h0
  rw [hz] at hγ
  exact (π_eq_zero_iff_exists_units z).2
    ⟨fun a b c => γ (i a) (i b) (i c), fun g h l n => hγ (i g) (i h) (i l) (i n)⟩

/-- **A class on the nerve that a lift pulls back to a non-zero one.** -/
theorem exists_kInvariantPullback_ne_zero :
    ∃ (κ : classifyingCohomology (BraidedAutGroupoid ℂ lines.carrier) (Additive ℂˣ) 4)
      (L : MonoidalFunctor (Discrete Klein) (BraidedAutGroupoid ℂ lines.carrier)),
      kInvariantPullback.{0, 0, 1, 1} L κ ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_lift
  obtain ⟨z, hz⟩ := exists_class_ne_zero
  refine ⟨classifyingCohomology.mk (inflatedCocycle signOfClass z), L, ?_⟩
  rw [kInvariantPullback_inflatedCocycle L (φ := MonoidHom.id Klein) hL]
  rwa [groupCohomology.map_id]

end SignLines

end FurtherTheory.FourthInvariant

end
