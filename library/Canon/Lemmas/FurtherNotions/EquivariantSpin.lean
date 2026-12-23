/-
The spins of equivariant objects of a braided crossed category.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Extension
import Canon.Lemmas.GroupCohomology.CarryCocycleZMod
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.QuantumTraceScale

/-!
# The spins of equivariant objects

The spin of an equivariant object of a braided crossed category is its braiding with itself, when
that is a scalar. Equivariant objects on one simple object of degree `g` differ by a character `χ`
of the group, which multiplies the spin by `χ g`.

Let `E` be a braided `ℤ/n`-crossed extension and `ζ ^ n = 1`. An equivariant object of `E` of degree
`a` is one of the twist of `E` by the carry cocycle of `ζ` when its structure isomorphisms are
multiplied by the powers of a number `t` with `t ^ n = ζ ^ (-a)`; its spin is then multiplied by
`t ^ a`.

* `FurtherNotions.EquivariantSpin.selfBraiding_eq`: the braiding of a homogeneous equivariant object
  with itself.
* `FurtherNotions.EquivariantSpin.exists_charge`: the character between two equivariant objects.
* `FurtherNotions.EquivariantSpin.exists_selfBraiding_iff`: the spins on one simple object.
* `FurtherNotions.EquivariantSpin.retwist`: the equivariant object of the twist.
* `FurtherNotions.EquivariantSpin.exists_selfBraiding_carryTwist_iff`: the spins on one simple object
  after the twist.
-/

noncomputable section

namespace FurtherNotions.EquivariantSpin

open CategoryTheory MonoidalCategory groupCohomology TensorCat FurtherTheory.CrossedTwist

universe w v u t

section Charge

variable {k : Type w} [Field k] {G : Type t} [Group G] {D : Type u} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] (S : BraidedGCrossed k G D)

/-- The braiding of an equivariant object with itself. -/
def selfBraiding (Y : Equivariant S.action) : Y.obj ⊗ Y.obj ⟶ Y.obj ⊗ Y.obj :=
  letI := S.equivariantBraidedCategory
  (β_ Y Y).hom.1

/-- On a homogeneous object it is the crossed braiding followed by the structure isomorphism. -/
theorem selfBraiding_eq (Y : Equivariant S.action) {g : G} (hY : S.grading.component g Y.obj) :
    selfBraiding S Y = (S.braiding g Y.obj hY Y.obj).hom ≫ (Y.u g).hom ▷ Y.obj := by
  have h := S.whiskerRight_comp_equivariantBraiding Y Y hY (𝟙 Y.obj)
  rwa [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h

/-- An equivariant object with the charge `χ` added. -/
def charge (χ : G →* kˣ) (Y : Equivariant S.action) : Equivariant S.action where
  obj := Y.obj
  u g := smulIso (χ g : k) (Units.ne_zero _) (Y.u g)
  comm g h := by
    change (S.action.F g).map ((χ h : k) • (Y.u h).hom) ≫ ((χ g : k) • (Y.u g).hom) =
      (S.action.γ g h).hom.app Y.obj ≫ ((χ (g * h) : k) • (Y.u (g * h)).hom)
    rw [S.map_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, Y.comm,
      map_mul, Units.val_mul, mul_comm]

/-- **Equivariant objects on one object differ by a charge.** -/
theorem exists_charge {Y Y' : Equivariant S.action}
    (hs : ∀ f : Y.obj ⟶ Y.obj, ∃ c : k, f = c • 𝟙 Y.obj) (h0 : 𝟙 Y.obj ≠ 0)
    (f : Y.obj ≅ Y'.obj) : ∃ χ : G →* kˣ, Equivariant.IsHom (charge S χ Y) Y' f.hom := by
  have h (g : G) : ∃ c : k,
      (S.action.F g).map f.hom ≫ (Y'.u g).hom = c • ((Y.u g).hom ≫ f.hom) := by
    obtain ⟨c, hc⟩ := hs ((Y.u g).inv ≫ (S.action.F g).map f.hom ≫ (Y'.u g).hom ≫ f.inv)
    refine ⟨c, ?_⟩
    rw [← cancel_epi (Y.u g).inv, ← cancel_mono f.inv, Category.assoc, Category.assoc, hc]
    simp
  choose c hc using h
  have inj {A B : D} (i : A ≅ Y.obj) (j : A ≅ B) {a b : k} (e : a • j.hom = b • j.hom) :
      a = b := by
    refine sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right h0)
    have e' : (a - b) • j.hom = 0 := by rw [sub_smul, e, sub_self]
    have e'' := congrArg (fun p => i.inv ≫ p ≫ j.inv ≫ i.hom) e'
    simpa using e''
  have hm (g h : G) : c (g * h) = c g * c h := by
    refine inj ((S.action.γ g h).app Y.obj ≪≫ Y.u (g * h))
      ((S.action.γ g h).app Y.obj ≪≫ Y.u (g * h) ≪≫ f) ?_
    simp only [Iso.trans_hom, Iso.app_hom]
    rw [← Linear.comp_smul, ← hc (g * h), ← (S.action.γ g h).hom.naturality_assoc]
    change (S.action.F g).map ((S.action.F h).map f.hom) ≫ (S.action.γ g h).hom.app Y'.obj ≫
      (Y'.u (g * h)).hom = _
    rw [← Y'.comm, ← Functor.map_comp_assoc, hc h, S.map_smul, Linear.smul_comp, Functor.map_comp,
      Category.assoc, hc g, Linear.comp_smul, reassoc_of% Y.comm g h, smul_smul, mul_comm]
  have h1 : c 1 = 1 := by
    have hne : c 1 ≠ 0 := fun h => zero_ne_one (α := k)
      (inj (Y.u 1) ((S.action.F 1).mapIso f ≪≫ Y'.u 1) (by
        simp only [Iso.trans_hom, Functor.mapIso_hom]
        rw [hc 1, h, zero_smul, one_smul, zero_smul]))
    exact (mul_eq_left₀ hne).1 ((hm 1 1).symm.trans (congrArg c (mul_one 1)))
  exact ⟨MonoidHom.toHomUnits ⟨⟨c, h1⟩, hm⟩, fun g =>
    (hc g).trans (Linear.smul_comp _ _ _ _ _ _).symm⟩

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The charge multiplies the spin by its value at the degree. -/
theorem selfBraiding_charge (χ : G →* kˣ) (Y : Equivariant S.action) {g : G}
    (hY : S.grading.component g Y.obj) :
    selfBraiding S (charge S χ Y) = (χ g : k) • selfBraiding S Y := by
  rw [selfBraiding_eq S Y hY, ← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight]
  exact selfBraiding_eq S (charge S χ Y) hY

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The spin is the same for isomorphic equivariant objects. -/
theorem selfBraiding_of_isHom {Y Y' : Equivariant S.action} (f : Y.obj ≅ Y'.obj)
    (hf : Equivariant.IsHom Y Y' f.hom) {θ : k} (h : selfBraiding S Y = θ • 𝟙 (Y.obj ⊗ Y.obj)) :
    selfBraiding S Y' = θ • 𝟙 (Y'.obj ⊗ Y'.obj) := by
  change (S.flipIso Y.obj Y).hom = _ at h
  change (S.flipIso Y'.obj Y').hom = _
  have e : Y.obj ◁ f.hom ≫ (S.flipIso Y.obj Y').hom = _ :=
    S.flipIso_naturality_right Y.obj (⟨f.hom, hf⟩ : Y ⟶ Y')
  rw [← cancel_epi (Y.obj ◁ f.hom ≫ f.hom ▷ Y'.obj), Category.assoc,
    S.flipIso_naturality_left f.hom Y', reassoc_of% e, h]
  simp [whisker_exchange]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- **The spins on one simple object** of degree `g` are the multiples of one of them by the values
at `g` of the characters of the group. -/
theorem exists_selfBraiding_iff [IsAlgClosed k] [IsFusion k D] {Y₀ : Equivariant S.action} {g : G}
    (hY₀ : S.grading.component g Y₀.obj) [Simple Y₀.obj] {θ₀ : k}
    (h₀ : selfBraiding S Y₀ = θ₀ • 𝟙 (Y₀.obj ⊗ Y₀.obj)) (θ : k) :
    (∃ Y : Equivariant S.action, Nonempty (Y₀.obj ≅ Y.obj) ∧
        selfBraiding S Y = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ χ : G →* kˣ, θ = χ g * θ₀ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  have spin (χ : G →* kˣ) : selfBraiding S (charge S χ Y₀) = (χ g * θ₀) • 𝟙 (Y₀.obj ⊗ Y₀.obj) := by
    rw [selfBraiding_charge S χ Y₀ hY₀, h₀, smul_smul]
  constructor
  · rintro ⟨Y, ⟨f⟩, hY⟩
    obtain ⟨χ, hχ⟩ := exists_charge S (Y := Y₀) (Y' := Y)
      (fun f => (endomorphism_simple_eq_smul_id k f).imp fun _ h => h.symm) (id_nonzero Y₀.obj) f
    have hY0 : ¬ Limits.IsZero Y.obj := fun h => id_nonzero Y₀.obj ((h.of_iso f).eq_of_src _ _)
    have h0 : 𝟙 (Y.obj ⊗ Y.obj) ≠ 0 := fun h =>
      not_isZero_tensor_of_isFusion (k := k) hY0 hY0 ((Limits.IsZero.iff_id_eq_zero _).2 h)
    exact ⟨χ, smul_left_injective k h0 (hY.symm.trans
      (selfBraiding_of_isHom S (Y := charge S χ Y₀) f hχ (spin χ)))⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨charge S χ Y₀, ⟨Iso.refl _⟩, spin χ⟩

end Charge

section Twist

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {n : ℕ} [NeZero n]
  [DecidableEq (Multiplicative (ZMod n))]
  (E : BraidedGCrossedExtension k (Multiplicative (ZMod n)) C) {ζ : kˣ} (hζ : ζ ^ n = 1)

/-- The twist of an extension by the carry cocycle of `ζ`. -/
abbrev carryTwist : BraidedGCrossedExtension k (Multiplicative (ZMod n)) C :=
  twistExtension E (isNormalizedMulCocycle₃_carryCocycle₃ hζ)

omit [NeZero n] [DecidableEq (Multiplicative (ZMod n))] in
/-- The scalar by which two translations compose on degree `a`. -/
theorem compScalar_carry (g h : Multiplicative (ZMod n)) (a : ZMod n) :
    compScalar (carryCocycle₃ n ζ) g h (Multiplicative.ofAdd a) =
      ζ ^ (a.val * ((g.toAdd.val + h.toAdd.val) / n)) := by
  have e : ∀ x y : Multiplicative (ZMod n), x * y * x⁻¹ = y := fun x y => by
    rw [mul_comm x y, mul_inv_cancel_right]
  rw [compScalar, e, e]
  simp only [carryCocycle₃, toAdd_ofAdd]
  rw [add_comm (h.toAdd.val) a.val]
  exact mul_inv_cancel_comm _ _

/-- The composition of two translations of the twist on an object of degree `a`. -/
theorem composition_carryTwist (g h : Multiplicative (ZMod n)) {a : ZMod n} {X : E.total.carrier}
    (hX : E.total.crossed.grading.component (Multiplicative.ofAdd a) X) :
    ((carryTwist E hζ).total.crossed.action.γ g h).hom.app X =
      (((ζ ^ (a.val * ((g.toAdd.val + h.toAdd.val) / n)))⁻¹ : kˣ) : k) •
        (E.total.crossed.action.γ g h).hom.app X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  rw [← compScalar_carry]
  exact compositionIso_hom_of_mem E.total.crossed g h hX

variable {a : ZMod n} {t : kˣ} (ht : t ^ n * ζ ^ a.val = 1)

include ht in
omit [DecidableEq (Multiplicative (ZMod n))] in
/-- The powers of `t` multiply up to the carries. -/
theorem pow_mul_pow (g h : Multiplicative (ZMod n)) :
    t ^ h.toAdd.val * t ^ g.toAdd.val =
      (ζ ^ (a.val * ((g.toAdd.val + h.toAdd.val) / n)))⁻¹ * t ^ (g * h).toAdd.val := by
  rw [← pow_add, toAdd_mul, ZMod.val_add, pow_mul, ← inv_pow, ← eq_inv_of_mul_eq_one_left ht,
    ← pow_mul, ← pow_add, Nat.div_add_mod, add_comm]

/-- **An equivariant object of the twist**: on an object of degree `a` the structure isomorphisms
are multiplied by the powers of `t`, where `t ^ n = ζ ^ (-a)`. -/
def retwist (Y : Equivariant E.total.crossed.action)
    (hY : E.total.crossed.grading.component (Multiplicative.ofAdd a) Y.obj) :
    Equivariant (carryTwist E hζ).total.crossed.action where
  obj := Y.obj
  u g := smulIso (C := E.total.carrier) ((t ^ g.toAdd.val : kˣ) : k) (Units.ne_zero _) (Y.u g)
  comm g h := by
    rw [composition_carryTwist E hζ g h hY]
    change (E.total.crossed.action.F g).map (((t ^ h.toAdd.val : kˣ) : k) • (Y.u h).hom) ≫
        (((t ^ g.toAdd.val : kˣ) : k) • (Y.u g).hom) =
      (_ • (E.total.crossed.action.γ g h).hom.app Y.obj) ≫
        (((t ^ (g * h).toAdd.val : kˣ) : k) • (Y.u (g * h)).hom)
    rw [E.total.crossed.map_smul, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, pow_mul_pow ht,
      Y.comm g h]

/-- **The spin is multiplied by `t ^ a`.** -/
theorem selfBraiding_retwist (Y : Equivariant E.total.crossed.action)
    (hY : E.total.crossed.grading.component (Multiplicative.ofAdd a) Y.obj) :
    @Eq (Y.obj ⊗ Y.obj ⟶ Y.obj ⊗ Y.obj)
      (selfBraiding (carryTwist E hζ).total.crossed (retwist E hζ ht Y hY))
      (((t ^ a.val : kˣ) : k) • selfBraiding E.total.crossed Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  rw [selfBraiding_eq E.total.crossed Y hY, ← Linear.comp_smul,
    ← MonoidalLinear.smul_whiskerRight]
  exact selfBraiding_eq (carryTwist E hζ).total.crossed (retwist E hζ ht Y hY) hY

/-- **The spins on one object after the twist.** If a simple object of degree `a` carries an
equivariant structure of spin `θ₀`, the spins of the equivariant structures on it after the twist
by the carry cocycle of `ζ` are the `t ^ a * θ₀` with `t ^ n = ζ ^ (-a)`. -/
theorem exists_selfBraiding_carryTwist_iff [IsAlgClosed k] (Y₀ : Equivariant E.total.crossed.action)
    (hY₀ : E.total.crossed.grading.component (Multiplicative.ofAdd a) Y₀.obj) [Simple Y₀.obj]
    {θ₀ : k} (h₀ : selfBraiding E.total.crossed Y₀ = θ₀ • 𝟙 (Y₀.obj ⊗ Y₀.obj)) (θ : k) :
    (∃ Y : Equivariant (carryTwist E hζ).total.crossed.action,
      Nonempty (@Iso E.total.carrier _ Y₀.obj Y.obj) ∧
        selfBraiding (carryTwist E hζ).total.crossed Y = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ t : kˣ, t ^ n * ζ ^ a.val = 1 ∧ θ = ((t ^ a.val : kˣ) : k) * θ₀ := by
  have spin {t : kˣ} (ht : t ^ n * ζ ^ a.val = 1) :
      selfBraiding (carryTwist E hζ).total.crossed (retwist E hζ ht Y₀ hY₀) =
        (((t ^ a.val : kˣ) : k) * θ₀) • 𝟙 _ :=
    (selfBraiding_retwist E hζ ht Y₀ hY₀).trans (by rw [h₀, smul_smul]; rfl)
  constructor
  · intro h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((ζ ^ a.val)⁻¹ : kˣ) : k) (NeZero.pos n)
    have hz0 : z ≠ 0 := fun h => (((ζ ^ a.val)⁻¹ : kˣ)).ne_zero (by
      rw [← hz, h, zero_pow (NeZero.ne n)])
    have ht : Units.mk0 z hz0 ^ n * ζ ^ a.val = 1 := by
      rw [← eq_inv_iff_mul_eq_one]
      exact Units.ext hz
    have : Simple (retwist E hζ ht Y₀ hY₀).obj := inferInstanceAs (Simple Y₀.obj)
    obtain ⟨χ, rfl⟩ := (exists_selfBraiding_iff (carryTwist E hζ).total.crossed
      (Y₀ := retwist E hζ ht Y₀ hY₀) hY₀ (spin ht) θ).1 h
    refine ⟨Units.mk0 z hz0 * χ (Multiplicative.ofAdd 1), ?_, ?_⟩
    · rw [mul_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one,
        mul_one, ht]
    · rw [mul_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, Units.val_mul]
      ring
  · rintro ⟨t, ht, rfl⟩
    exact ⟨retwist E hζ ht Y₀ hY₀, ⟨Iso.refl _⟩, spin ht⟩

end Twist

end FurtherNotions.EquivariantSpin

end
