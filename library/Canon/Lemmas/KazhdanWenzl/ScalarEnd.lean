/-
Semisimple tensor categories in which every simple object is isomorphic to the unit object.
-/
import Canon.Lemmas.KazhdanWenzl.HeckeTwist
import Canon.Lemmas.KazhdanWenzl.ScalarHecke

/-!
# Semisimple tensor categories with one simple object

In a tensor category over a field `k` the tensor powers of the unit object have only scalar
endomorphisms, so the Hecke algebras map onto their endomorphism algebras through the sign
homomorphism `HeckeAlgebraB.signHom`. The reconstruction of a tensor category from the Hecke
maps of a generating object then compares any two semisimple tensor categories in which the unit
object is the only simple object.

* `KazhdanWenzl.exists_eq_smul_id_lpow_unit`, `KazhdanWenzl.id_lpow_unit_ne_zero`: the
  endomorphisms of the tensor powers of the unit object are scalars, and these powers are not
  zero.
* `KazhdanWenzl.isTensorEquivalent_of_simple_iso_unit`: two semisimple tensor categories over a
  field of characteristic not two in which every simple object is isomorphic to the unit object
  are tensor equivalent.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u v' u'

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']

section Unit

variable [IsTensor k C] [IsSemisimple C] [IsTensor k C'] [IsSemisimple C']

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsTensor k C]
  [IsSemisimple C] in
/-- The tensor powers of the unit object are isomorphic to the unit object. -/
theorem nonempty_lpow_unit_iso (m : ℕ) : Nonempty (lpow (𝟙_ C) m ≅ 𝟙_ C) := by
  induction m with
  | zero => exact ⟨Iso.refl _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    exact ⟨ρ_ _ ≪≫ e⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSemisimple C] in
/-- In a tensor category the endomorphisms of the tensor powers of the unit object are
scalars. -/
theorem exists_eq_smul_id_lpow_unit (m : ℕ) (f : lpow (𝟙_ C) m ⟶ lpow (𝟙_ C) m) :
    ∃ c : k, f = c • 𝟙 (lpow (𝟙_ C) m) := by
  obtain ⟨e⟩ := nonempty_lpow_unit_iso (C := C) m
  obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := C)).2 (e.inv ≫ f ≫ e.hom)
  refine ⟨c, ?_⟩
  have hc' : c • 𝟙 (𝟙_ C) = e.inv ≫ f ≫ e.hom := hc
  calc f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    _ = c • 𝟙 (lpow (𝟙_ C) m) := by
      rw [← hc', Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- In a tensor category the tensor powers of the unit object are not zero. -/
theorem id_lpow_unit_ne_zero (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] (m : ℕ) :
    𝟙 (lpow (𝟙_ C) m) ≠ 0 := by
  obtain ⟨e⟩ := nonempty_lpow_unit_iso (C := C) m
  intro h0
  have h1 : 𝟙 (𝟙_ C) = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h0, Limits.zero_comp, Limits.comp_zero]
  have h2 : algebraMap k (End (𝟙_ C)) 1 = algebraMap k (End (𝟙_ C)) 0 := by
    rw [map_one, map_zero]
    exact h1
  exact one_ne_zero ((IsTensor.unit_end (k := k) (C := C)).1 h2)

/-- **Semisimple tensor categories with one simple object.** Two semisimple tensor categories
over a field of characteristic not two in which every simple object is isomorphic to the unit
object are tensor equivalent. -/
theorem isTensorEquivalent_of_simple_iso_unit (h2 : (2 : k) ≠ 0)
    (hC : ∀ S : C, Simple S → Nonempty (S ≅ 𝟙_ C))
    (hC' : ∀ S : C', Simple S → Nonempty (S ≅ 𝟙_ C')) : IsTensorEquivalent k C C' := by
  have ht : (1 : k) + 1 ≠ 0 := by rwa [one_add_one_eq_two]
  have hsc := exists_eq_smul_id_lpow_unit (k := k) (C := C)
  have hsc' := exists_eq_smul_id_lpow_unit (k := k) (C := C')
  have hne : ∀ m, 𝟙 (lpow (𝟙_ C) m) ≠ 0 := id_lpow_unit_ne_zero k
  have hne' : ∀ m, 𝟙 (lpow (𝟙_ C') m) ≠ 0 := id_lpow_unit_ne_zero k
  have hν : (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := Iso.inv_hom_id _
  have hμ : (λ_ (𝟙_ C')).inv ≫ (λ_ (𝟙_ C')).hom = 𝟙 (𝟙_ C') := Iso.inv_hom_id _
  let φ : ∀ m, HeckeAlgebraB k ((1 : k) - 1) 1 m →ₐ[k] End (lpow (𝟙_ C) m) :=
    fun m => HeckeAlgebraB.signHom (1 : k) (End (lpow (𝟙_ C) m)) m
  let φ' : ∀ m, HeckeAlgebraB k ((1 : k) - 1) 1 m →ₐ[k] End (lpow (𝟙_ C') m) :=
    fun m => HeckeAlgebraB.signHom (1 : k) (End (lpow (𝟙_ C') m)) m
  have hφ : ∀ m, Function.Surjective (φ m) :=
    fun m => signHom_surjective_of_scalar (𝟙_ C) 1 m (hsc m)
  have hφ' : ∀ m, Function.Surjective (φ' m) :=
    fun m => signHom_surjective_of_scalar (𝟙_ C') 1 m (hsc' m)
  have hker : ∀ m x, φ m x = 0 ↔ φ' m x = 0 := fun m x => by
    change HeckeAlgebraB.signHom (1 : k) (End (lpow (𝟙_ C) m)) m x = 0 ↔
      HeckeAlgebraB.signHom (1 : k) (End (lpow (𝟙_ C') m)) m x = 0
    rw [signHom_eq_zero_iff, signHom_eq_zero_iff, or_iff_left (hne m), or_iff_left (hne' m)]
  have hz : (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv = φ 1 1 := by
    rw [map_one, Iso.hom_inv_id]
    rfl
  have hz' : (λ_ (𝟙_ C')).hom ≫ (λ_ (𝟙_ C')).inv = φ' 1 1 := by
    rw [map_one, Iso.hom_inv_id]
    rfl
  have hzero : ∀ m m', ¬ m ≡ m' [MOD 1] → ∀ f : lpow (𝟙_ C) m ⟶ lpow (𝟙_ C) m', f = 0 :=
    fun m m' h => absurd (Nat.modEq_one) h
  have hzero' : ∀ m m', ¬ m ≡ m' [MOD 1] → ∀ f : lpow (𝟙_ C') m ⟶ lpow (𝟙_ C') m', f = 0 :=
    fun m m' h => absurd (Nat.modEq_one) h
  have hret : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow (𝟙_ C) m)) := fun S hS => by
    obtain ⟨e⟩ := hC S hS
    exact ⟨0, ⟨Retract.ofIso e⟩⟩
  have hret' : ∀ S : C', Simple S → ∃ m, Nonempty (Retract S (lpow (𝟙_ C') m)) :=
    fun S hS => by
      obtain ⟨e⟩ := hC' S hS
      exact ⟨0, ⟨Retract.ofIso e⟩⟩
  obtain ⟨b, θ, θ', hθ, -, hpow, hb, hb'⟩ := exists_theta_of_hecke (n := 1) ht one_ne_zero
    φ φ' hφ hφ' (signHom_T_eq_ePlace (𝟙_ C) 1) (signHom_T_eq_ePlace (𝟙_ C') 1) hker hν hμ 1 hz hz'
    (hne 1)
  rw [pow_one, pow_one] at hpow
  rw [← hpow] at hb'
  exact isTensorEquivalent_of_hecke ht Nat.one_pos φ φ' hφ hφ'
    (signHom_T_eq_ePlace (𝟙_ C) 1) (signHom_T_eq_ePlace (𝟙_ C') 1) hker hν hμ 1 hz hz' hzero hzero'
    hret hret' b hθ hb hb'

end Unit

end KazhdanWenzl
