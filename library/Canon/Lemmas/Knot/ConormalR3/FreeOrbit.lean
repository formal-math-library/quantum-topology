/-
Objects that represent a functor and carry a group of automorphisms as a basis.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A group from the object that represents a functor

Let `ω` be a functor to vector spaces over the field with two elements, and `U` an object that
represents it on a class of objects by an element `e` of `ω U`.  Suppose that a group acts on `U`
such that the orbit of `e` is a basis of `ω U`.  Then the endomorphisms of `U` are the group ring.
If the group has unique products, then the functor and the class determine it, since the units of
the group ring are the elements of the group.

## Main results

* `MonoidAlgebra.exists_eq_single_of_mul_eq_one`
* `CategoryTheory.IsFreeOrbit.exists_mulEquiv`
-/

open CategoryTheory

noncomputable section

/-- The units of a group ring over the field with two elements are the elements of the group if the
group has unique products. -/
theorem MonoidAlgebra.exists_eq_single_of_mul_eq_one {G : Type*} [Group G] [UniqueProds G]
    {a b : MonoidAlgebra (ZMod 2) G} (h : a * b = 1) : ∃ g, a = single g 1 := by
  have : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
  have ha : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 => by
    rw [show a = 0 from coeff_injective h0, zero_mul] at h
    exact zero_ne_one h
  have hb : b.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 => by
    rw [show b = 0 from coeff_injective h0, mul_zero] at h
    exact zero_ne_one h
  have hone : ∀ {x y : G}, x ∈ a.coeff.support → y ∈ b.coeff.support →
      UniqueMul a.coeff.support b.coeff.support x y → x * y = 1 := fun {x y} hx hy hu => by
    by_contra hne
    have h1 := coeff_mul_mul_of_uniqueMul hu
    rw [h, one_def, coeff_single, Finsupp.single_eq_of_ne hne] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hx) (Finsupp.mem_support_iff.1 hy) h1.symm
  have hcard : a.coeff.support.card * b.coeff.support.card ≤ 1 := by
    by_contra hlt
    obtain ⟨p, hp, q, hq, hpq, hup, huq⟩ :=
      TwoUniqueProds.uniqueMul_of_one_lt_card (not_le.1 hlt)
    rw [Finset.mem_product] at hp hq
    have h1 := huq hp.1 hp.2 ((hone hp.1 hp.2 hup).trans (hone hq.1 hq.2 huq).symm)
    exact hpq (Prod.ext h1.1 h1.2)
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (le_antisymm
    ((Nat.le_mul_of_pos_right _ hb.card_pos).trans hcard) ha.card_pos)
  have h2 : a.coeff g = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _
    (Finsupp.mem_support_iff.1 (by simp [hg]))
  refine ⟨g, coeff_injective ?_⟩
  rw [coeff_single, ← h2]
  exact Finsupp.support_subset_singleton.1 hg.le

namespace CategoryTheory

variable {D : Type*} [Category D] [Preadditive D]

/-- The object `U` represents `ω` on the objects with `P` by the element `e`, and the orbit of `e`
under the maps `d g` is a basis. -/
structure IsFreeOrbit (ω : D ⥤ ModuleCat.{0} (ZMod 2)) (P : ObjectProperty D) {U : D} (e : ω.obj U)
    {G : Type*} [Group G] (d : G → (U ⟶ U)) : Prop where
  prop : P U
  bijective : ∀ F, P F → Function.Bijective fun φ : U ⟶ F => ω.map φ e
  basis : Function.Bijective (Finsupp.linearCombination (ZMod 2) fun g => ω.map (d g) e)
  map_one : d 1 = 𝟙 U
  map_mul : ∀ g h, d (g * h) = d g ≫ d h

namespace IsFreeOrbit

variable {ω : D ⥤ ModuleCat.{0} (ZMod 2)} [ω.Additive] {P : ObjectProperty D} {U U' : D}
  {e : ω.obj U} {e' : ω.obj U'} {G G' : Type*} [Group G] [Group G'] {d : G → (U ⟶ U)}
  {d' : G' → (U' ⟶ U')} (h : IsFreeOrbit ω P e d) (h' : IsFreeOrbit ω P e' d')
include h

omit [Preadditive D] [ω.Additive] in
/-- The action is faithful. -/
theorem injective : Function.Injective d := fun g g' hg => by
  have := h.basis.1 (a₁ := Finsupp.single g 1) (a₂ := Finsupp.single g' 1) (by simp [hg])
  exact Finsupp.single_left_injective one_ne_zero this

/-- The endomorphisms are the group ring. -/
theorem exists_addEquiv : ∃ T : MonoidAlgebra (ZMod 2) G ≃+ (U ⟶ U),
    (∀ g, T (.single g 1) = d g) ∧ ∀ a b, T (a * b) = T a ≫ T b := by
  let ev : (U ⟶ U) ≃+ ω.obj U := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun φ : U ⟶ U => ω.map φ e) fun φ ψ => by simp) (h.bijective U h.prop)
  let T : MonoidAlgebra (ZMod 2) G ≃+ (U ⟶ U) :=
    (MonoidAlgebra.coeffAddEquiv.trans (LinearEquiv.ofBijective _ h.basis).toAddEquiv).trans ev.symm
  have hT (g : G) : T (.single g 1) = d g := ev.symm_apply_eq.2 (by simp; rfl)
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hT' (a b : MonoidAlgebra (ZMod 2) G) : T (a * b) = T a ≫ T b := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp [add_mul, ha, ha']
    | single g c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp [mul_add, hb, hb']
      | single g' c' =>
        obtain rfl | rfl := h2 c <;> obtain rfl | rfl := h2 c' <;> simp [hT, h.map_mul]
  exact ⟨T, hT, hT'⟩

/-- An endomorphism with an inverse is the action of an element of the group. -/
theorem exists_eq [UniqueProds G] {φ ψ : U ⟶ U} (hφ : φ ≫ ψ = 𝟙 U) : ∃ g, φ = d g := by
  obtain ⟨T, hT, hT'⟩ := h.exists_addEquiv
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_eq_single_of_mul_eq_one (a := T.symm φ) (b := T.symm ψ)
    (T.injective (by rw [hT', MonoidAlgebra.one_def, hT, h.map_one]; simpa using hφ))
  exact ⟨g, by rw [← hT, ← hg, T.apply_symm_apply]⟩

/-- Two such objects for one functor have isomorphic groups, and the isomorphism is compatible with
the actions. -/
theorem exists_mulEquiv [UniqueProds G] [UniqueProds G'] (h' : IsFreeOrbit ω P e' d') :
    ∃ θ : G ≃* G', ∀ F, P F → ∀ (φ : U ⟶ F) (φ' : U' ⟶ F), ω.map φ e = ω.map φ' e' →
      ∀ g, ω.map (d g ≫ φ) e = ω.map (d' (θ g) ≫ φ') e' := by
  obtain ⟨I, hI⟩ := (h.bijective U' h'.prop).2 e'
  obtain ⟨J, hJ⟩ := (h'.bijective U h.prop).2 e
  dsimp only at hI hJ
  have hIJ : I ≫ J = 𝟙 U := (h.bijective U h.prop).1 (by simp [hI, hJ])
  have hJI : J ≫ I = 𝟙 U' := (h'.bijective U' h'.prop).1 (by simp [hI, hJ])
  have key (g : G) : ∃ g' : G', J ≫ d g ≫ I = d' g' := h'.exists_eq (ψ := J ≫ d g⁻¹ ≫ I) (by
    have : d g ≫ d g⁻¹ = 𝟙 U := by rw [← h.map_mul, mul_inv_cancel, h.map_one]
    simp [reassoc_of% hIJ, reassoc_of% this, hJI])
  have key' (g' : G') : ∃ g : G, I ≫ d' g' ≫ J = d g := h.exists_eq (ψ := I ≫ d' g'⁻¹ ≫ J) (by
    have : d' g' ≫ d' g'⁻¹ = 𝟙 U' := by rw [← h'.map_mul, mul_inv_cancel, h'.map_one]
    simp [reassoc_of% hJI, reassoc_of% this, hIJ])
  choose θ hθ using key
  choose θ' hθ' using key'
  have hmul (g₁ g₂ : G) : θ (g₁ * g₂) = θ g₁ * θ g₂ := h'.injective (by
    rw [h'.map_mul, ← hθ, ← hθ, ← hθ, h.map_mul]
    simp [reassoc_of% hIJ])
  refine ⟨⟨⟨θ, θ', fun g => h.injective ?_, fun g' => h'.injective ?_⟩, hmul⟩, ?_⟩
  · rw [← hθ', ← hθ]
    simp [reassoc_of% hIJ, hIJ]
  · rw [← hθ, ← hθ']
    simp [reassoc_of% hJI, hJI]
  · intro F hF φ φ' he g
    have : φ = I ≫ φ' := (h.bijective F hF).1 (by simp [he, hI])
    change _ = ω.map (d' (θ g) ≫ φ') e'
    rw [← hθ, this]
    simp [hJ]

end IsFreeOrbit

end CategoryTheory

end
