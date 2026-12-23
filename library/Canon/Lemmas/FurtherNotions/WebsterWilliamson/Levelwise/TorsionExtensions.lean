import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor

/-!
# Extensions up to multiples

Let `i` be an exact functor and `q` a map from an object `X` to the image of an object `Q`. Then the
extensions of `Q` give extensions of `X`. This file has criteria for this map to be bijective up to
powers of a number `c`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.extMap i q`: the map of extensions.
* `FurtherNotions.WebsterWilliamson.IsExtBijective i c q N`: it is bijective up to powers of `c`.

## Main results

* `FurtherNotions.WebsterWilliamson.IsExtBijective.of_shortExact`: quotients of `Q`.
* `FurtherNotions.WebsterWilliamson.IsExtBijective.of_comm`: the five lemma.
-/

open CategoryTheory Abelian Limits

universe w w' v v' u u'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]

theorem comp_nsmul {X Y Z : A} {n m k : ℕ} (h : n + m = k) (c : ℕ) (x : Ext X Y n)
    (y : Ext Y Z m) : x.comp (c • y) h = c • x.comp y h :=
  map_nsmul (x.precomp Z h) c y

theorem comp_sub {X Y Z : A} {n m k : ℕ} (h : n + m = k) (x : Ext X Y n) (y z : Ext Y Z m) :
    x.comp (y - z) h = x.comp y h - x.comp z h :=
  map_sub (x.precomp Z h) y z

theorem eq_zero_of_epi {X Y Z : A} {g : X ⟶ Y} [Epi g] {x : Ext Y Z 0}
    (hx : (Ext.mk₀ g).comp x (zero_add 0) = 0) : x = 0 :=
  Ext.precomp_mk₀_injective_of_epi Z g (hx.trans (map_zero _).symm)

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C] (i : A ⥤ C) [i.Additive]
  [PreservesFiniteLimits i] [PreservesFiniteColimits i]

/-- The extensions of an object `X` that those of an object `Q` give, for a map from `X` to the
image of `Q` under an exact functor. -/
def extMap {X : C} {Q : A} (q : X ⟶ i.obj Q) (N : A) (n : ℕ) : Ext Q N n →+ Ext X (i.obj N) n :=
  ((Ext.mk₀ q).precomp (i.obj N) (zero_add n)).comp (i.mapExtAddHom Q N n)

/-- The map from the extensions of `Q` to those of `X` is bijective up to powers of `c`. -/
structure IsExtBijective (c : ℕ) {X : C} {Q : A} (q : X ⟶ i.obj Q) (N : A) : Prop where
  /-- Powers of `c` kill the extensions that vanish. -/
  injective {n : ℕ} {x : Ext Q N n} (hx : extMap i q N n x = 0) : ∃ m : ℕ, c ^ m • x = 0
  /-- The multiples of every extension by a power of `c` come from `Q`. -/
  surjective {n : ℕ} (y : Ext X (i.obj N) n) :
    ∃ (m : ℕ) (x : Ext Q N n), extMap i q N n x = c ^ m • y

variable {i} {N : A}

theorem extMap_apply {X : C} {Q : A} (q : X ⟶ i.obj Q) {n : ℕ} (x : Ext Q N n) :
    extMap i q N n x = (Ext.mk₀ q).comp (x.mapExactFunctor i) (zero_add n) := rfl

theorem extMap_comp_map {X : C} {Q Q' : A} (q : X ⟶ i.obj Q) (g : Q ⟶ Q') {n : ℕ}
    (x : Ext Q' N n) :
    extMap i (q ≫ i.map g) N n x = extMap i q N n ((Ext.mk₀ g).comp x (zero_add n)) := by
  rw [extMap_apply, extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

theorem mk₀_comp_extMap {X X' : C} (f : X' ⟶ X) {Q : A} (q : X ⟶ i.obj Q) {n : ℕ}
    (x : Ext Q N n) :
    (Ext.mk₀ f).comp (extMap i q N n x) (zero_add n) = extMap i (f ≫ q) N n x := by
  rw [extMap_apply, extMap_apply, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

namespace IsExtBijective

variable {c : ℕ}

/-- The quotient of `Q` by an object whose extensions powers of `c` kill. -/
theorem of_shortExact {S : ShortComplex A} (hS : S.ShortExact) {X : C} {q : X ⟶ i.obj S.X₂}
    (hq : IsExtBijective i c q N) (h : ∀ {n : ℕ} (x : Ext S.X₁ N n), ∃ m : ℕ, c ^ m • x = 0) :
    IsExtBijective i c (q ≫ i.map S.g) N where
  injective {n x} hx := by
    obtain ⟨m, hm⟩ := hq.injective ((extMap_comp_map q S.g x).symm.trans hx)
    rw [← comp_nsmul] at hm
    obtain _ | n := n
    · have := hS.epi_g
      exact ⟨m, eq_zero_of_epi hm⟩
    · obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N _ hm (add_comm 1 n)
      obtain ⟨r, hr⟩ := h y
      exact ⟨r + m, by rw [pow_add, mul_smul, ← hy, ← comp_nsmul, hr, Ext.comp_zero]⟩
  surjective {n} y := by
    obtain ⟨m, x, hx⟩ := hq.surjective y
    obtain ⟨r, hr⟩ := h ((Ext.mk₀ S.f).comp x (zero_add n))
    rw [← comp_nsmul] at hr
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hS N _ hr
    exact ⟨r + m, z, by rw [pow_add, mul_smul, ← hx, ← map_nsmul, ← hz, extMap_comp_map]⟩

section

variable {S : ShortComplex C} (hS : S.ShortExact) {U : ShortComplex A} (hU : U.ShortExact)
  {q₁ : S.X₁ ⟶ i.obj U.X₁} {q₂ : S.X₂ ⟶ i.obj U.X₂} {q₃ : S.X₃ ⟶ i.obj U.X₃}
  (h₁₂ : q₁ ≫ i.map U.f = S.f ≫ q₂) (h₂₃ : q₂ ≫ i.map U.g = S.g ≫ q₃)
include hS hU h₁₂ h₂₃

theorem extClass_comp {n : ℕ} (y : Ext U.X₁ N n) {m : ℕ} (h : 1 + n = m) :
    hS.extClass.comp (extMap i q₁ N n y) h = extMap i q₃ N m (hU.extClass.comp y h) := by
  have e := hS.extClass_naturality (hU.map_of_exact i) ⟨q₁, q₂, q₃, h₁₂, h₂₃⟩
  rw [extMap_apply, extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc_of_second_deg_zero]
  exact (congrArg (Ext.comp · (y.mapExactFunctor i) h) e).trans
    (Ext.comp_assoc _ _ _ (zero_add 1) h (by lia))

/-- The five lemma for a map of short exact sequences. -/
theorem of_comm (h₁ : IsExtBijective i c q₁ N) (h₂ : IsExtBijective i c q₂ N) :
    IsExtBijective i c q₃ N where
  injective {n x} hx := by
    have h : extMap i q₂ N n ((Ext.mk₀ U.g).comp x (zero_add n)) = 0 := by
      rw [← extMap_comp_map, h₂₃, ← mk₀_comp_extMap, hx, Ext.comp_zero]
    obtain ⟨m, hm⟩ := h₂.injective h
    rw [← comp_nsmul] at hm
    obtain _ | n := n
    · have := hU.epi_g
      exact ⟨m, eq_zero_of_epi hm⟩
    · obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hU N _ hm (add_comm 1 n)
      obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hS _ (extMap i q₁ N n y) (add_comm 1 n)
        (by rw [extClass_comp hS hU h₁₂ h₂₃, hy, map_nsmul, hx, smul_zero])
      obtain ⟨r, w', hw'⟩ := h₂.surjective w
      have h' : extMap i q₁ N n (c ^ r • y - (Ext.mk₀ U.f).comp w' (zero_add n)) = 0 := by
        rw [map_sub, map_nsmul, ← hw, ← extMap_comp_map, h₁₂, ← mk₀_comp_extMap, hw', comp_nsmul,
          sub_self]
      obtain ⟨s, hs⟩ := h₁.injective h'
      have := congrArg (Ext.comp hU.extClass · (add_comm 1 n)) hs
      rw [comp_nsmul, comp_sub, comp_nsmul, hy, hU.extClass_comp_assoc, sub_zero,
        Ext.comp_zero] at this
      exact ⟨s + (r + m), by rw [pow_add, pow_add, mul_smul, mul_smul, this]⟩
  surjective {n} y := by
    obtain ⟨m, w, hw⟩ := h₂.surjective ((Ext.mk₀ S.g).comp y (zero_add n))
    have h : extMap i q₁ N n ((Ext.mk₀ U.f).comp w (zero_add n)) = 0 := by
      rw [← extMap_comp_map, h₁₂, ← mk₀_comp_extMap, hw, comp_nsmul,
        ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp,
        smul_zero]
    obtain ⟨r, hr⟩ := h₁.injective h
    rw [← comp_nsmul] at hr
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ hU N _ hr
    have h' : (Ext.mk₀ S.g).comp (c ^ (r + m) • y - extMap i q₃ N n x) (zero_add n) = 0 := by
      rw [comp_sub, comp_nsmul, mk₀_comp_extMap, ← h₂₃, extMap_comp_map, hx, map_nsmul, hw, pow_add,
        mul_smul, sub_self]
    obtain _ | n := n
    · have := hS.epi_g
      exact ⟨r + m, x, (sub_eq_zero.1 (eq_zero_of_epi h')).symm⟩
    · obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₃ hS _ _ h' (add_comm 1 n)
      obtain ⟨s, t', ht'⟩ := h₁.surjective t
      refine ⟨s + (r + m), c ^ s • x + hU.extClass.comp t' (add_comm 1 n), ?_⟩
      rw [map_add, ← extClass_comp hS hU h₁₂ h₂₃, ht', comp_nsmul, ht, map_nsmul, ← smul_add,
        add_sub_cancel, pow_add _ s, mul_smul]

end

end IsExtBijective

end FurtherNotions.WebsterWilliamson
