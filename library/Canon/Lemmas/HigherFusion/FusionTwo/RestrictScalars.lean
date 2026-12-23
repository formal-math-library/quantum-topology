import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory

/-!
# Restriction of scalars for linear monoidal bicategories

Scalars of a field `k` act on the 2-morphisms of an `R`-linear bicategory through ring homomorphisms
`k → R` (`restrictLinear`), where the identity changes nothing (`restrictLinear_eq`). When there is
one homomorphism for all objects and `R` is finite over `k`, the monoidal bicategory stays linear
(`isLinear_restrict`).
-/

universe w v u w₀

open CategoryTheory Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B] {k R : Type w₀} [Field k] [Field R]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear R (a ⟶ b)]

/-- Scalars that act on 2-morphisms through ring homomorphisms, which may depend on the objects. -/
@[instance_reducible]
def restrictLinear (σ : B → B → k →+* R) (a b : B) : Linear k (a ⟶ b) where
  homModule f g := Module.compHom (f ⟶ g) (σ a b)
  smul_comp _ _ _ r η θ := Linear.smul_comp _ _ _ (σ a b r) η θ
  comp_smul _ _ _ η r θ := Linear.comp_smul _ _ _ η (σ a b r) θ

/-- Between objects where scalars act through the identity, they act as before. -/
theorem restrictLinear_eq {σ : B → B → R →+* R} {a b : B} (h : σ a b = RingHom.id R) :
    restrictLinear σ a b = inferInstanceAs (Linear R (a ⟶ b)) := by
  have (m n : Linear R (a ⟶ b)) (e : ∀ f g, m.homModule f g = n.homModule f g) : m = n := by
    cases m
    cases n
    congr
    exact funext₂ e
  exact this _ _ fun f g => Module.ext' _ _ fun r η => congrArg (fun τ => τ r • η) h

/-- A linear monoidal bicategory is linear over every subfield of finite index. -/
theorem isLinear_restrict {MB : MonoidalBicategory B} (h : MB.IsLinear R) {σ : k →+* R}
    (hσ : @Module.Finite k R _ _ (Module.compHom R σ)) :
    letI := restrictLinear (B := B) fun _ _ => σ
    MB.IsLinear k := by
  let _ := restrictLinear (B := B) fun _ _ => σ
  exact
    { homFinite a b := ⟨fun f g => by
        let _ := Module.compHom R σ
        have := (h.homFinite a b).finiteDimensional_hom f g
        have : IsScalarTower k R (f ⟶ g) := ⟨fun r s η => mul_smul (σ r) s η⟩
        exact Module.Finite.trans R (f ⟶ g)⟩
      whiskerLeft_add := h.whiskerLeft_add
      whiskerLeft_smul f _ _ r η := h.whiskerLeft_smul f (σ r) η
      add_whiskerRight := h.add_whiskerRight
      smul_whiskerRight r η g := h.smul_whiskerRight (σ r) η g
      map₂_add_smul_right η θ θ' r := h.map₂_add_smul_right η θ θ' (σ r)
      map₂_add_smul_left η η' θ r := h.map₂_add_smul_left η η' θ (σ r) }

end HigherFusion
