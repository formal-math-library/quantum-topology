/-
Relative Deligne tensor products with a factor that is free of rank one.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.FreeRankOne
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.BimoduleBalancedAction

/-!
# Relative products with a free factor of rank one

If the left module category `N` over `C` is free of rank one on `x`, then `m ↦ m ⊠ x` is an
equivalence from `M` to a relative Deligne tensor product `M ⊠_C N`; likewise on the other side.

* `FusionFieldTheory.Dualizable.isEquivalence_flip_obj_of_free`: a free second factor.
* `FusionFieldTheory.Dualizable.isEquivalence_obj_of_free`: a free first factor.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

/-- A commutative square with two invertible sides, read backwards. -/
private theorem inv_square {D : Type u} [Category.{v} D] {a b c d : D} {p : a ⟶ b} {q : c ⟶ d}
    (i : a ≅ c) (j : b ≅ d) (h : p ≫ j.hom = i.hom ≫ q) : q ≫ j.inv = i.inv ≫ p := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The image of a commutative square. -/
private theorem map_square {A D : Type u} [Category.{v} A] [Category.{v} D] (F : A ⥤ D)
    {x y y' z : A} {a : x ⟶ y} {b : y ⟶ z} {c : x ⟶ y'} {d : y' ⟶ z} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

/-- The image of a commutative square under a functor of two variables. -/
private theorem map_app_square {A B D : Type u} [Category.{v} A] [Category.{v} B]
    [Category.{v} D] (F : A ⥤ B ⥤ D) (n : B) {x y y' z : A} {a : x ⟶ y} {b : y ⟶ z}
    {c : x ⟶ y'} {d : y' ⟶ z} (h : a ≫ b = c ≫ d) :
    (F.map a).app n ≫ (F.map b).app n = (F.map c).app n ≫ (F.map d).app n :=
  map_square (F.flip.obj n) h

/-- The image of a commutative pentagon. -/
private theorem map_pentagon {A D : Type u} [Category.{v} A] [Category.{v} D] (F : A ⥤ D)
    {x y y₁ y₂ z : A} {a : x ⟶ y} {b : y ⟶ z} {c : x ⟶ y₁} {d : y₁ ⟶ y₂} {e : y₂ ⟶ z}
    (h : a ≫ b = c ≫ d ≫ e) : F.map a ≫ F.map b = F.map c ≫ F.map d ≫ F.map e := by
  rw [← F.map_comp, h, F.map_comp, F.map_comp]

private theorem paste_right {D : Type u} [Category.{v} D] {x₁ x₂ x₃ x₄ y₁ y₂ z s₁ s₂ : D}
    {x : x₁ ⟶ x₂} {y : x₂ ⟶ x₃} {b' : x₃ ⟶ x₄} {b : x₁ ⟶ y₁} {a : y₁ ⟶ y₂} {c : y₂ ⟶ x₄}
    {s' : x₄ ⟶ z} {p : y₂ ⟶ s₂} {c' : s₂ ⟶ z} {s : y₁ ⟶ s₁} {a' : s₁ ⟶ s₂}
    (h : x ≫ y ≫ b' = b ≫ a ≫ c) (h₁ : c ≫ s' = p ≫ c') (h₂ : a ≫ p = s ≫ a') :
    x ≫ y ≫ b' ≫ s' = (b ≫ s) ≫ a' ≫ c' := by
  rw [reassoc_of% h, h₁, reassoc_of% h₂, Category.assoc]

private theorem paste_left {D : Type u} [Category.{v} D] {x₀ x₁ x₂ x₃ x₄ y₁ y₂ z : D}
    {x : x₁ ⟶ x₂} {y : x₂ ⟶ x₃} {b' : x₃ ⟶ x₄} {b : x₁ ⟶ z} {t : z ⟶ x₄}
    {x' : x₀ ⟶ y₁} {e : y₁ ⟶ x₂} {d : x₀ ⟶ x₁} {y' : y₁ ⟶ y₂} {d' : y₂ ⟶ x₃}
    (h : x ≫ y ≫ b' = b ≫ t) (h₁ : x' ≫ e = d ≫ x) (h₂ : y' ≫ d' = e ≫ y) :
    x' ≫ y' ≫ d' ≫ b' = (d ≫ b) ≫ t := by
  rw [reassoc_of% h₂, reassoc_of% h₁, h, Category.assoc]

private theorem pentagon_right {D : Type u} [Category.{v} D] {x₀ x₁ x₂ x₃ y₁ y₂ z₁ z₂ z₃ : D}
    {a : x₀ ⟶ x₁} {b₁ : x₁ ⟶ x₂} {b₂ : x₂ ⟶ x₃} {b₃ : x₀ ⟶ y₁} {l : y₁ ⟶ x₃}
    {s : x₂ ⟶ z₁} {b₂' : z₁ ⟶ z₂} {t : x₃ ⟶ z₂} {v' : z₂ ⟶ z₃} {p : y₁ ⟶ y₂} {q : y₂ ⟶ z₃}
    (h : a ≫ b₁ ≫ b₂ = b₃ ≫ l) (h₁ : s ≫ b₂' = b₂ ≫ t) (h₂ : p ≫ q = l ≫ t ≫ v') :
    a ≫ (b₁ ≫ s) ≫ (b₂' ≫ v') = (b₃ ≫ p) ≫ q := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, reassoc_of% h]

private theorem pentagon_left {D : Type u} [Category.{v} D] {x₀ x₁ x₂ x₃ y₁ z₀ z₁ z₂ z₃ : D}
    {a : x₀ ⟶ x₁} {b₁ : x₁ ⟶ x₂} {b₂ : x₂ ⟶ x₃} {b₃ : x₀ ⟶ y₁} {l : y₁ ⟶ x₃}
    {a' : z₀ ⟶ z₁} {d₁ : z₁ ⟶ z₂} {t : z₂ ⟶ x₁} {b₁' : z₂ ⟶ z₃} {d₂ : z₃ ⟶ x₂} {d₃ : z₀ ⟶ x₀}
    (h : a ≫ b₁ ≫ b₂ = b₃ ≫ l) (h₁ : t ≫ b₁ = b₁' ≫ d₂) (h₂ : d₃ ≫ a = a' ≫ d₁ ≫ t) :
    a' ≫ (d₁ ≫ b₁') ≫ (d₂ ≫ b₂) = (d₃ ≫ b₃) ≫ l := by
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, h]

/-- The structure morphism of a left linear functor is natural in both variables. -/
private theorem actionHom_comp_μₗ {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {N N' : Type u} [Category.{v} N] [Category.{v} N'] [MonoidalLeftAction C N]
    [MonoidalLeftAction C N'] (G : N' ⥤ N) [G.LeftLinear C] {c c' : C} {n n' : N'}
    (f : c ⟶ c') (g : n ⟶ n') :
    (f ⊙ₗₘ (G.map g)) ≫ μₗ G c' n' = μₗ G c n ≫ G.map (f ⊙ₗₘ g) := by
  have h₁ : (f ⊵ₗ (G.obj n)) ≫ μₗ G c' n = μₗ G c n ≫ G.map (f ⊵ₗ n) := by
    apply μₗ_naturality_left
  have h₂ : (c' ⊴ₗ (G.map g)) ≫ μₗ G c' n' = μₗ G c' n ≫ G.map (c' ⊴ₗ g) := by
    apply μₗ_naturality_right
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, G.map_comp,
    Category.assoc, h₂, reassoc_of% h₁]

/-- The structure morphism of a right linear functor is natural in both variables. -/
private theorem map_actionHom_comp_δᵣ {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M M' : Type u} [Category.{v} M] [Category.{v} M'] [MonoidalRightAction C M]
    [MonoidalRightAction C M'] (G : M' ⥤ M) [G.RightLinear C] {c c' : C} {m m' : M'}
    (f : m ⟶ m') (g : c ⟶ c') :
    G.map (f ⊙ᵣₘ g) ≫ δᵣ G m' c' = δᵣ G m c ≫ ((G.map f) ⊙ᵣₘ g) := by
  have h₁ : G.map (f ⊵ᵣ c) ≫ δᵣ G m' c = δᵣ G m c ≫ ((G.map f) ⊵ᵣ c) := by
    apply δᵣ_naturality_left
  have h₂ : G.map (m' ⊴ᵣ g) ≫ δᵣ G m' c' = δᵣ G m' c ≫ ((G.obj m') ⊴ᵣ g) := by
    apply δᵣ_naturality_right
  rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, G.map_comp,
    Category.assoc, h₂, reassoc_of% h₁]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A balanced functor restricted along a left linear functor in the second variable. -/
private noncomputable def restrictRight {N' : Type u} [Category.{v} N'] [Preadditive N']
    [Linear k N'] [MonoidalLeftAction C N'] (T : BalancedFunctor k C M N P) (G : N' ⥤ N)
    [G.LeftLinear C] (hG : IsRightExactLinear k G) : BalancedFunctor k C M N' P where
  functor := T.functor ⋙ (Functor.whiskeringLeft N' N P).obj G
  isRightExactBilinear :=
    ⟨fun m => hG.comp (T.isRightExactBilinear.1 m),
      fun n => T.isRightExactBilinear.2 (G.obj n)⟩
  balancing := fun m β n => T.balancing m β (G.obj n) ≪≫ (T.functor.obj m).mapIso
    (⟨μₗ G β n, δₗ G β n,
      by first | apply Functor.LeftLinear.μₗ_comp_δₗ | simp,
      by first | apply Functor.LeftLinear.δₗ_comp_μₗ | simp⟩ :
      (β ⊙ₗ (G.obj n)) ≅ G.obj (β ⊙ₗ n))
  balancing_naturality := fun f => fun g => fun h => by
    have h' := paste_right (T.balancing_naturality f g (G.map h))
      (map_square (T.functor.obj _) (actionHom_comp_μₗ G g h))
      ((T.functor.map f).naturality _).symm
    exact h'
  pentagon := fun m β γ n => by
    have hb := T.balancing_naturality (𝟙 m) (𝟙 β) (μₗ G γ n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hb
    have ha : μₗ G (β ⊗ γ) n ≫ G.map (αₗ β γ n).hom =
        (αₗ β γ (G.obj n)).hom ≫ (β ⊴ₗ (μₗ G γ n)) ≫ μₗ G β (γ ⊙ₗ n) := by
      apply μₗ_associativity
    have h' := pentagon_right (T.pentagon m β γ (G.obj n)) hb
      (map_pentagon (T.functor.obj m) ha)
    exact h'
  triangle := fun m n => by
    have ha : (λₗ (G.obj n) : (𝟙_ C) ⊙ₗ (G.obj n) ≅ G.obj n).hom =
        μₗ G (𝟙_ C) n ≫ G.map (λₗ n : (𝟙_ C) ⊙ₗ n ≅ n).hom := by
      apply μₗ_unitality
    have h : (T.balancing m (𝟙_ C) (G.obj n)).hom ≫
        (T.functor.obj m).map (λₗ (G.obj n) : (𝟙_ C) ⊙ₗ (G.obj n) ≅ G.obj n).hom =
        (T.functor.map (ρᵣ m : m ⊙ᵣ (𝟙_ C) ≅ m).hom).app (G.obj n) := by
      exact T.triangle m (G.obj n)
    rw [ha, Functor.map_comp, ← Category.assoc] at h
    exact h

/-- A balanced functor restricted along a right linear functor in the first variable. -/
private noncomputable def restrictLeft {M' : Type u} [Category.{v} M'] [Preadditive M']
    [Linear k M'] [MonoidalRightAction C M'] (T : BalancedFunctor k C M N P) (G : M' ⥤ M)
    [G.RightLinear C] (hG : IsRightExactLinear k G) : BalancedFunctor k C M' N P where
  functor := G ⋙ T.functor
  isRightExactBilinear :=
    ⟨fun m => T.isRightExactBilinear.1 (G.obj m),
      fun n => hG.comp (T.isRightExactBilinear.2 n)⟩
  balancing := fun m β n => (T.functor.mapIso
    (⟨δᵣ G m β, Functor.LaxRightLinear.μᵣ G m β,
      by first | apply Functor.RightLinear.δᵣ_comp_μᵣ | simp,
      by first | apply Functor.RightLinear.μᵣ_comp_δᵣ | simp⟩ :
      G.obj (m ⊙ᵣ β) ≅ ((G.obj m) ⊙ᵣ β))).app n ≪≫ T.balancing (G.obj m) β n
  balancing_naturality := fun f => fun g => fun h => by
    have h' := paste_left (T.balancing_naturality (G.map f) g h)
      (map_app_square T.functor _ (map_actionHom_comp_δᵣ G f g))
      ((T.functor.map _).naturality h)
    exact h'
  pentagon := fun m β γ n => by
    have hb := T.balancing_naturality (δᵣ G m β) (𝟙 γ) (𝟙 n)
    simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_id,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at hb
    have ha : δᵣ G m (β ⊗ γ) ≫ (αᵣ (G.obj m) β γ).hom =
        G.map (αᵣ m β γ).hom ≫ δᵣ G (m ⊙ᵣ β) γ ≫ ((δᵣ G m β) ⊵ᵣ γ) := by
      apply δᵣ_associativity
    have ha' : (T.functor.map (δᵣ G m (β ⊗ γ))).app n ≫
        (T.functor.map (αᵣ (G.obj m) β γ).hom).app n =
        (T.functor.map (G.map (αᵣ m β γ).hom)).app n ≫
          (T.functor.map (δᵣ G (m ⊙ᵣ β) γ)).app n ≫
            (T.functor.map ((δᵣ G m β) ⊵ᵣ γ)).app n :=
      map_pentagon (T.functor.flip.obj n) ha
    have h' := pentagon_left (T.pentagon (G.obj m) β γ n) hb ha'
    exact h'
  triangle := fun m n => by
    have hi : (ρᵣ (G.obj m) : (G.obj m) ⊙ᵣ (𝟙_ C) ≅ G.obj m).inv =
        G.map (ρᵣ m : m ⊙ᵣ (𝟙_ C) ≅ m).inv ≫ δᵣ G m (𝟙_ C) := by
      apply δᵣ_unitality_inv
    have ha : δᵣ G m (𝟙_ C) ≫ (ρᵣ (G.obj m) : (G.obj m) ⊙ᵣ (𝟙_ C) ≅ G.obj m).hom =
        G.map (ρᵣ m : m ⊙ᵣ (𝟙_ C) ≅ m).hom := by
      rw [← cancel_epi (G.map (ρᵣ m : m ⊙ᵣ (𝟙_ C) ≅ m).inv), ← Category.assoc, ← hi,
        Iso.inv_hom_id, ← G.map_comp, Iso.inv_hom_id, G.map_id]
    have hb : (T.functor.map (δᵣ G m (𝟙_ C))).app n ≫
        (T.functor.map (ρᵣ (G.obj m) : (G.obj m) ⊙ᵣ (𝟙_ C) ≅ G.obj m).hom).app n =
        (T.functor.map (G.map (ρᵣ m : m ⊙ᵣ (𝟙_ C) ≅ m).hom)).app n := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, ha]
    have h : (T.balancing (G.obj m) (𝟙_ C) n).hom ≫
        (T.functor.obj (G.obj m)).map (λₗ n : (𝟙_ C) ⊙ₗ n ≅ n).hom =
        (T.functor.map (ρᵣ (G.obj m) : (G.obj m) ⊙ᵣ (𝟙_ C) ≅ G.obj m).hom).app n := by
      exact T.triangle (G.obj m) n
    rw [← h, ← Category.assoc] at hb
    exact hb

variable (C) in
/-- The functor `c ↦ c ⊙ₗ x` is left linear, by the associator of the action. -/
@[instance_reducible]
private def actionRightLinear (x : N) : (MonoidalLeftAction.actionRight C x).LeftLinear C :=
  have h₁ : ∀ {c c' : C} (f : c ⟶ c') (d : C), (f ▷ d) ⊵ₗ x ≫ (αₗ c' d x).hom =
      (αₗ c d x).hom ≫ f ⊵ₗ (d ⊙ₗ x) := fun f d => by simp
  have h₂ : ∀ (c : C) {d d' : C} (f : d ⟶ d'), (c ◁ f) ⊵ₗ x ≫ (αₗ c d' x).hom =
      (αₗ c d x).hom ≫ c ⊴ₗ (f ⊵ₗ x) := fun c _ _ f => by simp
  have h₃ : ∀ c c' d : C, (α_ c c' d).hom ⊵ₗ x ≫ (αₗ c (c' ⊗ d) x).hom ≫ c ⊴ₗ (αₗ c' d x).hom =
      (αₗ (c ⊗ c') d x).hom ≫ (αₗ c c' (d ⊙ₗ x)).hom := fun c c' d => by
    exact MonoidalLeftAction.associator_actionHom c c' d x
  have h₄ : ∀ d : C, (λ_ d).hom ⊵ₗ x = (αₗ (𝟙_ C) d x).hom ≫ (λₗ (d ⊙ₗ x)).hom := fun d => by
    exact MonoidalLeftAction.leftUnitor_actionHom d x
  have h₅ : ∀ c c' d : C, (αₗ (c ⊗ c') d x).inv ≫ (α_ c c' d).hom ⊵ₗ x =
      (αₗ c c' (d ⊙ₗ x)).hom ≫ c ⊴ₗ (αₗ c' d x).inv ≫ (αₗ c (c' ⊗ d) x).inv := fun c c' d => by
    have h := h₃ c c' d
    have h' : c ⊴ₗ (αₗ c' d x).hom ≫ c ⊴ₗ (αₗ c' d x).inv = 𝟙 _ :=
      (((MonoidalLeftAction.curriedAction C N).obj c).mapIso (αₗ c' d x)).hom_inv_id
    rw [Iso.inv_comp_eq, ← reassoc_of% h, reassoc_of% h', Iso.hom_inv_id, Category.comp_id]
  have h₆ : ∀ d : C, (λₗ (d ⊙ₗ x)).hom = (αₗ (𝟙_ C) d x).inv ≫ (λ_ d).hom ⊵ₗ x := fun d => by
    rw [h₄, Iso.inv_hom_id_assoc]
  have h₇ : ∀ d : C, (λₗ (d ⊙ₗ x)).inv = (λ_ d).inv ⊵ₗ x ≫ (αₗ (𝟙_ C) d x).hom := fun d => by
    rw [← cancel_mono (λₗ (d ⊙ₗ x)).hom, Category.assoc, ← h₄, Iso.inv_hom_id]
    exact ((MonoidalLeftAction.actionRight C x).mapIso (λ_ d)).inv_hom_id.symm
  { μₗ := fun c d => (αₗ c d x).inv
    δₗ := fun c d => (αₗ c d x).hom
    δₗ_naturality_left := by
      intro c c' f d
      exact h₁ f d
    δₗ_naturality_right := by
      intro c d d' f
      exact h₂ c f
    δₗ_associativity := by
      intro c c' d
      exact (h₃ c c' d).symm
    δₗ_unitality_inv := by
      intro d
      exact h₇ d
    μₗ_naturality_left := by
      intro c c' f d
      exact inv_square (αₗ c d x) (αₗ c' d x) (h₁ f d)
    μₗ_naturality_right := by
      intro c d d' f
      exact inv_square (αₗ c d x) (αₗ c d' x) (h₂ c f)
    μₗ_associativity := by
      intro c c' d
      exact h₅ c c' d
    μₗ_unitality := by
      intro d
      exact h₆ d
    μₗ_comp_δₗ := fun _ _ => Iso.inv_hom_id _
    δₗ_comp_μₗ := fun _ _ => Iso.hom_inv_id _ }

/-- A balanced functor factors through a relative Deligne tensor product. -/
private theorem exists_functor {T : BalancedFunctor k C M N P}
    (hT : IsRelativeDeligneProduct k T) {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    (hQ : ∃ a : Abelian Q, a.toPreadditive = ‹Preadditive Q›) (S : BalancedFunctor k C M N Q) :
    ∃ R : P ⥤ Q, IsRightExactLinear k R ∧
      ∃ ρ : ∀ (m : M) (n : N), R.obj ((T.functor.obj m).obj n) ≅ (S.functor.obj m).obj n,
        (∀ {m m' : M} (f : m ⟶ m') (n : N), R.map ((T.functor.map f).app n) ≫ (ρ m' n).hom =
          (ρ m n).hom ≫ (S.functor.map f).app n) ∧
        (∀ (m : M) {n n' : N} (g : n ⟶ n'), R.map ((T.functor.obj m).map g) ≫ (ρ m n').hom =
          (ρ m n).hom ≫ (S.functor.obj m).map g) ∧
        ∀ (m : M) (β : C) (n : N), R.map (T.balancing m β n).hom ≫ (ρ m (β ⊙ₗ n)).hom =
          (ρ (m ⊙ᵣ β) n).hom ≫ (S.balancing m β n).hom := by
  obtain ⟨aQ, haQ⟩ := hQ
  subst haQ
  have := hT.isEquivalence Q
  obtain ⟨H, ⟨θ⟩⟩ : ∃ H, Nonempty ((T.postcompFunctor Q).obj H ≅ S) :=
    ⟨_, ⟨(T.postcompFunctor Q).objObjPreimageIso S⟩⟩
  have hb : ∀ (t : (T.postcompFunctor Q).obj H ⟶ S) (m : M) (β : C) (n : N),
      (((T.postcompFunctor Q).obj H).balancing m β n).hom ≫ (t.natTrans.app m).app (β ⊙ₗ n) =
        (t.natTrans.app (m ⊙ᵣ β)).app n ≫ (S.balancing m β n).hom := by
    rintro ⟨t, ht⟩ m β n
    exact ht m β n
  refine ⟨H.obj, H.property, fun m n => ⟨(θ.hom.natTrans.app m).app n,
    (θ.inv.natTrans.app m).app n, ?_, ?_⟩, fun {m m'} f n => ?_, fun m {n n'} g => ?_,
    fun m β n => ?_⟩
  · have h := congrArg (fun t : (T.postcompFunctor Q).obj H ⟶ (T.postcompFunctor Q).obj H =>
      (t.natTrans.app m).app n) θ.hom_inv_id
    exact h
  · have h := congrArg (fun t : S ⟶ S => (t.natTrans.app m).app n) θ.inv_hom_id
    exact h
  · have h := congrArg (fun t => NatTrans.app t n) (θ.hom.natTrans.naturality f)
    exact h
  · exact (θ.hom.natTrans.app m).naturality g
  · exact hb θ.hom m β n

/-- Right exact functors on a relative Deligne tensor product are isomorphic if they are so on the
products `m ⊠ n`, compatibly with the balancing. -/
private theorem exists_iso_of_naturality {T : BalancedFunctor k C M N P}
    (hT : IsRelativeDeligneProduct k T) {F G : P ⥤ P} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G)
    (e : ∀ (m : M) (n : N), F.obj ((T.functor.obj m).obj n) ≅ G.obj ((T.functor.obj m).obj n))
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), F.map ((T.functor.map f).app n) ≫ (e m' n).hom =
      (e m n).hom ≫ G.map ((T.functor.map f).app n))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), F.map ((T.functor.obj m).map g) ≫ (e m n').hom =
      (e m n).hom ≫ G.map ((T.functor.obj m).map g))
    (h₃ : ∀ (m : M) (β : C) (n : N), F.map (T.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom =
      (e (m ⊙ᵣ β) n).hom ≫ G.map (T.balancing m β n).hom) :
    Nonempty (F ≅ G) := by
  obtain ⟨aP, haP⟩ := hT.abelian
  subst haP
  have := hT.isEquivalence P
  have hext : ∀ {U V : BalancedFunctor k C M N P} (s t : U ⟶ V),
      (∀ m n, (s.natTrans.app m).app n = (t.natTrans.app m).app n) → s = t := by
    rintro U V ⟨s, hs⟩ ⟨t, ht⟩ h
    obtain rfl : s = t := NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => h m n))
    rfl
  let X : (rightExactLinear k P P).FullSubcategory := ⟨F, hF⟩
  let Y : (rightExactLinear k P P).FullSubcategory := ⟨G, hG⟩
  let a : (T.postcompFunctor P).obj X ⟶ (T.postcompFunctor P).obj Y :=
    ⟨{  app := fun m =>
          { app := fun n => (e m n).hom
            naturality := fun _ _ g => h₂ m g }
        naturality := fun _ _ f => NatTrans.ext (funext fun n => h₁ f n) },
      fun m β n => by
        exact h₃ m β n⟩
  let b : (T.postcompFunctor P).obj Y ⟶ (T.postcompFunctor P).obj X :=
    ⟨{  app := fun m =>
          { app := fun n => (e m n).inv
            naturality := fun n n' g => inv_square (e m n) (e m n') (h₂ m g) }
        naturality := fun m m' f =>
          NatTrans.ext (funext fun n => inv_square (e m n) (e m' n) (h₁ f n)) },
      fun m β n => by
        have h := inv_square (e (m ⊙ᵣ β) n) (e m (β ⊙ₗ n)) (h₃ m β n)
        exact h⟩
  let θ : (T.postcompFunctor P).obj X ≅ (T.postcompFunctor P).obj Y :=
    ⟨a, b, hext _ _ fun m n => by
        change (e m n).hom ≫ (e m n).inv = _
        exact (e m n).hom_inv_id,
      hext _ _ fun m n => by
        change (e m n).inv ≫ (e m n).hom = _
        exact (e m n).inv_hom_id⟩
  exact ⟨(rightExactLinear k P P).ι.mapIso ((T.postcompFunctor P).preimageIso θ)⟩

/-- A relative Deligne tensor product of `M` with a module category free of rank one on `x` is
equivalent to `M` by `m ↦ m ⊠ x`. -/
theorem isEquivalence_flip_obj_of_free {T : BalancedFunctor k C M N P}
    (hT : IsRelativeDeligneProduct k T) (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hMC : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) (x : N)
    [(MonoidalLeftAction.actionRight C x).IsEquivalence] :
    (T.functor.flip.obj x).IsEquivalence := by
  let e := (MonoidalLeftAction.actionRight C x).asEquivalence
  let _ : e.functor.LeftLinear C := actionRightLinear C x
  let _ : e.inverse.LeftLinear C := inverseLeftLinear e
  have hG : IsRightExactLinear k e.inverse := IsRightExactLinear.inverse e (hN.2 x)
  obtain ⟨R, hR, ρ, hρ₁, -, -⟩ :=
    exists_functor hT hM (restrictRight (BalancedFunctor.ofRightAction k C M hMC) e.inverse hG)
  let E := T.functor.flip.obj x
  have hE : IsRightExactLinear k E := T.isRightExactBilinear.2 x
  -- `R` retracts `E`
  let u : e.inverse.obj x ≅ 𝟙_ C :=
    e.inverse.mapIso (λₗ x).symm ≪≫ e.unitIso.symm.app (𝟙_ C)
  let s : E ⋙ R ≅ 𝟭 M := NatIso.ofComponents
    (fun m => ρ m x ≪≫ (MonoidalRightAction.actionLeft C m).mapIso u ≪≫ ρᵣ m)
    fun {m m'} f => by
      have h₁ := hρ₁ f x
      change R.map ((T.functor.map f).app x) ≫ (ρ m' x).hom =
        (ρ m x).hom ≫ f ⊵ᵣ e.inverse.obj x at h₁
      change R.map ((T.functor.map f).app x) ≫ (ρ m' x).hom ≫ m' ⊴ᵣ u.hom ≫ (ρᵣ m').hom =
        ((ρ m x).hom ≫ m ⊴ᵣ u.hom ≫ (ρᵣ m).hom) ≫ f
      refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
        (Category.assoc _ _ _)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg ((ρ m x).hom ≫ ·) ?_
      change f ⊵ᵣ e.inverse.obj x ≫ m' ⊴ᵣ u.hom ≫ (ρᵣ m').hom =
        (m ⊴ᵣ u.hom ≫ (ρᵣ m).hom) ≫ f
      rw [← MonoidalRightAction.action_exchange_assoc]
      simp
  -- `E` retracts `R`
  obtain ⟨τ⟩ : Nonempty (E ⋙ R ⋙ E ≅ E) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s E ≪≫ E.leftUnitor⟩
  have hRE : IsRightExactLinear k (R ⋙ E) := hR.comp hE
  obtain ⟨φ⟩ : Nonempty (R ⋙ E ≅ 𝟭 P) := by
    obtain ⟨aP, haP⟩ := hT.abelian
    subst haP
    have := hT.isEquivalence P
    let H : (rightExactLinear k P P).FullSubcategory := ⟨R ⋙ E, hRE⟩
    let I : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
    obtain ⟨θ, hθ⟩ := exists_balanced_hom_of_free ((T.postcompFunctor P).obj H)
      ((T.postcompFunctor P).obj I) x τ.hom
    obtain ⟨θ', hθ'⟩ := exists_balanced_hom_of_free ((T.postcompFunctor P).obj I)
      ((T.postcompFunctor P).obj H) x τ.inv
    let θI : (T.postcompFunctor P).obj H ≅ (T.postcompFunctor P).obj I :=
      ⟨θ, θ', balanced_hom_ext_of_free x fun m => by
          change (θ.natTrans.app m).app x ≫ (θ'.natTrans.app m).app x = _
          rw [hθ, hθ']
          exact τ.hom_inv_id_app m,
        balanced_hom_ext_of_free x fun m => by
          change (θ'.natTrans.app m).app x ≫ (θ.natTrans.app m).app x = _
          rw [hθ, hθ']
          exact τ.inv_hom_id_app m⟩
    exact ⟨(rightExactLinear k P P).ι.mapIso ((T.postcompFunctor P).preimageIso θI)⟩
  exact (CategoryTheory.Equivalence.mk E R s.symm φ).isEquivalence_functor

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction in
/-- A relative Deligne tensor product of a module category free of rank one on `y` with `N` is
equivalent to `N` by `n ↦ y ⊠ n`. -/
theorem isEquivalence_obj_of_free {T : BalancedFunctor k C M N P}
    (hT : IsRelativeDeligneProduct k T) (hN' : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›)
    (hMC : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) (y : M)
    [(MonoidalRightAction.actionLeft C y).IsEquivalence] :
    (T.functor.obj y).IsEquivalence := by
  let e := (MonoidalRightAction.actionLeft C y).asEquivalence
  let _ : e.functor.RightLinear C := BalancedFunctor.ofRightAction.rightLinear k C M hMC y
  let _ : e.functor.LeftLinear Cᴹᵒᵖ := leftLinearMopOfRightLinear e.functor
  let _ : e.inverse.LeftLinear Cᴹᵒᵖ := inverseLeftLinear e
  let _ : e.inverse.RightLinear C := rightLinearOfLeftLinearMop e.inverse
  have hG : IsRightExactLinear k e.inverse := IsRightExactLinear.inverse e (hMC.2 y)
  obtain ⟨R, hR, ρ, hρ₁, hρ₂, hρ₃⟩ :=
    exists_functor hT hN' (restrictLeft (BalancedFunctor.ofLeftAction k C N hN) e.inverse hG)
  let E := T.functor.obj y
  have hE : IsRightExactLinear k E := T.isRightExactBilinear.1 y
  let u : e.inverse.obj y ≅ 𝟙_ C :=
    e.inverse.mapIso (ρᵣ y).symm ≪≫ e.unitIso.symm.app (𝟙_ C)
  let s : E ⋙ R ≅ 𝟭 N := NatIso.ofComponents
    (fun n => ρ y n ≪≫ (MonoidalLeftAction.actionRight C n).mapIso u ≪≫ λₗ n)
    fun {n n'} g => by
      have h₂ := hρ₂ y g
      refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans
        (Category.assoc _ _ _)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg ((ρ y n).hom ≫ ·) ?_
      change e.inverse.obj y ⊴ₗ g ≫ u.hom ⊵ₗ n' ≫ (λₗ n').hom =
        (u.hom ⊵ₗ n ≫ (λₗ n).hom) ≫ g
      rw [MonoidalLeftAction.action_exchange_assoc]
      simp
  -- the comparison `y ⊠ (G m ⊙ₗ n) ≅ m ⊠ n`
  let c : ∀ (m : M) (n : N), (T.functor.obj y).obj (e.inverse.obj m ⊙ₗ n) ≅
      (T.functor.obj m).obj n := fun m n =>
    (T.balancing y (e.inverse.obj m) n).symm ≪≫ (T.functor.mapIso (e.counitIso.app m)).app n
  -- the comparison is natural and compatible with the balancing, for any counit
  have key₁ : ∀ {g g' : C} {a a' : M} (p : g ⟶ g') (q : y ⊙ᵣ g ⟶ a) (q' : y ⊙ᵣ g' ⟶ a')
      (f : a ⟶ a') (n : N), y ⊴ᵣ p ≫ q' = q ≫ f →
        (T.functor.obj y).map (p ⊵ₗ n) ≫ (T.balancing y g' n).inv ≫ (T.functor.map q').app n =
          ((T.balancing y g n).inv ≫ (T.functor.map q).app n) ≫ (T.functor.map f).app n := by
    intro g g' a a' p q q' f n h
    have hb := T.balancing_naturality (𝟙 y) p (𝟙 n)
    simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hb
    rw [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← h, Functor.map_comp,
      NatTrans.comp_app, ← cancel_epi (T.balancing y g n).hom,
      Iso.hom_inv_id_assoc, ← reassoc_of% hb, Iso.hom_inv_id_assoc]
  have key₂ : ∀ {g : C} {a : M} (q : y ⊙ᵣ g ⟶ a) {n n' : N} (f : n ⟶ n'),
      (T.functor.obj y).map (g ⊴ₗ f) ≫ (T.balancing y g n').inv ≫ (T.functor.map q).app n' =
        ((T.balancing y g n).inv ≫ (T.functor.map q).app n) ≫ (T.functor.obj a).map f := by
    intro g a q n n' f
    have hb := T.balancing_naturality (𝟙 y) (𝟙 g) f
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
      MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hb
    rw [Category.assoc, ← NatTrans.naturality, ← cancel_epi (T.balancing y g n).hom,
      Iso.hom_inv_id_assoc, ← reassoc_of% hb, Iso.hom_inv_id_assoc]
  have key₃ : ∀ {g g' β : C} {a : M} (q : y ⊙ᵣ g ⟶ a) (q' : y ⊙ᵣ g' ⟶ a ⊙ᵣ β) (d : g' ⟶ g ⊗ β)
      (n : N), y ⊴ᵣ d ≫ (αᵣ y g β).hom ≫ q ⊵ᵣ β = q' →
        (T.functor.obj y).map (d ⊵ₗ n ≫ (αₗ g β n).hom) ≫
            (T.balancing y g (β ⊙ₗ n)).inv ≫ (T.functor.map q).app (β ⊙ₗ n) =
          ((T.balancing y g' n).inv ≫ (T.functor.map q').app n) ≫
            (T.balancing a β n).hom := by
    intro g g' β a q q' d n h
    have hb₁ := T.balancing_naturality (𝟙 y) d (𝟙 n)
    have hb₂ := T.balancing_naturality q (𝟙 β) (𝟙 n)
    simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_id,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
      at hb₁ hb₂
    rw [Category.assoc, ← cancel_epi (T.balancing y g' n).hom,
      Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc, ← reassoc_of% hb₁,
      ← reassoc_of% (T.pentagon y g β n), Iso.hom_inv_id_assoc, ← hb₂, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, h]
  -- pushing an equation under `E` in front of the comparison
  have push : ∀ {a a' : P} {b b' : N} {z z' : P} (p : a ⟶ a') (r : R.obj a ⟶ b)
      (r' : R.obj a' ⟶ b') (t : b ⟶ b') (c₁ : E.obj b ⟶ z) (c₂ : E.obj b' ⟶ z') (f : z ⟶ z'),
      R.map p ≫ r' = r ≫ t → E.map t ≫ c₂ = c₁ ≫ f →
        E.map (R.map p) ≫ E.map r' ≫ c₂ = (E.map r ≫ c₁) ≫ f := by
    intro a a' b b' z z' p r r' t c₁ c₂ f h h'
    rw [← E.map_comp_assoc, h, E.map_comp, Category.assoc, h', Category.assoc]
  obtain ⟨φ⟩ := exists_iso_of_naturality hT (hR.comp hE) isRightExactLinear_id
    (fun m n => E.mapIso (ρ m n) ≪≫ c m n)
    (fun {m m'} f n => push _ (ρ m n).hom (ρ m' n).hom _ (c m n).hom (c m' n).hom
      ((T.functor.map f).app n) (hρ₁ f n)
      (key₁ (e.inverse.map f) (e.counit.app m) (e.counit.app m') f n (e.counit.naturality f)))
    (fun m {n n'} g => push _ (ρ m n).hom (ρ m n').hom _ (c m n).hom (c m n').hom
      ((T.functor.obj m).map g) (hρ₂ m g) (key₂ (e.counit.app m) g))
    (fun m β n => push _ (ρ (m ⊙ᵣ β) n).hom (ρ m (β ⊙ₗ n)).hom _ (c (m ⊙ᵣ β) n).hom
      (c m (β ⊙ₗ n)).hom (T.balancing m β n).hom (hρ₃ m β n)
      (key₃ (e.counit.app m) (e.counit.app (m ⊙ᵣ β)) (δᵣ e.inverse m β) n
        (map_δₗ_inverse_comp_counit e (MonoidalOpposite.mop β) m)))
  exact (CategoryTheory.Equivalence.mk E R s.symm φ).isEquivalence_functor

end FusionFieldTheory.Dualizable
