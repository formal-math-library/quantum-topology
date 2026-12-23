/-
Lifting the orbit functor of a monoidal action to the Drinfeld centre.
-/
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.HigherFusion.FusionTwo.MultiplicationBraiding
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The central structure of the orbit of the unit

Let `act : E × N ⥤ N` be a monoidal functor with `act (𝟙, h) ≅ h` monoidally, and let
`j : act (γ, 𝟙) ≅ G γ` monoidally for a monoidal functor `G : E ⥤ N`. The commutations of
`(γ, 𝟙)` with `(𝟙, h)` in `E × N` give half-braidings of the values of `G`, so that `G` lifts to
the Drinfeld centre of `N`. When the braiding of `E` comes from a multiplication `Ψ` and
`act (γ, G δ) ≅ G (Ψ (γ, δ))` monoidally, the lift is braided.

## Main results

* `HigherFusion.Reduction.centralHalfBraiding`: the half-braidings.
* `HigherFusion.Reduction.exists_braided_lift`: the braided lift.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability.ThreeCells

noncomputable section

namespace HigherFusion.Reduction

/-- The images of commutations under a composite are the images of the images. -/
theorem mappedCommutation_comp {P : Type*} [Category P] [MonoidalCategory P] {D : Type*}
    [Category D] [MonoidalCategory D] {D' : Type*} [Category D'] [MonoidalCategory D']
    (F : P ⥤ D) [F.Monoidal] (G : D ⥤ D') [G.Monoidal] {p q : P} (s : p ⊗ q ≅ q ⊗ p) :
    (mappedCommutation (F ⋙ G) s).hom = (mappedCommutation G (mappedCommutation F s)).hom := by
  simp [mappedCommutation]

/-- The images of commutations under monoidally isomorphic functors correspond. -/
theorem mappedCommutation_natIso {P : Type*} [Category P] [MonoidalCategory P] {D : Type*}
    [Category D] [MonoidalCategory D] (F F' : P ⥤ D) [F.Monoidal] [F'.Monoidal]
    (i : ∀ p, F.obj p ≅ F'.obj p)
    (hi : ∀ {p q : P} (f : p ⟶ q), F.map f ≫ (i q).hom = (i p).hom ≫ F'.map f)
    (him : ∀ p q, μ F p q ≫ (i (p ⊗ q)).hom = ((i p).hom ⊗ₘ (i q).hom) ≫ μ F' p q)
    {p q : P} (s : p ⊗ q ≅ q ⊗ p) :
    ((i p).hom ⊗ₘ (i q).hom) ≫ (mappedCommutation F' s).hom =
      (mappedCommutation F s).hom ≫ ((i q).hom ⊗ₘ (i p).hom) := by
  simp only [mappedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [← reassoc_of% (him p q), ← reassoc_of% (hi s.hom)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← cancel_epi (μ F q p), reassoc_of% (him q p)]
  simp

/-- An invertible endomorphism of the unit that is multiplicative is the identity. -/
theorem eq_id_of_tensor {D : Type*} [Category D] [MonoidalCategory D] (t : 𝟙_ D ⟶ 𝟙_ D)
    [IsIso t] (h : (t ⊗ₘ t) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ t) : t = 𝟙 _ := by
  rw [← cancel_epi t, ← cancel_epi (λ_ (𝟙_ D)).hom, Category.comp_id, ← h, tensorHom_def,
    Category.assoc, leftUnitor_naturality, MonoidalCategory.unitors_equal,
    rightUnitor_naturality_assoc]

/-- The image of the commutation of an object with the unit, by the unitors. -/
theorem mappedCommutation_unit {P : Type*} [Category P] [MonoidalCategory P] {D : Type*}
    [Category D] [MonoidalCategory D] (F : P ⥤ D) [F.Monoidal] (q : P) :
    (mappedCommutation F (λ_ q ≪≫ (ρ_ q).symm)).hom =
      η F ▷ F.obj q ≫ (λ_ (F.obj q)).hom ≫ (ρ_ (F.obj q)).inv ≫ F.obj q ◁ ε F := by
  simp [mappedCommutation]

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {N : Type u₂} [Category.{v₂} N]
  [MonoidalCategory N] (act : E × N ⥤ N) [act.Monoidal] (G : E ⥤ N) [G.Monoidal]
  (u : ∀ h, act.obj (𝟙_ E, h) ≅ h) (j : ∀ γ, act.obj (γ, 𝟙_ N) ≅ G.obj γ)

/-- The commutation of `(γ, 𝟙)` with `(𝟙, h)` in a product. -/
def crossCommutation (γ : E) (h : N) :
    ((γ, 𝟙_ N) : E × N) ⊗ ((𝟙_ E, h) : E × N) ≅ ((𝟙_ E, h) : E × N) ⊗ ((γ, 𝟙_ N) : E × N) :=
  Iso.prod (ρ_ γ ≪≫ (λ_ γ).symm) (λ_ h ≪≫ (ρ_ h).symm)

/-- The image of that commutation, read at `G γ` and `h`. -/
def centralSwap (γ : E) (h : N) : G.obj γ ⊗ h ≅ h ⊗ G.obj γ :=
  (tensorIso (j γ) (u h)).symm ≪≫ mappedCommutation act (crossCommutation γ h) ≪≫
    tensorIso (u h) (j γ)

omit [G.Monoidal] in
/-- The swap, solved. -/
theorem centralSwap_hom (γ : E) (h : N) : (centralSwap act G u j γ h).hom =
    ((j γ).inv ⊗ₘ (u h).inv) ≫ (mappedCommutation act (crossCommutation γ h)).hom ≫
      ((u h).hom ⊗ₘ (j γ).hom) :=
  rfl

variable (hu : ∀ {h h' : N} (g : h ⟶ h'),
    act.map (Prod.mkHom (𝟙 (𝟙_ E)) g) ≫ (u h').hom = (u h).hom ≫ g)
  (hum : ∀ h h', μ act (𝟙_ E, h) (𝟙_ E, h') ≫
    act.map (Prod.mkHom (λ_ (𝟙_ E)).hom (𝟙 (h ⊗ h'))) ≫ (u (h ⊗ h')).hom =
      (u h).hom ⊗ₘ (u h').hom)
  (hj : ∀ {γ γ' : E} (f : γ ⟶ γ'),
    act.map (Prod.mkHom f (𝟙 (𝟙_ N))) ≫ (j γ').hom = (j γ).hom ≫ G.map f)
  (hjm : ∀ γ γ', μ act (γ, 𝟙_ N) (γ', 𝟙_ N) ≫
    act.map (Prod.mkHom (𝟙 (γ ⊗ γ')) (λ_ (𝟙_ N)).hom) ≫ (j (γ ⊗ γ')).hom =
      ((j γ).hom ⊗ₘ (j γ').hom) ≫ μ G γ γ')

omit [G.Monoidal] in
include hu hj in
/-- The swap is natural in both variables. -/
theorem centralSwap_naturality {γ γ' : E} (f : γ ⟶ γ') {h h' : N} (g : h ⟶ h') :
    (G.map f ⊗ₘ g) ≫ (centralSwap act G u j γ' h').hom =
      (centralSwap act G u j γ h).hom ≫ (g ⊗ₘ G.map f) := by
  have hn : (act.map (Prod.mkHom f (𝟙 _)) ⊗ₘ act.map (Prod.mkHom (𝟙 _) g)) ≫
      (mappedCommutation act (crossCommutation γ' h')).hom =
      (mappedCommutation act (crossCommutation γ h)).hom ≫
        (act.map (Prod.mkHom (𝟙 _) g) ⊗ₘ act.map (Prod.mkHom f (𝟙 _))) := by
    refine mappedCommutation_naturality act _ _ ?_
    ext <;> simp [crossCommutation]
  rw [centralSwap_hom, centralSwap_hom, ← cancel_epi ((j γ).hom ⊗ₘ (u h).hom),
    tensorHom_comp_tensorHom_assoc, ← hj f, ← hu g, ← tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc ((j γ').hom), Iso.hom_inv_id, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp, reassoc_of% hn, tensorHom_comp_tensorHom, hu g, hj f]
  simp

omit [G.Monoidal] in
include hum in
/-- The swap is monoidal in the second variable. -/
theorem centralSwap_tensor_right (γ : E) (h h' : N) :
    (α_ (G.obj γ) h h').hom ≫ (centralSwap act G u j γ (h ⊗ h')).hom ≫
        (α_ h h' (G.obj γ)).hom =
      (centralSwap act G u j γ h).hom ▷ h' ≫ (α_ h (G.obj γ) h').hom ≫
        h ◁ (centralSwap act G u j γ h').hom :=
  Multiplication.hexagon_forward_transport (j γ) (u h) (u h') (u (h ⊗ h'))
    (μ act _ _ ≫ act.map (Prod.mkHom (λ_ (𝟙_ E)).hom (𝟙 (h ⊗ h'))))
    ((Category.assoc _ _ _).trans (hum h h')) _ _ _
    (mappedCommutation_tensor_right act (p := (γ, 𝟙_ N)) (q := (𝟙_ E, h)) (r := (𝟙_ E, h'))
      (t := (𝟙_ E, h ⊗ h')) (Prod.mkHom (λ_ (𝟙_ E)).hom (𝟙 (h ⊗ h')))
      (s₁ := crossCommutation γ h) (s₂ := crossCommutation γ h')
      (s := crossCommutation γ (h ⊗ h'))
      (by ext <;> (simp [crossCommutation]; try monoidal)))

/-- The half-braiding of `G γ`. -/
def centralHalfBraiding (γ : E) : HalfBraiding (G.obj γ) where
  β := centralSwap act G u j γ
  monoidal h h' := by
    rw [← cancel_epi (α_ (G.obj γ) h h').hom, ← cancel_mono (α_ h h' (G.obj γ)).hom,
      Category.assoc, centralSwap_tensor_right act G u j hum]
    simp
  naturality {h h'} g := by
    have hn := centralSwap_naturality act G u j hu hj (𝟙 γ) g
    rw [G.map_id, id_tensorHom, tensorHom_id] at hn
    exact hn

omit [G.Monoidal] in
include hu hj in
/-- The images of morphisms commute with the half-braidings. -/
theorem map_centralSwap {γ γ' : E} (f : γ ⟶ γ') (h : N) :
    G.map f ▷ h ≫ (centralSwap act G u j γ' h).hom =
      (centralSwap act G u j γ h).hom ≫ h ◁ G.map f := by
  have hn := centralSwap_naturality act G u j hu hj f (𝟙 h)
  rwa [tensorHom_id, id_tensorHom] at hn

include hj hjm in
/-- The comparison of the unit is the unit map of `G`. -/
theorem ε_comp_comparison : ε act ≫ (j (𝟙_ E)).hom = ε G := by
  have ht : ε act ≫ (j (𝟙_ E)).hom ≫ η G = 𝟙 _ := by
    have : IsIso (ε act ≫ (j (𝟙_ E)).hom ≫ η G) := by infer_instance
    refine eq_id_of_tensor _ ?_
    rw [← cancel_mono (ε G)]
    have e := hjm (𝟙_ E) (𝟙_ E)
    have hl := Functor.LaxMonoidal.left_unitality act ((𝟙_ E, 𝟙_ N) : E × N)
    have e' : μ act (𝟙_ E, 𝟙_ N) (𝟙_ E, 𝟙_ N) ≫
        act.map (Prod.mkHom (λ_ (𝟙_ E)).hom (λ_ (𝟙_ N)).hom) ≫ (j (𝟙_ E)).hom =
        ((j (𝟙_ E)).hom ⊗ₘ (j (𝟙_ E)).hom) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ E)).hom := by
      rw [← reassoc_of% e, ← hj, ← act.map_comp_assoc]
      congr 2
      congr 1
      ext <;> simp
    have e'' : (ε act ⊗ₘ ε act) ≫ μ act (𝟙_ E, 𝟙_ N) (𝟙_ E, 𝟙_ N) ≫
        act.map (Prod.mkHom (λ_ (𝟙_ E)).hom (λ_ (𝟙_ N)).hom) = (λ_ (𝟙_ N)).hom ≫ ε act := by
      rw [tensorHom_def', Category.assoc]
      refine (congrArg (_ ≫ ·) hl.symm).trans ?_
      exact leftUnitor_naturality _
    have hG : (ε G ⊗ₘ ε G) ≫ μ G (𝟙_ E) (𝟙_ E) ≫ G.map (λ_ (𝟙_ E)).hom =
        (λ_ (𝟙_ N)).hom ≫ ε G := by
      rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality G]
      exact leftUnitor_naturality _
    calc _ = ((ε act ≫ (j (𝟙_ E)).hom ≫ η G) ⊗ₘ (ε act ≫ (j (𝟙_ E)).hom ≫ η G)) ≫
          ((ε G ⊗ₘ ε G) ≫ μ G (𝟙_ E) (𝟙_ E) ≫ G.map (λ_ (𝟙_ E)).hom) := by
          rw [hG, Category.assoc]
      _ = (ε act ⊗ₘ ε act) ≫ (((j (𝟙_ E)).hom ⊗ₘ (j (𝟙_ E)).hom) ≫ μ G _ _ ≫
          G.map (λ_ (𝟙_ E)).hom) := by
          rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
          simp [Category.assoc]
      _ = _ := by
          rw [← e', reassoc_of% e'']
          simp [Category.assoc]
  rw [← cancel_mono (η G), Category.assoc, ht, Functor.Monoidal.ε_η]

include hj hjm in
/-- The half-braiding of the unit is that of the unit of the centre. -/
theorem ε_centralSwap (h : N) :
    ε G ▷ h ≫ (centralSwap act G u j (𝟙_ E) h).hom =
      ((λ_ h).hom ≫ (ρ_ h).inv) ≫ h ◁ ε G := by
  rw [← ε_comp_comparison act G j hj hjm, centralSwap_hom, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  have hs : crossCommutation (N := N) (𝟙_ E) h =
      λ_ ((𝟙_ E, h) : E × N) ≪≫ (ρ_ ((𝟙_ E, h) : E × N)).symm :=
    Iso.ext (by ext <;> simp [crossCommutation, MonoidalCategory.unitors_equal,
      MonoidalCategory.unitors_inv_equal])
  have hc : (mappedCommutation act (crossCommutation (N := N) (𝟙_ E) h)).hom =
      η act ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ _ ◁ ε act := by
    rw [hs]
    exact mappedCommutation_unit act _
  rw [hc, tensorHom_def ((j _).inv), tensorHom_def' ((u h).hom)]
  simp only [Category.assoc]
  rw [hom_inv_whiskerRight_assoc, whisker_exchange_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc,
    leftUnitor_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whisker_exchange, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp]

include hjm in
/-- The swap is monoidal in the first variable. -/
theorem μ_centralSwap (γ γ' : E) (h : N) :
    μ G γ γ' ▷ h ≫ (centralSwap act G u j (γ ⊗ γ') h).hom =
      ((α_ (G.obj γ) (G.obj γ') h).hom ≫ G.obj γ ◁ (centralSwap act G u j γ' h).hom ≫
        (α_ (G.obj γ) h (G.obj γ')).inv ≫ (centralSwap act G u j γ h).hom ▷ G.obj γ' ≫
          (α_ h (G.obj γ) (G.obj γ')).hom) ≫ h ◁ μ G γ γ' := by
  let m : act.obj (γ ⊗ γ', 𝟙_ N) ≅ G.obj γ ⊗ G.obj γ' :=
    j (γ ⊗ γ') ≪≫ (Functor.Monoidal.μIso G γ γ').symm
  have key := Multiplication.hexagon_reverse_transport (j γ) (j γ') (u h) m
    (μ act _ _ ≫ act.map (Prod.mkHom (𝟙 (γ ⊗ γ')) (λ_ (𝟙_ N)).hom))
    (by simp [m, reassoc_of% (hjm γ γ')]) _ _ _
    (mappedCommutation_tensor_left act (p := (γ, 𝟙_ N)) (q := (γ', 𝟙_ N)) (r := (𝟙_ E, h))
      (t := (γ ⊗ γ', 𝟙_ N)) (Prod.mkHom (𝟙 (γ ⊗ γ')) (λ_ (𝟙_ N)).hom)
      (s₁ := crossCommutation γ h) (s₂ := crossCommutation γ' h)
      (s := crossCommutation (γ ⊗ γ') h)
      (by ext <;> (simp [crossCommutation]; try monoidal)))
  have hm : (m.inv ⊗ₘ (u h).inv) ≫
      (mappedCommutation act (crossCommutation (γ ⊗ γ') h)).hom ≫ ((u h).hom ⊗ₘ m.hom) =
      μ G γ γ' ▷ h ≫ (centralSwap act G u j (γ ⊗ γ') h).hom ≫ h ◁ δ G γ γ' := by
    simp [m, centralSwap_hom, tensorHom_def]
  rw [hm, ← centralSwap_hom, ← centralSwap_hom] at key
  rw [← cancel_mono (h ◁ δ G γ γ'), ← cancel_epi (α_ (G.obj γ) (G.obj γ') h).inv,
    ← cancel_mono (α_ h (G.obj γ) (G.obj γ')).inv]
  simp only [Category.assoc] at key ⊢
  rw [key]
  simp

omit [G.Monoidal] in
/-- An object of the centre whose half-braiding at `act (γ, 𝟙)` inverts the image of the
commutation inverts the swap. -/
theorem centralSwap_comp_halfBraiding (γ : E) (L : Center N)
    (h : act.obj (γ, 𝟙_ N) ◁ (u L.1).inv ≫
      (mappedCommutation act (crossCommutation γ L.1)).hom ≫
        (u L.1).hom ▷ act.obj (γ, 𝟙_ N) ≫ (L.2.β (act.obj (γ, 𝟙_ N))).hom = 𝟙 _) :
    (centralSwap act G u j γ L.1).hom ≫ (L.2.β (G.obj γ)).hom = 𝟙 _ := by
  rw [centralSwap_hom, tensorHom_def ((j γ).inv), tensorHom_def ((u L.1).hom)]
  simp only [Category.assoc]
  rw [L.2.naturality (j γ).hom, reassoc_of% h, inv_hom_whiskerRight]

/-- The orbit functor in the Drinfeld centre. -/
def centralFunctor : E ⥤ Center N :=
  Center.liftFunctor G (centralHalfBraiding act G u j hu hum hj) (map_centralSwap act G u j hu hj)

/-- The orbit functor in the Drinfeld centre is monoidal. -/
@[instance_reducible]
def centralFunctorMonoidal : (centralFunctor act G u j hu hum hj).Monoidal :=
  Center.liftFunctorMonoidal G (centralHalfBraiding act G u j hu hum hj)
    (map_centralSwap act G u j hu hj) (ε_centralSwap act G u j hj hjm)
    (μ_centralSwap act G u j hjm)

section Braided

variable (Ψ : E × E ⥤ E) [Ψ.Monoidal] (l : ∀ A, Ψ.obj (A, 𝟙_ E) ≅ A)
  (r : ∀ B, Ψ.obj (𝟙_ E, B) ≅ B)
  (hl : ∀ {A A' : E} (f : A ⟶ A'),
    Ψ.map (Prod.mkHom f (𝟙 (𝟙_ E))) ≫ (l A').hom = (l A).hom ≫ f)
  (hlm : ∀ A A', μ Ψ (A, 𝟙_ E) (A', 𝟙_ E) ≫
    Ψ.map (Prod.mkHom (𝟙 (A ⊗ A')) (λ_ (𝟙_ E)).hom) ≫ (l (A ⊗ A')).hom =
      (l A).hom ⊗ₘ (l A').hom)
  (θ : ∀ p : E × E, act.obj (p.1, G.obj p.2) ≅ G.obj (Ψ.obj p))
  (hθ : ∀ {p q : E × E} (f : p ⟶ q),
    act.map (Prod.mkHom f.1 (G.map f.2)) ≫ (θ q).hom = (θ p).hom ≫ G.map (Ψ.map f))
  (hθm : ∀ p q : E × E, μ act (p.1, G.obj p.2) (q.1, G.obj q.2) ≫
    act.map (Prod.mkHom (𝟙 (p.1 ⊗ q.1)) (μ G p.2 q.2)) ≫ (θ (p ⊗ q)).hom =
      ((θ p).hom ⊗ₘ (θ q).hom) ≫ μ G (Ψ.obj p) (Ψ.obj q) ≫ G.map (μ Ψ p q))

/-- The comparison `act (γ, 𝟙) ≅ G γ` through the multiplication. -/
def orbitIso (γ : E) : act.obj (γ, 𝟙_ N) ≅ G.obj γ :=
  act.mapIso (Iso.prod (Iso.refl γ) (Functor.Monoidal.εIso G)) ≪≫ θ (γ, 𝟙_ E) ≪≫
    G.mapIso (l γ)

omit [act.Monoidal] [Ψ.Monoidal] in
/-- The comparison, spelt out. -/
theorem orbitIso_hom (γ : E) : (orbitIso act G Ψ l θ γ).hom =
    act.map (Prod.mkHom (𝟙 γ) (ε G)) ≫ (θ (γ, 𝟙_ E)).hom ≫ G.map (l γ).hom :=
  rfl

omit [act.Monoidal] [Ψ.Monoidal] in
include hl hθ in
/-- The comparison is natural. -/
theorem orbitIso_naturality {γ γ' : E} (f : γ ⟶ γ') :
    act.map (Prod.mkHom f (𝟙 (𝟙_ N))) ≫ (orbitIso act G Ψ l θ γ').hom =
      (orbitIso act G Ψ l θ γ).hom ≫ G.map f := by
  simp only [orbitIso_hom, Category.assoc, ← G.map_comp, ← hl]
  rw [G.map_comp, ← reassoc_of% (hθ (p := (γ, 𝟙_ E)) (q := (γ', 𝟙_ E)) (Prod.mkHom f (𝟙 _))),
    ← act.map_comp_assoc, ← act.map_comp_assoc]
  congr 2
  ext <;> simp

include hlm hθ hθm in
/-- The comparison is monoidal. -/
theorem orbitIso_tensor (γ γ' : E) : μ act (γ, 𝟙_ N) (γ', 𝟙_ N) ≫
    act.map (Prod.mkHom (𝟙 (γ ⊗ γ')) (λ_ (𝟙_ N)).hom) ≫
      (orbitIso act G Ψ l θ (γ ⊗ γ')).hom =
    ((orbitIso act G Ψ l θ γ).hom ⊗ₘ (orbitIso act G Ψ l θ γ').hom) ≫ μ G γ γ' := by
  simp only [orbitIso_hom]
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
    μ_natural G, ← hlm, G.map_comp, G.map_comp,
    ← reassoc_of% (hθm (γ, 𝟙_ E) (γ', 𝟙_ E)), μ_natural_assoc act,
    ← reassoc_of% (hθ (p := ((γ, 𝟙_ E) : E × E) ⊗ (γ', 𝟙_ E)) (q := (γ ⊗ γ', 𝟙_ E))
      (Prod.mkHom (𝟙 (γ ⊗ γ')) (λ_ (𝟙_ E)).hom))]
  simp only [← act.map_comp_assoc]
  congr 3
  ext
  · simp
  · simp only [prod_comp_snd, prodMonoidal_tensorHom, Prod.mkHom]
    rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality G]
    exact (leftUnitor_naturality _).symm

variable [BraidedCategory E]
  (hβ : ∀ A B : E, ((l A).hom ⊗ₘ (r B).hom) ≫ (β_ A B).hom =
    (mappedCommutation Ψ (sectionCommutation A B)).hom ≫ ((r B).hom ⊗ₘ (l A).hom))

include hu hl hθ hθm hβ in
/-- The image of the braiding is the swap. -/
theorem μ_map_braiding (γ δ' : E) :
    μ G γ δ' ≫ G.map (β_ γ δ').hom =
      (centralSwap act G u (orbitIso act G Ψ l θ) γ (G.obj δ')).hom ≫ μ G δ' γ := by
  let r' : act.obj (𝟙_ E, G.obj δ') ≅ G.obj δ' := θ (𝟙_ E, δ') ≪≫ G.mapIso (r δ')
  let a : G.obj δ' ≅ G.obj δ' := (u (G.obj δ')).symm ≪≫ r'
  have h₁ : (G.map (l γ).hom ⊗ₘ G.map (r δ').hom) ≫ (mappedCommutation G (β_ γ δ')).hom =
      (mappedCommutation G (mappedCommutation Ψ (sectionCommutation γ δ'))).hom ≫
        (G.map (r δ').hom ⊗ₘ G.map (l γ).hom) :=
    mappedCommutation_naturality G _ _ (hβ γ δ')
  have h₂ := mappedCommutation_natIso (Functor.prod (𝟭 E) G ⋙ act) (Ψ ⋙ G) θ
    (fun f => hθ f) (fun p q => (Category.assoc _ _ _).trans (hθm p q)) (sectionCommutation γ δ')
  rw [mappedCommutation_comp, mappedCommutation_comp] at h₂
  have h₃ : (act.map (Prod.mkHom (𝟙 γ) (ε G)) ⊗ₘ
        act.map (Prod.mkHom (𝟙 (𝟙_ E)) (𝟙 (G.obj δ')))) ≫
      (mappedCommutation act
        (mappedCommutation (Functor.prod (𝟭 E) G) (sectionCommutation γ δ'))).hom =
      (mappedCommutation act (crossCommutation γ (G.obj δ'))).hom ≫
        (act.map (Prod.mkHom (𝟙 (𝟙_ E)) (𝟙 (G.obj δ'))) ⊗ₘ
          act.map (Prod.mkHom (𝟙 γ) (ε G))) := by
    refine mappedCommutation_naturality act _ _ ?_
    refine Prod.ext ?_ ?_
    · simp [mappedCommutation, sectionCommutation, crossCommutation]
    · change (ε G ⊗ₘ 𝟙 (G.obj δ')) ≫ (mappedCommutation G (λ_ δ' ≪≫ (ρ_ δ').symm)).hom =
        ((λ_ (G.obj δ')).hom ≫ (ρ_ (G.obj δ')).inv) ≫ (𝟙 (G.obj δ') ⊗ₘ ε G)
      rw [mappedCommutation_unit, tensorHom_id, id_tensorHom,
        Functor.Monoidal.whiskerRight_ε_η_assoc, Category.assoc]
  have hr : r'.hom = (u (G.obj δ')).hom ≫ a.hom := by simp [a]
  have e : ((orbitIso act G Ψ l θ γ).hom ⊗ₘ r'.hom) ≫ (mappedCommutation G (β_ γ δ')).hom =
      (mappedCommutation act (crossCommutation γ (G.obj δ'))).hom ≫
        (r'.hom ⊗ₘ (orbitIso act G Ψ l θ γ).hom) := by
    have hi : act.map (Prod.mkHom (𝟙 (𝟙_ E)) (𝟙 (G.obj δ'))) = 𝟙 _ := act.map_id _
    rw [hi] at h₃
    have hh : (orbitIso act G Ψ l θ γ).hom ⊗ₘ r'.hom =
        (act.map (Prod.mkHom (𝟙 γ) (ε G)) ⊗ₘ 𝟙 _) ≫ ((θ (γ, 𝟙_ E)).hom ⊗ₘ (θ (𝟙_ E, δ')).hom) ≫
          (G.map (l γ).hom ⊗ₘ G.map (r δ').hom) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      rfl
    rw [hh, Category.assoc, Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rfl
  have key : (mappedCommutation G (β_ γ δ')).hom =
      (centralSwap act G u (orbitIso act G Ψ l θ) γ (G.obj δ')).hom := by
    rw [← cancel_epi ((orbitIso act G Ψ l θ γ).hom ⊗ₘ r'.hom), e]
    have hn := centralSwap_naturality act G u (orbitIso act G Ψ l θ) hu
      (orbitIso_naturality act G Ψ l hl θ hθ) (𝟙 γ) a.hom
    rw [G.map_id] at hn
    calc _ = (mappedCommutation act (crossCommutation γ (G.obj δ'))).hom ≫
          ((u (G.obj δ')).hom ⊗ₘ (orbitIso act G Ψ l θ γ).hom) ≫ (a.hom ⊗ₘ 𝟙 _) := by
          rw [hr, tensorHom_comp_tensorHom, Category.comp_id]
      _ = ((orbitIso act G Ψ l θ γ).hom ⊗ₘ (u (G.obj δ')).hom) ≫
          ((centralSwap act G u (orbitIso act G Ψ l θ) γ (G.obj δ')).hom ≫
            (a.hom ⊗ₘ 𝟙 _)) := by
          rw [centralSwap_hom]
          simp [tensorHom_comp_tensorHom_assoc]
      _ = _ := by
          rw [← hn, tensorHom_comp_tensorHom_assoc, Category.comp_id, hr]
  rw [← key]
  simp [mappedCommutation]

include hu hum hl hlm hθ hθm hβ in
/-- **The orbit of the unit is a braided functor to the Drinfeld centre.** Its values are
centralized by the objects whose half-braidings invert the images of the commutations. -/
theorem exists_braided_lift :
    ∃ (Φ : E ⥤ Center N) (_ : Φ.Braided), Φ ⋙ Center.forget N = G ∧
      ∀ (γ : E) (L : Center N), (act.obj (γ, 𝟙_ N) ◁ (u L.1).inv ≫
        (mappedCommutation act (crossCommutation γ L.1)).hom ≫
          (u L.1).hom ▷ act.obj (γ, 𝟙_ N) ≫ (L.2.β (act.obj (γ, 𝟙_ N))).hom = 𝟙 _) →
        (β_ (Φ.obj γ) L).hom ≫ (β_ L (Φ.obj γ)).hom = 𝟙 _ :=
  ⟨centralFunctor act G u (orbitIso act G Ψ l θ) hu hum (orbitIso_naturality act G Ψ l hl θ hθ),
    Center.liftFunctorBraided G _
      (map_centralSwap act G u _ hu (orbitIso_naturality act G Ψ l hl θ hθ))
      (ε_centralSwap act G u _ (orbitIso_naturality act G Ψ l hl θ hθ)
        (orbitIso_tensor act G Ψ l hlm θ hθ hθm))
      (μ_centralSwap act G u _ (orbitIso_tensor act G Ψ l hlm θ hθ hθm))
      (μ_map_braiding act G u hu Ψ l r hl θ hθ hθm hβ),
    rfl, fun γ L h =>
      Center.ext _ _ (centralSwap_comp_halfBraiding act G u (orbitIso act G Ψ l θ) γ L h)⟩

end Braided

end HigherFusion.Reduction

end
