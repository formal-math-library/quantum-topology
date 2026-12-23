import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Functors of modules on `ℓ`-adic systems

An additive functor between categories of modules that preserves sheaves gives a functor between the
categories of modules over the projective systems of the rings `R / ℓ ^ m`. Adjoint functors stay
adjoint.

## Main definitions

* `FurtherNotions.WebsterWilliamson.composeModules S F ℓ G`: the functor.
* `FurtherNotions.WebsterWilliamson.composeModulesAdjunction`: the adjunction.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ)

/-- The modules over the projective system of the rings `R / ℓ ^ m`. -/
abbrev AdicModules (R : Type) [CommRing R] : Type 1 :=
  (Adic.IsModule ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory

variable {A O : Type} [CommRing A] [CommRing O]

section

variable {S F ℓ} {V W : AdicModules S F ℓ A}

theorem adicModules_hom_ext {f g : V ⟶ W}
    (h : ∀ m p, (f.hom.hom.f.app m).hom.app p = (g.hom.hom.f.app m).hom.app p) : f = g :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      h m p))))))

/-- A map of systems from maps of all sections. -/
def adicModulesHom (φ : ∀ m p, (V.obj.obj.a.obj m).obj.obj p ⟶ (W.obj.obj.a.obj m).obj.obj p)
    (h₁ : ∀ m {p q} (f : p ⟶ q), (V.obj.obj.a.obj m).obj.map f ≫ φ m q =
      φ m p ≫ (W.obj.obj.a.obj m).obj.map f)
    (h₂ : ∀ {m n} (f : m ⟶ n) p, (V.obj.obj.a.map f).hom.app p ≫ φ n p =
      φ m p ≫ (W.obj.obj.a.map f).hom.app p)
    (h₃ : ∀ m p, φ m _ ≫ (W.obj.obj.str.app m).hom.app p =
      (V.obj.obj.str.app m).hom.app p ≫ φ m p) : V ⟶ W :=
  ObjectProperty.homMk (ObjectProperty.homMk
    { f := { app m := ObjectProperty.homMk { app := φ m, naturality _ _ f := h₁ m f }
             naturality _ _ f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ h₂ f p)) }
      h := NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        h₃ m p))) })

end

section Compose

variable (G : ModuleCat.{0} A ⥤ ModuleCat.{0} O) [(lisseEtaleTopology S F).HasSheafCompose G]
  [G.Additive]

/-- An additive functor between categories of modules, on modules over projective systems. -/
def composeModules : AdicModules S F ℓ A ⥤ AdicModules S F ℓ O where
  obj V := ⟨⟨⟨V.obj.obj.a ⋙ sheafCompose _ G,
      Functor.whiskerRight V.obj.obj.str (sheafCompose _ G)⟩,
      have := V.obj.property
      inferInstanceAs (IsIso (Functor.whiskerRight V.obj.obj.str (sheafCompose _ G)))⟩,
    fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ by
      have h : ℓ ^ m • 𝟙 ((V.obj.obj.a.obj (op m)).obj.obj p) = 0 :=
        congr(($(V.property m)).hom.app p)
      have h' := congr(G.map $h)
      rw [G.map_nsmul, G.map_id, G.map_zero] at h'
      exact h'))⟩
  map f := adicModulesHom (fun m p ↦ G.map ((f.hom.hom.f.app m).hom.app p))
    (fun _ _ _ _ ↦ (G.map_comp _ _).symm.trans ((congrArg G.map
      (NatTrans.naturality _ _)).trans (G.map_comp _ _)))
    (fun g p ↦ (G.map_comp _ _).symm.trans ((congrArg G.map
      congr(($(f.hom.hom.f.naturality g)).hom.app p)).trans (G.map_comp _ _)))
    (fun m p ↦ (G.map_comp _ _).symm.trans ((congrArg G.map
      congr(($(NatTrans.congr_app f.hom.hom.h m)).hom.app p)).trans (G.map_comp _ _)))
  map_id _ := adicModules_hom_ext fun _ _ ↦ G.map_id _
  map_comp f g := adicModules_hom_ext fun m p ↦
    G.map_comp ((f.hom.hom.f.app m).hom.app p) ((g.hom.hom.f.app m).hom.app p)

instance : (composeModules S F ℓ G).Additive where
  map_add {_ _ f g} := adicModules_hom_ext fun m p ↦
    G.map_add (f := (f.hom.hom.f.app m).hom.app p) (g := (g.hom.hom.f.app m).hom.app p)

variable {G} {H : ModuleCat.{0} O ⥤ ModuleCat.{0} A} [(lisseEtaleTopology S F).HasSheafCompose H]
  [H.Additive]

/-- A map from the identity to a composite, on modules over projective systems. -/
def composeModulesUnit (η : 𝟭 _ ⟶ G ⋙ H) :
    𝟭 _ ⟶ composeModules S F ℓ G ⋙ composeModules S F ℓ H where
  app V := adicModulesHom (fun m p ↦ η.app ((V.obj.obj.a.obj m).obj.obj p))
    (fun _ _ _ _ ↦ η.naturality _) (fun _ _ ↦ η.naturality _) fun _ _ ↦ (η.naturality _).symm
  naturality _ _ _ := adicModules_hom_ext fun _ _ ↦ η.naturality _

/-- A map from a composite to the identity, on modules over projective systems. -/
def composeModulesCounit (ε : G ⋙ H ⟶ 𝟭 _) :
    composeModules S F ℓ G ⋙ composeModules S F ℓ H ⟶ 𝟭 _ where
  app V := adicModulesHom (fun m p ↦ ε.app ((V.obj.obj.a.obj m).obj.obj p))
    (fun _ _ _ _ ↦ ε.naturality _) (fun _ _ ↦ ε.naturality _) fun _ _ ↦ (ε.naturality _).symm
  naturality _ _ _ := adicModules_hom_ext fun _ _ ↦ ε.naturality _

/-- Adjoint functors between categories of modules are adjoint on modules over projective systems.
-/
def composeModulesAdjunction (adj : G ⊣ H) :
    composeModules S F ℓ G ⊣ composeModules S F ℓ H where
  unit := composeModulesUnit S F ℓ adj.unit
  counit := composeModulesCounit S F ℓ adj.counit
  left_triangle_components V := adicModules_hom_ext fun m p ↦
    adj.left_triangle_components ((V.obj.obj.a.obj m).obj.obj p)
  right_triangle_components V := adicModules_hom_ext fun m p ↦
    adj.right_triangle_components ((V.obj.obj.a.obj m).obj.obj p)

end Compose

end FurtherNotions.WebsterWilliamson
