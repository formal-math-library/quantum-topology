import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Hypercohomology
import Canon.StatementNotions.WebsterWilliamson.Pages

/-!
# Inverse images of sheaves with Frobenius maps

Let `f` be a map that commutes with maps `φ` and `ψ` of its source and its target. The inverse image
of a sheaf `F` with a map `F ⟶ ψ_* F` is a sheaf `G` with a map `G ⟶ φ_* G`. The inverse image of
the constant sheaf is the constant sheaf.

## Main definitions

* `FurtherNotions.WebsterWilliamson.frobeniusPullback`: the inverse image.
* `FurtherNotions.WebsterWilliamson.frobeniusPullbackConstantIso`: its value on the constant sheaf.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson _root_.WebsterWilliamson.FrobeniusSheaf

section Mate

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {K : C ⥤ D} {S : D ⥤ C}
  (c : K ⊣ S) {L : D ⥤ E} {R : E ⥤ D} (a : L ⊣ R) {K' : C ⥤ E} (c' : K' ⊣ R ⋙ S)
  {P : D ⥤ D} {Q : E ⥤ E} (σ : R ⋙ P ⟶ Q ⋙ R) (p : S ⟶ P ⋙ S) (q : R ⋙ S ⟶ Q ⋙ R ⋙ S)

/-- The maps from units to the values of two endofunctors correspond to each other under a left
adjoint functor. -/
theorem map_comp_mate_comp (h : ∀ X, p.app (R.obj X) ≫ S.map (σ.app X) = q.app X) {M : C}
    {s : K.obj M ⟶ P.obj (K.obj M)} (hs : c.unit.app M ≫ S.map s = c.unit.app M ≫ p.app _)
    {t : K'.obj M ⟶ Q.obj (K'.obj M)}
    (ht : c'.unit.app M ≫ S.map (R.map t) = c'.unit.app M ≫ q.app _) :
    (L.map s ≫ ((mateEquiv a a).symm σ).app (K.obj M)) ≫
        Q.map (((c.comp a).leftAdjointUniq c').hom.app M) =
      ((c.comp a).leftAdjointUniq c').hom.app M ≫ t := by
  set θ := ((c.comp a).leftAdjointUniq c').hom.app M with hθ
  have h₀ : c.unit.app M ≫ S.map (a.unit.app (K.obj M)) ≫ S.map (R.map θ) = c'.unit.app M := by
    have := Adjunction.unit_leftAdjointUniq_hom_app (c.comp a) c' M
    simpa using this
  have h₁ := unit_mateEquiv_symm a a σ (K.obj M)
  refine ((c.comp a).homEquiv _ _).injective ?_
  have h₂ := a.unit.naturality s
  have h₃ := p.naturality (a.unit.app (K.obj M))
  have h₄ := q.naturality θ
  have h₅ := h (L.obj (K.obj M))
  dsimp at h₁ h₂ h₃ h₄
  have h₆ := congrArg S.map h₁
  have h₇ := congrArg S.map h₂
  simp only [Functor.map_comp] at h₆ h₇
  simp only [Adjunction.homEquiv_unit, Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp,
    Category.assoc]
  rw [← reassoc_of% h₇, reassoc_of% hs, ← reassoc_of% h₆, ← reassoc_of% h₃, reassoc_of% h₅, ← h₄,
    reassoc_of% h₀, reassoc_of% h₀, ht]
end Mate

section Coalgebra

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ C} {G : D ⥤ D} (H : C ⥤ D)
  (α : F ⋙ H ⟶ H ⋙ G)

/-- The functor between coalgebras that `H` gives preserves finite limits if `H` and the two
endofunctors do. -/
theorem preservesFiniteLimits_mapCoalgebra [HasFiniteLimits C] [PreservesFiniteLimits F]
    [HasFiniteLimits D] [PreservesFiniteLimits G] [PreservesFiniteLimits H] :
    PreservesFiniteLimits (mapCoalgebra H α) := by
  have : PreservesFiniteLimits (mapCoalgebra H α ⋙ Endofunctor.Coalgebra.forget _) :=
    comp_preservesFiniteLimits (Endofunctor.Coalgebra.forget _) H
  exact ⟨fun J _ _ ↦
    have := reflectsLimitsOfShape_of_reflectsIsomorphisms (J := J)
      (G := Endofunctor.Coalgebra.forget G)
    preservesLimitsOfShape_of_reflects_of_preserves _ (Endofunctor.Coalgebra.forget _)⟩

/-- The functor between coalgebras that `H` gives preserves finite colimits if `H` does. -/
theorem preservesFiniteColimits_mapCoalgebra [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits H] : PreservesFiniteColimits (mapCoalgebra H α) := by
  have : PreservesFiniteColimits (mapCoalgebra H α ⋙ Endofunctor.Coalgebra.forget _) :=
    comp_preservesFiniteColimits (Endofunctor.Coalgebra.forget _) H
  exact ⟨fun J _ _ ↦
    have := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := J)
      (G := Endofunctor.Coalgebra.forget G)
    preservesColimitsOfShape_of_reflects_of_preserves _ (Endofunctor.Coalgebra.forget _)⟩

end Coalgebra

variable {X Y : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y}

/-- The two composites of direct images in a commutative square agree. -/
def pushforwardSquare (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f ⋙ TopCat.Sheaf.pushforward _ ψ ⟶
      TopCat.Sheaf.pushforward _ φ ⋙ TopCat.Sheaf.pushforward _ f :=
  eqToHom (congrArg (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)) h.symm)

/-- The map from the inverse image of a direct image to the direct image of the inverse image, for a
map that commutes with `φ` and `ψ`. -/
def pullbackPushforward (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) ψ ⋙ TopCat.Sheaf.pullback _ f ⟶
      TopCat.Sheaf.pullback _ f ⋙ TopCat.Sheaf.pushforward _ φ :=
  (mateEquiv (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f)).symm (pushforwardSquare f h)

/-- The inverse image under a map that commutes with `φ` and `ψ`. -/
def frobeniusPullback (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) : FrobeniusSheaf ψ ⥤ FrobeniusSheaf φ :=
  mapCoalgebra (TopCat.Sheaf.pullback _ f) (pullbackPushforward f h)

instance (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) : (frobeniusPullback f h).Additive :=
  inferInstanceAs (mapCoalgebra _ _).Additive

instance (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) : PreservesFiniteLimits (frobeniusPullback f h) :=
  preservesFiniteLimits_mapCoalgebra _ _

instance (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) : PreservesFiniteColimits (frobeniusPullback f h) :=
  preservesFiniteColimits_mapCoalgebra _ _

open StatementNotions.WebsterWilliamson

/-- The comparison of direct images is the identity on global sections. -/
theorem globalSections_map_pushforwardSquare (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ)
    (F : X.Sheaf (ModuleCat.{0} ℂ)) :
    (ClassicalLanglands.globalSections ℂ Y).map ((pushforwardSquare f h).app F) = 𝟙 _ :=
  (congrArg (ClassicalLanglands.globalSections ℂ Y).map (eqToHom_app _ F)).trans
    (eqToHom_map (ClassicalLanglands.globalSections ℂ Y) _)

variable (φ) in
/-- The section `1` of the constant sheaf goes to the section `1`. -/
theorem unit_comp_constant_str :
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop).unit.app
        (ModuleCat.of ℂ ℂ) ≫
      ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)).obj (.op ⊤)).map
        (constant φ).str =
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop).unit.app
      (ModuleCat.of ℂ ℂ) :=
  ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
    isTerminalTop).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The inverse image of the constant sheaf is the constant sheaf. -/
def frobeniusPullbackConstantIso (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) :
    (frobeniusPullback f h).obj (constant ψ) ≅ constant φ :=
  Endofunctor.Coalgebra.isoMk ((pullbackConstantSheafIso ℂ f).app (ModuleCat.of ℂ ℂ))
    (map_comp_mate_comp
      (constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ) isTerminalTop)
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f)
      (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop)
      (pushforwardSquare f h)
      { app _ := 𝟙 _ } { app _ := 𝟙 _ } (fun F ↦
        (Category.id_comp _).trans (globalSections_map_pushforwardSquare f h F))
      ((unit_comp_constant_str ψ).trans (Category.comp_id _).symm)
      ((unit_comp_constant_str φ).trans (Category.comp_id _).symm))

end FurtherNotions.WebsterWilliamson
