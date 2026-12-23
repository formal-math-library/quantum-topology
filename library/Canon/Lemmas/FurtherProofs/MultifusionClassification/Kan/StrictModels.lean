import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.EquivariantReplacement
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.HoPullback

/-!
# Strict models of maps of superspaces

A map between models of two superspaces may agree only up to homotopy with a given map of
superspaces.  Other models are made from the given map, and they agree with it strictly.  The maps
to them with a lift are the same.

## Main result

* `FurtherProofs.MultifusionClassification.exists_strict_models_of`
-/

universe u

open CategoryTheory HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- A natural replacement of superspaces keeps weak equivalences. -/
theorem isEquivariantWeakEquivalence_map {R : Superspace.{u} ⥤ Superspace.{u}}
    {η : 𝟭 _ ⟶ R} (hη : ∀ X, IsEquivariantWeakEquivalence (η.app X)) {X Y : Superspace.{u}}
    {f : X ⟶ Y} (hf : IsEquivariantWeakEquivalence f) :
    IsEquivariantWeakEquivalence (R.map f) := by
  refine IsWeakEquivalence.of_comp_left (hη X) ?_
  have h : (η.app X).hom ≫ (R.map f).hom = f.hom ≫ (η.app Y).hom :=
    congrArg Mod.Hom.hom (η.naturality f).symm
  rw [h]
  exact hf.comp (hη Y)

/-- Homotopic maps of superspaces stay so after composition. -/
theorem homotopic_comp {X Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]
    {f g : X ⟶ Y} (h : Superspace.Homotopic f g) (p : Y ⟶ Z) :
    Superspace.Homotopic (f ≫ p) (g ≫ p) :=
  congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X p)) h

/-- **Strict models.**  The map `g` agrees up to homotopy with `c`, on a superspace `S` that is
weakly equivalent to both sources. -/
theorem exists_strict_models_of {S N V T B W : Superspace.{u}} [SSet.KanComplex B.X]
    [SSet.KanComplex W.X] {i : S ⟶ N} {d : S ⟶ V} {c : V ⟶ T} {v : N ⟶ B} {w : T ⟶ W} {g : B ⟶ W}
    (hi : IsEquivariantWeakEquivalence i) (hd : IsEquivariantWeakEquivalence d)
    (hv : IsEquivariantWeakEquivalence v) (hw : IsEquivariantWeakEquivalence w)
    (h : Superspace.Homotopic (i ≫ v ≫ g) ((d ≫ c) ≫ w)) :
    ∃ (B' W' : Superspace.{u}) (_ : SSet.KanComplex B'.X) (_ : SSet.KanComplex W'.X)
      (v' : V ⟶ B') (w' : T ⟶ W') (g' : B' ⟶ W'),
      IsEquivariantWeakEquivalence v' ∧ IsEquivariantWeakEquivalence w' ∧ v' ≫ g' = c ≫ w' ∧
      ∀ {X X' : Superspace.{u}} (f : X ⟶ X'), AreEquivalent
        (hoPullback (Superspace.mapSpacePost X g) (Superspace.mapSpacePre f W))
        (hoPullback (Superspace.mapSpacePost X g') (Superspace.mapSpacePre f W')) := by
  obtain ⟨R, η, hR, hη'⟩ := ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{u}.X
  have hη (X) : IsEquivariantWeakEquivalence (η.app X) := .of_anodyneExtensions (hη' X)
  have hm {X Y : Superspace.{u}} {f : X ⟶ Y} := isEquivariantWeakEquivalence_map hη (f := f)
  refine ⟨R.obj V, R.obj T, hR _, hR _, η.app _, η.app _, R.map c, hη _, hη _,
    (η.naturality _).symm, fun f => ?_⟩
  have := hR B
  have := hR W
  have := hR T
  have := hR V
  have := hR S
  have h1 : Superspace.Homotopic (g ≫ η.app W) (η.app B ≫ R.map g) :=
    congrArg (fun t => SSet.π₀.mk (Superspace.toMapSpace t)) (η.naturality g)
  have h2 : Superspace.Homotopic (R.map (d ≫ c) ≫ R.map w) (R.map (i ≫ v) ≫ R.map g) := by
    refine homotopic_of_precomp (η.app S) (hη S) ?_
    have h3 := homotopic_comp h.symm (η.app W)
    have h4 : ((d ≫ c) ≫ w) ≫ η.app W = η.app S ≫ R.map (d ≫ c) ≫ R.map w := by
      rw [← R.map_comp]
      exact η.naturality ((d ≫ c) ≫ w)
    have h5 : (i ≫ v ≫ g) ≫ η.app W = η.app S ≫ R.map (i ≫ v) ≫ R.map g := by
      rw [← R.map_comp, Category.assoc i v g]
      exact η.naturality (i ≫ v ≫ g)
    rwa [h4, h5] at h3
  have h3 : Superspace.Homotopic (R.map (d ≫ c) ≫ 𝟙 _) (R.map d ≫ R.map c) := by
    rw [Category.comp_id, R.map_comp]
    rfl
  have hiv : IsEquivariantWeakEquivalence (i ≫ v) := IsWeakEquivalence.comp hi hv
  have hT : IsEquivariantWeakEquivalence (𝟙 (R.obj T)) := isWeakEquivalence_id _
  exact ((areEquivalent_hoPullback (B := B) (W := W) (hη B) (hη W) h1 f).trans
    (areEquivalent_hoPullback (hm hiv) (hm hw) h2 f).symm).trans
      (areEquivalent_hoPullback (hm hd) hT h3 f)

end FurtherProofs.MultifusionClassification
