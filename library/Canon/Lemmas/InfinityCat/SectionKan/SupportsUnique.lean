import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SectionKan.WideExtension

/-!
# Supports of an arrow are isomorphic

Two supports of an arrow are isomorphic.  So to see that the supports of a section become
coCartesian along the arrows that they support, it suffices to look at one support of every arrow.

## Main results

* `InfinityCat.SectionKan.IsSupport.exists_iso`: two supports of an arrow are isomorphic.
* `InfinityCat.SectionKan.supportsBecomeCoCartesian_of_exists`: one support of every arrow suffices.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- If the first edge of a triangle is coCartesian and the long one becomes coCartesian along `φ`,
then so does the last one. -/
theorem BecomesCoCartesian.last_of_triangle {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    [Quasicategory S] [Quasicategory X] (t : X _⦋2⦌) {φ : S _⦋1⦌}
    (h₂ : IsCoCartesianEdge p (X.δ 2 t)) (h : BecomesCoCartesian p (X.δ 1 t) φ) :
    BecomesCoCartesian p (X.δ 0 t) φ := by
  intro σ hσ₂ hσφ hσ₀
  obtain ⟨k, ⟨ρ⟩⟩ := exists_compStruct (Edge.mk' (X.δ 1 t)) ((Edge.mk' (X.δ 0 σ)).ofEq
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) hσ₂).trans (δ_comp_δ_self_apply (i := (0 : Fin 2)) t))) rfl)
  obtain ⟨Z, hZ₀, hZ₁, hZ₃⟩ := exists_tetrahedron₂ σ ρ.simplex t ρ.d₂ hσ₂ ρ.d₀.symm
  have h₀ : X.δ 0 (X.δ 2 Z) = X.δ 1 (X.δ 0 Z) :=
    δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) Z
  have h₁ : X.δ 1 (X.δ 2 Z) = X.δ 1 (X.δ 1 Z) := (δ_comp_δ_self_apply (i := (1 : Fin 3)) Z).symm
  have h₃ : X.δ 2 (X.δ 2 Z) = X.δ 2 (X.δ 3 Z) := δ_comp_δ_self_apply (i := (2 : Fin 3)) Z
  rw [← hZ₀, ← h₀]
  refine IsCoCartesianEdge.second_of_triangle inferInstance (X.δ 2 Z) (by rwa [h₃, hZ₃]) ?_
  rw [h₁, hZ₁]
  exact h _ ρ.d₂ ((congrArg (p.app _) ρ.d₀).trans hσφ) (ρ.d₀.symm ▸ hσ₀)

namespace SectionKan

variable {B D : Type u} [Category.{0} B] [Category.{0} D] {W : MorphismProperty B}
  [W.IsMultiplicative] {X : SSet.{u}} {p : X ⟶ nerve D} {G : B ⥤ D}

/-- An arrow of `W` that does not change a support is the identity. -/
theorem IsSupport.eq_id {r a b : B} {ι : r ⟶ a} {f : a ⟶ b} (h : IsSupport W ι f) {e : r ⟶ r}
    (he : W e) (h' : e ≫ ι = ι) : e = 𝟙 r :=
  (h.existsUnique_fac ι h.mem h.comp_mem).unique ⟨he, h'⟩ ⟨W.id_mem r, Category.id_comp ι⟩

/-- Two supports of an arrow are isomorphic. -/
theorem IsSupport.exists_iso {r r' a b : B} {ι : r ⟶ a} {ι' : r' ⟶ a} {f : a ⟶ b}
    (h : IsSupport W ι f) (h' : IsSupport W ι' f) :
    ∃ e : (⟨r⟩ : WideSubcategory W) ≅ ⟨r'⟩, e.hom.1 ≫ ι' = ι := by
  obtain ⟨k, ⟨hk, hkι⟩, -⟩ := h'.existsUnique_fac ι h.mem h.comp_mem
  obtain ⟨l, ⟨hl, hlι⟩, -⟩ := h.existsUnique_fac ι' h'.mem h'.comp_mem
  have hkl : (k ≫ l) ≫ ι = ι := by rw [Category.assoc, hlι, hkι]
  have hlk : (l ≫ k) ≫ ι' = ι' := by rw [Category.assoc, hkι, hlι]
  exact ⟨⟨⟨k, hk⟩, ⟨l, hl⟩, WideSubcategory.hom_ext _ (h.eq_id (W.comp_mem _ _ hk hl) hkl),
    WideSubcategory.hom_ext _ (h'.eq_id (W.comp_mem _ _ hl hk) hlk)⟩, hkι⟩

/-- It suffices that one support of every arrow becomes coCartesian along it. -/
theorem supportsBecomeCoCartesian_of_exists [InnerFibration p] {s : nerve (WideSubcategory W) ⟶ X}
    (h : ∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ (r : WideSubcategory W) (ι : r ⟶ ⟨a⟩), IsSupport W ι.hom f ∧
      BecomesCoCartesian p (s.app _ (ComposableArrows.mk₁ ι)) (ComposableArrows.mk₁ (G.map f))) :
    SupportsBecomeCoCartesian p G s := by
  intro r' a ι' b f hι'
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨r, ι, hι, hs⟩ := h f
  obtain ⟨e, he⟩ := hι.exists_iso hι'
  let t : X _⦋2⦌ := s.app _ (ComposableArrows.mk₂ e.hom ι')
  have h₂ : X.δ 2 t = s.app (op ⦋1⦌) (ComposableArrows.mk₁ e.hom) :=
    (δ_naturality_apply s 2 _).symm.trans (congrArg (s.app _) (nerve.δ₂_mk₂_eq e.hom ι'))
  have h₁ : X.δ 1 t = s.app (op ⦋1⦌) (ComposableArrows.mk₁ ι) :=
    (δ_naturality_apply s 1 _).symm.trans (congrArg (s.app _) ((nerve.δ₁_mk₂_eq e.hom ι').trans
      (congrArg ComposableArrows.mk₁ (WideSubcategory.hom_ext _ he))))
  have h₀ : X.δ 0 t = s.app (op ⦋1⦌) (ComposableArrows.mk₁ ι') :=
    (δ_naturality_apply s 0 _).symm.trans (congrArg (s.app _) (nerve.δ₀_mk₂_eq e.hom ι'))
  rw [← h₀]
  refine BecomesCoCartesian.last_of_triangle t ?_ (h₁ ▸ hs)
  rw [h₂]
  exact isCoCartesianEdge_of_isInvertibleEdge inferInstance ((nerve.edgeMk e.hom).map s)
    ((isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_edgeMk_of_isIso e.hom).map s))

end SectionKan

end InfinityCat
