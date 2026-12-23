import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition

/-!
# Comparing two functors over the same forgetful square

Let `e` be an equivalence and `l` a left adjoint, both from `C` to `D`, which followed by
`u : D ⟶ A` are `p : C ⟶ V` followed by an equivalence.  Then `l` is `e` after a left adjoint
endofunctor of `C` over `p`, so it is an equivalence once every such endofunctor is one on
homotopy categories.

## Main results

* `InfinityCat.isEquivalence_of_forgetful_selfMap`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {C D V A : SSet.QCat.{u}}

/-- **Equivalence from a second functor over the forgetful square.**  A left adjoint over the
same forgetful square as an equivalence is an equivalence when the left adjoint endofunctors of
the source over `p` are equivalences of its homotopy category. -/
theorem isEquivalence_of_forgetful_selfMap {e l : C ⟶ D} {r : D ⟶ C}
    (adj : InfinityCat.Adjunction l r) (he : IsEquivalence e.hom) {u : D.obj ⟶ A.obj}
    {p : C ⟶ V} {g : V.obj ⟶ A.obj} (hg : IsEquivalence g)
    (hl : AreNaturallyEquivalent (l.hom ≫ u) (p.hom ≫ g))
    (he' : AreNaturallyEquivalent (e.hom ≫ u) (p.hom ≫ g))
    (hself : ∀ φ ψ : C ⟶ C, InfinityCat.Adjunction φ ψ →
      AreNaturallyEquivalent (φ.hom ≫ p.hom) p.hom → (HoCat.functor φ).IsEquivalence) :
    IsEquivalence l.hom := by
  have := C.property
  have := D.property
  have := A.property
  have := V.property
  obtain ⟨hC, hD, G, h₀, hee⟩ := id he
  let e' : D ⟶ C := ObjectProperty.homMk G
  obtain ⟨e'', ⟨ae'⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := e')
    ⟨hD, hC, e.hom, hee.symm, h₀.symm⟩
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨aφ⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a.comp ae'⟩
  have hφe : AreNaturallyEquivalent ((l ≫ e').hom ≫ e.hom) l.hom := by
    change AreNaturallyEquivalent ((l.hom ≫ G) ≫ e.hom) l.hom
    simpa only [Category.assoc, Category.comp_id] using hee.comp_left l.hom
  have hφp : AreNaturallyEquivalent ((l ≫ e').hom ≫ p.hom) p.hom := by
    obtain ⟨-, -, g', h₁, -⟩ := id hg
    have h₂ : AreNaturallyEquivalent (((l ≫ e').hom ≫ p.hom) ≫ g) (p.hom ≫ g) := by
      refine AreNaturallyEquivalent.trans ?_ hl
      refine AreNaturallyEquivalent.trans (g := (((l ≫ e').hom ≫ e.hom) ≫ u)) ?_
        (hφe.comp_right u)
      simpa only [Category.assoc] using (he'.comp_left (l ≫ e').hom).symm
    have h₃ : AreNaturallyEquivalent ((((l ≫ e').hom ≫ p.hom) ≫ g) ≫ g') ((p.hom ≫ g) ≫ g') :=
      h₂.comp_right g'
    simp only [Category.assoc] at h₃
    have h₄ := (h₁.comp_left ((l ≫ e').hom ≫ p.hom))
    have h₅ := h₁.comp_left p.hom
    simp only [Category.assoc, Category.comp_id] at h₄ h₅
    exact (h₄.trans h₃).trans h₅.symm
  have := hself _ _ aφ hφp
  exact (IsEquivalence.comp aφ.isEquivalence_of_isEquivalence_functor he).of_areNaturallyEquivalent
    hφe

end InfinityCat
