import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Resolutions of sections by endomorphisms of their domain

Let `c` be a cone of endomorphisms of `K` over `u : K ⟶ S` that ends at the identity, for
instance a natural resolution of modules.  A section `G` of `q` over `u` composed with it is a
cone of sections with apex `G`; it is a colimit cocone as soon as it is initial over its diagram
at every vertex.  So `G` lies in every class closed under colimits that contains the composites
of `G` with the terms of the resolution.

## Main results

* `InfinityCat.exists_isColimitCocone_fullSections_of_resolution`: the colimit cocone.
* `InfinityCat.mem_of_resolution`: membership in a class closed under colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open relativeCones

variable {K L X S : SSet.{u}} {q : X ⟶ S} {u : K ⟶ S} {P : Set (((ihom K).obj X) _⦋0⦌)}

/-- **A resolution of the domain gives a colimit cocone of sections.**  The cone of composites of
`G` with the terms of `c` is a colimit cocone with apex `G` when its value at every vertex is
initial over its diagram. -/
theorem exists_isColimitCocone_fullSections_of_resolution (c : (L ⊗ Δ[1]) ⊗ K ⟶ K)
    (hcu : c ≫ u = snd _ _ ≫ u) (hc₁ : ι₁ ▷ K ≫ c = snd L K) (G : K ⟶ X) (hG : G ≫ q = u)
    (hGP : homVertexEquiv K X G ∈ P)
    (hcP : ∀ l : L _⦋0⦌, homVertexEquiv K X
      (lift (SSet.const ((ι₀ : L ⟶ L ⊗ Δ[1]).app _ l)) (𝟙 K) ≫ c ≫ G) ∈ P)
    (hinit : ∀ (k : K _⦋0⦌) (z : (relativeCones q L) _⦋0⦌),
      coneAt z = lift (𝟙 (L ⊗ Δ[1])) (SSet.const k) ≫ c ≫ G → apexAt z = G.app _ k →
      IsInitialOver (toDiagrams q L) z) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}))
      (x : (fullSections q u P : SSet.{u}) _⦋0⦌),
      IsColimitCocone h x ∧ x.1 = homVertexEquiv K X G ∧ ∀ l : L _⦋0⦌,
        ((ι₀ ≫ h).app _ l).1 = homVertexEquiv K X
          (lift (SSet.const ((ι₀ : L ⟶ L ⊗ Δ[1]).app _ l)) (𝟙 K) ≫ c ≫ G) := by
  let H : K ⊗ (L ⊗ Δ[1]) ⟶ X := (β_ _ _).hom ≫ c ≫ G
  obtain ⟨h, hh⟩ := exists_hom_sections (π := q) (u := u) H (by
    simp only [H, Category.assoc, hG, hcu]
    rw [← Category.assoc]
    congr 1)
  have hval : ∀ b : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌, (h.app _ b).1 =
      homVertexEquiv K X (lift (SSet.const b) (𝟙 K) ≫ c ≫ G) := fun b => by
    refine (homVertexEquiv K X).symm_apply_eq.1 ?_
    rw [show (h.app _ b).1 = (h ≫ (sections q u).ι).app _ b from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, hh]
    simp only [H, ← Category.assoc]
    congr 2
  let xs : (sections q u : SSet.{u}) _⦋0⦌ := ⟨homVertexEquiv K X G, by
    rw [vertex_mem_fibre_iff]
    exact congrArg (homVertexEquiv K S) hG⟩
  have hx : ι₁ ≫ h = SSet.const xs := by
    refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh]
    refine Eq.trans (b := fst K L ≫ G) ?_ ?_
    · ext d ⟨k, l⟩
      exact congrArg (G.app d) (congrArg (fun φ : L ⊗ K ⟶ K => φ.app d (l, k)) hc₁)
    · refine MonoidalClosed.curry_injective ?_
      rw [MonoidalClosed.curry_uncurry, const_comp]
      ext m t
      apply Functor.functorHom_ext
      intro Y f
      rfl
  have hcol : IsColimitCocone h xs := isColimitCocone_sections hx fun k z hz hza => by
    refine hinit k z (hz.trans ?_) (hza.trans ?_)
    · rw [hh]
      simp only [H, ← Category.assoc]
      congr 2
    · exact congrArg (fun φ : K ⟶ X => φ.app _ k) ((homVertexEquiv K X).symm_apply_apply G)
  let Q : Set ((sections q u : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' P
  have hhP : ∀ b, h.app _ b ∈ Q := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    · exact (congrArg (· ∈ P) (hval _)).mpr (hcP l)
    · refine (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => φ.app _ l ∈ Q) hx).mpr ?_
      rw [const_app_vertex]
      exact hGP
  let inc : (fullSections q u P : SSet.{u}) ⟶ (sections q u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  let iso : (fullSubcomplex (sections q u : SSet.{u}) Q : SSet.{u}) ≅ fullSections q u P :=
    { hom := Subcomplex.lift ((fullSubcomplex _ Q).ι ≫ (sections q u).ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift inc (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  exact ⟨Subcomplex.lift h (range_le_fullSubcomplex h hhP) ≫ iso.hom,
    iso.hom.app _ ⟨xs, (vertex_mem_fullSubcomplex_iff _).2 hGP⟩,
    (isColimitCocone_of_comp_fullSubcomplex_ι
      (Subcomplex.lift h (range_le_fullSubcomplex h hhP))
      ⟨xs, (vertex_mem_fullSubcomplex_iff _).2 hGP⟩ hcol).comp_iso iso,
    rfl, fun l => hval _⟩

/-- A section lies in every class of sections closed under colimits of the shape of a resolution
that contains its composites with the terms of the resolution. -/
theorem mem_of_resolution (c : (L ⊗ Δ[1]) ⊗ K ⟶ K)
    (hcu : c ≫ u = snd _ _ ≫ u) (hc₁ : ι₁ ▷ K ≫ c = snd L K)
    (g : (fullSections q u P : SSet.{u}) _⦋0⦌)
    (hcP : ∀ l : L _⦋0⦌, homVertexEquiv K X (lift (SSet.const ((ι₀ : L ⟶ L ⊗ Δ[1]).app _ l))
      (𝟙 K) ≫ c ≫ (homVertexEquiv K X).symm g.1) ∈ P)
    (hinit : ∀ (k : K _⦋0⦌) (z : (relativeCones q L) _⦋0⦌),
      coneAt z = lift (𝟙 (L ⊗ Δ[1])) (SSet.const k) ≫ c ≫ (homVertexEquiv K X).symm g.1 →
      apexAt z = ((homVertexEquiv K X).symm g.1).app _ k → IsInitialOver (toDiagrams q L) z)
    (R : Set ((fullSections q u P : SSet.{u}) _⦋0⦌))
    (hR : ∀ (h : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u})) (x), IsColimitCocone h x →
      (∀ l, (ι₀ ≫ h).app _ l ∈ R) → x ∈ R)
    (hlevels : ∀ (l : L _⦋0⦌) (y : (fullSections q u P : SSet.{u}) _⦋0⦌),
      y.1 = homVertexEquiv K X (lift (SSet.const ((ι₀ : L ⟶ L ⊗ Δ[1]).app _ l)) (𝟙 K) ≫ c ≫
        (homVertexEquiv K X).symm g.1) → y ∈ R) :
    g ∈ R := by
  have hg : ((homVertexEquiv K X).symm g.1) ≫ q = u :=
    (homVertexEquiv K S).injective ((congrArg (((ihom K).map q).app _)
      ((homVertexEquiv K X).apply_symm_apply g.1)).trans
        ((vertex_mem_fibre_iff _ _ _).1 g.2.1))
  obtain ⟨h, x, hh, hx, hl⟩ := exists_isColimitCocone_fullSections_of_resolution c hcu hc₁
    ((homVertexEquiv K X).symm g.1) hg
    (((homVertexEquiv K X).apply_symm_apply g.1).symm ▸
      (vertex_mem_fullSubcomplex_iff _).1 g.2.2) hcP hinit
  obtain rfl : x = g := Subtype.ext (hx.trans ((homVertexEquiv K X).apply_symm_apply g.1))
  exact hR h x hh fun l => hlevels l _ (hl l)

end InfinityCat
