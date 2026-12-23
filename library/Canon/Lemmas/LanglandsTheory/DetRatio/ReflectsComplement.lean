import Canon.Lemmas.LanglandsTheory.DetRatio.ComparisonId
import Canon.Lemmas.LanglandsTheory.DetRatio.SideMaps

/-!
# Partners reflected along maps of complements

Maps of two sides over one base, with a map of the complements of the supports in the other
direction compatible with both, reflect partners.

## Main results

* `LanglandsTheory.comparisonHom_comp_mapOver`
* `LanglandsTheory.reflectsPartners_of_complement`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Comparing along two maps of torsors is comparing along their composite. -/
theorem comparisonHom_comp_mapOver {Y Y' Y'' : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor (hopfGroup k H) Y} {Q : SchemeTorsor (hopfGroup k H) Y'}
    {R : SchemeTorsor (hopfGroup k H) Y''} {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} (e : MapOver g R Q)
    (e' : MapOver f Q P) (V : FDComod.{u, u} k H) {U : Y.left.Opens} {U₁ : Y'.left.Opens}
    {W : Y''.left.Opens} (h₁ : U₁ ≤ f.left ⁻¹ᵁ U) (h₂ : W ≤ g.left ⁻¹ᵁ U₁)
    (h : W ≤ (g ≫ f).left ⁻¹ᵁ U) (s : Γ(P.associatedBundle V, U)) :
    LanglandsSpectral.comparisonHom e V h₂ (LanglandsSpectral.comparisonHom e' V h₁ s) =
      LanglandsSpectral.comparisonHom (e.comp e') V h s := by
  have hid : (W : Y''.left.Opens) ≤ (𝟙 Y'' : Y'' ⟶ Y'').left ⁻¹ᵁ W := le_rfl
  rw [comparisonHom_square V e' e (e.comp e') (MapOver.idMap R (f := 𝟙 Y'') rfl)
    (Category.id_comp _).symm h₁ h₂ h hid, comparisonHom_eq_res V rfl _ rfl hid le_rfl,
    Scheme.Modules.res_self]

/-- Maps of torsors with one map of total spaces compare alike. -/
theorem comparisonHom_congr_hom {Y Y' : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor (hopfGroup k H) Y} {Q : SchemeTorsor (hopfGroup k H) Y'} {f f' : Y' ⟶ Y}
    (hf : f = f') (m : MapOver f Q P) (m' : MapOver f' Q P) (hm : m.hom = m'.hom)
    (V : FDComod.{u, u} k H) {U : Y.left.Opens} {W : Y'.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    (h' : W ≤ f'.left ⁻¹ᵁ U) (s : Γ(P.associatedBundle V, U)) :
    LanglandsSpectral.comparisonHom m V h s = LanglandsSpectral.comparisonHom m' V h' s := by
  subst hf
  obtain rfl : m = m' := MapOver.ext hm
  rfl

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {c c' : DiscSquare H (X ⊗ testScheme R)} {h : DiscSquare.Hom (testHom (𝟙 R)) c c'}
  {F G : c.Side} {F' G' : c'.Side} (gF : DiscSquare.Side.Hom h F F')
  (gG : DiscSquare.Side.Hom h G G')

/-- **Maps compatible with a map of the complements in the other direction reflect partners.** -/
theorem reflectsPartners_of_complement {σ₁ : c.Y₀ ⟶ c'.Y₀}
    (hσ : σ₁ ≫ c'.ι ≫ X ◁ testHom (𝟙 R) = c.ι) (p₁ : MapOver σ₁ c.P₀ c'.P₀)
    (hF : p₁.hom ≫ F'.e.hom ≫ gF.p.hom = F.e.hom)
    (hG : p₁.hom ≫ G'.e.hom ≫ gG.p.hom = G.e.hom) : ReflectsPartners gF gG := by
  intro W W' hW hW' U s t hst
  have hbox : c.ι.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1 ≤
      σ₁.left ⁻¹ᵁ (c'.ι.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W'.1) := by
    have e : (X ◁ testHom (𝟙 R)).left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1 ≤
        box X.hom (testScheme R) U.1 W'.1 := by
      rw [LanglandsStatement.whiskerLeft_testHom_id]
      refine box_mono le_rfl ?_
      intro y hy
      refine hW' ?_
      rw [PuncturedDiscData.testHom_id]
      exact hy
    intro x hx
    refine e ?_
    show (σ₁ ≫ c'.ι ≫ X ◁ testHom (𝟙 R)).left x ∈ box X.hom (testScheme R) U.1 W.1
    rw [hσ]
    exact hx
  have key : ∀ {P : c.Side} {P' : c'.Side} (g : DiscSquare.Side.Hom h P P')
      (_ : p₁.hom ≫ P'.e.hom ≫ g.p.hom = P.e.hom)
      (x : Γ(bundle P (adjointComodule k H), box X.hom (testScheme R) U.1 W.1)),
      LanglandsSpectral.comparisonHom p₁ (adjointComodule k H) hbox
          (LanglandsSpectral.comparisonHom P'.e (adjointComodule k H)
            (le_refl (c'.ι.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W'.1))
            (boxHom g (adjointComodule k H) hW U.1 x)) =
        LanglandsSpectral.comparisonHom P.e (adjointComodule k H)
          (le_refl (c.ι.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1)) x := fun {P P'} g hg x => by
    have h₁ : c'.ι.left ⁻¹ᵁ box X.hom (testScheme R) U.1 W'.1 ≤
        (c'.ι ≫ X ◁ testHom (𝟙 R)).left ⁻¹ᵁ box X.hom (testScheme R) U.1 W.1 :=
      c'.ι.left.preimage_mono (box_le_preimage_whisker (testHom (𝟙 R)) U.1 hW)
    unfold boxHom
    rw [comparisonHom_comp_mapOver P'.e g.p (adjointComodule k H) _ _ h₁,
      comparisonHom_comp_mapOver p₁ (P'.e.comp g.p) (adjointComodule k H) h₁ hbox
        (hbox.trans (σ₁.left.preimage_mono h₁))]
    exact comparisonHom_congr_hom hσ _ _ hg _ _ _ x
  rw [mem_partners] at hst ⊢
  rw [← key gF hF s, ← key gG hG t, hst]

end LanglandsTheory

end
