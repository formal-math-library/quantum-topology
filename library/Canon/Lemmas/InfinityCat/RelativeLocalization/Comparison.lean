import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Localizations over the nerve of a category

Let `p : D ⥤ I` be a functor along which isomorphisms lift and let `L : nerve D ⟶ E` be a
localization with a map `q` to the nerve of `I` over `p`.  If one such localization is a
coCartesian fibration, then every one is: the comparison equivalence keeps coCartesian edges and
isomorphisms of the base lift to every localization.

## Main results

* `InfinityCat.exists_vertexIso_of_isLocalizationAt`: localizations are essentially
  surjective.
* `InfinityCat.exists_isEquivalence_of_isLocalizationAt`: localizations are unique.
* `InfinityCat.RelativeLocalization.isCoCartesianFibration_of_isLocalizationAt`.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

open CobordismGeneral.Localisation

section Localization

variable {A B B' : SSet.{u}} {S : A _⦋1⦌ → Prop} {L : A ⟶ B} {L' : A ⟶ B'}

/-- Every vertex of a localization is isomorphic to the image of a vertex. -/
theorem exists_vertexIso_of_isLocalizationAt [Quasicategory A] [Quasicategory B]
    (hL : IsLocalizationAt S L) (x : B _⦋0⦌) :
    ∃ a : A _⦋0⦌, B.VertexIso (L.app _ a) x := by
  let P : Set (B _⦋0⦌) := {x | ∃ a : A _⦋0⦌, B.VertexIso (L.app _ a) x}
  let L₀ : A ⟶ (fullSubcomplex B P : SSet.{u}) := SSet.Subcomplex.lift L
    (range_le_fullSubcomplex L fun a => ⟨a, ⟨Iso.refl _⟩⟩)
  obtain ⟨r, hr⟩ := exists_extension hL inferInstance L₀ fun e he => by
    obtain ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩ := isInvertibleEdge_fullSubcomplex (L₀.app _ e)
      (isInvertibleEdge_mk' (hL.1 e he))
    exact isInvertibleEdge_of_left_right _ cg cl
  have h : NatEquiv (r ≫ (fullSubcomplex B P).ι) (𝟙 B) := natEquiv_of_comp hL inferInstance (by
    rw [← Category.assoc, Category.comp_id]
    exact natEquiv_comp_right hr _)
  obtain ⟨a, ⟨i⟩⟩ : (r.app (op ⦋0⦌) x).1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (r.app _ x).2
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv h) x
  exact ⟨a, ⟨i ≪≫ j⟩⟩

/-- Two localizations at the same class are equivalent under their source. -/
theorem exists_isEquivalence_of_isLocalizationAt [Quasicategory B] [Quasicategory B']
    (hL : IsLocalizationAt S L) (hL' : IsLocalizationAt S L') :
    ∃ T : B ⟶ B', IsEquivalence T ∧ NatEquiv (L ≫ T) L' := by
  obtain ⟨T, hT⟩ := exists_extension hL inferInstance L' hL'.1
  obtain ⟨G, hG⟩ := exists_extension hL' inferInstance L hL.1
  refine ⟨T, ⟨inferInstance, inferInstance, G, ?_, ?_⟩, hT⟩
  · refine areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_of_comp hL inferInstance ?_))
    rw [← Category.assoc, Category.comp_id]
    exact natEquiv_trans (natEquiv_comp_right hT G) hG
  · refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL' inferInstance ?_)
    rw [← Category.assoc, Category.comp_id]
    exact natEquiv_trans (natEquiv_comp_right hG T) hT

end Localization

section Nerve

variable {I : Type (max v w)} [Category.{v} I] {X : SSet.{max v w}}

/-- Naturally equivalent maps to the nerve of a category differ by a natural isomorphism. -/
theorem exists_natural_iso_of_natEquiv [Quasicategory X] {f g : X ⟶ nerve I}
    (h : NatEquiv f g) :
    ∃ θ : ∀ x, nerveEquiv (f.app _ x) ≅ nerveEquiv (g.app _ x), ∀ {x y : X _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map f) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_natEquiv h
  have : ∀ x, IsIso (nerve.homEquiv (componentEdge H h₀ h₁ x)) := fun x =>
    (isInvertibleEdge_iff_isIso_homEquiv _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
        (component_eq_app_σ H x) (hH x))
  exact ⟨fun x => asIso (nerve.homEquiv (componentEdge H h₀ h₁ x)),
    fun e => homEquiv_map_comp_componentEdge H h₀ h₁ e⟩

/-- The image of an edge in a nerve is its morphism. -/
theorem app_eq_mk₁_homEquiv (q : X ⟶ nerve I) {x y : X _⦋0⦌} (e : Edge x y) :
    q.app _ e.edge = ComposableArrows.mk₁ (nerve.homEquiv (e.map q)) :=
  (((nerve.mk₁_homEquiv_apply (e.map q)).trans (ComposableArrows.mk₁_hom _)).symm :
    (e.map q).edge = _)

/-- Two composable coCartesian edges over morphisms compose to a coCartesian edge over their
composite. -/
theorem exists_coCartesianEdge_comp {q : X ⟶ nerve I} (hq : InnerFibration q) {a b c : I}
    {e e' : X _⦋1⦌} (hs : X.δ 0 e = X.δ 1 e') {β : a ⟶ b} {γ : b ⟶ c}
    (he : q.app _ e = ComposableArrows.mk₁ β) (he' : q.app _ e' = ComposableArrows.mk₁ γ)
    (hce : IsCoCartesianEdge q e) (hce' : IsCoCartesianEdge q e') :
    ∃ g : X _⦋1⦌, X.δ 1 g = X.δ 1 e ∧ X.δ 0 g = X.δ 0 e' ∧
      q.app _ g = ComposableArrows.mk₁ (β ≫ γ) ∧ IsCoCartesianEdge q g := by
  obtain ⟨t, h₂, h₀, ht⟩ := exists_two_simplex_of_innerFibration hq e e' hs
    (ComposableArrows.mk₂ β γ) ((nerve.δ₂_mk₂_eq β γ).trans he.symm)
    ((nerve.δ₀_mk₂_eq β γ).trans he'.symm)
  refine ⟨X.δ 1 t, ?_, ?_, ?_, IsCoCartesianEdge.long_of_triangle hq t (h₂.symm ▸ hce) (h₀.symm ▸ hce')⟩
  · rw [← h₂]
    exact SSet.δ_comp_δ_self_apply (S := X) (i := 1) t
  · rw [← h₀]
    exact (SSet.δ_comp_δ_self_apply (S := X) (i := 0) t).symm
  · rw [δ_naturality_apply, ht, nerve.δ₁_mk₂_eq]

end Nerve

namespace RelativeLocalization

variable {D I : Type (max v w)} [Category.{v} D] [Category.{v} I] {p : D ⥤ I}

/-- Isomorphisms of the base lift to invertible, hence coCartesian, edges of a localization. -/
theorem exists_coCartesianEdge_of_iso {X : SSet.{max v w}} [Quasicategory X]
    {S : (nerve D) _⦋1⦌ → Prop} {L : nerve D ⟶ X} {q : X ⟶ nerve I}
    (hL : IsLocalizationAt S L) (hLq : L ≫ q = nerveMap p)
    (hp : ∀ (d : D) {i : I} (α : p.obj d ≅ i), ∃ (d' : D) (φ : d ≅ d'),
      p.IsHomLift α.hom φ.hom)
    (x : X _⦋0⦌) {i : I} (α : nerveEquiv (q.app _ x) ≅ i) :
    ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ q.app _ e = ComposableArrows.mk₁ α.hom ∧
      IsCoCartesianEdge q e := by
  have hq := innerFibration_of_quasicategory_nerve q
  obtain ⟨a, ⟨i₀⟩⟩ := exists_vertexIso_of_isLocalizationAt hL x
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso i₀.symm
  obtain ⟨d, rfl⟩ := (nerveEquiv (C := D)).symm.surjective a
  have hd : nerveEquiv (C := I) (q.app (op ⦋0⦌) (L.app (op ⦋0⦌) (nerveEquiv.symm d))) = p.obj d :=
    congrArg (fun φ : nerve D ⟶ nerve I =>
      nerveEquiv (C := I) (φ.app (op ⦋0⦌) (nerveEquiv.symm d))) hLq
  let β : nerveEquiv (q.app _ x) ⟶ p.obj d := nerve.homEquiv (g.map q) ≫ eqToHom hd
  have : IsIso β := by
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (hg.map q)
    infer_instance
  obtain ⟨d', φ, hφ⟩ := hp d ((asIso β).symm ≪≫ α)
  let e₁ : X _⦋1⦌ := L.app _ (ComposableArrows.mk₁ φ.hom)
  have hqg : q.app _ g.edge = ComposableArrows.mk₁ β :=
    (app_eq_mk₁_homEquiv q g).trans ((mk₁_eq_mk₁_iff _ _).2 ⟨rfl, hd, by
      simp only [β, Category.assoc, eqToHom_trans]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)
  have hqe₁ : q.app _ e₁ = ComposableArrows.mk₁ (inv β ≫ α.hom) := by
    refine (congrArg (fun ψ : nerve D ⟶ nerve I =>
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.hom)) hLq).trans
      ((nerveMap_app_mk₁ (F := p) φ.hom).trans ?_)
    refine (mk₁_eq_mk₁_iff _ _).2
      ⟨rfl, IsHomLift.codomain_eq p ((asIso β).symm ≪≫ α).hom φ.hom, ?_⟩
    rw [IsHomLift.fac' p ((asIso β).symm ≪≫ α).hom φ.hom]
    simp
  have hs : X.δ 0 g.edge = X.δ 1 e₁ := g.tgt_eq.trans
    ((congrArg (L.app (op ⦋0⦌)) (show nerveEquiv.symm d = (nerve D).δ 1
      (ComposableArrows.mk₁ φ.hom) from ComposableArrows.ext₀ rfl)).trans (δ_naturality_apply L _ _))
  obtain ⟨e, h₁, -, he, hc⟩ := exists_coCartesianEdge_comp hq hs hqg hqe₁
    (isCoCartesianEdge_of_isInvertibleEdge hq g (by
      obtain ⟨g', l', ⟨c⟩, ⟨c'⟩⟩ := hg
      exact isInvertibleEdge_of_left_right g c c'))
    (isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' e₁)
      (LocalizationExistence.isInvertibleEdge_app L (isInvertibleEdge_nerve_mk₁ φ.hom)))
  refine ⟨e, h₁.trans g.src_eq, he.trans ?_, hc⟩
  rw [IsIso.hom_inv_id_assoc]

/-- **Every localization of an opfibration is a coCartesian fibration** when one is. -/
theorem isCoCartesianFibration_of_isLocalizationAt {E E' : SSet.{max v w}} [Quasicategory E]
    [Quasicategory E'] {S : (nerve D) _⦋1⦌ → Prop} {L : nerve D ⟶ E} {q : E ⟶ nerve I}
    {L' : nerve D ⟶ E'} {q' : E' ⟶ nerve I} (hq : IsCoCartesianFibration q)
    (hL : IsLocalizationAt S L) (hL' : IsLocalizationAt S L')
    (hLq : L ≫ q = nerveMap p) (hLq' : L' ≫ q' = nerveMap p)
    (hp : ∀ (d : D) {i : I} (α : p.obj d ≅ i), ∃ (d' : D) (φ : d ≅ d'),
      p.IsHomLift α.hom φ.hom) :
    IsCoCartesianFibration q' := by
  have hq' := innerFibration_of_quasicategory_nerve q'
  refine ⟨hq', fun x f hf => ?_⟩
  obtain ⟨T, hT, hLT⟩ := exists_isEquivalence_of_isLocalizationAt hL hL'
  obtain ⟨θ, hθ⟩ := exists_natural_iso_of_natEquiv (f := q) (g := T ≫ q')
    (natEquiv_symm (natEquiv_of_comp hL inferInstance (by
      rw [← Category.assoc, hLq, ← hLq']
      exact natEquiv_comp_right hLT q')))
  obtain ⟨-, -, G, -, hGT⟩ := id hT
  obtain ⟨i₀⟩ := vertexIso_app_of_areNaturallyEquivalent hGT x
  obtain ⟨z, g₁, hg₁⟩ : ∃ (z : E _⦋0⦌) (g₁ : Edge x (T.app _ z)), IsInvertibleEdge g₁ :=
    ⟨G.app _ x, exists_isInvertibleEdge_of_iso i₀.symm⟩
  obtain ⟨a', j, f₁, rfl⟩ := ComposableArrows.mk₁_surjective (C := I) f
  obtain rfl : a' = nerveEquiv (q'.app _ x) := congrArg nerveEquiv hf
  obtain ⟨α₁, hα₁, hqg₁⟩ : ∃ α₁ : nerveEquiv (C := I) (q'.app (op ⦋0⦌) x) ⟶
      nerveEquiv (C := I) (q'.app (op ⦋0⦌) (T.app (op ⦋0⦌) z)),
      IsIso α₁ ∧ q'.app _ g₁.edge = ComposableArrows.mk₁ α₁ :=
    ⟨_, (isInvertibleEdge_iff_isIso_homEquiv _).1 (hg₁.map q'), app_eq_mk₁_homEquiv q' g₁⟩
  let ι := @inv _ _ _ _ α₁ hα₁
  obtain ⟨e, he₁, he, hec⟩ := hq.2 z (ComposableArrows.mk₁ ((θ z).hom ≫ ι ≫ f₁))
    (ComposableArrows.ext₀ rfl)
  subst he₁
  obtain ⟨h0, h1, he'⟩ :=
    (mk₁_eq_mk₁_iff _ _).1 ((app_eq_mk₁_homEquiv q (Edge.mk' e)).symm.trans he)
  subst h1
  let h₂ := nerve.homEquiv (((Edge.mk' e).map T).map q')
  have hh₂ : α₁ ≫ h₂ ≫ (θ (E.δ 0 e)).inv = f₁ := by
    have key : ∀ {A B C C' F : I} (α : A ⟶ B) [IsIso α] (s : C ≅ B) (t : F ≅ C') (h : B ⟶ C')
        (a : C ⟶ F) (f : A ⟶ F), a ≫ t.hom = s.hom ≫ h → a = s.hom ≫ inv α ≫ f →
          α ≫ h ≫ t.inv = f := fun α _ s t h a f e₁ e₂ => by
      rw [← cancel_epi (inv α), IsIso.inv_hom_id_assoc, ← cancel_epi s.hom,
        ← Category.assoc, ← e₁, Category.assoc, Iso.hom_inv_id, Category.comp_id, e₂]
    exact key α₁ (θ (E.δ 1 e)) (θ (E.δ 0 e)) h₂ _ f₁ (hθ (Edge.mk' e)) (by simpa using he')
  obtain ⟨g₃, hg₃, hqg₃, hg₃c⟩ := exists_coCartesianEdge_of_iso hL' hLq' hp
    (T.app _ (E.δ 0 e)) (θ (E.δ 0 e)).symm
  have hc₁ : IsCoCartesianEdge q' g₁.edge := isCoCartesianEdge_of_isInvertibleEdge hq' g₁ (by
    obtain ⟨g', l', ⟨c⟩, ⟨c'⟩⟩ := hg₁
    exact isInvertibleEdge_of_left_right g₁ c c')
  have hc₂ : IsCoCartesianEdge q' (T.app _ e) := hT.isCoCartesianEdge_app θ hθ hec
  obtain ⟨g₄, hg₄, hg₄', hqg₄, hg₄c⟩ := exists_coCartesianEdge_comp hq'
    (g₁.tgt_eq.trans (δ_naturality_apply T _ _)) hqg₁
    (app_eq_mk₁_homEquiv q' ((Edge.mk' e).map T)) hc₁ hc₂
  obtain ⟨g₅, hg₅, -, hqg₅, hg₅c⟩ := exists_coCartesianEdge_comp hq'
    (hg₄'.trans ((δ_naturality_apply T _ _).symm.trans hg₃.symm)) hqg₄ hqg₃ hg₄c hg₃c
  refine ⟨g₅, hg₅.trans (hg₄.trans g₁.src_eq), hqg₅.trans ?_, hg₅c⟩
  exact congrArg ComposableArrows.mk₁ ((Category.assoc _ _ _).trans hh₂)

end RelativeLocalization

end InfinityCat
