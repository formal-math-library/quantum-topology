/-
Functors between categories of morphisms of 2-vector spaces.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.TwoVectHom
import Canon.Lemmas.FurtherProofs.CatC.SemisimpleFunctors

/-!
# Morphisms of 2-vector spaces as functors

Let `e` be the unit of a bicategory of 2-vector spaces.  A morphism `f : a ⟶ b` is known by the
functor from `e ⟶ a` to `e ⟶ b` that composes with `f`, which is right exact and linear, and all
such functors arise.

## Main results

* `FurtherProofs.CatC.IsTwoVect.existsUnique_whiskerLeft`: 2-morphisms are the transformations of
  the functors.
* `FurtherProofs.CatC.IsTwoVect.exists_postcomp_iso`: right exact linear functors compose with a
  morphism.
-/

open CategoryTheory CategoryTheory.Limits Bicategory

universe w v u

namespace FurtherProofs.CatC.IsTwoVect

variable {B : Type u} [Bicategory.{w, v} B] {e : B} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]

/-- Transformations of composition functors commute with composition. -/
theorem app_comp (h : IsTwoVect e) {a b : B} {f f' : a ⟶ b} {θ : ∀ u : e ⟶ a, u ≫ f ⟶ u ≫ f'}
    (hθ : ∀ {u v : e ⟶ a} (g : u ⟶ v), g ▷ f ≫ θ v = θ u ≫ g ▷ f') (w : e ⟶ e) (j : e ⟶ a) :
    θ (w ≫ j) = (α_ w j f).hom ≫ w ◁ θ j ≫ (α_ w j f').inv := by
  classical
  have hl := @h.isLeftAdjoint
  obtain ⟨n, t, i, p, h1, h2, h3⟩ := h.isSimpleBasis.exists_sum w
  let c : Bicone fun _ : Fin n => 𝟙 e :=
    { pt := w, π := p, ι := i, ι_π := fun k l => by
        by_cases hk : k = l
        · subst hk
          simp [h1]
        · simp [hk, h2 k l hk] }
  have hc : IsColimit (Cofan.mk w i) := (isBilimitOfTotal c h3).isColimit
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (postcomp e f) _ _
    (isColimitCofanMkObjOfIsColimit (postcomp e j) _ _ hc)) _ _ fun k => ?_
  change i k ▷ j ▷ f ≫ θ (w ≫ j) = i k ▷ j ▷ f ≫ (α_ w j f).hom ≫ w ◁ θ j ≫ (α_ w j f').inv
  have h4 : θ (𝟙 e ≫ j) = (λ_ j).hom ▷ f ≫ θ j ≫ (λ_ j).inv ▷ f' := by
    rw [reassoc_of% hθ]
    simp
  rw [hθ, h4, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp

/-- Transformations of composition functors come from unique 2-morphisms. -/
theorem existsUnique_whiskerLeft (h : IsTwoVect e) {a b : B} {f f' : a ⟶ b}
    (τ : postcomp e f ⟶ postcomp e f') : ∃! α : f ⟶ f', ∀ u : e ⟶ a, u ◁ α = τ.app u := by
  have hl := @h.isLeftAdjoint
  have hr := @h.isRightAdjoint
  obtain ⟨n, i, p, -, -, c, ⟨hc⟩⟩ := h.exists_sum a
  let θ : ∀ u : e ⟶ a, u ≫ f ⟶ u ≫ f' := τ.app
  have hθ : ∀ {u v : e ⟶ a} (g : u ⟶ v), g ▷ f ≫ θ v = θ u ≫ g ▷ f' := fun g => τ.naturality g
  change ∃! α : f ⟶ f', ∀ u : e ⟶ a, u ◁ α = θ u
  let α : f ⟶ f' := Cofan.IsColimit.desc (isColimitRight hc f) fun s =>
    (α_ (p s) (i s) f).hom ≫ p s ◁ θ (i s) ≫ (α_ (p s) (i s) f').inv ≫ c s ▷ f' ≫ (λ_ f').hom
  have hα : ∀ s, (c s ▷ f ≫ (λ_ f).hom) ≫ α = (α_ (p s) (i s) f).hom ≫ p s ◁ θ (i s) ≫
      (α_ (p s) (i s) f').inv ≫ c s ▷ f' ≫ (λ_ f').hom :=
    fun s => Cofan.IsColimit.fac (isColimitRight hc f) _ s
  refine ⟨α, fun u => ?_, fun β hβ => ?_⟩
  · refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (precomp b u) _ _
      (isColimitRight hc f)) _ _ fun s => ?_
    change u ◁ (c s ▷ f ≫ (λ_ f).hom) ≫ u ◁ α = u ◁ (c s ▷ f ≫ (λ_ f).hom) ≫ θ u
    rw [← whiskerLeft_comp, hα]
    have h1 := hθ ((α_ u (p s) (i s)).hom ≫ u ◁ c s ≫ (ρ_ u).hom)
    rw [app_comp h hθ (u ≫ p s) (i s)] at h1
    simp only [comp_whiskerRight, Category.assoc] at h1
    have h2 : (α_ u (p s ≫ i s) f).hom ≫ u ◁ (c s ▷ f ≫ (λ_ f).hom) =
        (u ◁ c s) ▷ f ≫ (ρ_ u).hom ▷ f := by simp
    rw [← cancel_epi (α_ u (p s ≫ i s) f).hom, ← cancel_epi ((α_ u (p s) (i s)).hom ▷ f),
      reassoc_of% h2, h1]
    simp
  · refine Cofan.IsColimit.hom_ext (isColimitRight hc f) _ _ fun s => ?_
    change (c s ▷ f ≫ (λ_ f).hom) ≫ β = (c s ▷ f ≫ (λ_ f).hom) ≫ α
    rw [hα, ← hβ, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
    simp

/-- Right exact linear functors are composition functors. -/
theorem exists_postcomp_iso (h : IsTwoVect e) {a b : B} (F : (e ⟶ a) ⥤ (e ⟶ b))
    [PreservesFiniteColimits F]
    (hF : ∀ (u : e ⟶ a) (z : ℂ), F.map (scalar u z) = scalar (F.obj u) z) :
    ∃ f : a ⟶ b, Nonempty (postcomp e f ≅ F) := by
  have hl := @h.isLeftAdjoint
  have hr := @h.isRightAdjoint
  have := h.hasFiniteCoproducts
  obtain ⟨n, i, p, ψ, h0, c, ⟨hc⟩⟩ := h.exists_sum a
  obtain ⟨_, _, hz, -, -⟩ := h.exists_linear a
  have hi := h.isSimpleBasis_of_isColimit hz ψ h0 hc
  obtain ⟨_, _, hz', -, -⟩ := h.exists_linear b
  have hlin : ∀ (G : (e ⟶ a) ⥤ (e ⟶ b)) [PreservesFiniteColimits G],
      (∀ (u : e ⟶ a) (z : ℂ), G.map (scalar u z) = scalar (G.obj u) z) →
        G.Additive ∧ G.Linear ℂ := fun G _ hG => by
    have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := e ⟶ a)
    have := hasZeroObject_of_hasInitial_object (C := e ⟶ a)
    have := hasZeroObject_of_hasInitial_object (C := e ⟶ b)
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
    refine ⟨Functor.additive_of_preservesBinaryBiproducts G, ⟨fun {u v} g z => ?_⟩⟩
    rw [← Category.id_comp g, ← Linear.smul_comp, hz, G.map_comp, hG, ← hz', G.map_comp, G.map_id]
    simp
  -- the morphism with the values of `F` at the simple objects
  let f : a ⟶ b := ∐ fun t => p t ≫ F.obj (i t)
  have φ : ∀ s, (postcomp e f).obj (i s) ≅ F.obj (i s) := fun s => by
    have : IsIso (i s ◁ Sigma.ι (fun t => p t ≫ F.obj (i t)) s) :=
      isIso_of_isInitial (isColimitCofanMkObjOfIsColimit (precomp b (i s)) _ _
        (coproductIsCoproduct fun t => p t ≫ F.obj (i t))) fun t hs =>
          ⟨((h0 s t hs.symm).some.isInitialObj (postcomp e (F.obj (i t))) _).ofIso (α_ _ _ _)⟩
    exact (asIso (i s ◁ Sigma.ι (fun t => p t ≫ F.obj (i t)) s)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (ψ s).some _ ≪≫ λ_ _
  obtain ⟨h1, h2⟩ := hlin F hF
  have := h.preservesFiniteColimits_postcomp (e := e) f
  obtain ⟨h3, h4⟩ := hlin (postcomp e f) fun u z => scalar_whiskerRight u f z
  obtain ⟨τ, hτ, -⟩ := hi.existsUnique_natTrans fun s => (φ s).hom
  obtain ⟨τ', hτ', -⟩ := hi.existsUnique_natTrans fun s => (φ s).inv
  exact ⟨f, ⟨⟨τ, τ',
    (hi.existsUnique_natTrans fun s => 𝟙 _).unique (by simp [hτ, hτ']) fun s => rfl,
    (hi.existsUnique_natTrans fun s => 𝟙 _).unique (by simp [hτ, hτ']) fun s => rfl⟩⟩⟩

end FurtherProofs.CatC.IsTwoVect
