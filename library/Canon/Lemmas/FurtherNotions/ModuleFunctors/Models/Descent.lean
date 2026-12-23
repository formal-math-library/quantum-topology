import Canon.Lemmas.CobordismProgram.Models.LocalisationProducts
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Models.FurtherTheory.FirstVertex.Localization

/-!
# Maps over the base of an isofibration from the category of simplices

Let `p : E ⟶ B` be an isofibration of quasicategories and `π : X ⟶ B` a map.  A map over `B` from
the nerve of the category of simplices of `X` to `E` that inverts the operators fixing first
vertices comes from a map `X ⟶ E` over `B`, and this is unique up to equivalence over `B`.

## Main results

* `FurtherNotions.exists_descent`
* `FurtherNotions.areNaturallyEquivalentOver_of_firstVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation MapEdge

namespace FurtherNotions

variable {K X E B : SSet.{u}} {p : E ⟶ B} [Quasicategory E] [Quasicategory B]

/-- A transformation whose image in the base is homotopic to the constant one gives an equivalence
over the base. -/
theorem areNaturallyEquivalentOver_of_cls [InnerFibration p] {f g : K ⟶ E} {t : K ⟶ B}
    {a : K ⊗ Δ[1] ⟶ E} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (ha : IsInvertibleTransformation a)
    (hf : f ≫ p = t) {h₀ : ι₀ ≫ a ≫ p = t} {h₁ : ι₁ ≫ a ≫ p = t}
    (h : cls (a ≫ p) h₀ h₁ = 𝟙 _) : AreNaturallyEquivalentOver p f g := by
  have hg : g ≫ p = t := by rw [← a₁, Category.assoc, h₁]
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (cls_comp_cls_iff (a ≫ p) (fst _ _ ≫ t) (fst _ _ ≫ t) h₀ h₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
      (by rw [h, Category.id_comp])
  have hid : IsInvertibleTransformation (fst K Δ[1] ≫ g) := fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.id (g.app _ k)) (component_fst_comp g k).symm
      (isInvertibleEdge_id (g.app _ k))
  obtain ⟨c, c₀, c₁, cp, hc⟩ := exists_transformation_over_of_prism (r := p) a (fst _ _ ≫ g)
    (by rw [a₁, ι₀_fst_assoc]) σ σ₂ (by rw [σ₀, Category.assoc, hg]) σ₁ ha hid
  exact areNaturallyEquivalentOver_of_transformation c (c₀.trans a₀)
    (c₁.trans (ι₁_fst_assoc _ _)) (by rw [cp, hf]) hc

omit [Quasicategory B] in
/-- Homotopic transformations have one class. -/
theorem cls_eq_of_homotopic {f g : K ⟶ E} {a b : K ⊗ Δ[1] ⟶ E}
    (h : ProductLocalization.Homotopic a b) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g) : cls a a₀ a₁ = cls b b₀ b₁ := by
  subst a₁
  refine Eq.trans ?_ ((cls_comp_cls_iff a (fst K Δ[1] ≫ ι₁ ≫ a) b a₀ rfl (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) b₀ b₁).2 h)
  rw [cls_fst, Category.comp_id]

omit [Quasicategory B] in
/-- A transformation is invertible as soon as its restriction to the category of simplices is
homotopic to an invertible one. -/
theorem isInvertibleTransformation_of_firstVertex {f g : nerve X.Elements ⟶ E} {a : X ⊗ Δ[1] ⟶ E}
    {b : nerve X.Elements ⊗ Δ[1] ⟶ E} (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g)
    (h : ProductLocalization.Homotopic ((firstVertex X ▷ Δ[1]) ≫ a) b)
    (hb : IsInvertibleTransformation b) : IsInvertibleTransformation a := by
  have a₀ := h.source.symm.trans b₀
  have a₁ := h.target.symm.trans b₁
  have := isIso_cls b b₀ b₁ hb
  have : IsIso (cls _ a₀ a₁) := by rw [cls_eq_of_homotopic h a₀ a₁ b₀ b₁]; infer_instance
  have ha := (isInvertibleTransformation_iff _ a₀ a₁).2 fun k =>
    isIso_component_of_isIso_cls _ a₀ a₁ k
  intro x
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
    (ha (Pair.vertexElement x))
  rw [← Category.assoc, lift_whiskerRight, const_comp, Pair.firstVertex_vertexElement]

omit [Quasicategory E] [Quasicategory B] in
/-- The images of homotopic transformations are homotopic. -/
theorem homotopic_comp {a b : K ⊗ Δ[1] ⟶ E} (h : ProductLocalization.Homotopic a b) (p : E ⟶ B) :
    ProductLocalization.Homotopic (a ≫ p) (b ≫ p) := by
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := h
  exact ⟨σ ≫ p, by rw [← Category.assoc, σ₂], by rw [← Category.assoc, σ₀]; rfl,
    by rw [← Category.assoc, σ₁]⟩

/-- **Uniqueness.**  Maps over the base that are equivalent over it on the category of simplices are
equivalent over it. -/
theorem areNaturallyEquivalentOver_of_firstVertex {F G : X ⟶ E} (h : F ≫ p = G ≫ p)
    (hFG : AreNaturallyEquivalentOver p (firstVertex X ≫ F) (firstVertex X ≫ G)) :
    AreNaturallyEquivalentOver p F G := by
  have := hFG.innerFibration
  obtain ⟨θ, θ₀, θ₁, θp, hθ⟩ := hFG.exists_invertibleTransformation
  obtain ⟨α, α₀, α₁, hα⟩ :=
    ProductLocalization.exists_full (isLocalizationAt_firstVertex X) F G θ θ₀ θ₁
  have e₀ : ι₀ ≫ α ≫ p = F ≫ p := by rw [← Category.assoc, α₀]
  have e₁ : ι₁ ≫ α ≫ p = F ≫ p := by rw [← Category.assoc, α₁, h]
  have hp := ProductLocalization.homotopic_of_restrict (isLocalizationAt_firstVertex X)
    (a := α ≫ p) (b := fst _ _ ≫ F ≫ p) (by rw [ι₀_fst_assoc, e₀]) (by rw [ι₁_fst_assoc, e₁]) (by
      have := homotopic_comp hα p
      rwa [Category.assoc, θp, Category.assoc, ← whiskerRight_fst_assoc] at this)
  refine areNaturallyEquivalentOver_of_cls α₀ α₁
    (isInvertibleTransformation_of_firstVertex θ₀ θ₁ hα hθ) rfl (h₀ := e₀) (h₁ := e₁) ?_
  rw [cls_eq_of_homotopic hp e₀ e₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _), cls_fst]

/-- **Existence.**  A map over the base on the category of simplices that inverts the operators
fixing first vertices comes from a map over the base. -/
theorem exists_descent (hp : InfinityCat.IsIsofibration p) (π : X ⟶ B) (Ψ : nerve X.Elements ⟶ E)
    (hΨ : ∀ e, FixesFirst X e → E.IsInvertibleEdge (Ψ.app _ e)) (h : Ψ ≫ p = firstVertex X ≫ π) :
    ∃ Φ : X ⟶ E, Φ ≫ p = π ∧ AreNaturallyEquivalentOver p (firstVertex X ≫ Φ) Ψ := by
  have := hp.2.2.1
  obtain ⟨Φ₀, hΦ₀⟩ := exists_extension (isLocalizationAt_firstVertex X) inferInstance Ψ hΨ
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := areNaturallyEquivalent_iff_natEquiv.2 hΦ₀
  have t₀ : ι₀ ≫ θ ≫ p = firstVertex X ≫ Φ₀ ≫ p := by rw [← Category.assoc, θ₀, Category.assoc]
  have t₁ : ι₁ ≫ θ ≫ p = firstVertex X ≫ π := by rw [← Category.assoc, θ₁, h]
  obtain ⟨α, α₀, α₁, hα⟩ := ProductLocalization.exists_full (isLocalizationAt_firstVertex X)
    (Φ₀ ≫ p) π (θ ≫ p) t₀ t₁
  have hα' := isInvertibleTransformation_of_firstVertex t₀ t₁ hα (hθ.image p)
  have hα₀ := hα.source.symm.trans t₀
  have hα₁ := hα.target.symm.trans t₁
  obtain ⟨H, H₀, Hp, hH⟩ := hp.exists_lift_transformation Φ₀ α α₀.symm hα'
  have a₀ : ι₀ ≫ (firstVertex X ▷ Δ[1]) ≫ H = firstVertex X ≫ Φ₀ := by rw [ι₀_comp_assoc, H₀]
  have a₁ : ι₁ ≫ (firstVertex X ▷ Δ[1]) ≫ H = firstVertex X ≫ ι₁ ≫ H := ι₁_comp_assoc _ _
  have := isIso_cls _ a₀ a₁ (hH.restrict (firstVertex X))
  have := isIso_cls θ θ₀ θ₁ hθ
  obtain ⟨b, b₀, b₁, hb⟩ := exists_cls_eq (inv (cls _ a₀ a₁) ≫ cls θ θ₀ θ₁)
  have : IsIso (cls b b₀ b₁) := by rw [hb]; infer_instance
  have hΦ : (ι₁ ≫ H) ≫ p = π := by rw [Category.assoc, Hp, α₁]
  refine ⟨ι₁ ≫ H, hΦ, areNaturallyEquivalentOver_of_cls b₀ b₁
    ((isInvertibleTransformation_iff b b₀ b₁).2 fun k => isIso_component_of_isIso_cls b b₀ b₁ k)
    (t := firstVertex X ≫ π) (by rw [Category.assoc, hΦ])
    (h₀ := by rw [← Category.assoc, b₀, Category.assoc, hΦ])
    (h₁ := by rw [← Category.assoc, b₁, h]) ?_⟩
  have key := cls_comp_congr (cls_comp_postcomp p (show cls _ a₀ a₁ ≫ cls b b₀ b₁ = cls θ θ₀ θ₁ by
      rw [hb, IsIso.hom_inv_id_assoc])) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) Hp)) rfl rfl
    hα₀ hα₁ (by rw [← Category.assoc, b₀, Category.assoc, hΦ]) (by rw [← Category.assoc, b₁, h])
    t₀ t₁
  have := isIso_cls _ t₀ t₁ (hθ.image p)
  rw [cls_eq_of_homotopic hα hα₀ hα₁ t₀ t₁] at key
  exact (cancel_epi (cls _ t₀ t₁)).1 (key.trans (Category.comp_id _).symm)

end FurtherNotions
