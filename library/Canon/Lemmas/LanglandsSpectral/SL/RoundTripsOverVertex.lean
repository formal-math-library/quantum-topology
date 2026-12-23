import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripColimit

/-!
# Cocones of round trips from one arrow over the vertex of a cone

Let `e ⊣ e'` be an adjunction of families over a base `E`, `Q` a functor out of the second family
with a transformation `δ` from `pull ≫ Q` to the projection, and let cones from `A` and from `Y`
map to the two families, compatibly with `ev : A ⟶ Y` and with `p : L ⟶ Y`, as do sheaves on the
Ran space to sheaves on the powers of a curve.  An arrow `θ : ev g ⟶ p d` gives a transformation
of sections.  If its transpose is invertible at each object of `E`, the cocone of the two counits
at `d` is a colimit cocone as soon as that of the arrow is one.

## Main results

* `LanglandsSpectral.isColimitCocone_counits_of_arrow`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

open InfinityCat InfinityCat.MapEdge

variable {E A Y L N : SSet.{u}} {R M : SSet.QCat.{u}} {e : R ⟶ M} {e' : M ⟶ R}

/-- An edge of the vertex of a cone as a transformation of the sections at its ends. -/
def sectionArrow (coneY : Y ⊗ E ⟶ N) {a b : Y _⦋0⦌} (θ : Edge a b) : E ⊗ Δ[1] ⟶ N :=
  lift (snd E Δ[1] ≫ SSet.yonedaEquiv.symm θ.edge) (fst E Δ[1]) ≫ coneY

/-- The transformation of an edge starts at the section of its source. -/
theorem ι₀_sectionArrow (coneY : Y ⊗ E ⟶ N) {a b : Y _⦋0⦌} (θ : Edge a b) :
    ι₀ ≫ sectionArrow coneY θ = lift (SSet.const a) (𝟙 E) ≫ coneY := by
  rw [sectionArrow, comp_lift_assoc, ι₀_snd_edge, ι₀_fst]

/-- The transformation of an edge ends at the section of its target. -/
theorem ι₁_sectionArrow (coneY : Y ⊗ E ⟶ N) {a b : Y _⦋0⦌} (θ : Edge a b) :
    ι₁ ≫ sectionArrow coneY θ = lift (SSet.const b) (𝟙 E) ≫ coneY := by
  rw [sectionArrow, comp_lift_assoc, ι₁_snd_edge, ι₁_fst]

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable [SSet.Quasicategory L]

/-- **Colimit cocones of round trips from one arrow.** -/
theorem isColimitCocone_counits_of_arrow (adj : InfinityCat.Adjunction e e')
    (Q : M.obj ⟶ L) (pull : L ⊗ E ⟶ M.obj) (δ : (L ⊗ E) ⊗ Δ[1] ⟶ L) (δ₀ : ι₀ ≫ δ = pull ≫ Q)
    (δ₁ : ι₁ ≫ δ = fst L E) (coneA : A ⊗ E ⟶ R.obj) (coneY : Y ⊗ E ⟶ M.obj) (ev : A ⟶ Y)
    (p : L ⟶ Y) (hs : coneA ≫ e.hom = ev ▷ E ≫ coneY) (hp : p ▷ E ≫ coneY = pull)
    {d : L _⦋0⦌} {g : A _⦋0⦌} (θ : Edge (ev.app _ g) (p.app _ d))
    (hinv : ∀ τ : E ⊗ Δ[1] ⟶ R.obj, ∀ (τ₀ : ι₀ ≫ τ = lift (SSet.const g) (𝟙 E) ≫ coneA)
      (τ₁ : ι₁ ≫ τ = (lift (SSet.const d) (𝟙 E) ≫ pull) ≫ e'.hom),
      cls ((lift (SSet.const g) (𝟙 E) ≫ coneA) ▷ Δ[1] ≫ adj.unit) (adj.ι₀_whisker_unit _)
          (adj.ι₁_whisker_unit _) ≫
        cls (f := ((lift (SSet.const g) (𝟙 E) ≫ coneA) ≫ e.hom) ≫ e'.hom)
          (g := (lift (SSet.const d) (𝟙 E) ≫ pull) ≫ e'.hom) (sectionArrow coneY θ ≫ e'.hom)
          (by rw [reassoc_of% ι₀_sectionArrow coneY θ]; simp [reassoc_of% hs])
          (by rw [reassoc_of% ι₁_sectionArrow coneY θ]; simp [← hp]) =
        cls τ τ₀ τ₁ → InfinityCat.IsInvertibleTransformation τ)
    (hcol : ∀ (h : E ⊗ Δ[1] ⟶ L)
      (h₀ : ι₀ ≫ h = ((lift (SSet.const g) (𝟙 E) ≫ coneA) ≫ e.hom) ≫ Q)
      (h₁ : ι₁ ≫ h = SSet.const d),
      cls (g := (lift (SSet.const d) (𝟙 E) ≫ pull) ≫ Q) (sectionArrow coneY θ ≫ Q)
          (by rw [reassoc_of% ι₀_sectionArrow coneY θ]; simp [reassoc_of% hs])
          (by rw [reassoc_of% ι₁_sectionArrow coneY θ]; simp [← hp]) ≫
        cls (g := SSet.const d) (lift (SSet.const d) (𝟙 E) ▷ Δ[1] ≫ δ)
          (by rw [ι₀_comp_assoc, δ₀, Category.assoc])
          (by rw [ι₁_comp_assoc, δ₁, lift_fst]) = cls h h₀ h₁ → IsColimitCocone h d)
    (c : E ⊗ Δ[1] ⟶ L)
    (c₀ : ι₀ ≫ c = (((lift (SSet.const d) (𝟙 E) ≫ pull) ≫ e'.hom) ≫ e.hom) ≫ Q)
    (c₁ : ι₁ ≫ c = SSet.const d)
    (hc : cls (g := (lift (SSet.const d) (𝟙 E) ≫ pull) ≫ Q)
          (((lift (SSet.const d) (𝟙 E) ≫ pull) ▷ Δ[1] ≫ adj.counit) ≫ Q)
          (by rw [← Category.assoc, adj.ι₀_whisker_counit])
          (by rw [← Category.assoc, adj.ι₁_whisker_counit]) ≫
        cls (g := SSet.const d) (lift (SSet.const d) (𝟙 E) ▷ Δ[1] ≫ δ)
          (by rw [ι₀_comp_assoc, δ₀, Category.assoc])
          (by rw [ι₁_comp_assoc, δ₁, lift_fst]) = cls c c₀ c₁) :
    IsColimitCocone c d := by
  let σ := lift (SSet.const g) (𝟙 E) ≫ coneA
  let f := lift (SSet.const d) (𝟙 E) ≫ pull
  let a := sectionArrow coneY θ
  have a₀ : ι₀ ≫ a = σ ≫ e.hom := by
    simp [a, σ, ι₀_sectionArrow, hs]
  have a₁ : ι₁ ≫ a = f := by
    simp [a, f, ι₁_sectionArrow, ← hp]
  obtain ⟨τ, τ₀, τ₁, hτ⟩ := exists_cls_eq
    (cls (σ ▷ Δ[1] ≫ adj.unit) (adj.ι₀_whisker_unit σ) (adj.ι₁_whisker_unit σ) ≫
      cls (a ≫ e'.hom) (by rw [← Category.assoc, a₀] : ι₀ ≫ a ≫ e'.hom = (σ ≫ e.hom) ≫ e'.hom)
        (by rw [← Category.assoc, a₁] : ι₁ ≫ a ≫ e'.hom = f ≫ e'.hom))
  have hτi := hinv τ τ₀ τ₁ hτ.symm
  have hsymm := adj.cls_transpose_symm a₀ a₁ τ₀ τ₁ hτ.symm
  have hQ := cls_comp_postcomp Q hsymm
  obtain ⟨i, i₀, i₁, hi⟩ := exists_cls_eq
    (cls (f := (σ ≫ e.hom) ≫ Q) (g := f ≫ Q) (a ≫ Q) (by rw [← Category.assoc, a₀])
        (by rw [← Category.assoc, a₁]) ≫
      cls (g := SSet.const d) (lift (SSet.const d) (𝟙 E) ▷ Δ[1] ≫ δ)
          (by rw [ι₀_comp_assoc, δ₀, Category.assoc])
          (by rw [ι₁_comp_assoc, δ₁, lift_fst]))
  have hcolim := hcol i i₀ i₁ hi.symm
  have W₀ : ι₀ ≫ (τ ≫ e.hom) ≫ Q = (σ ≫ e.hom) ≫ Q := by simp [reassoc_of% τ₀, σ]
  have W₁ : ι₁ ≫ (τ ≫ e.hom) ≫ Q = ((f ≫ e'.hom) ≫ e.hom) ≫ Q := by simp [reassoc_of% τ₁, f]
  have hWi : InfinityCat.IsInvertibleTransformation ((τ ≫ e.hom) ≫ Q) := fun k => by
    refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (e.hom ≫ Q)) ?_ ((hτi k).map _)
    simp only [SSet.yonedaEquiv_comp]
    rfl
  have : IsIso (cls ((τ ≫ e.hom) ≫ Q) W₀ W₁) := MapEdge.isIso_cls _ W₀ W₁ hWi
  obtain ⟨W', W'₀, W'₁, hW', hW'i⟩ := exists_cls_comp_eq_id ((τ ≫ e.hom) ≫ Q) W₀ W₁ hWi
  refine isColimitCocone_of_invertible_comp hW'i W'₀ W'₁ hcolim i₀ i₁ c₀ c₁ ?_
  rw [← hc, hi]
  exact (congrArg (fun t => cls W' W'₀ W'₁ ≫ t ≫ _) hQ.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hW').trans (Category.id_comp _)))).trans rfl))

end LanglandsSpectral

end
