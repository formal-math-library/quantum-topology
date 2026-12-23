import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.Stable.SquarePasting

/-!
# Families of diagrams out of initial extensions

A diagram `z` that is an initial extension along `j` has a family to every diagram `z'` over any
family between the restrictions along `j`, and the class of such a family in the homotopy category
of diagrams is determined by the class of its restriction.

## Main results

* `InfinityCat.IsInitialExtension.exists_family`: existence of families.
* `InfinityCat.IsInitialExtension.cls_eq`: uniqueness of their classes.
* `InfinityCat.homMk_component_eq_of_cls_eq`: homotopic families have homotopic components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

variable {A B C : SSet.{u}}

/-- Restriction of a family to a shape has the components at the image vertices. -/
theorem component_whiskerRight_edge (j : A ⟶ B) (H : B ⊗ Δ[1] ⟶ C) {a b : A ⟶ C}
    (h₀ : ι₀ ≫ j ▷ Δ[1] ≫ H = a) (h₁ : ι₁ ≫ j ▷ Δ[1] ≫ H = b) {f g : B ⟶ C}
    (H₀ : ι₀ ≫ H = f) (H₁ : ι₁ ≫ H = g) (k : A _⦋0⦌) :
    (component (j ▷ Δ[1] ≫ H) h₀ h₁ k).edge = (component H H₀ H₁ (j.app _ k)).edge := by
  change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ j ▷ Δ[1] ≫ H) =
    SSet.yonedaEquiv (lift (SSet.const (j.app _ k)) (𝟙 _) ≫ H)
  rw [lift_whiskerRight_assoc, const_comp]

/-- **Families with the same class have homotopic components.** -/
theorem homMk_component_eq_of_cls_eq [Quasicategory C] {f g : B ⟶ C} {H H' : B ⊗ Δ[1] ⟶ C}
    {H₀ : ι₀ ≫ H = f} {H₁ : ι₁ ≫ H = g} {H₀' : ι₀ ≫ H' = f} {H₁' : ι₁ ≫ H' = g}
    (h : cls H H₀ H₁ = cls H' H₀' H₁') (k : B _⦋0⦌) :
    HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated =
      HomotopyCategory.homMk (component H' H₀' H₁' k).toTruncated := by
  have e₀ : ι₀ ≫ fst B Δ[1] ≫ g = g := ι₀_fst_assoc _ _
  have e₁ : ι₁ ≫ fst B Δ[1] ≫ g = g := ι₁_fst_assoc _ _
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff H (fst _ _ ≫ g) H' H₀ H₁ e₀ e₁ H₀' H₁').1
    (by rw [MapEdge.cls_fst, Category.comp_id, h])
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := H₀) (a₁ := H₁) (b₀ := e₀) (b₁ := e₁)
    (c₀ := H₀') (c₁ := H₁') h₂ h₀ h₁ k
  rw [MapEdge.component_fst] at s
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm).trans
      (HomotopyCategory.homMk_comp_homMk s.toTruncated))

/-- The class of a restricted family is the restricted class. -/
theorem edge_mapEdge_pre (j : A ⟶ B) {f g : B ⟶ C} (H : B ⊗ Δ[1] ⟶ C) (H₀ : ι₀ ≫ H = f)
    (H₁ : ι₁ ≫ H = g) :
    ((MonoidalClosed.pre j).app C).app _ (MapEdge.mapEdge H H₀ H₁).edge =
      (MapEdge.mapEdge (j ▷ Δ[1] ≫ H) (f := j ≫ f) (g := j ≫ g)
        (by rw [ι₀_comp_assoc, H₀]) (by rw [ι₁_comp_assoc, H₁])).edge :=
  TwoCells.pre_app_funSimplex j H

variable {S : B.Subcomplex}

/-- **An initial extension has a family to every diagram over every family of restrictions.** -/
theorem IsInitialExtension.exists_family {z z' : B ⟶ C} (hz : IsInitialExtension S.ι z)
    (h : (S : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = S.ι ≫ z) (h₁ : ι₁ ≫ h = S.ι ≫ z') :
    ∃ H : B ⊗ Δ[1] ⟶ C, ι₀ ≫ H = z ∧ ι₁ ≫ H = z' ∧ S.ι ▷ Δ[1] ≫ H = h := by
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S h z z' h₀ h₁
  obtain ⟨F, hF⟩ := isInitialExtension_iff_unionProd.1 hz 0 f (by
    ext d b
    exact hf₀ d _ rfl)
  have hmem : ∀ d i, endSimplex d i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
    fun d i hu => by
      obtain ⟨l, hl⟩ := hu (1 - i)
      exact (by decide : ∀ i : Fin 2, i ≠ 1 - i) i (hl.symm.trans rfl).symm
  refine ⟨F, ?_, ?_, ?_⟩
  · ext d b
    exact (congrArg (fun φ => φ.app d ⟨(b, endSimplex d 0),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hmem d 0))⟩) hF).trans (hf₀ d _ rfl)
  · ext d b
    exact (congrArg (fun φ => φ.app d ⟨(b, endSimplex d 1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hmem d 1))⟩) hF).trans (hf₁ d _ rfl)
  · ext d ⟨⟨b, hb⟩, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(b, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)⟩) hF).trans (hfS d _ hb)

/-- **The class of a family out of an initial extension is determined by its restriction.** -/
theorem IsInitialExtension.cls_eq [Quasicategory C] {j : A ⟶ B} {z z' : B ⟶ C}
    (hz : IsInitialExtension j z) {H H' : B ⊗ Δ[1] ⟶ C} (H₀ : ι₀ ≫ H = z) (H₁ : ι₁ ≫ H = z')
    (H₀' : ι₀ ≫ H' = z) (H₁' : ι₁ ≫ H' = z')
    (h : cls (j ▷ Δ[1] ≫ H) (f := j ≫ z) (g := j ≫ z')
        (by rw [ι₀_comp_assoc, H₀]) (by rw [ι₁_comp_assoc, H₁]) =
      cls (j ▷ Δ[1] ≫ H') (by rw [ι₀_comp_assoc, H₀']) (by rw [ι₁_comp_assoc, H₁'])) :
    cls H H₀ H₁ = cls H' H₀' H₁' := by
  have hv : ∀ w : B ⟶ C, homVertexEquiv B C w = MapEdge.mapVertex w := fun w =>
    Functor.functorHom_ext fun _ _ => rfl
  rw [IsInitialExtension, hv] at hz
  refine (hz.bijective_map (MapEdge.mapVertex z')).1 ?_
  have hr : ∀ w : B ⟶ C, ((MonoidalClosed.pre j).app C).app _ (MapEdge.mapVertex w) =
      MapEdge.mapVertex (j ≫ w) := fun w => Functor.functorHom_ext fun _ _ => rfl
  have key : ∀ (G : B ⊗ Δ[1] ⟶ C) (G₀ : ι₀ ≫ G = z) (G₁ : ι₁ ≫ G = z'),
      eqToHom (congrArg HomotopyCategory.mk (hr z).symm) ≫
        HomotopyCategory.homMk ((MapEdge.mapEdge G G₀ G₁).map
          ((MonoidalClosed.pre j).app C)).toTruncated ≫
          eqToHom (congrArg HomotopyCategory.mk (hr z')) =
        cls (j ▷ Δ[1] ≫ G) (f := j ≫ z) (g := j ≫ z')
          (by rw [ι₀_comp_assoc, G₀]) (by rw [ι₁_comp_assoc, G₁]) := fun G G₀ G₁ =>
    TwoCells.eqToHom_homMk_eqToHom _ _ (edge_mapEdge_pre j G G₀ G₁) _ _
  have e := ((key H H₀ H₁).trans h).trans (key H' H₀' H₁').symm
  rw [cancel_epi, cancel_mono] at e
  exact e

end InfinityCat

end
