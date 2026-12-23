import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Extending arrows along the transformations of an adjunction

Let `F : C ⟶ D` and `G : D ⟶ C` be maps of quasicategories with transformations `η : 𝟭 ⟶ F ≫ G`
and `ε : G ≫ F ⟶ 𝟭` that satisfy the triangle identity of `F`.  A family of arrows
`e : F g ⟶ τ` given on a simplicial subset with all the vertices, over a map `τ` given on the
whole, extends to the whole as soon as the transpose of `e` at the last vertices of the new
simplices is invertible.  Such an arrow is therefore final in its comma category, which is the
lifting form of the universal property of a counit (Lurie, *Higher topos theory*,
Proposition 5.2.2.8); the dual statement holds for a left adjoint.

## Main results

* `InfinityCat.exists_prism_extension`: two composable homotopies and a prism over a subset.
* `InfinityCat.exists_arrow_extension_counit`, `InfinityCat.exists_arrow_extension_unit`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

open MapEdge (cls component)

variable {B C D K T : SSet.{u}}

/-- The last side of a prism starts where the first one does. -/
theorem ι₀_whiskerLeft_δ_one (T : SSet.{u}) :
    (ι₀ : T ⟶ T ⊗ Δ[1]) ≫ T ◁ stdSimplex.δ (1 : Fin 3) = ι₀ ≫ T ◁ stdSimplex.δ 2 := by
  ext ⟨⟨d⟩⟩ z
  · rfl
  · rfl

/-- The last side of a prism ends where the second one does. -/
theorem ι₁_whiskerLeft_δ_one (T : SSet.{u}) :
    (ι₁ : T ⟶ T ⊗ Δ[1]) ≫ T ◁ stdSimplex.δ (1 : Fin 3) = ι₁ ≫ T ◁ stdSimplex.δ 0 := by
  ext ⟨⟨d⟩⟩ z
  · rfl
  · rfl

/-- The map from `T` followed by the face of the point opposite the vertex `0` is the end `1`. -/
theorem whiskerLeft_δ_zero_eq (T : SSet.{u}) :
    T ◁ stdSimplex.δ (0 : Fin 2) = fst T Δ[0] ≫ ι₁ := by
  ext ⟨⟨d⟩⟩ z
  · rfl
  · exact congrArg (fun j : Fin 1 => ((0 : Fin 2).succAbove j).val)
      (Subsingleton.elim (α := Fin 1) _ 0)

/-- The map from `T` followed by the face of the point opposite the vertex `1` is the end `0`. -/
theorem whiskerLeft_δ_one_eq (T : SSet.{u}) :
    T ◁ stdSimplex.δ (1 : Fin 2) = fst T Δ[0] ≫ ι₀ := by
  ext ⟨⟨d⟩⟩ z
  · rfl
  · exact congrArg (fun j : Fin 1 => ((1 : Fin 2).succAbove j).val)
      (Subsingleton.elim (α := Fin 1) _ 0)

/-- Two composable homotopies on the whole and a prism between their restrictions to a
simplicial subset extend to a prism on the whole. -/
theorem exists_prism_extension [Quasicategory D] (A : B.Subcomplex) (a b : B ⊗ Δ[1] ⟶ D)
    (hab : ι₁ ≫ a = ι₀ ≫ b) (P : (A : SSet.{u}) ⊗ Δ[2] ⟶ D)
    (hP₂ : ((A : SSet.{u}) ◁ stdSimplex.δ 2) ≫ P = A.ι ▷ Δ[1] ≫ a)
    (hP₀ : ((A : SSet.{u}) ◁ stdSimplex.δ 0) ≫ P = A.ι ▷ Δ[1] ≫ b) :
    ∃ Q : B ⊗ Δ[2] ⟶ D, A.ι ▷ Δ[2] ≫ Q = P ∧
      (B ◁ stdSimplex.δ 2) ≫ Q = a ∧ (B ◁ stdSimplex.δ 0) ≫ Q = b := by
  have hcompat : stdSimplex.δ (0 : Fin 2) ≫ curry a = stdSimplex.δ (1 : Fin 2) ≫ curry b := by
    rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq,
      Category.assoc, Category.assoc, hab]
  let φ : (Λ[2, 1] : SSet.{u}) ⟶ (ihom B).obj D :=
    horn₂₁.isPushout.desc (curry a) (curry b) hcompat
  have hφ₀₁ : B ◁ horn₂₁.ι₀₁ ≫ uncurry φ = a := by
    rw [← uncurry_natural_left, horn₂₁.isPushout.inl_desc, uncurry_curry]
  have hφ₁₂ : B ◁ horn₂₁.ι₁₂ ≫ uncurry φ = b := by
    rw [← uncurry_natural_left, horn₂₁.isPushout.inr_desc, uncurry_curry]
  have h₀₁ : horn₂₁.ι₀₁ ≫ (Λ[2, 1] : Subcomplex.{u} _).ι = stdSimplex.δ (2 : Fin 3) :=
    horn.ι_ι 1 2 (by simp)
  have h₁₂ : horn₂₁.ι₁₂ ≫ (Λ[2, 1] : Subcomplex.{u} _).ι = stdSimplex.δ (0 : Fin 3) :=
    horn.ι_ι 1 0 (by simp)
  have hw : A.ι ▷ (Λ[2, 1] : SSet.{u}) ≫ uncurry φ =
      (A : SSet.{u}) ◁ (Λ[2, 1] : Subcomplex.{u} _).ι ≫ P := by
    refine curry_injective (horn₂₁.isPushout.hom_ext ?_ ?_)
    · rw [← curry_natural_left, ← curry_natural_left, ← whiskerLeft_comp_assoc, h₀₁, hP₂,
        ← Category.assoc, whisker_exchange, Category.assoc, hφ₀₁]
    · rw [← curry_natural_left, ← curry_natural_left, ← whiskerLeft_comp_assoc, h₁₂, hP₀,
        ← Category.assoc, whisker_exchange, Category.assoc, hφ₁₂]
  obtain ⟨Q, hQ⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι A
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide)))
    ((Subcomplex.unionProd.isPushout A Λ[2, 1]).desc (uncurry φ) P hw)
  have hQ₁ : B ◁ (Λ[2, 1] : Subcomplex.{u} _).ι ≫ Q = uncurry φ := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hQ,
      (Subcomplex.unionProd.isPushout _ _).inl_desc]
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hQ,
      (Subcomplex.unionProd.isPushout _ _).inr_desc]
  · rw [← h₀₁, whiskerLeft_comp_assoc, hQ₁, hφ₀₁]
  · rw [← h₁₂, whiskerLeft_comp_assoc, hQ₁, hφ₁₂]

/-- A prism restricts along a map of the parameters. -/
theorem whiskerRight_whiskerLeft_δ (g : K ⟶ T) (i : Fin 3) {W : SSet.{u}} (σ : T ⊗ Δ[2] ⟶ W) :
    (K ◁ stdSimplex.δ i) ≫ g ▷ Δ[2] ≫ σ = g ▷ Δ[1] ≫ (T ◁ stdSimplex.δ i) ≫ σ := by
  rw [← Category.assoc, whisker_exchange, Category.assoc]

/-- A homotopy whiskered with a constant map. -/
theorem whiskerRight_fst_comp (g : K ⟶ T) {W : SSet.{u}} (f : T ⟶ W) :
    g ▷ Δ[1] ≫ fst T Δ[1] ≫ f = fst K Δ[1] ≫ g ≫ f := by
  rw [← Category.assoc, whiskerRight_fst, Category.assoc]

/-- The class of a composite with a prism, at a vertex. -/
theorem homMk_component_of_cls_comp [Quasicategory D] {f g k : K ⟶ D} {a b c : K ⊗ Δ[1] ⟶ D}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k} (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁)
    (v : K _⦋0⦌) :
    Truncated.HomotopyCategory.homMk (component a a₀ a₁ v).toTruncated ≫
        Truncated.HomotopyCategory.homMk (component b b₀ b₁ v).toTruncated =
      Truncated.HomotopyCategory.homMk (component c c₀ c₁ v).toTruncated := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ v
  exact Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated

/-- The restriction of a prism composite along a map of the parameters, in classes. -/
theorem cls_whiskerRight_comp [Quasicategory D] (g : K ⟶ T)
    (a b c : T ⊗ Δ[1] ⟶ D) {k k' k'' : K ⟶ D}
    (σ : T ⊗ Δ[2] ⟶ D) (h₂ : (T ◁ stdSimplex.δ 2) ≫ σ = a) (h₀ : (T ◁ stdSimplex.δ 0) ≫ σ = b)
    (h₁ : (T ◁ stdSimplex.δ 1) ≫ σ = c) (a₀ : ι₀ ≫ g ▷ Δ[1] ≫ a = k)
    (a₁ : ι₁ ≫ g ▷ Δ[1] ≫ a = k') (b₀ : ι₀ ≫ g ▷ Δ[1] ≫ b = k') (b₁ : ι₁ ≫ g ▷ Δ[1] ≫ b = k'')
    (c₀ : ι₀ ≫ g ▷ Δ[1] ≫ c = k) (c₁ : ι₁ ≫ g ▷ Δ[1] ≫ c = k'') :
    cls (g ▷ Δ[1] ≫ a) a₀ a₁ ≫ cls (g ▷ Δ[1] ≫ b) b₀ b₁ = cls (g ▷ Δ[1] ≫ c) c₀ c₁ :=
  (MapEdge.cls_comp_cls_iff _ _ _ a₀ a₁ b₀ b₁ c₀ c₁).2 ⟨g ▷ Δ[2] ≫ σ,
    by rw [whiskerRight_whiskerLeft_δ, h₂], by rw [whiskerRight_whiskerLeft_δ, h₀],
    by rw [whiskerRight_whiskerLeft_δ, h₁]⟩

/-- Composites of classes are kept by composition with a map. -/
theorem cls_comp_map [Quasicategory C] [Quasicategory D] (F : C ⟶ D) {f g k : K ⟶ C}
    {a b c : K ⊗ Δ[1] ⟶ C} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g}
    {b₁ : ι₁ ≫ b = k} {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) :
    cls (f := f ≫ F) (g := g ≫ F) (a ≫ F) (by rw [← Category.assoc, a₀])
        (by rw [← Category.assoc, a₁]) ≫
      cls (g := k ≫ F) (b ≫ F) (by rw [← Category.assoc, b₀]) (by rw [← Category.assoc, b₁]) =
      cls (c ≫ F) (by rw [← Category.assoc, c₀]) (by rw [← Category.assoc, c₁]) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  exact (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ ≫ F, by rw [reassoc_of% h₂],
    by rw [reassoc_of% h₀], by rw [reassoc_of% h₁]⟩

variable [Quasicategory C] [Quasicategory D] {F : C ⟶ D} {G : D ⟶ C}

/-- A family of arrows from the values of `F` on a simplicial subset with all the vertices, to a
map given on the whole, extends to the whole when its transposes at the last vertices of the
new simplices are invertible. -/
theorem exists_arrow_extension_counit (η : C ⊗ Δ[1] ⟶ C) (ε : D ⊗ Δ[1] ⟶ D)
    (hη₀ : ι₀ ≫ η = 𝟙 C) (hη₁ : ι₁ ≫ η = F ≫ G) (hε₀ : ι₀ ≫ ε = G ≫ F) (hε₁ : ι₁ ≫ ε = 𝟙 D)
    (htri : ∃ σ : C ⊗ Δ[2] ⟶ D, (C ◁ stdSimplex.δ 2) ≫ σ = η ≫ F ∧
      (C ◁ stdSimplex.δ 0) ≫ σ = (F ▷ Δ[1]) ≫ ε ∧ (C ◁ stdSimplex.δ 1) ≫ σ = fst C Δ[1] ≫ F)
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : (A : SSet.{u}) ⟶ C)
    (τ : B ⟶ D) (e : (A : SSet.{u}) ⊗ Δ[1] ⟶ D) (e₀ : ι₀ ≫ e = g ≫ F) (e₁ : ι₁ ≫ e = A.ι ≫ τ)
    (hinv : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsIso
        (Truncated.HomotopyCategory.homMk (component (g ▷ Δ[1] ≫ η)
            (f := g) (g := g ≫ F ≫ G) (by rw [ι₀_comp_assoc, hη₀, Category.comp_id])
            (by rw [ι₁_comp_assoc, hη₁])
            ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩).toTruncated ≫
          Truncated.HomotopyCategory.homMk (component (e ≫ G)
            (f := g ≫ F ≫ G) (g := A.ι ≫ τ ≫ G) (by rw [reassoc_of% e₀])
            (by rw [reassoc_of% e₁])
            ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b,
              hA _⟩).toTruncated)) :
    ∃ (g' : B ⟶ C) (e' : B ⊗ Δ[1] ⟶ D), A.ι ≫ g' = g ∧ A.ι ▷ Δ[1] ≫ e' = e ∧
      ι₀ ≫ e' = g' ≫ F ∧ ι₁ ≫ e' = τ := by
  have a₀ : ι₀ ≫ g ▷ Δ[1] ≫ η = g := by rw [ι₀_comp_assoc, hη₀, Category.comp_id]
  have a₁ : ι₁ ≫ g ▷ Δ[1] ≫ η = g ≫ F ≫ G := by rw [ι₁_comp_assoc, hη₁]
  have b₀ : ι₀ ≫ e ≫ G = g ≫ F ≫ G := by rw [reassoc_of% e₀]
  have b₁ : ι₁ ≫ e ≫ G = A.ι ≫ τ ≫ G := by rw [reassoc_of% e₁]
  obtain ⟨c, c₀, c₁, hc⟩ :=
    MapEdge.exists_cls_eq (cls (g ▷ Δ[1] ≫ η) a₀ a₁ ≫ cls (e ≫ G) b₀ b₁)
  obtain ⟨φ, hφA, hφ₁⟩ := exists_cylinder_extension A hA c (τ ≫ G) c₁ fun n b hb hbA => by
    have h := hinv n b hb hbA
    have h' := (congrArg (fun m => IsIso m) (homMk_component_of_cls_comp hc.symm
      ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ _).op b, hA _⟩)).mp h
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ h'
    exact ⟨I.ofEq rfl⟩
  -- the composite of the extended transpose with the counit
  have hab : ι₁ ≫ φ ≫ F = ι₀ ≫ τ ▷ Δ[1] ≫ ε := by
    rw [reassoc_of% hφ₁, ι₀_comp_assoc, hε₀]
  have hc' : cls (f := g ≫ F) (g := A.ι ≫ τ ≫ G ≫ F) (c ≫ F) (by rw [reassoc_of% c₀])
      (by rw [reassoc_of% c₁]) ≫
      cls (g := A.ι ≫ τ) ((A.ι ≫ τ) ▷ Δ[1] ≫ ε) (by rw [ι₀_comp_assoc, hε₀, Category.assoc])
        (by rw [ι₁_comp_assoc, hε₁, Category.comp_id]) = cls e e₀ e₁ := by
    have h₁ := cls_comp_map F hc.symm
    have h₂ := MapEdge.cls_square ((e ▷ Δ[1]) ≫ ε) (e ≫ G ≫ F) ((A.ι ≫ τ) ▷ Δ[1] ≫ ε)
      ((g ≫ F) ▷ Δ[1] ≫ ε) e (f := g ≫ F ≫ G ≫ F) (g := A.ι ≫ τ ≫ G ≫ F) (g' := g ≫ F)
      (k := A.ι ≫ τ) (by rw [reassoc_of% e₀]) (by rw [reassoc_of% e₁])
      (by rw [ι₀_comp_assoc, hε₀, Category.assoc]) (by rw [ι₁_comp_assoc, hε₁, Category.comp_id])
      (by rw [ι₀_comp_assoc, hε₀, Category.assoc]) (by rw [ι₁_comp_assoc, hε₁, Category.comp_id])
      e₀ e₁ (by rw [ι₀_comp_assoc, hε₀]) (by rw [← comp_whiskerRight_assoc, e₁])
      (by rw [← comp_whiskerRight_assoc, e₀]) (by rw [ι₁_comp_assoc, hε₁, Category.comp_id])
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := htri
    have h₃ := cls_whiskerRight_comp g _ _ _ σ hσ₂ hσ₀ hσ₁
      (k := g ≫ F) (k' := g ≫ F ≫ G ≫ F) (k'' := g ≫ F)
      (by rw [ι₀_comp_assoc, reassoc_of% hη₀])
      (by rw [ι₁_comp_assoc, reassoc_of% hη₁])
      (by rw [ι₀_comp_assoc, ι₀_comp_assoc, hε₀])
      (by rw [ι₁_comp_assoc, ι₁_comp_assoc, hε₁, Category.comp_id])
      (by rw [whiskerRight_fst_comp, ι₀_fst_assoc])
      (by rw [whiskerRight_fst_comp, ι₁_fst_assoc])
    simp only [whiskerRight_fst_comp, MapEdge.cls_fst, ← comp_whiskerRight_assoc] at h₃
    simp only [Category.assoc] at h₁ h₂ h₃ ⊢
    exact (congrArg (· ≫ _) h₁.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₃).trans (Category.id_comp _)))))
  obtain ⟨P, hP₂, hP₀, hP₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hc'
  obtain ⟨Q, hQP, hQ₂, hQ₀⟩ := exists_prism_extension A (φ ≫ F) (τ ▷ Δ[1] ≫ ε) hab P
    (by rw [hP₂, reassoc_of% hφA]) (by rw [hP₀, comp_whiskerRight_assoc])
  refine ⟨ι₀ ≫ φ, (B ◁ stdSimplex.δ 1) ≫ Q, ?_, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hφA, c₀]
  · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hQP, hP₁]
  · rw [← Category.assoc, ι₀_whiskerLeft_δ_one, Category.assoc, hQ₂, Category.assoc]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ_one, Category.assoc, hQ₀, ι₁_comp_assoc, hε₁,
      Category.comp_id]

/-- A homotopy on a simplicial subset with all the vertices, from the restriction of a map on the
whole simplicial set, extends when its components at the first vertices of the new simplices
are invertible. -/
theorem exists_cylinder_extension_zero (A : B.Subcomplex) (hA : ∀ x : B _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (c : (A : SSet.{u}) ⊗ Δ[1] ⟶ C) (v : B ⟶ C) (hc : ι₀ ≫ c = A.ι ≫ v)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → Nonempty (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b,
          hA _⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ c))).InvStruct) :
    ∃ φ : B ⊗ Δ[1] ⟶ C, (A.ι ▷ Δ[1]) ≫ φ = c ∧ ι₀ ≫ φ = v := by
  have := HomInitial.quasicategory_point.{u}
  have : InnerFibration (stdSimplex.isTerminalObj₀.from C) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have hswap : ∀ T : SSet.{u},
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ lift (snd Δ[1] T) (fst Δ[1] T) =
        (ι₀ : T ⟶ T ⊗ Δ[1]) := fun T => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨L, hL₁, hL₀, -⟩ := exists_lift_homotopy_zero (p := stdSimplex.isTerminalObj₀.from C)
    A hA (lift (snd Δ[1] _) (fst Δ[1] _) ≫ c) v (stdSimplex.isTerminalObj₀.from _)
    (by rw [← Category.assoc, hswap, hc]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun n b hb hbA => by
      refine isCoCartesianEdge_of_invStruct _ ?_
      obtain ⟨I⟩ := hedge n b hb hbA
      refine ⟨I.ofEq ?_⟩
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst])
  refine ⟨lift (snd B Δ[1]) (fst B Δ[1]) ≫ L, ?_, ?_⟩
  · have h := congrArg (fun ψ => lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1]) ≫ ψ) hL₁
    simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
      Category.id_comp] at h
    rw [← h, ← Category.assoc]
    refine congrArg (· ≫ L) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  · rw [← hL₀, ← Category.assoc]
    refine congrArg (· ≫ L) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

variable {L : D ⟶ C}

/-- A family of arrows to the values of `F` on a simplicial subset with all the vertices, from a
map given on the whole, extends to the whole when its transposes at the first vertices of the
new simplices are invertible. -/
theorem exists_arrow_extension_unit (η : D ⊗ Δ[1] ⟶ D) (ε : C ⊗ Δ[1] ⟶ C)
    (hη₀ : ι₀ ≫ η = 𝟙 D) (hη₁ : ι₁ ≫ η = L ≫ F) (hε₀ : ι₀ ≫ ε = F ≫ L) (hε₁ : ι₁ ≫ ε = 𝟙 C)
    (htri : ∃ σ : C ⊗ Δ[2] ⟶ D, (C ◁ stdSimplex.δ 2) ≫ σ = (F ▷ Δ[1]) ≫ η ∧
      (C ◁ stdSimplex.δ 0) ≫ σ = ε ≫ F ∧ (C ◁ stdSimplex.δ 1) ≫ σ = fst C Δ[1] ≫ F)
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (x : (A : SSet.{u}) ⟶ C)
    (τ : B ⟶ D) (e : (A : SSet.{u}) ⊗ Δ[1] ⟶ D) (e₀ : ι₀ ≫ e = A.ι ≫ τ) (e₁ : ι₁ ≫ e = x ≫ F)
    (hinv : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsIso
        (Truncated.HomotopyCategory.homMk (component (e ≫ L)
            (f := A.ι ≫ τ ≫ L) (g := x ≫ F ≫ L) (by rw [reassoc_of% e₀])
            (by rw [reassoc_of% e₁])
            ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩).toTruncated ≫
          Truncated.HomotopyCategory.homMk (component (x ▷ Δ[1] ≫ ε)
            (f := x ≫ F ≫ L) (g := x) (by rw [ι₀_comp_assoc, hε₀])
            (by rw [ι₁_comp_assoc, hε₁, Category.comp_id])
            ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩).toTruncated)) :
    ∃ (x' : B ⟶ C) (e' : B ⊗ Δ[1] ⟶ D), A.ι ≫ x' = x ∧ A.ι ▷ Δ[1] ≫ e' = e ∧
      ι₀ ≫ e' = τ ∧ ι₁ ≫ e' = x' ≫ F := by
  have a₀ : ι₀ ≫ e ≫ L = A.ι ≫ τ ≫ L := by rw [reassoc_of% e₀]
  have a₁ : ι₁ ≫ e ≫ L = x ≫ F ≫ L := by rw [reassoc_of% e₁]
  have b₀ : ι₀ ≫ x ▷ Δ[1] ≫ ε = x ≫ F ≫ L := by rw [ι₀_comp_assoc, hε₀]
  have b₁ : ι₁ ≫ x ▷ Δ[1] ≫ ε = x := by rw [ι₁_comp_assoc, hε₁, Category.comp_id]
  obtain ⟨c, c₀, c₁, hc⟩ :=
    MapEdge.exists_cls_eq (cls (e ≫ L) a₀ a₁ ≫ cls (x ▷ Δ[1] ≫ ε) b₀ b₁)
  obtain ⟨φ, hφA, hφ₀⟩ := exists_cylinder_extension_zero A hA c (τ ≫ L) c₀ fun n b hb hbA => by
    have h := hinv n b hb hbA
    have h' := (congrArg (fun m => IsIso m) (homMk_component_of_cls_comp hc.symm
      ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ _).op b, hA _⟩)).mp h
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ h'
    exact ⟨I.ofEq rfl⟩
  have hab : ι₁ ≫ τ ▷ Δ[1] ≫ η = ι₀ ≫ φ ≫ F := by
    rw [reassoc_of% hφ₀, ι₁_comp_assoc, hη₁]
  have hc' : cls (f := A.ι ≫ τ) (g := A.ι ≫ τ ≫ L ≫ F) ((A.ι ≫ τ) ▷ Δ[1] ≫ η)
        (by rw [ι₀_comp_assoc, hη₀, Category.comp_id]) (by rw [ι₁_comp_assoc, hη₁, Category.assoc]) ≫
      cls (g := x ≫ F) (c ≫ F) (by rw [reassoc_of% c₀]) (by rw [reassoc_of% c₁]) =
        cls e e₀ e₁ := by
    have h₁ := cls_comp_map F hc.symm
    have h₂ := MapEdge.cls_square ((e ▷ Δ[1]) ≫ η) e ((x ≫ F) ▷ Δ[1] ≫ η)
      ((A.ι ≫ τ) ▷ Δ[1] ≫ η) (e ≫ L ≫ F) (f := A.ι ≫ τ) (g := x ≫ F)
      (g' := A.ι ≫ τ ≫ L ≫ F) (k := x ≫ F ≫ L ≫ F) e₀ e₁
      (by rw [ι₀_comp_assoc, hη₀, Category.comp_id]) (by rw [ι₁_comp_assoc, hη₁, Category.assoc])
      (by rw [ι₀_comp_assoc, hη₀, Category.comp_id]) (by rw [ι₁_comp_assoc, hη₁, Category.assoc])
      (by rw [reassoc_of% e₀]) (by rw [reassoc_of% e₁])
      (by rw [ι₀_comp_assoc, hη₀, Category.comp_id]) (by rw [← comp_whiskerRight_assoc, e₁])
      (by rw [← comp_whiskerRight_assoc, e₀]) (by rw [ι₁_comp_assoc, hη₁])
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := htri
    have h₃ := cls_whiskerRight_comp x _ _ _ σ hσ₂ hσ₀ hσ₁
      (k := x ≫ F) (k' := x ≫ F ≫ L ≫ F) (k'' := x ≫ F)
      (by rw [ι₀_comp_assoc, ι₀_comp_assoc, hη₀, Category.comp_id])
      (by rw [ι₁_comp_assoc, ι₁_comp_assoc, hη₁])
      (by rw [ι₀_comp_assoc, reassoc_of% hε₀])
      (by rw [ι₁_comp_assoc, reassoc_of% hε₁])
      (by rw [whiskerRight_fst_comp, ι₀_fst_assoc])
      (by rw [whiskerRight_fst_comp, ι₁_fst_assoc])
    simp only [whiskerRight_fst_comp, MapEdge.cls_fst, ← comp_whiskerRight_assoc] at h₃
    simp only [Category.assoc] at h₁ h₂ h₃ ⊢
    exact (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₃).trans (Category.comp_id _)))))
  obtain ⟨P, hP₂, hP₀, hP₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hc'
  obtain ⟨Q, hQP, hQ₂, hQ₀⟩ := exists_prism_extension A (τ ▷ Δ[1] ≫ η) (φ ≫ F) hab P
    (by rw [hP₂, comp_whiskerRight_assoc]) (by rw [hP₀, reassoc_of% hφA])
  refine ⟨ι₁ ≫ φ, (B ◁ stdSimplex.δ 1) ≫ Q, ?_, ?_, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hφA, c₁]
  · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hQP, hP₁]
  · rw [← Category.assoc, ι₀_whiskerLeft_δ_one, Category.assoc, hQ₂, ι₀_comp_assoc, hη₀,
      Category.comp_id]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ_one, Category.assoc, hQ₀, Category.assoc]

end InfinityCat
