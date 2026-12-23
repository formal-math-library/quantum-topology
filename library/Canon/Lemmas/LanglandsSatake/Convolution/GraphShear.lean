import Canon.Lemmas.LanglandsSatake.Convolution.GraphFactorSmooth
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductFlat
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The shear by the graphs

A graph carries two subspaces to one image only if they agree. So a graph `Γ` and the image `Γ ∘ V`
of a lattice determine the lattice `V`, and the shear `(Γ, V) ↦ (Γ, Γ ∘ V)` is a closed immersion.

## Main results

* `LanglandsSatake.GraphMatrix.relationImage_injective`: the image under a graph is injective.
* `LanglandsSatake.isClosedImmersion_graphShear`: the shear is a closed immersion.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

/-- A graph matrix carries two subspaces to one image only if they agree. -/
theorem GraphMatrix.relationImage_injective {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι]
    [Fintype κ] [DecidableEq ι] {n : Type v} [Fintype n] [DecidableEq n] {r : Type w} [Fintype r]
    [DecidableEq r] (G : GraphMatrix A ι κ n r) :
    Function.Injective (relationImage (LinearMap.ker G.matrix.mulVecLin)) := by
  have key : ∀ {V V' : Submodule A (ι → A)}, relationImage (LinearMap.ker G.matrix.mulVecLin) V ≤
      relationImage (LinearMap.ker G.matrix.mulVecLin) V' → V ≤ V' := fun {V V'} h ζ hζ => by
    have hmem : ∀ ξ, Sum.elim ξ (-(G.rightInv *ᵥ (G.source *ᵥ ζ))) ∈
        LinearMap.ker G.matrix.mulVecLin ↔ G.source *ᵥ ξ = G.source *ᵥ ζ := fun ξ => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix, Matrix.fromCols_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        G.target_mul_rightInv, Matrix.one_mulVec, add_neg_eq_zero]
    obtain ⟨ξ, hξ, he⟩ := mem_relationImage.1 (h (mem_relationImage.2 ⟨ζ, hζ, (hmem ζ).2 rfl⟩))
    have := congrArg (G.leftInv *ᵥ ·) ((hmem ξ).1 he)
    simp only [Matrix.mulVec_mulVec, G.leftInv_mul_source, Matrix.one_mulVec] at this
    exact this ▸ hξ
  exact fun V V' h => le_antisymm (key h.le) (key h.ge)

section Factor

variable {K : Type u} [Field K] {ι κ : Type u} [Fintype ι] [Fintype κ]
  {X : Over (Spec (CommRingCat.of K))}

/-- A graph and the image of a subspace determine the subspace. -/
theorem eq_of_lift_imageHom_eq {g : X ⟶ graphFactor K ι κ} {v v' : X ⟶ latticeFactor K ι}
    (h : prod.lift g v ≫ imageHom K ι κ = prod.lift g v' ≫ imageHom K ι κ) : v = v' := by
  classical
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A) (V V' : Submodule A (ι → A))
    (N : Submodule A (ι ⊕ κ → A)), IsPointOf (x ≫ v.left) V ∧ IsPointOf (x ≫ v'.left) V' ∧
      IsPointOf (x ≫ (g ≫ graphFactorι K ι κ).left) N)
    (fun y => exists_nhd_isPointOf₃ _ _ _ y) ?_
  rintro A x ⟨_, V, V', N, hV, hV', hN⟩
  refine specHom_ext_away fun p => ?_
  obtain ⟨s, hs, d, G, hG⟩ := exists_away_isPointOf_graph (z := x ≫ g.left)
    (by rwa [Category.assoc, ← Over.comp_left]) p
  let B := Localization.Away s
  let b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hW : IsPointOf ((b ≫ x) ≫ v.left) (extendSubmodule B V) := by
    rw [Category.assoc]
    exact hV.map B
  have hW' : IsPointOf ((b ≫ x) ≫ v'.left) (extendSubmodule B V') := by
    rw [Category.assoc]
    exact hV'.map B
  have hG' : IsPointOf ((b ≫ x) ≫ (g ≫ graphFactorι K ι κ).left)
      (LinearMap.ker G.matrix.mulVecLin) := by
    simpa only [Over.comp_left, Category.assoc] using hG
  have e := (isPointOf_lift_imageHom hG' hW).submodule_unique
    (h ▸ isPointOf_lift_imageHom hG' hW')
  have := hW.unique (G.relationImage_injective e ▸ hW')
  exact ⟨s, hs, (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))⟩

end Factor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ)

/-- A graph and the image of a lattice determine the lattice. -/
theorem mono_graphShear : Mono (prod.lift prod.fst (graphAct ρ a b)) := by
  refine ⟨fun {X} f g h => ?_⟩
  have h₁ : f ≫ prod.fst = g ≫ prod.fst := by
    simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) h
  have h₂ : f ≫ graphAct ρ a b = g ≫ graphAct ρ a b := by
    simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) h
  refine Limits.prod.hom_ext h₁ (latticeAmbient_hom_ext ρ fun j => ?_)
  have e (s : X ⟶ graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) :
      s ≫ graphAct ρ a b ≫ latticeProj ρ b j = prod.lift (s ≫ prod.fst ≫ graphProj ρ a b j)
        ((s ≫ prod.snd) ≫ latticeProj ρ a j) ≫ imageHom k (ρ.Slots j a) (ρ.Slots j b) := by
    rw [graphAct_proj, ← Category.assoc]
    congr 1
    ext1 <;> simp [prod.lift_fst, prod.lift_snd]
  refine eq_of_lift_imageHom_eq (g := f ≫ prod.fst ≫ graphProj ρ a b j) ?_
  have := (e f).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ latticeProj ρ b j) h₂).trans ((Category.assoc _ _ _).trans (e g))))
  rwa [← Category.assoc g, ← h₁, Category.assoc] at this

/-- **The shear by the graphs is a closed immersion.** -/
theorem isClosedImmersion_graphShear :
    IsClosedImmersion (prod.lift prod.fst (graphAct ρ a b)).left := by
  have := mono_graphShear ρ a b
  have : Mono (prod.lift prod.fst (graphAct ρ a b)).left := Over.mono_left_of_mono _
  have hfst (c : ℕ) : IsProper (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient c k ⟶ _).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_prod_left _ _).flip inferInstance
  have := hfst a
  have := hfst b
  have : IsProper ((prod.lift prod.fst (graphAct ρ a b)).left ≫
      (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient b k ⟶ _).left) := by
    rw [← Over.comp_left, prod.lift_fst]
    infer_instance
  have := IsProper.of_comp (prod.lift prod.fst (graphAct ρ a b)).left
    (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient b k ⟶ _).left
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨this, inferInstance⟩

end LanglandsSatake

end
