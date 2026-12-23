import Canon.Lemmas.LanglandsSatake.GraphComposition.Morphisms
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Direct sums of subspaces in a change of coordinates

Let `C` be an invertible matrix from `K^ν` to `K^ι × K^κ`.  A subspace of `K^ι` and one of `K^κ`
have a direct sum in `K^ν`, the span of the rows of `[M₁ 0; 0 M₂] C`.  This is a morphism from the
product of the two disjoint unions of Grassmannians to the third, and a closed immersion: it is
proper and injective on points.

## Main definitions

* `LanglandsSatake.splitEquations`: the equations of the direct sum.
* `LanglandsSatake.splitHom`: the morphism.

## Main results

* `LanglandsSatake.isPointOf_splitHom`, `LanglandsSatake.isClosedImmersion_splitHom`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

section Equations

variable {A : Type u} [CommRing A] {ι κ ν : Type u}

/-- In equations, the direct sum of two subspaces: the forms vanishing on both. -/
def sumEquations (N₁ : Submodule A (ι → A)) (N₂ : Submodule A (κ → A)) :
    Submodule A (ι ⊕ κ → A) :=
  N₁.comap (LinearMap.funLeft A A Sum.inl) ⊓ N₂.comap (LinearMap.funLeft A A Sum.inr)

/-- Membership in the equations of a direct sum. -/
theorem mem_sumEquations {N₁ : Submodule A (ι → A)} {N₂ : Submodule A (κ → A)}
    {v : ι ⊕ κ → A} :
    v ∈ sumEquations N₁ N₂ ↔ v ∘ Sum.inl ∈ N₁ ∧ v ∘ Sum.inr ∈ N₂ :=
  Iff.rfl

/-- The equations of a direct sum of extended subspaces. -/
theorem extendSubmodule_sumEquations (B : Type u) [CommRing B] [Algebra A B]
    (N₁ : Submodule A (ι → A)) (N₂ : Submodule A (κ → A)) :
    extendSubmodule B (sumEquations N₁ N₂) =
      sumEquations (extendSubmodule B N₁) (extendSubmodule B N₂) := by
  refine le_antisymm ?_ ?_
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨vectorMap_mem_extendSubmodule h₁, vectorMap_mem_extendSubmodule h₂⟩
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_sumEquations.1 hx
  let L₁ : (ι → B) →ₗ[B] (ι ⊕ κ → B) :=
    { toFun a := Sum.elim a 0
      map_add' a b := funext fun i => by cases i <;> simp
      map_smul' c a := funext fun i => by cases i <;> simp }
  let L₂ : (κ → B) →ₗ[B] (ι ⊕ κ → B) :=
    { toFun a := Sum.elim 0 a
      map_add' a b := funext fun i => by cases i <;> simp
      map_smul' c a := funext fun i => by cases i <;> simp }
  have hL₁ : extendSubmodule B N₁ ≤ (extendSubmodule B (sumEquations N₁ N₂)).comap L₁ := by
    rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rw [show L₁ (vectorMap B a) = vectorMap B (Sum.elim a (0 : κ → A)) from
      funext fun i => by cases i <;> simp [L₁]]
    exact vectorMap_mem_extendSubmodule
      (show Sum.elim a (0 : κ → A) ∈ sumEquations N₁ N₂ from ⟨ha, N₂.zero_mem⟩)
  have hL₂ : extendSubmodule B N₂ ≤ (extendSubmodule B (sumEquations N₁ N₂)).comap L₂ := by
    rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rw [show L₂ (vectorMap B a) = vectorMap B (Sum.elim (0 : ι → A) a) from
      funext fun i => by cases i <;> simp [L₂]]
    exact vectorMap_mem_extendSubmodule
      (show Sum.elim (0 : ι → A) a ∈ sumEquations N₁ N₂ from ⟨N₁.zero_mem, ha⟩)
  rw [show x = L₁ (x ∘ Sum.inl) + L₂ (x ∘ Sum.inr) from
    funext fun i => by cases i <;> simp [L₁, L₂]]
  exact add_mem (hL₁ h₁) (hL₂ h₂)

variable [Fintype ν]

/-- In equations, the direct sum of two subspaces in the coordinates given by `C`. -/
def splitEquations (C : Matrix (ι ⊕ κ) ν A) (N₁ : Submodule A (ι → A))
    (N₂ : Submodule A (κ → A)) : Submodule A (ν → A) :=
  (sumEquations N₁ N₂).comap C.mulVecLin

/-- Membership in the equations of a direct sum in new coordinates. -/
theorem mem_splitEquations {C : Matrix (ι ⊕ κ) ν A} {N₁ : Submodule A (ι → A)}
    {N₂ : Submodule A (κ → A)} {v : ν → A} :
    v ∈ splitEquations C N₁ N₂ ↔ (C *ᵥ v) ∘ Sum.inl ∈ N₁ ∧ (C *ᵥ v) ∘ Sum.inr ∈ N₂ :=
  Iff.rfl

/-- The direct sum of the row spans of `M₁` and `M₂` is that of `[M₁ 0; 0 M₂] C`. -/
theorem splitEquations_ker [Fintype ι] [Fintype κ] {m : Type v} {n : Type w}
    (C : Matrix (ι ⊕ κ) ν A) (M₁ : Matrix m ι A) (M₂ : Matrix n κ A) :
    splitEquations C (LinearMap.ker M₁.mulVecLin) (LinearMap.ker M₂.mulVecLin) =
      LinearMap.ker (Matrix.fromBlocks M₁ 0 0 M₂ * C).mulVecLin := by
  ext v
  simp only [mem_splitEquations, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp [Function.comp_def]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
  {C : Matrix (ι ⊕ κ) ν A} {D : Matrix ν (ι ⊕ κ) A}

/-- The equations of a direct sum in new coordinates commute with base change. -/
theorem extendSubmodule_splitEquations (hCD : C * D = 1) (hDC : D * C = 1) (B : Type u)
    [CommRing B] [Algebra A B] (N₁ : Submodule A (ι → A)) (N₂ : Submodule A (κ → A)) :
    extendSubmodule B (splitEquations C N₁ N₂) =
      splitEquations (C.map (algebraMap A B)) (extendSubmodule B N₁) (extendSubmodule B N₂) := by
  have hmap : ∀ {m n : Type u} [Fintype n] (X : Matrix m n A) (v : n → A),
      X.map (algebraMap A B) *ᵥ vectorMap B v = vectorMap B (X *ᵥ v) := fun X v =>
    funext fun i => (RingHom.map_mulVec (algebraMap A B) X v i).symm
  rw [splitEquations, splitEquations, ← extendSubmodule_sumEquations]
  refine le_antisymm ?_ ?_
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hmap]
    exact vectorMap_mem_extendSubmodule hv
  intro x hx
  have hD : extendSubmodule B (sumEquations N₁ N₂) ≤
      (extendSubmodule B ((sumEquations N₁ N₂).comap C.mulVecLin)).comap
        (D.map (algebraMap A B)).mulVecLin := by
    rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hmap]
    refine vectorMap_mem_extendSubmodule ?_
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hCD,
      Matrix.one_mulVec]
  have hx' := hD (Submodule.mem_comap.1 hx)
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, hDC, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at hx'

omit [DecidableEq ν] in
/-- A direct sum determines its summands. -/
theorem eq_and_eq_of_splitEquations_eq (hCD : C * D = 1) {N₁ N₁' : Submodule A (ι → A)}
    {N₂ N₂' : Submodule A (κ → A)}
    (h : splitEquations C N₁ N₂ = splitEquations C N₁' N₂') : N₁ = N₁' ∧ N₂ = N₂' := by
  have key : ∀ w, w ∈ sumEquations N₁ N₂ ↔ w ∈ sumEquations N₁' N₂' := fun w => by
    have := SetLike.ext_iff.1 h (D *ᵥ w)
    simpa [splitEquations, Matrix.mulVec_mulVec, hCD] using this
  refine ⟨?_, ?_⟩ <;> ext a
  · simpa [mem_sumEquations] using key (Sum.elim a 0)
  · simpa [mem_sumEquations] using key (Sum.elim 0 a)

end Equations

variable {K : Type u} [CommRing K] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- The direct sum of two points is a point. -/
theorem exists_isPointOf_splitEquations {A : Type u} [CommRing A] [Algebra K A]
    {C : Matrix (ι ⊕ κ) ν A} {D : Matrix ν (ι ⊕ κ) A} (hDC : D * C = 1) 
    (hCD : C * D = 1)
    {z₁ : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι).left} {N₁ : Submodule A (ι → A)}
    (h₁ : IsPointOf z₁ N₁)
    {z₂ : Spec (CommRingCat.of A) ⟶ (latticeFactor K κ).left} {N₂ : Submodule A (κ → A)}
    (h₂ : IsPointOf z₂ N₂) :
    ∃ z : Spec (CommRingCat.of A) ⟶ (latticeFactor K ν).left,
      IsPointOf z (splitEquations C N₁ N₂) := by
  classical
  obtain ⟨d₁, φ₁, rfl, -⟩ := h₁
  obtain ⟨d₂, φ₂, rfl, -⟩ := h₂
  refine exists_isPointOf_of_local (n := Fin d₁ ⊕ Fin d₂) fun p => ?_
  obtain ⟨g₁, hg₁, M₁, hM₁⟩ := (pointsEquiv K ι d₁ A φ₁).2 p
  obtain ⟨g₂, hg₂, M₂, hM₂⟩ := (pointsEquiv K κ d₂ A φ₂).2 p
  obtain ⟨J₁, hJ₁⟩ := hM₁.exists_isUnit_minor
  obtain ⟨J₂, hJ₂⟩ := hM₂.exists_isUnit_minor
  obtain ⟨S₁, hS₁⟩ := exists_rightInverse hJ₁
  obtain ⟨S₂, hS₂⟩ := exists_rightInverse hJ₂
  obtain ⟨g, hg, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hg₁ hg₂
  let L := Localization.Away g
  refine ⟨g, hg, Matrix.fromBlocks (M₁.map α) 0 0 (M₂.map β) * C.map (algebraMap A L),
    D.map (algebraMap A L) * Matrix.fromBlocks (S₁.map α) 0 0 (S₂.map β), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.map (algebraMap A L)), ← Matrix.map_mul, hCD,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.fromBlocks_multiply,
      ← Matrix.map_mul, ← Matrix.map_mul, hS₁, hS₂, Matrix.map_one _ (map_zero α) (map_one α),
      Matrix.map_one _ (map_zero β) (map_one β)]
    simp [Matrix.fromBlocks_one]
  · rw [extendSubmodule_splitEquations hCD hDC, extendSubmodule_algHom α hS₁ hM₁.eq_ker,
      extendSubmodule_algHom β hS₂ hM₂.eq_ker, splitEquations_ker]

/-- There is exactly one morphism taking two subspaces to their direct sum. -/
theorem existsUnique_splitHom (C : Matrix (ι ⊕ κ) ν K) 
    (hC : ∃ D : Matrix ν (ι ⊕ κ) K, C * D = 1 ∧ D * C = 1) :
    ∃! f : latticeFactor K ι ⨯ latticeFactor K κ ⟶ latticeFactor K ν,
      ∀ (A : Type u) [CommRing A] [Algebra K A]
        (x : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι ⨯ latticeFactor K κ).left)
        (N₁ : Submodule A (ι → A)) (N₂ : Submodule A (κ → A)),
        IsPointOf (x ≫ (prod.fst : _ ⟶ latticeFactor K ι).left) N₁ →
        IsPointOf (x ≫ (prod.snd : _ ⟶ latticeFactor K κ).left) N₂ →
        IsPointOf (x ≫ f.left) (splitEquations (C.map (algebraMap K A)) N₁ N₂) := by
  classical
  obtain ⟨D, hCD, hDC⟩ := hC
  have hCD' : ∀ (A : Type u) [CommRing A] [Algebra K A],
      C.map (algebraMap K A) * D.map (algebraMap K A) = 1 ∧
        D.map (algebraMap K A) * C.map (algebraMap K A) = 1 := fun A _ _ => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hCD, hDC]
    constructor <;> exact Matrix.map_one _ (map_zero _) (map_one _)
  let X := latticeFactor K ι ⨯ latticeFactor K κ
  let R : ∀ A : CommRingCat.{u}, (Spec A ⟶ X.left) → (Spec A ⟶ (latticeFactor K ν).left) → Prop :=
    fun A x z => ∃ (_ : Algebra K A) (N₁ : Submodule A (ι → A)) (N₂ : Submodule A (κ → A)),
      IsPointOf (x ≫ (prod.fst : X ⟶ latticeFactor K ι).left) N₁ ∧
      IsPointOf (x ≫ (prod.snd : X ⟶ latticeFactor K κ).left) N₂ ∧
      IsPointOf z (splitEquations (C.map (algebraMap K A)) N₁ N₂)
  have natural : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) x z, R A x z →
      R B (Spec.map φ ≫ x) (Spec.map φ ≫ z) := by
    rintro A B φ x z ⟨i, N₁, N₂, h₁, h₂, hz⟩
    let _ : Algebra A B := φ.hom.toAlgebra
    let _ : Algebra K B := (φ.hom.comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨inferInstance, extendSubmodule B N₁, extendSubmodule B N₂, ?_, ?_, ?_⟩
    · rw [Category.assoc]
      exact h₁.map B
    · rw [Category.assoc]
      exact h₂.map B
    · have := hz.map B
      rw [extendSubmodule_splitEquations (hCD' A).1 (hCD' A).2, Matrix.map_map,
        ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq] at this
      exact this
  have unique : ∀ (A : CommRingCat.{u}) x z z', R A x z → R A x z' → z = z' := by
    rintro A x z z' ⟨i, N₁, N₂, h₁, h₂, hz⟩ ⟨j, N₁', N₂', h₁', h₂', hz'⟩
    obtain rfl : j = i := algebra_eq_of_isPointOf h₁' h₁
    rw [h₁.submodule_unique h₁', h₂.submodule_unique h₂'] at hz
    exact hz.unique hz'
  have loc : ∀ y : X.left, ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left),
      IsOpenImmersion x ∧ y ∈ Set.range x ∧ ∃ z, R A x z := by
    intro y
    obtain ⟨A, x, hx, hy, i, N₁, N₂, h₁, h₂⟩ :=
      exists_nhd_isPointOf (prod.fst : X ⟶ latticeFactor K ι)
        (prod.snd : X ⟶ latticeFactor K κ) y
    obtain ⟨z, hz⟩ := exists_isPointOf_splitEquations (hCD' A).2 (hCD' A).1 h₁ h₂
    exact ⟨A, x, hx, hy, z, i, N₁, N₂, h₁, h₂, hz⟩
  obtain ⟨f, hf, huniq⟩ := existsUnique_hom_of_points R natural unique
    (fun A x z ⟨i, N₁, N₂, h₁, h₂, hz⟩ =>
      hz.comp_hom.trans (h₁.comp_hom.symm.trans (comp_left_comp_hom _ x))) loc
  refine ⟨f, fun A _ _ x N₁ N₂ h₁ h₂ => ?_, fun g hg => huniq g ?_⟩
  · obtain ⟨z, hz⟩ := exists_isPointOf_splitEquations (hCD' A).2 (hCD' A).1 h₁ h₂
    rwa [hf (.of A) x z ⟨inferInstance, N₁, N₂, h₁, h₂, hz⟩]
  · rintro A x z ⟨i, N₁, N₂, h₁, h₂, hz⟩
    exact (hg A x N₁ N₂ h₁ h₂).unique hz

variable (C : Matrix (ι ⊕ κ) ν K) (hC : ∃ D : Matrix ν (ι ⊕ κ) K, C * D = 1 ∧ D * C = 1)

/-- The morphism that takes two subspaces to their direct sum in the coordinates given by `C`. -/
def splitHom : latticeFactor K ι ⨯ latticeFactor K κ ⟶ latticeFactor K ν :=
  (existsUnique_splitHom C hC).choose

/-- The value of `splitHom` at a point. -/
theorem isPointOf_splitHom {A : Type u} [CommRing A] [Algebra K A]
    {x : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι ⨯ latticeFactor K κ).left}
    {N₁ : Submodule A (ι → A)} {N₂ : Submodule A (κ → A)}
    (h₁ : IsPointOf (x ≫ (prod.fst : _ ⟶ latticeFactor K ι).left) N₁)
    (h₂ : IsPointOf (x ≫ (prod.snd : _ ⟶ latticeFactor K κ).left) N₂) :
    IsPointOf (x ≫ (splitHom C hC).left) (splitEquations (C.map (algebraMap K A)) N₁ N₂) :=
  (existsUnique_splitHom C hC).choose_spec.1 A x N₁ N₂ h₁ h₂

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν] in
/-- Maps into a product of two objects over a base agree when they agree to the base and to both
factors. -/
theorem over_prod_hom_ext {S : Scheme.{u}} {X Y : Over S} {T : Scheme.{u}}
    {f g : T ⟶ (X ⨯ Y).left} (w : f ≫ (X ⨯ Y).hom = g ≫ (X ⨯ Y).hom)
    (h₁ : f ≫ (prod.fst : X ⨯ Y ⟶ X).left = g ≫ (prod.fst : X ⨯ Y ⟶ X).left)
    (h₂ : f ≫ (prod.snd : X ⨯ Y ⟶ Y).left = g ≫ (prod.snd : X ⨯ Y ⟶ Y).left) : f = g :=
  congrArg CommaMorphism.left (prod.hom_ext (f := (Over.homMk f rfl :
    Over.mk (f ≫ (X ⨯ Y).hom) ⟶ _)) (g := Over.homMk g w.symm)
      (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂))

/-- A subspace pair is determined by its direct sum. -/
theorem mono_splitHom : Mono (splitHom C hC) := by
  refine ⟨fun {T} g g' h => ?_⟩
  have hCD := hC.choose_spec.1
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A) (N₁ : Submodule A (ι → A))
    (N₂ : Submodule A (κ → A)), IsPointOf (x ≫ (g ≫ prod.fst).left) N₁ ∧
      IsPointOf (x ≫ (g ≫ prod.snd).left) N₂)
    (fun y => exists_nhd_isPointOf _ _ y) ?_
  rintro A x ⟨i, N₁, N₂, h₁, h₂⟩
  have hbase : ∀ (f : T ⟶ latticeFactor K ι ⨯ latticeFactor K κ),
      (x ≫ f.left) ≫ (latticeFactor K ι ⨯ latticeFactor K κ).hom =
        Spec.map (CommRingCat.ofHom (algebraMap K A)) := fun f => by
    rw [← h₁.comp_hom, comp_left_comp_hom, comp_left_comp_hom]
  refine specHom_ext_away fun p => ?_
  obtain ⟨a, ha, d, M, J, hJ, -, hM⟩ := exists_away_isPointOf (x ≫ (g' ≫ prod.fst).left)
    ((comp_left_comp_hom _ x).trans ((comp_left_comp_hom _ x).symm.trans h₁.comp_hom)) p
  obtain ⟨b, hb, d', M', J', hJ', -, hM'⟩ := exists_away_isPointOf (x ≫ (g' ≫ prod.snd).left)
    ((comp_left_comp_hom _ x).trans ((comp_left_comp_hom _ x).symm.trans h₁.comp_hom)) p
  obtain ⟨e, he, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p ha hb
  refine ⟨e, he, ?_⟩
  let L := Localization.Away e
  let s := Spec.map (CommRingCat.ofHom (algebraMap A L))
  have hbc : ∀ {μ : Type u} [Fintype μ] {Y : Over (Spec (CommRingCat.of K))} {c : A}
      (φ : Localization.Away c →ₐ[A] L) {f : Y ⟶ latticeFactor K μ}
      {y : Spec (CommRingCat.of A) ⟶ Y.left} {N : Submodule (Localization.Away c) (μ → _)},
      IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away c))) ≫ y ≫ f.left)
        N → ∃ N', IsPointOf (s ≫ y ≫ f.left) (N' : Submodule L (μ → L)) := by
    intro μ _ Y c φ f y N hN
    let _ : Algebra (Localization.Away c) L := φ.toRingHom.toAlgebra
    have : IsScalarTower K (Localization.Away c) L :=
      IsScalarTower.of_algebraMap_eq fun r => ((φ.restrictScalars K).commutes r).symm
    refine ⟨extendSubmodule L N, ?_⟩
    have := hN.map L
    rwa [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      show (algebraMap (Localization.Away c) L).comp (algebraMap A _) = algebraMap A L from
        RingHom.ext φ.commutes] at this
  obtain ⟨N₁', h₁'⟩ := hbc α hM
  obtain ⟨N₂', h₂'⟩ := hbc β hM'
  have hg₁ := h₁.map L
  have hg₂ := h₂.map L
  have hsum : ∀ {f : T ⟶ latticeFactor K ι ⨯ latticeFactor K κ} {P₁ : Submodule L (ι → L)}
      {P₂ : Submodule L (κ → L)}, IsPointOf (s ≫ x ≫ (f ≫ prod.fst).left) P₁ →
      IsPointOf (s ≫ x ≫ (f ≫ prod.snd).left) P₂ →
      IsPointOf ((s ≫ x ≫ f.left) ≫ (splitHom C hC).left)
        (splitEquations (C.map (algebraMap K L)) P₁ P₂) := fun {f P₁ P₂} hP₁ hP₂ =>
    isPointOf_splitHom C hC (by simpa using hP₁) (by simpa using hP₂)
  have e₁ := hsum hg₁ hg₂
  have e₂ := hsum h₁' h₂'
  have heq : (s ≫ x ≫ g.left) ≫ (splitHom C hC).left =
      (s ≫ x ≫ g'.left) ≫ (splitHom C hC).left := by
    simp only [Category.assoc, ← Over.comp_left, h]
  rw [heq] at e₁
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_splitEquations_eq
    (D := hC.choose.map (algebraMap K L))
    (by rw [← Matrix.map_mul, hCD, Matrix.map_one _ (map_zero _) (map_one _)])
    (e₁.submodule_unique e₂)
  refine over_prod_hom_ext
    (by simp) ?_ ?_
  · simpa [s] using hg₁.unique h₁'
  · simpa [s] using hg₂.unique h₂'

/-- **The direct sum is a closed immersion:** it is proper and a monomorphism. -/
theorem isClosedImmersion_splitHom : IsClosedImmersion (splitHom C hC).left := by
  have hp : ∀ (μ : Type u) [Fintype μ], IsProper (latticeFactor K μ).hom := fun μ _ =>
    isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase K μ d
  have := hp ι
  have := hp κ
  have := hp ν
  have hprod : IsProper (latticeFactor K ι ⨯ latticeFactor K κ).hom := by
    rw [← Over.w (prod.fst : latticeFactor K ι ⨯ latticeFactor K κ ⟶ latticeFactor K ι)]
    have : IsProper (prod.fst : latticeFactor K ι ⨯ latticeFactor K κ ⟶ latticeFactor K ι).left :=
      MorphismProperty.of_isPullback (P := @IsProper)
        (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd _ _)).flip (hp κ)
    infer_instance
  have hf : IsProper (splitHom C hC).left := by
    have : IsProper ((splitHom C hC).left ≫ (latticeFactor K ν).hom) := by rwa [Over.w]
    exact IsProper.of_comp _ (latticeFactor K ν).hom
  have := mono_splitHom C hC
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hf, inferInstance⟩

end LanglandsSatake
