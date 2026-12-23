import Canon.Lemmas.LanglandsSatake.Fibre.SumAmbient
import Canon.Lemmas.LanglandsSatake.Fibre.TranslationPoints

/-!
# Sums of windows in families

A family over `Spec R` of matrices from the slots of two levels to those of a third gives the
family of direct sums of lattices: the sum in the coordinates of the two levels followed by the
change of coordinates of the family.  At a rational point it is the sum at that point.

## Main definitions

* `LanglandsSatake.familySumAmbient`: `(V, V', s) ↦ ((V ⊕ V') P_s, s)`.

## Main results

* `LanglandsSatake.isPointOf_familySumAmbient`: the values.
* `LanglandsSatake.rationalSlice_familySumAmbient`: the fibres.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b c : ℕ} {R : Type u} [CommRing R] [Algebra k R]
  (P : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hP : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, P j * D = 1)

/-- The sum in one factor, in the coordinates of the two levels. -/
def sumFactor (a c : ℕ) (j : Fin ρ.count) :
    ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶
      latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j c) :=
  prod.map (latticeProj ρ a j) (latticeProj ρ c j) ≫
    splitHom (1 : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j a ⊕ ρ.Slots j c) k)
      ⟨1, one_mul 1, one_mul 1⟩

/-- **The family of direct sums of lattices.** -/
def familySumAmbient :
    (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶
      ρ.latticeAmbient b k ⨯ baseOver k R :=
  prod.lift (Pi.lift fun j => prod.map (sumFactor ρ a c j) (𝟙 _) ≫
    matrixImageHom (squareRows (P j)) (exists_rightInverse_squareRows (hP j)) ≫ prod.fst) prod.snd

/-- The parameter is kept. -/
theorem familySumAmbient_snd : familySumAmbient ρ P hP ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- The factors. -/
theorem familySumAmbient_factor (j : Fin ρ.count) :
    familySumAmbient ρ P hP ≫ prod.fst ≫ latticeProj ρ b j =
      prod.map (sumFactor ρ a c j) (𝟙 _) ≫
        matrixImageHom (squareRows (P j)) (exists_rightInverse_squareRows (hP j)) ≫ prod.fst := by
  unfold familySumAmbient
  exact (prod.lift_fst_assoc _ _ _).trans (Pi.lift_π _ _)

/-- The values: the sum in the coordinates of the family. -/
theorem isPointOf_familySumAmbient (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra R A] [IsScalarTower k R A] {X : Over (Spec (CommRingCat.of k))}
    {g : X ⟶ (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R}
    {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hs : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {N₁ : Submodule A (ρ.Slots j a → A)} {N₂ : Submodule A (ρ.Slots j c → A)}
    (h₁ : IsPointOf (x ≫ (g ≫ prod.fst ≫ prod.fst ≫ latticeProj ρ a j).left) N₁)
    (h₂ : IsPointOf (x ≫ (g ≫ prod.fst ≫ prod.snd ≫ latticeProj ρ c j).left) N₂) :
    IsPointOf (x ≫ (g ≫ familySumAmbient ρ P hP ≫ prod.fst ≫ latticeProj ρ b j).left)
      (splitEquations ((P j).map (algebraMap R A)) N₁ N₂) := by
  rw [familySumAmbient_factor, ← Category.assoc, ← point_comp]
  have hsum : IsPointOf (x ≫ (g ≫ prod.fst ≫ sumFactor ρ a c j).left) (sumEquations N₁ N₂) := by
    have h : IsPointOf ((x ≫ (g ≫ prod.fst ≫
        prod.map (latticeProj ρ a j) (latticeProj ρ c j)).left) ≫
        (splitHom (1 : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j a ⊕ ρ.Slots j c) k)
          ⟨1, one_mul 1, one_mul 1⟩).left) _ :=
      isPointOf_splitHom _ _ (by rw [point_comp]; simpa using h₁) (by rw [point_comp]; simpa using h₂)
    rw [point_comp, Matrix.map_one _ (map_zero _) (map_one _), splitEquations,
      Matrix.mulVecLin_one, Submodule.comap_id] at h
    simpa only [sumFactor, Category.assoc] using h
  have h := isPointOf_matrixImageHom (k := k) (squareRows (P j))
    (exists_rightInverse_squareRows (hP j)) (x := x ≫ (g ≫ prod.map (sumFactor ρ a c j) (𝟙 _)).left)
    (by rw [point_comp, Category.assoc, prod.map_snd, Category.comp_id]; exact hs)
    (by rw [point_comp, Category.assoc, prod.map_fst]; exact hsum)
  rwa [squareRows_map, matrixImage_squareRows] at h

/-- **The fibre at a rational point** is the direct sum there. -/
theorem rationalSlice_familySumAmbient (ε : R →ₐ[k] k)
    (P₀ : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k)
    (hP₀ : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) k,
      P₀ j * D = 1 ∧ D * P₀ j = 1) (h : ∀ j, (P j).map ε = P₀ j) :
    rationalSlice ε _ ≫ familySumAmbient ρ P hP = sumAmbient ρ P₀ hP₀ ≫ rationalSlice ε _ := by
  refine Limits.prod.hom_ext ?_ ?_
  · refine latticeAmbient_hom_ext ρ fun j => ?_
    have hfst : rationalSlice ε (ρ.latticeAmbient b k) ≫ prod.fst = 𝟙 _ := prod.lift_fst _ _
    rw [Category.assoc _ _ prod.fst, Category.assoc, Category.assoc _ (rationalSlice ε _),
      hfst, Category.comp_id, sumAmbient_proj]
    refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A)
      (N₁ : Submodule A (ρ.Slots j a → A)) (N₂ : Submodule A (ρ.Slots j c → A)),
        IsPointOf (x ≫ (prod.fst ≫ latticeProj ρ a j).left) N₁ ∧
          IsPointOf (x ≫ (prod.snd ≫ latticeProj ρ c j).left) N₂)
      (fun y => exists_nhd_isPointOf _ _ y) ?_
    rintro A x ⟨i, N₁, N₂, h₁, h₂⟩
    let _ : Algebra R A := ((algebraMap k A).comp ε.toRingHom).toAlgebra
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r =>
      congrArg (algebraMap k A) (ε.commutes r).symm
    have e : ((P j).map (algebraMap R A)) = (P₀ j).map (algebraMap k A) := by
      rw [← h j, Matrix.map_map]
      rfl
    have hs : x ≫ (rationalSlice ε (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ≫ prod.snd).left =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      have hb : x ≫ (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom =
          Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
        (comp_left_comp_hom _ x).symm.trans h₁.comp_hom
      rw [rationalSlice, prod.lift_snd, Over.comp_left]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)).trans ?_
      exact (Spec.map_comp _ _).symm
    refine (isPointOf_familySumAmbient ρ P hP j hs (N₁ := N₁) (N₂ := N₂) ?_ ?_).unique ?_
    · rwa [rationalSlice, prod.lift_fst_assoc, Category.id_comp]
    · rwa [rationalSlice, prod.lift_fst_assoc, Category.id_comp]
    rw [e, Over.comp_left, ← Category.assoc]
    refine isPointOf_splitHom _ _ ?_ ?_
    · rwa [point_comp, prod.map_fst]
    · rwa [point_comp, prod.map_snd]
  · rw [Category.assoc, familySumAmbient_snd, Category.assoc, rationalSlice, rationalSlice,
      prod.lift_snd, prod.lift_snd, ← Category.assoc, comp_toBaseOver]

end LanglandsSatake

end
