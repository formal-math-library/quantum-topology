/-
Lemmas only: the modular matrix of the vacua of a level.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Spheres
import Canon.Lemmas.FurtherProofs.LevelVacua.DualWeight
import Canon.Lemmas.FurtherProofs.LevelVacua.ModularSquare
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.IsotopyScalar
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.PoleTurn
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Twist

/-!
# The modular matrix

The linear maps of the torus act on its vacua.  In a basis adapted to a cut of the torus, the twist
along the cut is the diagonal matrix of the conformal weights, and the matrix `S` of a quarter turn
turns the fusion matrices into diagonal ones.  The relation of the modular group then shows that the
square of `S` exchanges the labels with their duals.

## Main results

* `LevelVacua.IsVacuaIdentification.exists_modularMatrix`: the matrix `S` with these properties.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

section hom

variable {Λ : Type} [LabelSet Λ]

/-- The composite of two linear maps of the torus has the class of the product. -/
theorem isotopyClass_torusHom_comp (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (torusHom Λ A ≫ torusHom Λ B).toMorphism.isotopyClass =
      (torusHom Λ (B * A)).toMorphism.isotopyClass := by
  refine congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun q => ?_))
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  refine (congrArg (Manifold.FlatTorus.matrixDiffeo B)
    (Manifold.FlatTorus.matrixDiffeo_proj A x)).trans
      ((Manifold.FlatTorus.matrixDiffeo_proj B _).trans
        (Eq.trans ?_ (Manifold.FlatTorus.matrixDiffeo_proj (B * A) x).symm))
  rw [Matrix.SpecialLinearGroup.coe_mul, Manifold.FlatTorus.latticeMap_mul]
  rfl

end hom

variable {D : LevelData} {V : BordismB.ModularFunctor D.Label} {e : SectionIdentification V}

/-- The operators of the linear maps of the torus multiply up to scalars. -/
theorem IsVacuaIdentification.exists_torusHom_mul (he : IsVacuaIdentification V e)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ c : ℂ, ((V.map (torusHom D.Label B)).hom.hom * (V.map (torusHom D.Label A)).hom.hom :
        Module.End ℂ (V.obj (torus D.Label))) = c • (V.map (torusHom D.Label (B * A))).hom.hom := by
  obtain ⟨c, hc⟩ := he.exists_map_eq_smul (isotopyClass_torusHom_comp (Λ := D.Label) A B)
  refine ⟨c, LinearMap.ext fun x => Eq.trans ?_ (hc x)⟩
  rw [map_comp_apply]
  rfl

/-- The operator of the inverse matrix is the inverse operator up to a scalar. -/
theorem IsVacuaIdentification.exists_torusHom_inv (he : IsVacuaIdentification V e)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ c : ℂ, c • ((V.map (torusHom D.Label A⁻¹)).hom.hom * (V.map (torusHom D.Label A)).hom.hom :
        Module.End ℂ (V.obj (torus D.Label))) = 1 := by
  have h : (𝟙 (torus D.Label) : torus D.Label ⟶ torus D.Label).toMorphism.isotopyClass =
      (torusHom D.Label A ≫ torusHom D.Label A⁻¹).toMorphism.isotopyClass := by
    rw [isotopyClass_torusHom_comp, inv_mul_cancel]
    refine congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun q => ?_))
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
    refine Eq.trans ?_ (Manifold.FlatTorus.matrixDiffeo_proj 1 x).symm
    rw [Matrix.SpecialLinearGroup.coe_one, Manifold.FlatTorus.latticeMap_one]
    rfl
  obtain ⟨c, hc⟩ := he.exists_map_eq_smul h
  refine ⟨c, LinearMap.ext fun x => Eq.trans ?_ ((hc x).symm.trans ?_)⟩
  · rw [map_comp_apply]
    rfl
  · rw [V.map_id]
    rfl

/-- **The modular matrix**, from operators of the torus that have the fusion matrices in a basis
adapted to the cut and are diagonal on the images of this basis under the quarter turns. -/
theorem IsVacuaIdentification.exists_modularMatrix [Fintype D.Label] [DecidableEq D.Label]
    (he : IsVacuaIdentification V e) {b : Module.Basis D.Label ℂ (V.obj (torus D.Label))}
    {X : D.Label → Module.End ℂ (V.obj (torus D.Label))}
    (hb : ∀ μ ν, ν ≠ μ → torusComponent V ν (b μ) = 0)
    (hX : ∀ a, LinearMap.toMatrix b b (X a) = (fusionMatrix V a).map (Nat.cast : ℕ → ℂ))
    (hq : ∀ A, A = quarterTurn ∨ A = quarterTurn⁻¹ → ∀ a μ, ∃ c : ℂ,
      X a (V.map (torusHom D.Label A) (b μ)) = c • V.map (torusHom D.Label A) (b μ)) :
    ∃ (S : Matrix D.Label D.Label ℂ) (l : D.Label → D.Label → ℂ) (θ : D.Label → ℂ) (c : ℂ),
      (∀ x, θ x = Complex.exp (2 * Real.pi * Complex.I * D.conformalWeight x)) ∧ IsUnit S.det ∧
      (∀ a, (fusionMatrix V a).map (Nat.cast : ℕ → ℂ) * S = S * Matrix.diagonal (l a)) ∧
      (∀ x z, z ≠ LabelSet.dual x → (S * S) z x = 0) ∧
      ∀ x y, θ x * (S * Matrix.diagonal θ * S) x y * θ y = c * S x y := by
  let F : Matrix.SpecialLinearGroup (Fin 2) ℤ → Module.End ℂ (V.obj (torus D.Label)) :=
    fun A => (V.map (torusHom D.Label A)).hom.hom
  let P : Matrix.SpecialLinearGroup (Fin 2) ℤ → Matrix D.Label D.Label ℂ :=
    fun A => LinearMap.toMatrix b b (F A)
  let θ : D.Label → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * D.conformalWeight x)
  have hP : ∀ A i μ, P A i μ = b.repr (F A (b μ)) i := fun A i μ =>
    LinearMap.toMatrix_apply b b (F A) i μ
  have hdiag : ∀ A, A = quarterTurn ∨ A = quarterTurn⁻¹ → ∃ l : D.Label → D.Label → ℂ, ∀ a,
      (fusionMatrix V a).map (Nat.cast : ℕ → ℂ) * P A = P A * Matrix.diagonal (l a) :=
    fun A hA => by
      choose l hl using hq A hA
      refine ⟨l, fun a => ?_⟩
      rw [← hX, ← LinearMap.toMatrix_mul]
      ext i μ
      rw [Matrix.mul_diagonal, hP, LinearMap.toMatrix_apply, Module.End.mul_apply]
      refine (congrArg (fun v => b.repr v i) (hl a μ)).trans ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
  have hT : P seamTwist = Matrix.diagonal θ := by
    ext ν μ
    have h : F seamTwist (b μ) = θ μ • b μ := cutComponent_ext (D := torusCut) fun ν => by
      refine (torusComponent_seamTwist V ν (b μ)).trans ((he.map_poleTurn _ _).trans
        (Eq.trans ?_ (map_smul (torusComponent V ν) (θ μ) (b μ)).symm))
      rcases eq_or_ne ν μ with rfl | hν
      · have h1 := torusCut.glueing.label_right
          (pushLabel torusCut.diffeo fun _ => (LabelSet.one : D.Label)) ν
        exact congrArg (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x) •
          torusComponent V ν (b ν)) ((congrArg D.conformalWeight h1).trans
            (LevelData.conformalWeight_dual ν))
      · have h0 := hb μ ν hν
        exact ((congrArg _ h0).trans (smul_zero _)).trans ((congrArg _ h0).trans (smul_zero _)).symm
    rw [hP, h, map_smul, Finsupp.smul_apply, b.repr_self, Matrix.diagonal_apply]
    rcases eq_or_ne ν μ with rfl | hν
    · simp
    · simp [hν]
  have hmul : ∀ A B, ∃ c : ℂ, P B * P A = c • P (B * A) := fun A B => by
    obtain ⟨c, hc⟩ := he.exists_torusHom_mul A B
    exact ⟨c, by rw [← LinearMap.toMatrix_mul, hc, map_smul]⟩
  obtain ⟨l, hl⟩ := hdiag _ (.inl rfl)
  obtain ⟨l', hl'⟩ := hdiag _ (.inr rfl)
  obtain ⟨r, hr⟩ := he.exists_torusHom_inv quarterTurn
  have hinv : r • P quarterTurn⁻¹ * P quarterTurn = 1 := by
    rw [Matrix.smul_mul, ← LinearMap.toMatrix_mul, ← map_smul, hr, LinearMap.toMatrix_one]
  have hdet := Matrix.isUnit_det_of_left_inverse hinv
  have hrel : ∃ c : ℂ, Matrix.diagonal θ * P quarterTurn * Matrix.diagonal θ * P quarterTurn *
      Matrix.diagonal θ = c • P quarterTurn := by
    obtain ⟨c₁, h₁⟩ := hmul quarterTurn seamTwist
    obtain ⟨c₂, h₂⟩ := hmul seamTwist (seamTwist * quarterTurn)
    obtain ⟨c₃, h₃⟩ := hmul quarterTurn (seamTwist * quarterTurn * seamTwist)
    obtain ⟨c₄, h₄⟩ := hmul seamTwist (seamTwist * quarterTurn * seamTwist * quarterTurn)
    rw [seamTwist_mul_quarterTurn] at h₄
    exact ⟨c₁ * c₂ * c₃ * c₄, by
      simp only [← hT, h₁, h₂, h₃, h₄, Matrix.smul_mul, smul_smul]⟩
  obtain ⟨c, hc⟩ := hrel
  have hST : ∀ x y, θ x * (P quarterTurn * Matrix.diagonal θ * P quarterTurn) x y * θ y =
      c * P quarterTurn x y := fun x y => by
    have h := congrFun (congrFun hc x) y
    rw [Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul] at h
    rw [Matrix.mul_assoc]
    exact h
  refine ⟨P quarterTurn, l, θ, c, fun _ => rfl, hdet, hl, fun x z hz => ?_, hST⟩
  refine Matrix.mul_self_apply_eq_zero (N := fun a => (fusionMatrix V a).map (Nat.cast : ℕ → ℂ))
    (o := LabelSet.one) (l := l) (l' := l') (θ := θ) LabelSet.dual_dual (fun a b => ?_)
    (fun a b => ?_) hdet hl (fun a => ?_) (fun x => Complex.exp_ne_zero _) (fun x => ?_) hST hz
  · rw [Matrix.map_apply, fusionMatrix_one_apply]
    split_ifs <;> simp
  · rw [Matrix.map_apply, fusionMatrix_apply_one]
    split_ifs <;> simp
  · rw [Matrix.inv_eq_left_inv hinv, Matrix.mul_smul, hl', Matrix.smul_mul]
  · simp only [θ, LevelData.conformalWeight_dual]

end LevelVacua
