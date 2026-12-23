/-
Cubes in Kan complexes over open boxes.
-/
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Cubes over open boxes

In a Kan complex five faces of a cube, agreeing on their common edges, bound a cube: the ends of
the first direction, of which the second is constant, the ends of the second direction, and the
end of the third.

## Main results

* `HigherCat.boundaryOneTensorDesc_inj`: maps on two copies are pairs of maps.
* `HigherCat.exists_cube_of_box`: **the cube.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- Two copies of a space receive pairs of maps faithfully. -/
theorem boundaryOneTensorDesc_inj {W Z : SSet.{u}} {a₀ a₁ b₀ b₁ : W ⟶ Z}
    (h : boundaryOneTensorDesc a₀ a₁ = boundaryOneTensorDesc b₀ b₁) : a₀ = b₀ ∧ a₁ = b₁ := by
  have hv : ∀ v : Fin 2, SSet.stdSimplex.obj₀Equiv.symm v ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun v hs => by
    obtain ⟨x, hx⟩ := hs (if v = 0 then 1 else 0)
    fin_cases v <;> fin_cases x <;> exact absurd hx (by decide)
  have key := fun v : Fin 2 => congrArg (fun t =>
    lift (SSet.const (⟨SSet.stdSimplex.obj₀Equiv.symm v, hv v⟩ :
      (∂Δ[1] : SSet.{u}) _⦋0⦌)) (𝟙 W) ≫ t) h
  exact ⟨key 0, key 1⟩

variable {K : SSet.{u}}

/-- **Five faces which agree on their edges bound a cube.** -/
theorem exists_cube_of_box [SSet.KanComplex K] (S : Δ[1] ⊗ Δ[1] ⟶ K) (c : K _⦋0⦌)
    (F : Fin 2 → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K)) (Q : Δ[1] ⊗ Δ[1] ⟶ K)
    (hF₀ : ∀ j, pathSpace.incl Δ[1] 0 ≫ F j = pathSpace.incl Δ[1] j ≫ S)
    (hF₁ : ∀ j, pathSpace.incl Δ[1] 1 ≫ F j = SSet.const c)
    (hQ₀ : pathSpace.incl Δ[1] 0 ≫ Q =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S)
    (hQ₁ : pathSpace.incl Δ[1] 1 ≫ Q = SSet.const c)
    (hQs : ∀ j : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ Q =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ F j) :
    ∃ T : Δ[1] ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ K,
      pathSpace.incl _ 0 ≫ T = S ∧ pathSpace.incl _ 1 ≫ T = SSet.const c ∧
      (∀ j, Δ[1] ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ T = F j) ∧
      Δ[1] ◁ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ T = Q := by
  let ι := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let p := (MonoidalClosed.pre ι).app K
  have : Fibration p := inferInstance
  let e₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
  let l : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj K := curry ((β_ _ _).hom ≫ Q)
  let E : Fin 2 → ((Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj K) := ![curry S, curry (SSet.const c)]
  let H : Δ[1] ⊗ Δ[1] ⟶ (ihom (∂Δ[1] : SSet.{u})).obj K :=
    curry (boundaryOneTensorDesc (F 0) (F 1))
  have hpre : ∀ G : Δ[1] ⊗ Δ[1] ⟶ K, curry G ≫ p =
      curry (boundaryOneTensorDesc (pathSpace.incl Δ[1] 0 ≫ G) (pathSpace.incl Δ[1] 1 ≫ G)) :=
    fun G => (curry_pre_app _ _).trans (congrArg curry (boundary_ι_whiskerRight_comp G))
  have hH : ∀ v : Fin 2, pathSpace.incl Δ[1] v ≫ H = curry (boundaryOneTensorDesc
      (pathSpace.incl Δ[1] v ≫ F 0) (pathSpace.incl Δ[1] v ≫ F 1)) := fun v => by
    rw [← curry_natural_left, whiskerLeft_boundaryOneTensorDesc]
  have htop : boundaryOneTensorDesc (E 0) (E 1) ≫ p = ι ▷ Δ[1] ≫ H := by
    have hdesc : boundaryOneTensorDesc (E 0) (E 1) ≫ p =
        boundaryOneTensorDesc (E 0 ≫ p) (E 1 ≫ p) := by
      ext n s
      exact apply_ite (p.app n) _ _ _
    refine hdesc.trans (Eq.trans ?_ (boundary_ι_whiskerRight_comp H).symm)
    refine congrArg₂ boundaryOneTensorDesc ((hpre S).trans ?_) ((hpre _).trans ?_)
    · rw [hH, hF₀, hF₀]
    · rw [hH, hF₁, hF₁, SSet.comp_const, SSet.comp_const]
  have hl : l ≫ p = lift (𝟙 _) e₁ ≫ H := by
    refine (hpre _).trans ?_
    rw [← curry_natural_left, whiskerLeft_boundaryOneTensorDesc]
    refine congrArg curry (congrArg₂ boundaryOneTensorDesc ((?_ : _ = _).trans (hQs 0))
      ((?_ : _ = _).trans (hQs 1))) <;>
    · rw [← Category.assoc]
      exact congrArg (· ≫ Q) (by ext n t <;> rfl)
  have he : ι ≫ l = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      boundaryOneTensorDesc (E 0) (E 1) := by
    have hd : ∀ b₀ b₁ : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj K,
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ boundaryOneTensorDesc b₀ b₁ =
          lift (𝟙 (∂Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
            boundaryOneTensorDesc (e₁ ≫ b₀) (e₁ ≫ b₁) := fun b₀ b₁ => by
      ext n s
      rfl
    have hι : ι ≫ l = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
        ι ▷ Δ[1] ≫ fst _ _ ≫ l := by simp
    rw [hι, boundary_ι_whiskerRight_comp, hd, hd (E 0)]
    refine congrArg (_ ≫ ·) (congrArg₂ boundaryOneTensorDesc ?_ ?_)
    · change e₁ ≫ pathSpace.incl Δ[1] 0 ≫ fst _ _ ≫ curry _ = e₁ ≫ curry S
      rw [← Category.assoc (pathSpace.incl _ _), ← Category.assoc e₁, ← curry_natural_left,
        ← curry_natural_left]
      refine congrArg curry (Eq.trans ?_ ((congrArg (fst _ _ ≫ ·) hQ₀).trans ?_)) <;>
      · simp only [← Category.assoc]
        refine congrArg (· ≫ _) ?_
        ext n t <;> rfl
    · change e₁ ≫ pathSpace.incl Δ[1] 1 ≫ fst _ _ ≫ curry _ = e₁ ≫ curry (SSet.const c)
      rw [← Category.assoc (pathSpace.incl _ _), ← Category.assoc e₁, ← curry_natural_left,
        ← curry_natural_left, SSet.comp_const]
      refine congrArg curry (Eq.trans ?_ ((congrArg (fst _ _ ≫ ·) hQ₁).trans (SSet.comp_const _ _)))
      simp only [← Category.assoc]
      refine congrArg (· ≫ _) ?_
      ext n t <;> rfl
  obtain ⟨G, hG, hGj, hG₁⟩ := exists_lift_cylinder_of_mono ι H _ 1 l htop hl he
  let σ : Δ[1] ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hend : ∀ v, pathSpace.incl _ v ≫ σ ≫ uncurry G = uncurry (pathSpace.incl Δ[1] v ≫ G) :=
    fun v => by
      rw [uncurry_natural_left, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      ext n t <;> rfl
  have hside : pathSpace.incl Δ[1] 0 ≫ G = E 0 ∧ pathSpace.incl Δ[1] 1 ≫ G = E 1 :=
    boundaryOneTensorDesc_inj ((boundary_ι_whiskerRight_comp G).symm.trans hGj)
  refine ⟨σ ≫ uncurry G, ?_, ?_, fun j => ?_, ?_⟩
  · rw [hend, hside.1]
    exact uncurry_curry S
  · rw [hend, hside.2]
    exact uncurry_curry _
  · have h : boundaryOneTensorDesc (pathSpace.incl _ 0 ≫ uncurry G)
        (pathSpace.incl _ 1 ≫ uncurry G) = boundaryOneTensorDesc (F 0) (F 1) := by
      refine curry_injective (Eq.trans ?_ hG)
      rw [← boundary_ι_whiskerRight_comp, ← curry_pre_app, curry_uncurry]
    have hj : ∀ j, pathSpace.incl _ j ≫ uncurry G = F j :=
      Fin.forall_fin_two.2 (boundaryOneTensorDesc_inj h)
    refine Eq.trans ?_ (hj j)
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (by ext n t <;> rfl)
  · rw [← Category.assoc, show Δ[1] ◁ lift (𝟙 _) e₁ ≫ σ = (β_ _ _).hom ≫ Δ[1] ◁ lift (𝟙 _) e₁ by
      ext n t <;> rfl, Category.assoc, ← uncurry_natural_left, hG₁]
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]

end HigherCat
