/-
A closed string beside another string.
-/
import Canon.Lemmas.LatticeConjectures.Modular.QTrace

/-!
# Fusing a closed string into a parallel one

A string `t` closed to a loop beside a string `w` is fused into it: an endomorphism of `X ⊗ t`
with the leg `t` closed, beside `w`, is the sum over the strings `u`, weighted by their dimensions,
of the same endomorphism on the splittings of `w` into `t` and `u`.

## Main results

* `FurtherTheorems.WalkerWang.sum_qdim_smul_splitting`: the loop to the left of the string.
-/

open CategoryTheory MonoidalCategory FusionTheory LatticeConjectures

universe u

namespace FurtherTheorems.WalkerWang

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The string `w` with a pair of `t` and its dual created beside it, projected to a string `u` in
the product of the dual and `w`. -/
noncomputable def createBeside {t w u : M} (η : T.V (T.dual t) w u) :
    simpleObj T w ⟶ simpleObj T t ⊗ simpleObj T u :=
  (λ_ (simpleObj T w)).inv ≫ (labelCoevaluation t ▷ simpleObj T w) ≫ (α_ _ _ _).hom ≫
    (simpleObj T t ◁ adjointHom (splitting η))

/-- Creating a pair beside a string splits it, with bent coefficients. -/
theorem createBeside_eq {t w u : M} (η : T.V (T.dual t) w u) :
    createBeside η = ∑ i : T.V t u w,
      ((√(T.qdim t) : ℂ) * T.bendLeft (T.cup t) w u η i) • splitting i := by
  have h := splitting_comp_associator t (T.dual t) w w ⟨T.one, T.cup t, T.unitR w⟩
  rw [createBeside, ← splitting_unitR, labelCoevaluation]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rw [← Category.assoc (splitting (T.cup t) ▷ _), ← Category.assoc (splitting (T.unitR w)), h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single u, Fintype.sum_prod_type, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single η]
    · rw [FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul, whiskerLeft_id,
        Category.comp_id, smul_smul]
      rfl
    · intro η' h'
      rw [FusionTheory.splitting_comp_adjointHom, if_neg h', zero_smul]
      simp
  · intro q hq
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hom_simpleObj_eq_zero hq (splitting r.2 ≫ adjointHom (splitting η))]
    simp

/-- The product of the coefficients of two created pairs, summed over the channels. -/
theorem sum_bendLeft_mul_star {t w u : M} (i j : T.V t u w) :
    ∑ η, (√(T.qdim t) : ℂ) * T.bendLeft (T.cup t) w u η i *
        star ((√(T.qdim t) : ℂ) * T.bendLeft (T.cup t) w u η j) =
      if i = j then ((T.qdim u / T.qdim w : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun (T.conjTranspose_mul_bendLeft (T.cup t) w u) j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  calc _ = (T.qdim t : ℂ) * ∑ η, star (T.bendLeft (T.cup t) w u η j) *
        T.bendLeft (T.cup t) w u η i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        have hs : star ((√(T.qdim t) : ℝ) : ℂ) = (√(T.qdim t) : ℝ) := Complex.conj_ofReal _
        have hq : (T.qdim t : ℂ) = (√(T.qdim t) : ℝ) * (√(T.qdim t) : ℝ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (T.qdim_pos t).le]
        rw [star_mul', hs, hq]
        ring
    _ = _ := by
        rw [h, T.qdim_dual]
        by_cases hij : i = j
        · subst hij
          have := T.qdim_pos t
          have := T.qdim_pos w
          rw [if_pos rfl, if_pos rfl, mul_one, ← Complex.ofReal_mul]
          congr 1
          field_simp
        · rw [if_neg hij, if_neg (Ne.symm hij), mul_zero, mul_zero]

/-- A closed string beside `w`, through the channels of its dual with `w`. -/
theorem closeLabel_whiskerRight {X Y : T.Obj} (t w : M)
    (f : X ⊗ simpleObj T t ⟶ Y ⊗ simpleObj T t) :
    closeLabel t f ▷ simpleObj T w = ∑ u, ∑ η : T.V (T.dual t) w u,
      (X ◁ createBeside η) ≫ (α_ _ _ _).inv ≫ (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫
        (Y ◁ adjointHom (createBeside η)) := by
  have hadj : ∀ {u : M} (η : T.V (T.dual t) w u), adjointHom (createBeside η) =
      (simpleObj T t ◁ splitting η) ≫ (α_ _ _ _).inv ≫
        (adjointHom (labelCoevaluation t) ▷ simpleObj T w) ≫ (λ_ (simpleObj T w)).hom := by
    intro u η
    simp only [createBeside, adjointHom_comp, adjointHom_whiskerRight, adjointHom_whiskerLeft,
      adjointHom_adjointHom, adjointHom_leftUnitor_inv, Category.assoc]
    rw [show adjointHom (α_ (simpleObj T t) (simpleObj T (T.dual t)) (simpleObj T w)).hom =
      (α_ _ _ _).inv from isUnitaryIso_associator _ _ _]
  have hterm : ∀ {u : M} (η : T.V (T.dual t) w u),
      (X ◁ createBeside η) ≫ (α_ _ _ _).inv ≫ (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫
        (Y ◁ adjointHom (createBeside η)) =
      (X ◁ ((λ_ (simpleObj T w)).inv ≫ (labelCoevaluation t ▷ simpleObj T w) ≫ (α_ _ _ _).hom)) ≫
        (α_ _ _ _).inv ≫ (f ▷ (simpleObj T (T.dual t) ⊗ simpleObj T w)) ≫
          ((Y ⊗ simpleObj T t) ◁ (adjointHom (splitting η) ≫ splitting η)) ≫ (α_ _ _ _).hom ≫
            (Y ◁ ((α_ _ _ _).inv ≫ (adjointHom (labelCoevaluation t) ▷ simpleObj T w) ≫
              (λ_ (simpleObj T w)).hom)) := by
    intro u η
    rw [hadj]
    simp only [createBeside, whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, ← whisker_exchange_assoc,
      associator_naturality_right_assoc]
  simp only [hterm]
  have hsum : ∀ {Z₁ Z₂ Z₃ : T.Obj} (A : Z₁ ⟶ Z₂ ⊗ (simpleObj T (T.dual t) ⊗ simpleObj T w))
      (A' : Z₂ ⊗ (simpleObj T (T.dual t) ⊗ simpleObj T w) ⟶ Z₃),
      ∑ u, ∑ η : T.V (T.dual t) w u, A ≫ (Z₂ ◁ (adjointHom (splitting η) ≫ splitting η)) ≫ A' =
        A ≫ A' := by
    intro Z₁ Z₂ Z₃ A A'
    simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum,
      sum_adjointHom_splitting_comp]
    rw [whiskerLeft_id, Category.id_comp]
  have h := hsum ((X ◁ ((λ_ (simpleObj T w)).inv ≫ (labelCoevaluation t ▷ simpleObj T w) ≫
    (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ (f ▷ (simpleObj T (T.dual t) ⊗ simpleObj T w)))
    ((α_ _ _ _).hom ≫ (Y ◁ ((α_ _ _ _).inv ≫ (adjointHom (labelCoevaluation t) ▷ simpleObj T w) ≫
      (λ_ (simpleObj T w)).hom)))
  simp only [Category.assoc] at h
  refine Eq.trans ?_ h.symm
  simp only [closeLabel]
  monoidal

/-- **Fusing a closed string into a parallel one.** An endomorphism with the leg `t` closed,
beside `w`, is the weighted sum over `u` of the endomorphism on the splittings of `w` into `t`
and `u`. -/
theorem sum_qdim_smul_splitting {X Y : T.Obj} (t w : M)
    (f : X ⊗ simpleObj T t ⟶ Y ⊗ simpleObj T t) :
    ∑ u, (T.qdim u : ℂ) • ∑ i : T.V t u w, (X ◁ splitting i) ≫ (α_ _ _ _).inv ≫
        (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫ (Y ◁ adjointHom (splitting i)) =
      (T.qdim w : ℂ) • (closeLabel t f ▷ simpleObj T w) := by
  have hw : (T.qdim w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (T.qdim_pos w).ne'
  rw [closeLabel_whiskerRight, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hη : ∀ η : T.V (T.dual t) w u, (X ◁ createBeside η) ≫ (α_ _ _ _).inv ≫
      (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫ (Y ◁ adjointHom (createBeside η)) =
      ∑ i : T.V t u w, ∑ j : T.V t u w, ((√(T.qdim t) : ℂ) * T.bendLeft (T.cup t) w u η i *
        star ((√(T.qdim t) : ℂ) * T.bendLeft (T.cup t) w u η j)) •
        ((X ◁ splitting i) ≫ (α_ _ _ _).inv ≫ (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫
          (Y ◁ adjointHom (splitting j))) := by
    intro η
    rw [createBeside_eq]
    simp only [adjointHom_sum, adjointHom_smul, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  simp only [hη]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := T.V (T.dual t) w u), ← Finset.sum_smul, sum_bendLeft_mul_star,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  field_simp

end FurtherTheorems.WalkerWang
