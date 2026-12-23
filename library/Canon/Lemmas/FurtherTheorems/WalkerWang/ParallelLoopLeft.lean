/-
A closed string on the other side of a string.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingVertex
import Canon.Lemmas.FurtherTheorems.WalkerWang.ParallelLoop

/-!
# Fusing a closed string into a parallel one on its left

The mirror image of `Canon.Lemmas.FurtherTheorems.WalkerWang.ParallelLoop`: the closed string `t` runs
to the right of the string `w` into which it is fused, so its leg is closed on the left.

## Main definitions

* `FurtherTheorems.WalkerWang.closeLabelLeft`: the closing of a leg on the left.

## Main results

* `FurtherTheorems.WalkerWang.sum_qdim_smul_splitting_left`: the loop to the right of the string.
* `FurtherTheorems.WalkerWang.closeLabelLeft_channel`: a closed channel.
-/

open CategoryTheory MonoidalCategory FusionTheory LatticeConjectures

universe u

namespace FurtherTheorems.WalkerWang

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The creation of the dual of `t` and `t`, of squared norm the quantum dimension. -/
noncomputable def pairCreation (t : M) :
    𝟙_ T.Obj ⟶ simpleObj T (T.dual t) ⊗ simpleObj T t :=
  (√(T.qdim t) : ℂ) • splitting (T.cupRev t)

/-- The leg `t` of a morphism, closed by a loop on the left. -/
noncomputable def closeLabelLeft {X Y : T.Obj} (t : M)
    (f : simpleObj T t ⊗ X ⟶ simpleObj T t ⊗ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ (pairCreation t ▷ X) ≫ (α_ _ _ _).hom ≫ (simpleObj T (T.dual t) ◁ f) ≫
    (α_ _ _ _).inv ≫ (adjointHom (pairCreation t) ▷ Y) ≫ (λ_ Y).hom

/-- The string `w` with a pair of the dual of `t` and `t` created beside it, projected to a string
`u` in the product of `w` and the dual. -/
noncomputable def createBehind {t w u : M} (η : T.V w (T.dual t) u) :
    simpleObj T w ⟶ simpleObj T u ⊗ simpleObj T t :=
  (ρ_ (simpleObj T w)).inv ≫ (simpleObj T w ◁ pairCreation t) ≫ (α_ _ _ _).inv ≫
    (adjointHom (splitting η) ▷ simpleObj T t)

/-- Creating a pair beside a string splits it, with bent coefficients. -/
theorem createBehind_eq {t w u : M} (η : T.V w (T.dual t) u) :
    createBehind η = ∑ i : T.V u t w,
      ((√(T.qdim t) : ℂ) * star (T.bendRight (T.cupRev t) w u η i)) • splitting i := by
  have h := SplittingVertex.splitting_assoc_inv (T.unitL w) (T.cupRev t)
  rw [createBehind, ← splitting_unitL, pairCreation]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rw [← Category.assoc (splitting (T.unitL w)), h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single u, Fintype.sum_prod_type, Fintype.sum_eq_single η,
    Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul, id_whiskerRight,
      Category.comp_id, smul_smul]
    rfl
  · intro η' h'
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [FusionTheory.splitting_comp_adjointHom, if_neg h', zero_smul]
    simp
  · intro q hq
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hom_simpleObj_eq_zero hq (splitting r.1 ≫ adjointHom (splitting η))]
    simp

/-- The product of the coefficients of two created pairs, summed over the channels. -/
theorem sum_bendRight_mul_star {t w u : M} (i j : T.V u t w) :
    ∑ η, (√(T.qdim t) : ℂ) * star (T.bendRight (T.cupRev t) w u η i) *
        star ((√(T.qdim t) : ℂ) * star (T.bendRight (T.cupRev t) w u η j)) =
      if i = j then ((T.qdim u / T.qdim w : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun (T.conjTranspose_mul_bendRight (T.cupRev t) w u) i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  have hs : star ((√(T.qdim t) : ℝ) : ℂ) = (√(T.qdim t) : ℝ) := Complex.conj_ofReal _
  have hq : (T.qdim t : ℂ) = (√(T.qdim t) : ℝ) * (√(T.qdim t) : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (T.qdim_pos t).le]
  calc _ = (T.qdim t : ℂ) * ∑ η, star (T.bendRight (T.cupRev t) w u η i) *
        T.bendRight (T.cupRev t) w u η j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [star_mul', hs, star_star, hq]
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
        · rw [if_neg hij, if_neg hij, mul_zero, mul_zero]

/-- A closed string beside `w`, through the channels of `w` with its dual. -/
theorem whiskerLeft_closeLabelLeft {X Y : T.Obj} (t w : M)
    (f : simpleObj T t ⊗ X ⟶ simpleObj T t ⊗ Y) :
    simpleObj T w ◁ closeLabelLeft t f = ∑ u, ∑ η : T.V w (T.dual t) u,
      (createBehind η ▷ X) ≫ (α_ _ _ _).hom ≫ (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫
        (adjointHom (createBehind η) ▷ Y) := by
  have hadj : ∀ {u : M} (η : T.V w (T.dual t) u), adjointHom (createBehind η) =
      (splitting η ▷ simpleObj T t) ≫ (α_ _ _ _).hom ≫
        (simpleObj T w ◁ adjointHom (pairCreation t)) ≫ (ρ_ (simpleObj T w)).hom := by
    intro u η
    simp only [createBehind, adjointHom_comp, adjointHom_whiskerRight, adjointHom_whiskerLeft,
      adjointHom_adjointHom, adjointHom_rightUnitor_inv, Category.assoc]
    rw [show adjointHom (α_ (simpleObj T w) (simpleObj T (T.dual t)) (simpleObj T t)).inv =
      (α_ _ _ _).hom from (isUnitaryIso_associator _ _ _).symm]
  have hterm : ∀ {u : M} (η : T.V w (T.dual t) u),
      (createBehind η ▷ X) ≫ (α_ _ _ _).hom ≫ (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫
        (adjointHom (createBehind η) ▷ Y) =
      (((ρ_ (simpleObj T w)).inv ≫ (simpleObj T w ◁ pairCreation t) ≫ (α_ _ _ _).inv) ▷ X) ≫
        (α_ _ _ _).hom ≫ ((simpleObj T w ⊗ simpleObj T (T.dual t)) ◁ f) ≫
          ((adjointHom (splitting η) ≫ splitting η) ▷ (simpleObj T t ⊗ Y)) ≫ (α_ _ _ _).inv ≫
            (((α_ _ _ _).hom ≫ (simpleObj T w ◁ adjointHom (pairCreation t)) ≫
              (ρ_ (simpleObj T w)).hom) ▷ Y) := by
    intro u η
    rw [hadj]
    simp only [createBehind, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
  simp only [hterm]
  have hsum : ∀ {Z₁ Z₂ Z₃ : T.Obj} (A : Z₁ ⟶ (simpleObj T w ⊗ simpleObj T (T.dual t)) ⊗ Z₂)
      (A' : (simpleObj T w ⊗ simpleObj T (T.dual t)) ⊗ Z₂ ⟶ Z₃),
      ∑ u, ∑ η : T.V w (T.dual t) u, A ≫ ((adjointHom (splitting η) ≫ splitting η) ▷ Z₂) ≫ A' =
        A ≫ A' := by
    intro Z₁ Z₂ Z₃ A A'
    simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight,
      sum_adjointHom_splitting_comp]
    rw [id_whiskerRight, Category.id_comp]
  have h := hsum ((((ρ_ (simpleObj T w)).inv ≫ (simpleObj T w ◁ pairCreation t) ≫
    (α_ _ _ _).inv) ▷ X) ≫ (α_ _ _ _).hom ≫ ((simpleObj T w ⊗ simpleObj T (T.dual t)) ◁ f))
    ((α_ _ _ _).inv ≫ (((α_ _ _ _).hom ≫ (simpleObj T w ◁ adjointHom (pairCreation t)) ≫
      (ρ_ (simpleObj T w)).hom) ▷ Y))
  simp only [Category.assoc] at h
  refine Eq.trans ?_ h.symm
  simp only [closeLabelLeft]
  monoidal

/-- **Fusing a closed string into a parallel one on its left.** An endomorphism with the leg `t`
closed, beside `w`, is the weighted sum over `u` of the endomorphism on the splittings of `w` into
`u` and `t`. -/
theorem sum_qdim_smul_splitting_left {X Y : T.Obj} (t w : M)
    (f : simpleObj T t ⊗ X ⟶ simpleObj T t ⊗ Y) :
    ∑ u, (T.qdim u : ℂ) • ∑ i : T.V u t w, (splitting i ▷ X) ≫ (α_ _ _ _).hom ≫
        (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫ (adjointHom (splitting i) ▷ Y) =
      (T.qdim w : ℂ) • (simpleObj T w ◁ closeLabelLeft t f) := by
  have hw : (T.qdim w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (T.qdim_pos w).ne'
  rw [whiskerLeft_closeLabelLeft, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hη : ∀ η : T.V w (T.dual t) u, (createBehind η ▷ X) ≫ (α_ _ _ _).hom ≫
      (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫ (adjointHom (createBehind η) ▷ Y) =
      ∑ i : T.V u t w, ∑ j : T.V u t w,
        ((√(T.qdim t) : ℂ) * star (T.bendRight (T.cupRev t) w u η i) *
          star ((√(T.qdim t) : ℂ) * star (T.bendRight (T.cupRev t) w u η j))) •
        ((splitting i ▷ X) ≫ (α_ _ _ _).hom ≫ (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫
          (adjointHom (splitting j) ▷ Y)) := by
    intro η
    rw [createBehind_eq]
    simp only [adjointHom_sum, adjointHom_smul, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  simp only [hη]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := T.V w (T.dual t) u), ← Finset.sum_smul, sum_bendRight_mul_star,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  field_simp

/-- A splitting of `c` into `t` and `s`, with the leg `t` bent to the left. -/
noncomputable def bendLegLeft {t s c : M} (i : T.V t s c) :
    simpleObj T (T.dual t) ⊗ simpleObj T c ⟶ simpleObj T s :=
  (simpleObj T (T.dual t) ◁ splitting i) ≫ (α_ _ _ _).inv ≫
    (adjointHom (pairCreation t) ▷ simpleObj T s) ≫ (λ_ (simpleObj T s)).hom

/-- A bent splitting in adjoint splittings. -/
theorem bendLegLeft_eq {t s c : M} (i : T.V t s c) :
    bendLegLeft i = ∑ k : T.V (T.dual t) c s,
      ((√(T.qdim t) : ℂ) * star (T.bendLeft (T.cupRev t) s c i k)) • adjointHom (splitting k) := by
  have hk : ∀ k : T.V (T.dual t) c s, splitting k ≫ bendLegLeft i =
      ((√(T.qdim t) : ℂ) * star (T.bendLeft (T.cupRev t) s c i k)) • 𝟙 (simpleObj T s) := by
    intro k
    have h := SplittingVertex.splitting_assoc_inv k i
    rw [bendLegLeft, ← Category.assoc (splitting k), h, pairCreation, adjointHom_smul,
      Complex.star_def, Complex.conj_ofReal]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul, ← comp_whiskerRight_assoc]
    rw [Finset.sum_eq_single ⟨T.one, T.cupRev t, T.unitR s⟩]
    · rw [FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul, id_whiskerRight,
        splitting_unitR]
      erw [Category.id_comp, Iso.inv_hom_id]
      rw [smul_smul]
      rfl
    · rintro ⟨q, g, h⟩ - hne
      by_cases hq : q = T.one
      · subst hq
        obtain rfl := T.unitR_unique s h
        rw [FusionTheory.splitting_comp_adjointHom, if_neg fun e => hne (by subst e; rfl),
          zero_smul]
        simp
      · rw [hom_simpleObj_eq_zero hq (splitting g ≫ adjointHom (splitting (T.cupRev t)))]
        simp
    · simp
  conv_lhs => rw [← Category.id_comp (bendLegLeft i), ← sum_adjointHom_splitting_comp (T.dual t) c]
  simp only [Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single s (fun c' _ hc' => Finset.sum_eq_zero fun l _ => by
    rw [hom_simpleObj_eq_zero hc' (splitting l ≫ bendLegLeft i), Limits.comp_zero]) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hk, Linear.comp_smul, Category.comp_id]

/-- A leg closed on the left on the channel `c` gives `d_c / d_s`. -/
theorem closeLabelLeft_channel {t s c : M} (i : T.V t s c) :
    closeLabelLeft t (adjointHom (splitting i) ≫ splitting i) =
      ((T.qdim c / T.qdim s : ℝ) : ℂ) • 𝟙 (simpleObj T s) := by
  have hK : closeLabelLeft t (adjointHom (splitting i) ≫ splitting i) =
      adjointHom (bendLegLeft i) ≫ bendLegLeft i := by
    simp only [bendLegLeft, closeLabelLeft, whiskerLeft_comp, adjointHom_comp,
      adjointHom_whiskerRight, adjointHom_whiskerLeft, adjointHom_adjointHom,
      adjointHom_leftUnitor, Category.assoc]
    rw [show adjointHom (α_ (simpleObj T (T.dual t)) (simpleObj T t) (simpleObj T s)).inv =
      (α_ _ _ _).hom from (isUnitaryIso_associator _ _ _).symm]
  rw [hK, bendLegLeft_eq, adjointHom_sum]
  simp only [adjointHom_smul, adjointHom_adjointHom, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, FusionTheory.splitting_comp_adjointHom, smul_smul,
    ← Finset.sum_smul]
  congr 1
  have h := congrFun (congrFun (T.bendLeft_mul_conjTranspose (T.cupRev t) s c) i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  have hs : star ((√(T.qdim t) : ℝ) : ℂ) = (√(T.qdim t) : ℝ) := Complex.conj_ofReal _
  have hq : (T.qdim t : ℂ) = (√(T.qdim t) : ℝ) * (√(T.qdim t) : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (T.qdim_pos t).le]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_mul',
    star_star, hs]
  calc _ = (T.qdim t : ℂ) * ∑ k, T.bendLeft (T.cupRev t) s c i k *
        star (T.bendLeft (T.cupRev t) s c i k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [hq]; ring
    _ = _ := by
        rw [h, ← Complex.ofReal_mul]
        have := T.qdim_pos t
        congr 1
        field_simp

end FurtherTheorems.WalkerWang
