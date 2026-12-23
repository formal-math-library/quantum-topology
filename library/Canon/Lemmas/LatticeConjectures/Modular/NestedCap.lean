import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily
import Canon.Lemmas.LatticeConjectures.Modular.PlanarBend

/-!
# A chain capped against the partners of its bundle

A chain on a bundle, followed by a chain on the nested partners of its points and the nested caps,
is zero unless the second chain starts with the same junctions seen from the other side, and
then it is the rest of that chain, with the weight of the last gap of the bundle in its first.

## Main results

* `LatticeConjectures.Modular.chainMirrorOnto`
* `LatticeConjectures.Modular.chainVec_comp_nestedCap`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace LatticeConjectures.Modular

section Monoidal

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] {G A B J W H Y K R : C}

/-- The caps of a longer bundle: the inner caps act first. -/
theorem nested_step (f : G ⟶ A ⊗ J) (c : J ⟶ W ⊗ H) (e : H ⟶ Y ⊗ K) (N : W ⊗ Y ⟶ B ⊗ R)
    (κ : A ⊗ B ⟶ 𝟙_ C) :
    (f ≫ A ◁ c ≫ (α_ A W H).inv) ≫ (A ⊗ W) ◁ e ≫ (α_ (A ⊗ W) Y K).inv ≫
        ((α_ A W Y).hom ≫ A ◁ N ≫ (α_ A B R).inv ≫ κ ▷ R ≫ (λ_ R).hom) ▷ K =
      f ≫ A ◁ ((c ≫ W ◁ e ≫ (α_ W Y K).inv ≫ N ▷ K) ≫ (α_ B R K).hom) ≫
        (α_ A B (R ⊗ K)).inv ≫ κ ▷ (R ⊗ K) ≫ (λ_ (R ⊗ K)).hom := by
  monoidal

/-- A cap slides out of what follows it. -/
theorem cap_slide (f : G ⟶ A ⊗ J) (p : J ⟶ B ⊗ H) (x : H ⟶ K) (κ : A ⊗ B ⟶ 𝟙_ C) :
    f ≫ A ◁ (p ≫ B ◁ x) ≫ (α_ A B K).inv ≫ κ ▷ K ≫ (λ_ K).hom =
      (f ≫ A ◁ p ≫ (α_ A B H).inv ≫ κ ▷ H ≫ (λ_ H).hom) ≫ x := by
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

end Monoidal

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The partners of a chain on a bundle, in front of a further chain. -/
def chainMirrorOnto : ∀ {w : List α} {g h : M}, Chain T pt w g h →
    ∀ {acc : List α} {k : M}, Chain T pt acc g k →
      Chain T pt ((w.map σ).reverseAux acc) h k
  | [], _, _, c, _, _, x => c.2 ▸ x
  | a :: _, g, _, ⟨_, φ, c⟩, acc, _, x =>
    chainMirrorOnto c (acc := σ a :: acc) ⟨g, stepFlipAt hσ a φ, x⟩

/-- Two junctions capped against each other whose outer gaps agree. -/
theorem stepVec_comp_capAt (a : α) {g m : M} (φ : Step T (pt a) g m)
    (ψ : Step T (pt (σ a)) m g) :
    stepVec φ ≫ pointObj T (pt a) ◁ stepVec ψ ≫ (α_ _ _ _).inv ≫
        capAt hσ a ▷ simpleObj T g ≫ (λ_ (simpleObj T g)).hom =
      (if ψ = stepFlipAt hσ a φ then (√(T.qdim m / T.qdim g) : ℂ) else 0) •
        𝟙 (simpleObj T g) := by
  have h := congrArg adjointHom (cupAt_comp_chord hσ a φ ψ)
  simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_smul,
    adjointHom_adjointHom, adjointHom_id, adjointHom_leftUnitor_inv,
    show adjointHom (α_ (pointObj T (pt a)) (pointObj T (pt (σ a))) (simpleObj T g)).hom = _ from
      isUnitaryIso_associator _ _ _, Category.assoc] at h
  rw [capAt, h, apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal,
    ← junction_stepFlipAt hσ a φ]
  congr 1
  refine if_congr ⟨fun e => ?_, fun e => by rw [e]⟩ rfl rfl
  simpa using e

/-- **A chain against its nested caps.** A chain on a bundle and a chain on the partners in front
of `acc`, capped: the chains on `acc` that complete the mirror of the first to the second. -/
theorem chainVec_comp_nestedCap : ∀ (w : List α) {g h : M} (c : Chain T pt w g h) (acc : List α)
    {k : M} (e : Chain T pt ((w.map σ).reverseAux acc) h k),
    chainVec c ≫ pointsObj T pt w ◁ chainVec e ≫ (α_ _ _ _).inv ≫
        nestedCap hσ w acc ▷ simpleObj T k =
      ∑ x : Chain T pt acc g k,
        (if e = chainMirrorOnto hσ c x then (√(T.qdim h / T.qdim g) : ℂ) else 0) • chainVec x
  | [], g, h, ⟨⟨⟩, hgh⟩, acc, k, e => by
    subst hgh
    have key : ∀ e : Chain T pt acc g k,
        (eqToHom rfl ≫ (λ_ (simpleObj T g)).inv) ≫ 𝟙_ T.Obj ◁ chainVec e ≫ (α_ _ _ _).inv ≫
          (λ_ (pointsObj T pt acc)).hom ▷ simpleObj T k =
        ∑ x : Chain T pt acc g k,
          (if e = x then (√(T.qdim g / T.qdim g) : ℂ) else 0) • chainVec x := by
      intro e
      rw [Finset.sum_eq_single e]
      · rw [if_pos rfl, div_self (T.qdim_pos g).ne', Real.sqrt_one, Complex.ofReal_one, one_smul]
        simp
      · intro x _ hx
        rw [if_neg fun h : e = x => hx h.symm, zero_smul]
      · simp
    exact key e
  | a :: w, g, h, ⟨j, φ, c⟩, acc, k, e => by
    have ih := chainVec_comp_nestedCap w c (σ a :: acc) e
    have hnest : chainVec (l := a :: w) (⟨j, φ, c⟩ : Chain T pt (a :: w) g h) ≫
        pointsObj T pt (a :: w) ◁ chainVec e ≫ (α_ _ _ _).inv ≫
          nestedCap hσ (a :: w) acc ▷ simpleObj T k =
      stepVec φ ≫ pointObj T (pt a) ◁ ((chainVec c ≫ pointsObj T pt w ◁ chainVec e ≫
          (α_ _ _ _).inv ≫ nestedCap hσ w (σ a :: acc) ▷ simpleObj T k) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ capAt hσ a ▷ _ ≫
          (λ_ (pointsObj T pt acc ⊗ simpleObj T k)).hom := by
      exact nested_step (stepVec φ) (chainVec c) (chainVec e) (nestedCap hσ w (σ a :: acc))
        (capAt hσ a)
    refine hnest.trans ?_
    erw [ih]
    simp only [Preadditive.sum_comp, whiskerLeft_sum, Preadditive.comp_sum,
      Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    have step : ∀ (g₀ : M) (ψ : Step T (pt (σ a)) j g₀) (x : Chain T pt acc g₀ k),
        stepVec φ ≫ pointObj T (pt a) ◁
            (chainVec (l := σ a :: acc) (⟨g₀, ψ, x⟩ : Chain T pt (σ a :: acc) j k) ≫
              (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ capAt hσ a ▷ _ ≫ (λ_ _).hom =
        (stepVec φ ≫ pointObj T (pt a) ◁ stepVec ψ ≫ (α_ _ _ _).inv ≫
          capAt hσ a ▷ simpleObj T g₀ ≫ (λ_ _).hom) ≫ chainVec x := by
      intro g₀ ψ x
      rw [chainVec]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine (cap_slide _ _ _ _).trans ?_
      simp only [Category.assoc]
    refine (Fintype.sum_sigma _).trans ?_
    rw [Finset.sum_eq_single g]
    · refine (Fintype.sum_prod_type _).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (stepFlipAt hσ a φ)]
      · rw [step, stepVec_comp_capAt, if_pos rfl, Linear.smul_comp, Category.id_comp, smul_smul,
          ite_mul, zero_mul, ← Complex.ofReal_mul,
          ← Real.sqrt_mul (div_pos (T.qdim_pos h) (T.qdim_pos j)).le,
          div_mul_div_cancel₀ (T.qdim_pos j).ne']
        congr 1
      · intro ψ _ hψ
        rw [step, stepVec_comp_capAt, if_neg hψ, zero_smul, Limits.zero_comp, smul_zero]
      · simp
    · intro g₀ _ hg₀
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [step, hom_simpleObj_eq_zero (Ne.symm hg₀) (stepVec φ ≫ pointObj T (pt a) ◁ stepVec y.1 ≫
        (α_ _ _ _).inv ≫ capAt hσ a ▷ simpleObj T g₀ ≫ (λ_ _).hom), Limits.zero_comp, smul_zero]
    · simp

end LatticeConjectures.Modular
