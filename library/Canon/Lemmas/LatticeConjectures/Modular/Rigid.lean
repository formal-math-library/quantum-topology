import Canon.Lemmas.LatticeConjectures.Modular.Decomposition
import Canon.Lemmas.FusionTheory.SimpleObjects
import Canon.Lemmas.FusionTheory.Vacuum
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Duals in the category of a fusion theory

The vacuum splittings give every simple object an exact pairing with the simple object of the
dual label, normalised so that either loop has the value of the quantum dimension. Summing over
the simple summands gives every object `X` an exact pairing with `dualObj X`; the adjoints of the
two morphisms give the pairing in the other order.

## Main definitions

* `LatticeConjectures.labelCoevaluation`, `LatticeConjectures.labelEvaluation`
* `LatticeConjectures.dualObj`, `LatticeConjectures.coevaluation`, `LatticeConjectures.evaluation`
* `LatticeConjectures.exactPairing`, `LatticeConjectures.exactPairingReverse`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The splitting off of the vacuum on the left is the inverse left unitor. -/
theorem splitting_unitR (a : M) :
    splitting (T.unitR a) = (λ_ (simpleObj T a)).inv :=
  simpleObj_hom_ext fun j =>
    show splitting (T.unitR a) a (gen T a) j =
      (isoOfEquiv (leftUnitEquiv (simpleObj T a))).inv a (gen T a) j from by
    obtain ⟨x, rfl⟩ := (leftUnitEquiv (simpleObj T a) a).symm.surjective j
    obtain rfl : x = gen T a := rfl
    exact (if_pos rfl).trans
      (show (1 : Matrix _ _ ℂ) (gen T a)
        (leftUnitEquiv (simpleObj T a) a ((leftUnitEquiv (simpleObj T a) a).symm (gen T a))) = 1
        from by rw [Equiv.apply_symm_apply, Matrix.one_apply_eq]).symm

/-- The splitting off of the vacuum on the right is the inverse right unitor. -/
theorem splitting_unitL (a : M) :
    splitting (T.unitL a) = (ρ_ (simpleObj T a)).inv :=
  simpleObj_hom_ext fun j =>
    show splitting (T.unitL a) a (gen T a) j =
      (isoOfEquiv (rightUnitEquiv (simpleObj T a))).inv a (gen T a) j from by
    obtain ⟨x, rfl⟩ := (rightUnitEquiv (simpleObj T a) a).symm.surjective j
    obtain rfl : x = gen T a := rfl
    exact (if_pos rfl).trans
      (show (1 : Matrix _ _ ℂ) (gen T a)
        (rightUnitEquiv (simpleObj T a) a ((rightUnitEquiv (simpleObj T a) a).symm (gen T a))) = 1
        from by rw [Equiv.apply_symm_apply, Matrix.one_apply_eq]).symm

/-- The inverse left unitor of an object is adjoint to the left unitor. -/
theorem adjointHom_leftUnitor_inv (X : T.Obj) :
    adjointHom (λ_ X).inv = (λ_ X).hom :=
  (isUnitaryIso_isoOfEquiv (leftUnitEquiv X)).symm

/-- The inverse right unitor of an object is adjoint to the right unitor. -/
theorem adjointHom_rightUnitor_inv (X : T.Obj) :
    adjointHom (ρ_ X).inv = (ρ_ X).hom :=
  (isUnitaryIso_isoOfEquiv (rightUnitEquiv X)).symm

/-- The left unitor is adjoint to its inverse. -/
theorem adjointHom_leftUnitor (X : T.Obj) : adjointHom (λ_ X).hom = (λ_ X).inv :=
  isUnitaryIso_isoOfEquiv (leftUnitEquiv X)

/-- The right unitor is adjoint to its inverse. -/
theorem adjointHom_rightUnitor (X : T.Obj) : adjointHom (ρ_ X).hom = (ρ_ X).inv :=
  isUnitaryIso_isoOfEquiv (rightUnitEquiv X)

/-- The adjoint is semilinear. -/
theorem adjointHom_smul {X Y : T.Obj} (k : ℂ) (f : X ⟶ Y) :
    adjointHom (k • f) = star k • adjointHom f :=
  funext fun a => Matrix.conjTranspose_smul k (f a)

/-- The adjoint is additive. -/
theorem adjointHom_sum {ι : Type*} (S : Finset ι) {X Y : T.Obj} (f : ι → (X ⟶ Y)) :
    adjointHom (∑ i ∈ S, f i) = ∑ i ∈ S, adjointHom (f i) :=
  funext fun a => by simp [adjointHom, Matrix.conjTranspose_sum]

/-- The amplitude of the zigzag of a label. -/
noncomputable abbrev zigzagAmplitude (T : FusionTheory M) (a : M) : ℂ :=
  T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩

/-- Straightening the zigzag of a label gives its amplitude. -/
theorem zigzag_label (a : M) :
    splitting (T.unitR a) ≫ (splitting (T.cup a) ▷ simpleObj T a) ≫ (α_ _ _ _).hom ≫
        (simpleObj T a ◁ adjointHom (splitting (T.cupRev a))) =
      zigzagAmplitude T a • splitting (T.unitL a) := by
  rw [← Category.assoc (splitting (T.cup a) ▷ simpleObj T a), ← Category.assoc,
    splitting_comp_associator a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
  rw [Finset.sum_eq_single ⟨T.one, T.unitL a, T.cupRev a⟩]
  · rw [splitting_comp_adjointHom, if_pos rfl, one_smul, whiskerLeft_id, Category.comp_id]
  · rintro ⟨q, g, h⟩ - hne
    by_cases hq : q = T.one
    · subst hq
      obtain rfl := T.unitL_unique a g
      rw [splitting_comp_adjointHom, if_neg fun e => hne (by subst e; rfl), zero_smul,
        MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, smul_zero]
    · rw [hom_simpleObj_eq_zero hq (splitting h ≫ adjointHom (splitting (T.cupRev a))),
          MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero,
        smul_zero]
  · simp

/-- Straightening the zigzag of the antiparticle gives the same amplitude. -/
theorem zigzag_label_dual (a : M) :
    (simpleObj T (T.dual a) ◁ splitting (T.cup a)) ≫ (α_ _ _ _).inv ≫
        (adjointHom (splitting (T.cupRev a)) ▷ simpleObj T (T.dual a)) =
      zigzagAmplitude T a • ((ρ_ (simpleObj T (T.dual a))).hom ≫
        (λ_ (simpleObj T (T.dual a))).inv) := by
  have h : splitting (T.unitR (T.dual a)) ≫
      (splitting (T.cupRev a) ▷ simpleObj T (T.dual a)) ≫ (α_ _ _ _).hom ≫
        (simpleObj T (T.dual a) ◁ adjointHom (splitting (T.cup a))) =
      star (zigzagAmplitude T a) • splitting (T.unitL (T.dual a)) := by
    rw [← Category.assoc (splitting (T.cupRev a) ▷ simpleObj T (T.dual a)), ← Category.assoc,
      splitting_comp_associator (T.dual a) a (T.dual a) (T.dual a)
        ⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
    rw [Finset.sum_eq_single ⟨T.one, T.unitL (T.dual a), T.cup a⟩]
    · rw [splitting_comp_adjointHom, if_pos rfl, one_smul, whiskerLeft_id, Category.comp_id,
        F_zigzag_star]
    · rintro ⟨q, g, h⟩ - hne
      by_cases hq : q = T.one
      · subst hq
        obtain rfl := T.unitL_unique _ g
        rw [splitting_comp_adjointHom, if_neg fun e => hne (by subst e; rfl), zero_smul,
          MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, smul_zero]
      · rw [hom_simpleObj_eq_zero hq (splitting h ≫ adjointHom (splitting (T.cup a))),
            MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero,
          smul_zero]
    · simp
  have h' := congrArg adjointHom h
  rw [adjointHom_smul, splitting_unitR, splitting_unitL, adjointHom_comp, adjointHom_comp,
    adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_adjointHom,
    adjointHom_leftUnitor_inv, adjointHom_rightUnitor_inv, isUnitaryIso_associator,
    star_star] at h'
  rw [← cancel_mono (λ_ (simpleObj T (T.dual a))).hom]
  simpa [Linear.smul_comp] using h'

/-- The amplitude of a zigzag does not vanish. -/
theorem zigzagAmplitude_ne_zero (a : M) : zigzagAmplitude T a ≠ 0 :=
  T.duality a

/-- The creation of a pair, of squared norm the quantum dimension. -/
noncomputable def labelCoevaluation (a : M) :
    𝟙_ T.Obj ⟶ simpleObj T a ⊗ simpleObj T (T.dual a) :=
  (√(T.qdim a) : ℂ) • splitting (T.cup a)

/-- The annihilation of a pair that straightens the zigzags of `labelCoevaluation`. -/
noncomputable def labelEvaluation (a : M) :
    simpleObj T (T.dual a) ⊗ simpleObj T a ⟶ 𝟙_ T.Obj :=
  ((√(T.qdim a) : ℂ) * zigzagAmplitude T a)⁻¹ • adjointHom (splitting (T.cupRev a))

/-- The two normalisations cancel the amplitude of the zigzag. -/
theorem normalisation_mul_zigzagAmplitude (a : M) :
    ((√(T.qdim a) : ℂ) * zigzagAmplitude T a)⁻¹ * ((√(T.qdim a) : ℂ) * zigzagAmplitude T a) = 1 :=
  inv_mul_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos a)))
    (T.duality a))

/-- The first zigzag of a label straightens. -/
theorem label_evaluation_coevaluation (a : M) :
    (labelCoevaluation a ▷ simpleObj T a) ≫ (α_ _ _ _).hom ≫
        (simpleObj T a ◁ labelEvaluation a) =
      (λ_ (simpleObj T a)).hom ≫ (ρ_ (simpleObj T a)).inv := by
  have h := zigzag_label (T := T) a
  rw [splitting_unitR, splitting_unitL, Iso.inv_comp_eq, Linear.comp_smul] at h
  simp only [labelCoevaluation, labelEvaluation, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  erw [h, smul_smul]
  rw [show ∀ k : ℂ, ∀ f : (𝟙_ T.Obj) ⊗ simpleObj T a ⟶ simpleObj T a ⊗ 𝟙_ T.Obj,
    k = 1 → k • f = f from fun k f hk => by rw [hk, one_smul]]
  rw [← normalisation_mul_zigzagAmplitude a]
  ring

/-- The second zigzag of a label straightens. -/
theorem label_coevaluation_evaluation (a : M) :
    (simpleObj T (T.dual a) ◁ labelCoevaluation a) ≫ (α_ _ _ _).inv ≫
        (labelEvaluation a ▷ simpleObj T (T.dual a)) =
      (ρ_ (simpleObj T (T.dual a))).hom ≫ (λ_ (simpleObj T (T.dual a))).inv := by
  simp only [labelCoevaluation, labelEvaluation, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  erw [zigzag_label_dual a, smul_smul]
  rw [show ∀ k : ℂ, ∀ f : simpleObj T (T.dual a) ⊗ (𝟙_ T.Obj) ⟶ (𝟙_ T.Obj) ⊗ simpleObj T (T.dual a),
    k = 1 → k • f = f from fun k f hk => by rw [hk, one_smul]]
  rw [← normalisation_mul_zigzagAmplitude a]
  ring

/-- The loop of a pair creation has the value of the quantum dimension. -/
theorem labelCoevaluation_comp_adjointHom (a : M) :
    labelCoevaluation a ≫ adjointHom (labelCoevaluation a) = (T.qdim a : ℂ) • 𝟙 (𝟙_ T.Obj) := by
  rw [labelCoevaluation, adjointHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  erw [splitting_comp_adjointHom]
  rw [if_pos rfl, one_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (T.qdim_pos a).le]
  rfl

/-- The loop in the other direction has the same value. -/
theorem adjointHom_labelEvaluation_comp (a : M) :
    adjointHom (labelEvaluation a) ≫ labelEvaluation a = (T.qdim a : ℂ) • 𝟙 (𝟙_ T.Obj) := by
  rw [labelEvaluation, adjointHom_smul, adjointHom_adjointHom, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  erw [splitting_comp_adjointHom]
  rw [if_pos rfl, one_smul, Complex.star_def, Complex.conj_mul', norm_inv, norm_mul,
    T.norm_zigzag, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 (T.qdim_pos a))]
  congr 1
  have hs := Real.sqrt_pos.2 (T.qdim_pos a)
  have hq := T.qdim_pos a
  rw [← Complex.ofReal_pow]
  congr 1
  field_simp
  rw [Real.sq_sqrt hq.le]

/-- The dual object: a summand `a` of `X` gives a summand `T.dual a`. -/
def dualObj (X : T.Obj) : T.Obj where
  carrier c := {p : Σ a, X.carrier a // T.dual p.1 = c}

/-- The summand of the dual object that pairs with a given summand. -/
abbrev dualElement {X : T.Obj} {a : M} (x : X.carrier a) : (dualObj X).carrier (T.dual a) :=
  ⟨⟨a, x⟩, rfl⟩

/-- The creation of an object and its dual. -/
noncomputable def coevaluation (X : T.Obj) : 𝟙_ T.Obj ⟶ X ⊗ dualObj X :=
  ∑ a : M, ∑ x : X.carrier a,
    labelCoevaluation a ≫ (component x ⊗ₘ component (dualElement x))

/-- The annihilation of the dual of an object and the object. -/
noncomputable def evaluation (X : T.Obj) : dualObj X ⊗ X ⟶ 𝟙_ T.Obj :=
  ∑ a : M, ∑ x : X.carrier a,
    (coordinate (dualElement x) ⊗ₘ coordinate x) ≫ labelEvaluation a

/-- The dual summands are orthogonal where the summands are. -/
theorem component_dualElement_comp_coordinate {X : T.Obj} {a b : M} (x : X.carrier a)
    (y : X.carrier b) (h : (⟨a, x⟩ : Σ a, X.carrier a) ≠ ⟨b, y⟩) :
    component (dualElement x) ≫ coordinate (dualElement y) = 0 := by
  by_cases hab : a = b
  · subst hab
    rw [component_comp_coordinate]
    have hne : dualElement x ≠ dualElement y := fun e => h (congrArg Subtype.val e)
    rw [if_neg hne, zero_smul]
  · exact component_comp_coordinate_of_ne
      (fun e => hab (by simpa [dual_dual] using congrArg T.dual e)) _ _

/-- A dual summand is paired with its own summand alone. -/
theorem component_whiskerRight_evaluation {X : T.Obj} {a : M} (x : X.carrier a) :
    (component (dualElement x) ▷ X) ≫ evaluation X =
      (simpleObj T (T.dual a) ◁ coordinate x) ≫ labelEvaluation a := by
  simp only [evaluation, Preadditive.comp_sum, ← Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single x]
  · rw [component_comp_coordinate_self, id_tensorHom]
  · intro y _ hy
    rw [component_dualElement_comp_coordinate x y (by simpa using Ne.symm hy)]
    simp
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [component_dualElement_comp_coordinate x y fun e => hb (congrArg Sigma.fst e).symm]
    simp
  · simp

/-- A summand is created with its own dual summand alone. -/
theorem coevaluation_whiskerRight_coordinate {X : T.Obj} {a : M} (x : X.carrier a) :
    coevaluation X ≫ (coordinate x ▷ dualObj X) =
      labelCoevaluation a ≫ (simpleObj T a ◁ component (dualElement x)) := by
  simp only [coevaluation, Preadditive.sum_comp, Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single x]
  · rw [component_comp_coordinate_self, id_tensorHom]
  · intro y _ hy
    simp [component_comp_coordinate, hy]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [component_comp_coordinate_of_ne hb]
  · simp

/-- The first zigzag of an object straightens. -/
theorem evaluation_coevaluation (X : T.Obj) :
    (coevaluation X ▷ X) ≫ (α_ _ _ _).hom ≫ (X ◁ evaluation X) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  have key : ∀ (a : M) (x : X.carrier a),
      ((labelCoevaluation a ≫ (component x ⊗ₘ component (dualElement x))) ▷ X) ≫
          (α_ _ _ _).hom ≫ (X ◁ evaluation X) =
        (λ_ X).hom ≫ (coordinate x ≫ component x) ≫ (ρ_ X).inv := by
    intro a x
    calc _ = (labelCoevaluation a ▷ X) ≫ (α_ _ _ _).hom ≫ (component x ▷ _) ≫
          (X ◁ ((component (dualElement x) ▷ X) ≫ evaluation X)) := by
          rw [tensorHom_def]
          simp
      _ = (labelCoevaluation a ▷ X) ≫ (α_ _ _ _).hom ≫
          (simpleObj T a ◁ (simpleObj T (T.dual a) ◁ coordinate x)) ≫
            (simpleObj T a ◁ labelEvaluation a) ≫ (component x ▷ 𝟙_ T.Obj) := by
          rw [component_whiskerRight_evaluation, ← whisker_exchange, whiskerLeft_comp,
            Category.assoc]
      _ = (𝟙_ T.Obj ◁ coordinate x) ≫ ((labelCoevaluation a ▷ simpleObj T a) ≫ (α_ _ _ _).hom ≫
            (simpleObj T a ◁ labelEvaluation a)) ≫ (component x ▷ 𝟙_ T.Obj) := by
          simp only [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
            Category.assoc]
      _ = _ := by
          rw [label_evaluation_coevaluation]
          simp [id_whiskerLeft, whiskerRight_id]
  simp only [coevaluation, sum_whiskerRight, Preadditive.sum_comp, key]
  simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, sum_coordinate_comp_component,
    Category.id_comp]

/-- The second zigzag of an object straightens. -/
theorem coevaluation_evaluation (X : T.Obj) :
    (dualObj X ◁ coevaluation X) ≫ (α_ _ _ _).inv ≫ (evaluation X ▷ dualObj X) =
      (ρ_ (dualObj X)).hom ≫ (λ_ (dualObj X)).inv := by
  have key : ∀ (a : M) (x : X.carrier a),
      (dualObj X ◁ coevaluation X) ≫ (α_ _ _ _).inv ≫
          (((coordinate (dualElement x) ⊗ₘ coordinate x) ≫ labelEvaluation a) ▷ dualObj X) =
        (ρ_ (dualObj X)).hom ≫ (coordinate (dualElement x) ≫ component (dualElement x)) ≫
          (λ_ (dualObj X)).inv := by
    intro a x
    calc _ = (coordinate (dualElement x) ▷ 𝟙_ T.Obj) ≫
          (simpleObj T (T.dual a) ◁ (coevaluation X ≫ (coordinate x ▷ dualObj X))) ≫
            (α_ _ _ _).inv ≫ (labelEvaluation a ▷ dualObj X) := by
          rw [tensorHom_def (coordinate (dualElement x)) (coordinate x)]
          simp only [comp_whiskerRight, Category.assoc]
          rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
            ← associator_inv_naturality_middle_assoc, whiskerLeft_comp_assoc]
      _ = (coordinate (dualElement x) ▷ 𝟙_ T.Obj) ≫
          ((simpleObj T (T.dual a) ◁ labelCoevaluation a) ≫ (α_ _ _ _).inv ≫
            (labelEvaluation a ▷ simpleObj T (T.dual a))) ≫
              (𝟙_ T.Obj ◁ component (dualElement x)) := by
          rw [coevaluation_whiskerRight_coordinate]
          simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
            whisker_exchange]
      _ = _ := by
          rw [label_coevaluation_evaluation]
          simp [id_whiskerLeft, whiskerRight_id]
  simp only [evaluation, sum_whiskerRight, Preadditive.comp_sum, key]
  simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  rw [show (∑ a : M, ∑ x : X.carrier a, coordinate (dualElement x) ≫ component (dualElement x)) =
    𝟙 (dualObj X) from ?_, Category.id_comp]
  rw [← sum_coordinate_comp_component (dualObj X),
    ← Fintype.sum_sigma' (fun a x => coordinate (dualElement x) ≫ component (dualElement x)),
    ← Fintype.sum_sigma' (fun c (p : (dualObj X).carrier c) => coordinate p ≫ component p)]
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv fun p : Σ a, X.carrier a => T.dual p.1).symm
    _ _ fun _ => rfl

/-- Every object is in exact pairing with its dual object. -/
@[implicit_reducible]
noncomputable def exactPairing (X : T.Obj) : ExactPairing X (dualObj X) where
  coevaluation' := coevaluation X
  evaluation' := evaluation X
  coevaluation_evaluation' := coevaluation_evaluation X
  evaluation_coevaluation' := evaluation_coevaluation X

/-- The adjoints of creation and annihilation straighten the first zigzag of the dual object. -/
theorem adjoint_evaluation_coevaluation (X : T.Obj) :
    (adjointHom (evaluation X) ▷ dualObj X) ≫ (α_ _ _ _).hom ≫
        (dualObj X ◁ adjointHom (coevaluation X)) =
      (λ_ (dualObj X)).hom ≫ (ρ_ (dualObj X)).inv := by
  simpa only [adjointHom_comp, adjointHom_whiskerRight, adjointHom_whiskerLeft,
    adjointHom_rightUnitor, adjointHom_leftUnitor_inv,
    show adjointHom (α_ (dualObj X) X (dualObj X)).inv = (α_ _ _ _).hom from
      (isUnitaryIso_associator _ _ _).symm, Category.assoc]
    using congrArg adjointHom (coevaluation_evaluation X)

/-- The adjoints of creation and annihilation straighten the second zigzag of the dual object. -/
theorem adjoint_coevaluation_evaluation (X : T.Obj) :
    (X ◁ adjointHom (evaluation X)) ≫ (α_ _ _ _).inv ≫ (adjointHom (coevaluation X) ▷ X) =
      (ρ_ X).hom ≫ (λ_ X).inv := by
  simpa only [adjointHom_comp, adjointHom_whiskerRight, adjointHom_whiskerLeft,
    adjointHom_rightUnitor_inv, adjointHom_leftUnitor,
    show adjointHom (α_ X (dualObj X) X).hom = (α_ _ _ _).inv from
      isUnitaryIso_associator _ _ _, Category.assoc]
    using congrArg adjointHom (evaluation_coevaluation X)

/-- Every object is the right partner of its dual in the pairing of the adjoints. -/
@[implicit_reducible]
noncomputable def exactPairingReverse (X : T.Obj) : ExactPairing (dualObj X) X where
  coevaluation' := adjointHom (evaluation X)
  evaluation' := adjointHom (coevaluation X)
  coevaluation_evaluation' := adjoint_coevaluation_evaluation X
  evaluation_coevaluation' := adjoint_evaluation_coevaluation X

/-- The quantum dimension of an object: the sum over its simple summands. -/
noncomputable def objDim (X : T.Obj) : ℂ :=
  ∑ a : M, Fintype.card (X.carrier a) * (T.qdim a : ℂ)

end LatticeConjectures
