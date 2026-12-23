import Canon.Lemmas.LatticeConjectures.Modular.PlanarStep
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Pass

/-!
# Two points of a curve change their order

Two neighbouring points of one label with the junctions between their gaps form a chain. When the
points cross, the chain becomes a combination of the chains in the other order. For two exits the
coefficients are those of a passage of the waiting junction; for the other directions the
junctions at an entry are bent, and the coefficients are the same up to weights of the gaps and
conjugation.

## Main definitions

* `LatticeConjectures.Modular.objSplittings`: the splittings of the category of a fusion theory.
* `LatticeConjectures.Modular.bendPoint`: a morphism out of a string bent into one out of the rest.

## Main results

* `LatticeConjectures.Modular.crossing_exit_exit`, `crossing_exit_entry`, `crossing_entry_entry`.
-/

open CategoryTheory MonoidalCategory FusionTheory
open Autonomous (crossMap crossMap_naturality_right)

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A morphism out of a string and `A` bent to one out of `A` alone. -/
noncomputable def bendPoint (s : M) {A Y : T.Obj} (f : simpleObj T s ⊗ A ⟶ Y) :
    A ⟶ simpleObj T (T.dual s) ⊗ Y :=
  cupInsert (s, false) A ≫ simpleObj T (T.dual s) ◁ f

/-- Bending commutes with what follows. -/
theorem bendPoint_comp (s : M) {A Y Z : T.Obj} (f : simpleObj T s ⊗ A ⟶ Y) (g : Y ⟶ Z) :
    bendPoint s (f ≫ g) = bendPoint s f ≫ simpleObj T (T.dual s) ◁ g := by
  simp [bendPoint]

/-- Bending is linear. -/
theorem bendPoint_smul (s : M) {A Y : T.Obj} (k : ℂ) (f : simpleObj T s ⊗ A ⟶ Y) :
    bendPoint s (k • f) = k • bendPoint s f := by
  simp [bendPoint, MonoidalLinear.whiskerLeft_smul]

/-- Bending is additive. -/
theorem bendPoint_sum (s : M) {ι : Type*} (S : Finset ι) {A Y : T.Obj}
    (f : ι → (simpleObj T s ⊗ A ⟶ Y)) :
    bendPoint s (∑ i ∈ S, f i) = ∑ i ∈ S, bendPoint s (f i) := by
  simp [bendPoint, whiskerLeft_sum, Preadditive.comp_sum]

/-- A bent fusion is a junction at an entry. -/
theorem bendPoint_fusion {s g h : M} (φ : T.V s g h) :
    bendPoint s (adjointHom (splitting φ)) =
      (√(T.qdim h / T.qdim g) : ℂ) • stepVec (p := (s, false)) φ := by
  have hg := T.qdim_pos g
  have hh := T.qdim_pos h
  rw [stepVec, smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    show T.qdim h / T.qdim g * (T.qdim g / T.qdim h) = 1 by field_simp, Real.sqrt_one,
    Complex.ofReal_one, one_smul]
  simp only [bendPoint, cupInsert, cup, Category.assoc]
  rfl

/-- Bending passes what happens beside the string. -/
theorem bendPoint_whiskerLeft_comp (s : M) {A A' Y : T.Obj} (f : A ⟶ A')
    (g : simpleObj T s ⊗ A' ⟶ Y) :
    bendPoint s (simpleObj T s ◁ f ≫ g) = f ≫ bendPoint s g := by
  rw [bendPoint, bendPoint, cupInsert_naturality_assoc, whiskerLeft_comp]
  rfl

variable (B : T.Braiding)

/-- The splittings of the category of a fusion theory, with their adjoints as fusions. -/
noncomputable def objSplittings :
    letI := B.braidedCategory
    Skein.Splittings B B.twistNatIso (simpleObj T) :=
  letI := B.braidedCategory
  { split := splittingBasis
    fuse := fun ψ => adjointHom (splitting ψ)
    assoc := fun a b c u l => by
      simp only [splittingBasis_apply]
      exact splitting_comp_associator a b c u l
    braid := fun a b c ψ => by
      simp only [splittingBasis_apply]
      exact Braiding.splitting_comp_exchange B.R ψ
    twist := fun a => B.twist_simpleObj a
    split_fuse := fun a b c ψ ψ' => by
      rw [splittingBasis_apply, FusionTheory.splitting_comp_adjointHom]
      split_ifs <;> simp
    hom_eq_zero := fun hne f => hom_simpleObj_eq_zero hne f
    sum_fuse_split := fun a b => by
      simp only [splittingBasis_apply]
      exact sum_adjointHom_splitting_comp a b }

/-- A crossing beside a created pair is a crossing with the bent string. -/
theorem crossing_bendPoint (o : Bool) (s : M) {A X Y Z : T.Obj} (m : A ⟶ Z ⊗ X)
    (f : simpleObj T s ⊗ X ⟶ Y) :
    letI := B.braidedCategory
    bendPoint s (simpleObj T s ◁ m ≫ (α_ _ _ _).inv ≫
        crossMap o (simpleObj T s) Z ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ f) =
      m ≫ Z ◁ bendPoint s f ≫ (α_ _ _ _).inv ≫
        crossMap (!o) Z (simpleObj T (T.dual s)) ▷ Y ≫ (α_ _ _ _).hom := by
  let _ := B.braidedCategory
  let S := simpleObj T s
  let S' := simpleObj T (T.dual s)
  let η : 𝟙_ T.Obj ⟶ S' ⊗ S := cup (s, false)
  have hcup : ∀ W : T.Obj, cupInsert (s, false) W = (λ_ W).inv ≫ η ▷ W ≫ (α_ _ _ _).hom :=
    fun _ => rfl
  -- the created pair passes the string
  have hunit : crossMap (!o) Z (𝟙_ T.Obj) = (ρ_ Z).hom ≫ (λ_ Z).inv := by
    cases o <;> simp [crossMap, braiding_tensorUnit_right]
  have hpair : Z ◁ η ≫ (α_ _ _ _).inv ≫ crossMap (!o) Z S' ▷ S ≫ (α_ _ _ _).hom =
      ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ η ▷ Z ≫ (α_ _ _ _).hom ≫ S' ◁ crossMap o S Z := by
    rw [Skein.crossMap_whiskerRight, Bool.not_not, ← Category.assoc (Z ◁ η),
      crossMap_naturality_right, hunit]
    simp only [Category.assoc]
  calc bendPoint s (S ◁ m ≫ (α_ _ _ _).inv ≫ crossMap o S Z ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ f)
      = m ≫ ((λ_ (Z ⊗ X)).inv ≫ η ▷ (Z ⊗ X) ≫ (α_ _ _ _).hom) ≫ S' ◁ ((α_ _ _ _).inv ≫
          crossMap o S Z ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ f) := by
        rw [← hcup, cupInsert_naturality_assoc, bendPoint, whiskerLeft_comp]
        rfl
    _ = m ≫ ((ρ_ Z).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ η ▷ Z ≫ (α_ _ _ _).hom ≫
          S' ◁ crossMap o S Z)) ▷ X ≫ (α_ _ _ _).hom ≫ S' ◁ ((α_ _ _ _).hom ≫ Z ◁ f) := by
        congr 1
        monoidal
    _ = m ≫ ((ρ_ Z).inv ≫ (Z ◁ η ≫ (α_ _ _ _).inv ≫ crossMap (!o) Z S' ▷ S ≫
          (α_ _ _ _).hom)) ▷ X ≫ (α_ _ _ _).hom ≫ S' ◁ ((α_ _ _ _).hom ≫ Z ◁ f) := by
        rw [hpair]
    _ = m ≫ Z ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          crossMap (!o) Z S' ▷ (S ⊗ X) ≫ (α_ _ _ _).hom ≫ S' ◁ Z ◁ f := by
        congr 1
        monoidal
    _ = m ≫ Z ◁ bendPoint s f ≫ (α_ _ _ _).inv ≫ crossMap (!o) Z S' ▷ Y ≫
          (α_ _ _ _).hom := by
        rw [← hcup, bendPoint, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right]
        rfl

/-- Exchanging the two junctions conjugates a passage and reverses its crossing. -/
theorem passCoeff_not (o : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    passCoeff B (!o) ψ₀ ψ ψ₀' ψ' = star (passCoeff B o ψ ψ₀ ψ' ψ₀') := by
  simp only [passCoeff, star_sum, star_mul']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ =>
    Finset.sum_congr rfl fun η _ => ?_
  cases o <;> simp [crossingCoeff] <;> ring

/-- **Two exits cross.** -/
theorem crossing_exit_exit (o : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    letI := B.braidedCategory
    stepVec (p := (s, true)) ψ₀' ≫ simpleObj T s ◁ stepVec (p := (s, true)) ψ ≫
        (α_ _ _ _).inv ≫ crossMap o (simpleObj T s) (simpleObj T s) ▷ simpleObj T X ≫
        (α_ _ _ _).hom ≫
        adjointHom (stepVec (p := (s, true)) ψ' ≫
          simpleObj T s ◁ stepVec (p := (s, true)) ψ₀) =
      passCoeff B o ψ ψ₀ ψ' ψ₀' • 𝟙 (simpleObj T X') := by
  let _ := B.braidedCategory
  have h := (objSplittings B).split_passPicture_fuse o ψ ψ₀ ψ' ψ₀'
  simp only [Skein.Splittings.passPicture, objSplittings, splittingBasis_apply,
    Category.assoc] at h
  rw [adjointHom_comp, adjointHom_whiskerLeft]
  exact h

/-- **An exit and an entry cross.** -/
theorem crossing_exit_entry (o : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    letI := B.braidedCategory
    stepVec (p := (s, true)) ψ ≫ simpleObj T s ◁ stepVec (p := (s, false)) ψ₀ ≫
        (α_ _ _ _).inv ≫
        crossMap (!o) (simpleObj T s) (simpleObj T (T.dual s)) ▷ simpleObj T W ≫
        (α_ _ _ _).hom ≫
        adjointHom (stepVec (p := (s, false)) ψ₀' ≫
          simpleObj T (T.dual s) ◁ stepVec (p := (s, true)) ψ') =
      ((√(T.qdim X / T.qdim W) * √(T.qdim X' / T.qdim U) : ℂ) *
        passCoeff B o ψ ψ₀ ψ' ψ₀') • 𝟙 (simpleObj T U) := by
  let _ := B.braidedCategory
  have hX := T.qdim_pos X
  have hW := T.qdim_pos W
  have hvec : stepVec (p := (s, false)) ψ₀ =
      (√(T.qdim X / T.qdim W) : ℂ) • bendPoint s (adjointHom (splitting ψ₀)) := by
    rw [bendPoint_fusion, smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      show T.qdim X / T.qdim W * (T.qdim W / T.qdim X) = 1 by field_simp, Real.sqrt_one,
      Complex.ofReal_one, one_smul]
  have hpic : splitting ψ ≫ simpleObj T s ◁ bendPoint s (adjointHom (splitting ψ₀)) ≫
        (α_ _ _ _).inv ≫
        crossMap (!o) (simpleObj T s) (simpleObj T (T.dual s)) ▷ simpleObj T W ≫
        (α_ _ _ _).hom =
      bendPoint s ((objSplittings B).passPicture o ψ ψ₀) := by
    rw [← crossing_bendPoint B]
    simp only [Skein.Splittings.passPicture, objSplittings, splittingBasis_apply]
  rw [hvec, MonoidalLinear.whiskerLeft_smul]
  change splitting ψ ≫ ((√(T.qdim X / T.qdim W) : ℂ) • _) ≫ _ = _
  simp only [Linear.smul_comp, Linear.comp_smul]
  erw [reassoc_of% hpic]
  rw [(objSplittings B).pass_up o ψ ψ₀, bendPoint_sum]
  simp only [bendPoint_smul, bendPoint_comp, objSplittings, splittingBasis_apply,
    bendPoint_fusion, Linear.smul_comp, Preadditive.sum_comp, adjointHom_comp,
    adjointHom_whiskerLeft, Category.assoc, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single X', Fintype.sum_eq_single (ψ', ψ₀')]
  · rw [← whiskerLeft_comp_assoc]
    erw [FusionTheory.splitting_comp_adjointHom ψ' ψ', if_pos rfl, one_smul, whiskerLeft_id,
      Category.id_comp, stepVec_comp_adjointHom (p := (s, false)) ψ₀' ψ₀', if_pos rfl, one_smul]
    congr 1
    ring
  · rintro ⟨φ', φ₀'⟩ hne
    rw [← whiskerLeft_comp_assoc]
    erw [FusionTheory.splitting_comp_adjointHom φ' ψ']
    by_cases h1 : φ' = ψ'
    · subst h1
      erw [if_pos rfl, one_smul, whiskerLeft_id, Category.id_comp,
        stepVec_comp_adjointHom (p := (s, false)) φ₀' ψ₀',
        if_neg (fun e => hne (by rw [e])), zero_smul, smul_zero]
    · simp [h1]
  · intro Y hY
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [← whiskerLeft_comp_assoc]
    erw [hom_simpleObj_eq_zero hY (splitting φ.1 ≫ adjointHom (splitting ψ'))]
    simp

/-- The roots of the ratios of the dimensions round a crossing cancel. -/
theorem sqrt_qdim_ratios_mul (U W X X' : M) :
    (√(T.qdim U / T.qdim X') * √(T.qdim X / T.qdim U) *
      (√(T.qdim X' / T.qdim W) * √(T.qdim W / T.qdim X)) : ℂ) = 1 := by
  have hU := T.qdim_pos U
  have hW := T.qdim_pos W
  have hX := T.qdim_pos X
  have hX' := T.qdim_pos X'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_eq_one,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), Real.sqrt_eq_one]
  field_simp

/-- **Two entries cross.** -/
theorem crossing_entry_entry (o : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    letI := B.braidedCategory
    stepVec (p := (s, false)) ψ ≫ simpleObj T (T.dual s) ◁ stepVec (p := (s, false)) ψ₀' ≫
        (α_ _ _ _).inv ≫
        crossMap (!o) (simpleObj T (T.dual s)) (simpleObj T (T.dual s)) ▷ simpleObj T X' ≫
        (α_ _ _ _).hom ≫
        adjointHom (stepVec (p := (s, false)) ψ₀ ≫
          simpleObj T (T.dual s) ◁ stepVec (p := (s, false)) ψ') =
      star (passCoeff B o ψ ψ₀ ψ' ψ₀') • 𝟙 (simpleObj T X) := by
  let _ := B.braidedCategory
  let σ := objSplittings B
  have hvec : ∀ {g h : M} (φ : T.V s g h), stepVec (p := (s, false)) φ =
      (√(T.qdim g / T.qdim h) : ℂ) • bendPoint s (adjointHom (splitting φ)) := fun {g h} φ => by
    have hg := T.qdim_pos g
    have hh := T.qdim_pos h
    rw [bendPoint_fusion, smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      show T.qdim g / T.qdim h * (T.qdim h / T.qdim g) = 1 by field_simp, Real.sqrt_one,
      Complex.ofReal_one, one_smul]
  let G : simpleObj T s ⊗ (simpleObj T s ⊗ simpleObj T X) ⟶ simpleObj T X' := ((α_ _ _ _).inv ≫
    crossMap (!o) (simpleObj T s) (simpleObj T s) ▷ simpleObj T X ≫ (α_ _ _ _).hom ≫
      simpleObj T s ◁ adjointHom (splitting ψ)) ≫ adjointHom (splitting ψ₀')
  -- both ends bent
  have hpic : bendPoint s (adjointHom (splitting ψ)) ≫
      simpleObj T (T.dual s) ◁ bendPoint s (adjointHom (splitting ψ₀')) ≫ (α_ _ _ _).inv ≫
      crossMap (!o) (simpleObj T (T.dual s)) (simpleObj T (T.dual s)) ▷ simpleObj T X' ≫
      (α_ _ _ _).hom = bendPoint s (bendPoint s G) := by
    have h1 :=
      crossing_bendPoint B (!o) s (𝟙 (simpleObj T s ⊗ simpleObj T X)) (adjointHom (splitting ψ))
    simp only [whiskerLeft_id, Category.id_comp] at h1
    have h2 := crossing_bendPoint B o s (bendPoint s (adjointHom (splitting ψ)))
      (adjointHom (splitting ψ₀'))
    rw [← h2]
    congr 1
    simp only [G]
    rw [bendPoint_comp, h1, Bool.not_not]
    simp only [Category.assoc]
  -- the crossing in the basis of two fusions
  have hG : G = ∑ W' : M, ∑ φ₀ : T.V s X W', ∑ φ' : T.V s W' X',
      star (passCoeff B o ψ φ₀ φ' ψ₀') •
        (simpleObj T s ◁ adjointHom (splitting φ₀) ≫ adjointHom (splitting φ')) := by
    have hres : G = ∑ W' : M, ∑ φ₀ : T.V s X W', simpleObj T s ◁ adjointHom (splitting φ₀) ≫
        simpleObj T s ◁ splitting φ₀ ≫ G := by
      conv_lhs =>
        rw [← Category.id_comp G, ← whiskerLeft_id,
          ← sum_adjointHom_splitting_comp (T := T) s X]
      simp only [whiskerLeft_sum, Preadditive.sum_comp, whiskerLeft_comp, Category.assoc]
    rw [hres]
    refine Finset.sum_congr rfl fun W' _ => Finset.sum_congr rfl fun φ₀ _ => ?_
    conv_lhs =>
      rw [← Category.id_comp (simpleObj T s ◁ splitting φ₀ ≫ G),
        ← sum_adjointHom_splitting_comp (T := T) s W']
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [Finset.sum_eq_single X']
    · refine Finset.sum_congr rfl fun φ' _ => ?_
      have h := σ.split_passPicture_fuse (!o) φ₀ ψ ψ₀' φ'
      rw [passCoeff_not] at h
      simp only [σ, Skein.Splittings.passPicture, objSplittings, splittingBasis_apply,
        Category.assoc] at h
      simp only [G, Category.assoc]
      erw [h, Linear.comp_smul, Linear.comp_smul, Category.comp_id]
    · intro Y _ hY
      refine Finset.sum_eq_zero fun φ' _ => ?_
      erw [hom_simpleObj_eq_zero hY (splitting φ' ≫ simpleObj T s ◁ splitting φ₀ ≫ G)]
      simp
    · simp
  rw [hvec ψ, hvec ψ₀', MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  erw [reassoc_of% hpic]
  rw [hG]
  simp only [bendPoint_sum, bendPoint_smul, bendPoint_whiskerLeft_comp]
  simp only [bendPoint_comp, bendPoint_smul, bendPoint_fusion,
    Linear.smul_comp, Linear.comp_smul, smul_smul,
    Preadditive.sum_comp, adjointHom_comp, adjointHom_whiskerLeft, Category.assoc,
    Finset.smul_sum]
  rw [Fintype.sum_eq_single W, Fintype.sum_eq_single ψ₀, Fintype.sum_eq_single ψ']
  · rw [← whiskerLeft_comp_assoc]
    erw [stepVec_comp_adjointHom (p := (s, false)) ψ' ψ', if_pos rfl, one_smul, whiskerLeft_id,
      Category.id_comp, stepVec_comp_adjointHom (p := (s, false)) ψ₀ ψ₀, if_pos rfl, one_smul]
    congr 1
    have h := sqrt_qdim_ratios_mul (T := T) U W X X'
    linear_combination star (passCoeff B o ψ ψ₀ ψ' ψ₀') * h
  · intro φ' hφ
    rw [← whiskerLeft_comp_assoc]
    erw [stepVec_comp_adjointHom (p := (s, false)) φ' ψ']
    simp [hφ]
  · intro φ₀ hφ
    refine Finset.sum_eq_zero fun φ' _ => ?_
    rw [← whiskerLeft_comp_assoc]
    erw [stepVec_comp_adjointHom (p := (s, false)) φ' ψ']
    by_cases h' : φ' = ψ'
    · subst h'
      erw [if_pos rfl, one_smul, whiskerLeft_id, Category.id_comp,
        stepVec_comp_adjointHom (p := (s, false)) φ₀ ψ₀, if_neg hφ, zero_smul, smul_zero]
    · simp [h']
  · intro Y hY
    refine Finset.sum_eq_zero fun φ₀ _ => Finset.sum_eq_zero fun φ' _ => ?_
    rw [← whiskerLeft_comp_assoc]
    erw [hom_simpleObj_eq_zero hY (stepVec (p := (s, false)) φ' ≫
      adjointHom (stepVec (p := (s, false)) ψ'))]
    simp

end LatticeConjectures.Modular
