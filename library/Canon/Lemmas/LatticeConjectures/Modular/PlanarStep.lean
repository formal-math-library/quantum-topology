import Canon.Lemmas.LatticeConjectures.Modular.Rigid
import Canon.Lemmas.LatticeConjectures.Modular.PartialTrace
import Canon.Lemmas.FusionTheory.Duality

/-!
# Points of a curve and the junctions between their gaps

A curve of label `s` meets a line in a point, at which it leaves (`(s, true)`, object `s`) or
arrives (`(s, false)`, object `T.dual s`). With a gap label `g` on the left of the point and `h` on
its right, a junction is indexed by a splitting of one gap into `s` and the other, the same seen
from either end of a piece of curve. The junctions form an orthonormal basis of the morphisms
from `g` into the point times `h`, and a pair of opposite points created by a cup selects equal
junctions, with the weight `√(d_m / d_g)` of the enclosed gap `m` in the gap `g`.

## Main definitions

* `LatticeConjectures.Modular.Step`, `LatticeConjectures.Modular.stepVec`
* `LatticeConjectures.Modular.cup`, `LatticeConjectures.Modular.cupInsert`

## Main results

* `stepVec_comp_adjointHom`, `sum_adjointHom_stepVec_comp`: orthonormal and complete.
* `cupInsert_comp_chord`: the evaluation of one chord.
-/

open CategoryTheory MonoidalCategory FusionTheory
open scoped Matrix

universe u v w

namespace LatticeConjectures.Modular

/-- A zigzag slides out of a composite. -/
theorem snake_slide {C : Type w} [Category.{v} C] [MonoidalCategory C] {X X' Y Z W : C}
    (η : 𝟙_ C ⟶ X ⊗ X') (ε : X' ⊗ X ⟶ 𝟙_ C)
    (h : η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv)
    (f : Z ⟶ X ⊗ Y) (g : X ⊗ Y ⟶ W) :
    (λ_ Z).inv ≫ η ▷ Z ≫ (α_ X X' Z).hom ≫
        X ◁ (X' ◁ f ≫ (α_ X' X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) ≫ g = f ≫ g := by
  have h1 : (λ_ Z).inv ≫ η ▷ Z ≫ (α_ X X' Z).hom ≫ X ◁ (X' ◁ f) =
      f ≫ (λ_ (X ⊗ Y)).inv ≫ η ▷ (X ⊗ Y) ≫ (α_ X X' (X ⊗ Y)).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  have h2 : (λ_ (X ⊗ Y)).inv ≫ η ▷ (X ⊗ Y) ≫ (α_ X X' (X ⊗ Y)).hom ≫
      X ◁ ((α_ X' X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) =
      ((λ_ X).inv ≫ (η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε) ≫ (ρ_ X).hom) ▷ Y := by
    monoidal
  rw [h] at h2
  rw [whiskerLeft_comp, Category.assoc, reassoc_of% h1, reassoc_of% h2]
  simp

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The other end of a piece of curve: the same label, the other direction. -/
abbrev opposite (p : M × Bool) : M × Bool := (p.1, !p.2)

variable (T) in
/-- The object of a point: its label at an exit, the dual label at an entry. -/
abbrev pointObj (p : M × Bool) : T.Obj := simpleObj T (bif p.2 then p.1 else T.dual p.1)

variable (T) in
/-- The junctions of a point between the gap `g` on its left and `h` on its right. -/
abbrev Step (p : M × Bool) (g h : M) : Type :=
  T.V p.1 (bif p.2 then h else g) (bif p.2 then g else h)

/-- A junction seen from the other end of its piece of curve. -/
def stepFlip : ∀ {p : M × Bool} {g h : M}, Step T p g h ≃ Step T (opposite p) h g
  | (_, true), _, _ => Equiv.refl _
  | (_, false), _, _ => Equiv.refl _

/-- A junction as a morphism out of the gap on the left. -/
noncomputable def stepVec :
    ∀ {p : M × Bool} {g h : M}, Step T p g h → (simpleObj T g ⟶ pointObj T p ⊗ simpleObj T h)
  | (_, true), _, _, φ => splitting φ
  | (s, false), g, h, φ => (√(T.qdim g / T.qdim h) : ℂ) • ((λ_ (simpleObj T g)).inv ≫
      (adjointHom (labelEvaluation s) ▷ simpleObj T g) ≫ (α_ _ _ _).hom ≫
        (simpleObj T (T.dual s) ◁ adjointHom (splitting φ)))

/-- The creation of two opposite points, the given one on the left. -/
noncomputable def cup : ∀ p : M × Bool, 𝟙_ T.Obj ⟶ pointObj T p ⊗ pointObj T (opposite p)
  | (s, true) => labelCoevaluation s
  | (s, false) => adjointHom (labelEvaluation s)

/-- The creation of two opposite points at the left of an object. -/
noncomputable def cupInsert (p : M × Bool) (Y : T.Obj) :
    Y ⟶ pointObj T p ⊗ (pointObj T (opposite p) ⊗ Y) :=
  (λ_ Y).inv ≫ (cup p ▷ Y) ≫ (α_ _ _ _).hom

/-- The creation of a pair is natural in what stands to its right. -/
@[reassoc]
theorem cupInsert_naturality (p : M × Bool) {Y Y' : T.Obj} (f : Y ⟶ Y') :
    f ≫ cupInsert p Y' = cupInsert p Y ≫ pointObj T p ◁ (pointObj T (opposite p) ◁ f) := by
  simp only [cupInsert, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

variable (T) in
/-- The coefficients of the junctions at an entry in the basis of splittings. -/
noncomputable def entryMatrix (s g h : M) : Matrix (T.V s g h) (T.V (T.dual s) h g) ℂ :=
  ((√(T.qdim g / T.qdim h) : ℂ) * star ((√(T.qdim s) : ℂ) * zigzagAmplitude T s)⁻¹) •
    T.bendLeft (T.cupRev s) g h

/-- A junction at an entry in the basis of splittings. -/
theorem stepVec_entry (s g h : M) (φ : T.V s g h) :
    stepVec (p := (s, false)) φ = ∑ y, entryMatrix T s g h φ y • splitting y := by
  have key : splitting (T.unitR g) ≫ (splitting (T.cupRev s) ▷ simpleObj T g) ≫
      (α_ _ _ _).hom ≫ (simpleObj T (T.dual s) ◁ adjointHom (splitting φ)) =
      ∑ y, T.bendLeft (T.cupRev s) g h φ y • splitting y := by
    rw [← Category.assoc (splitting (T.cupRev s) ▷ _), ← Category.assoc,
      splitting_comp_associator (T.dual s) s g g ⟨T.one, T.cupRev s, T.unitR g⟩,
      Preadditive.sum_comp, Fintype.sum_sigma]
    simp only [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
    rw [Finset.sum_eq_single h, Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single φ]
      · rw [FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul, whiskerLeft_id,
          Category.comp_id]
        rfl
      · intro x _ hx
        rw [FusionTheory.splitting_comp_adjointHom, if_neg hx, zero_smul,
          MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, smul_zero]
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hom_simpleObj_eq_zero hq (splitting x.2 ≫ adjointHom (splitting φ)),
        MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, smul_zero]
    · simp
  change (√(T.qdim g / T.qdim h) : ℂ) • _ = _
  rw [labelEvaluation, adjointHom_smul, adjointHom_adjointHom,
    MonoidalLinear.smul_whiskerRight, ← splitting_unitR]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  erw [key]
  simp only [Finset.smul_sum, smul_smul, entryMatrix, Matrix.smul_apply, smul_eq_mul]

/-- The squared norm of the factor of the junctions at an entry. -/
theorem entry_factor (s g h : M) :
    ((√(T.qdim g / T.qdim h) : ℂ) * star ((√(T.qdim s) : ℂ) * zigzagAmplitude T s)⁻¹) *
        star ((√(T.qdim g / T.qdim h) : ℂ) * star ((√(T.qdim s) : ℂ) * zigzagAmplitude T s)⁻¹) *
          ((T.qdim h / (T.qdim s * T.qdim g) : ℝ) : ℂ) = 1 := by
  have hs := T.qdim_pos s
  have hg := T.qdim_pos g
  have hh := T.qdim_pos h
  rw [Complex.star_def, Complex.mul_conj', norm_mul, Complex.norm_conj, norm_inv, norm_mul,
    T.norm_zigzag, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_eq_one, mul_pow, inv_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le]
  field_simp

/-- The coefficients of the junctions at an entry are orthonormal. -/
theorem entryMatrix_mul_conjTranspose (s g h : M) :
    entryMatrix T s g h * (entryMatrix T s g h)ᴴ = 1 := by
  rw [entryMatrix, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    T.bendLeft_mul_conjTranspose, smul_smul, smul_smul, entry_factor, one_smul]

/-- The coefficients of the junctions at an entry are complete. -/
theorem conjTranspose_mul_entryMatrix (s g h : M) :
    (entryMatrix T s g h)ᴴ * entryMatrix T s g h = 1 := by
  rw [entryMatrix, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    T.conjTranspose_mul_bendLeft, smul_smul, smul_smul]
  rw [mul_comm (star _), entry_factor, one_smul]

/-- Combinations of splittings have the Gram matrix of their coefficients. -/
theorem sum_smul_splitting_comp_adjointHom {A : Type*} {a b c : M}
    (K : Matrix A (T.V a b c) ℂ) (i j : A) :
    (∑ y, K i y • splitting y) ≫ adjointHom (∑ y, K j y • splitting y) =
      (K * Kᴴ) i j • 𝟙 (simpleObj T c) := by
  simp only [adjointHom_sum, adjointHom_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · erw [FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul, smul_smul]
    rw [mul_comm]
  · intro z _ hz
    erw [FusionTheory.splitting_comp_adjointHom]
    simp [hz]
  · simp

/-- Combinations of splittings resolve as their coefficients do. -/
theorem sum_adjointHom_comp_sum_smul_splitting {A : Type*} [Fintype A] {a b c : M}
    (K : Matrix A (T.V a b c) ℂ) :
    ∑ i, adjointHom (∑ y, K i y • splitting y) ≫ (∑ y, K i y • splitting y) =
      ∑ y, ∑ z, (Kᴴ * K) y z • (adjointHom (splitting y) ≫ splitting z) := by
  simp only [adjointHom_sum, adjointHom_smul, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (K i z)]

/-- The junctions at an entry are orthonormal. -/
theorem stepVec_entry_comp_adjointHom (s g h : M) (φ φ' : T.V s g h) :
    stepVec (p := (s, false)) φ ≫ adjointHom (stepVec (p := (s, false)) φ') =
      (if φ = φ' then (1 : ℂ) else 0) • 𝟙 (simpleObj T g) := by
  rw [stepVec_entry, stepVec_entry]
  erw [sum_smul_splitting_comp_adjointHom (entryMatrix T s g h) φ φ']
  rw [entryMatrix_mul_conjTranspose, Matrix.one_apply]

/-- The junctions at an entry with a given gap on the right are complete. -/
theorem sum_adjointHom_stepVec_entry_comp (s h : M) :
    ∑ g, ∑ φ : T.V s g h, adjointHom (stepVec (p := (s, false)) φ) ≫
        stepVec (p := (s, false)) φ =
      𝟙 (simpleObj T (T.dual s) ⊗ simpleObj T h) := by
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_)
    (sum_adjointHom_splitting_comp (T := T) (T.dual s) h)
  simp only [stepVec_entry]
  refine (sum_adjointHom_comp_sum_smul_splitting (entryMatrix T s g h)).trans ?_
  simp [conjTranspose_mul_entryMatrix, Matrix.one_apply]

/-- The junctions of a point are orthonormal. -/
theorem stepVec_comp_adjointHom : ∀ {p : M × Bool} {g h : M} (φ φ' : Step T p g h),
    stepVec φ ≫ adjointHom (stepVec φ') = (if φ = φ' then (1 : ℂ) else 0) • 𝟙 (simpleObj T g)
  | (_, true), _, _, φ, φ' => FusionTheory.splitting_comp_adjointHom φ φ'
  | (s, false), g, h, φ, φ' => stepVec_entry_comp_adjointHom s g h φ φ'

/-- The junctions of a point with a given gap on the right are complete. -/
theorem sum_adjointHom_stepVec_comp : ∀ (p : M × Bool) (h : M),
    ∑ g, ∑ φ : Step T p g h, adjointHom (stepVec φ) ≫ stepVec φ =
      𝟙 (pointObj T p ⊗ simpleObj T h)
  | (s, true), h => sum_adjointHom_splitting_comp (T := T) s h
  | (s, false), h => sum_adjointHom_stepVec_entry_comp s h

/-- A chord selects equal junctions, with the weight of the enclosed gap in the outer one. -/
theorem cupInsert_comp_chord {p : M × Bool} {g m : M} (φ : Step T p g m)
    (ψ : Step T (opposite p) m g) :
    cupInsert p (simpleObj T g) ≫ pointObj T p ◁ adjointHom (stepVec ψ) ≫
        adjointHom (stepVec φ) =
      (if ψ = stepFlip φ then (√(T.qdim m / T.qdim g) : ℂ) else 0) • 𝟙 (simpleObj T g) := by
  obtain ⟨s, _ | _⟩ := p
  · have hm := T.qdim_pos m
    have hg := T.qdim_pos g
    have hne : (√(T.qdim g / T.qdim m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    have hX : cupInsert (s, false) (simpleObj T g) ≫
        simpleObj T (T.dual s) ◁ adjointHom (splitting ψ) =
        (√(T.qdim g / T.qdim m) : ℂ)⁻¹ • stepVec (p := (s, false)) ψ := by
      rw [stepVec, smul_smul, inv_mul_cancel₀ hne, one_smul]
      simp only [cupInsert, cup, Category.assoc]
      rfl
    rw [← Category.assoc]
    erw [hX]
    rw [Linear.smul_comp]
    erw [stepVec_comp_adjointHom (p := (s, false)) ψ φ]
    rw [smul_smul, mul_ite, mul_zero, mul_one]
    congr 1
    refine if_congr Iff.rfl ?_ rfl
    rw [← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]
  · change cupInsert (s, true) (simpleObj T g) ≫ simpleObj T s ◁
        adjointHom (stepVec (p := (s, false)) ψ) ≫ adjointHom (splitting φ) = _
    rw [stepVec, adjointHom_smul, adjointHom_comp, adjointHom_comp, adjointHom_comp,
      adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_adjointHom,
      adjointHom_adjointHom, adjointHom_leftUnitor_inv, isUnitaryIso_associator,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, cupInsert]
    simp only [Category.assoc]
    erw [snake_slide (labelCoevaluation s) (labelEvaluation s) (label_evaluation_coevaluation s)
      (splitting ψ) (adjointHom (splitting φ))]
    rw [FusionTheory.splitting_comp_adjointHom, smul_smul, Complex.star_def, Complex.conj_ofReal,
      mul_ite, mul_zero, mul_one]
    rfl

end LatticeConjectures.Modular
