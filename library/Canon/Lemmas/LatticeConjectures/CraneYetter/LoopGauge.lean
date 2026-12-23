/-
The loops seen from a vertex as labels.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeNetwork

/-!
# Loops as labels

A loop seen from an end of its edge is a point with the label of the edge in its direction, or
with the dual label against it. In the second case the pairing of the point with its opposite is
that of the label up to the phase of the zigzag, which the passage from points to labels carries
on the opposite point. Then both creations of a pair
correspond.

## Main definitions

* `LatticeConjectures.Modular.loopSeen`: the point of a loop with a label and a direction.
* `LatticeConjectures.Modular.loopIso`, `LatticeConjectures.Modular.loopBackIso`: the point and
  its opposite as a label and its dual.

## Main results

* `LatticeConjectures.Modular.cup_loopSeen`, `LatticeConjectures.Modular.cup_opposite_loopSeen`:
  the creations of the pair.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The zigzag amplitude of the dual label is the conjugate one. -/
theorem zigzagAmplitude_dual (a : M) :
    zigzagAmplitude T (T.dual a) = star (zigzagAmplitude T a) := by
  have key : ∀ (y : M) (_ : y = a) (i : T.V (T.dual a) y T.one) (i' : T.V y (T.dual a) T.one),
      T.F (T.dual a) y (T.dual a) (T.dual a) ⟨T.one, i, T.unitR (T.dual a)⟩
          ⟨T.one, T.unitL (T.dual a), i'⟩ = star (zigzagAmplitude T a) := by
    intro y hy i i'
    subst hy
    have := T.subsingleton_V_one (T.dual y) y
    have := T.subsingleton_V_one y (T.dual y)
    obtain rfl := Subsingleton.elim i (T.cupRev y)
    obtain rfl := Subsingleton.elim i' (T.cup y)
    exact T.F_zigzag_star y
  exact key _ (T.dual_dual a) _ _

/-- The dimension times the amplitude of the zigzag is a phase. -/
theorem qdim_mul_zigzagAmplitude_mul_star (a : M) :
    (T.qdim a : ℂ) * zigzagAmplitude T a * star ((T.qdim a : ℂ) * zigzagAmplitude T a) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_mul, T.norm_zigzag, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (T.qdim_pos a), ← Complex.ofReal_pow, Complex.ofReal_eq_one]
  have := T.qdim_pos a
  field_simp

variable (T) in
/-- The point of a loop whose edge has the label `j`, along the edge (`b`) or against it. -/
def loopSeen (b : Bool) (j : M) : M × Bool :=
  (bif b then j else T.dual j, b)

variable (T) in
/-- The phase between the pairing of a loop's point and that of its label. -/
noncomputable def loopPhase (b : Bool) (j : M) : ℂ :=
  bif b then 1 else (T.qdim j : ℂ) * zigzagAmplitude T j

/-- The phase is one. -/
theorem loopPhase_mul_star (b : Bool) (j : M) : loopPhase T b j * star (loopPhase T b j) = 1 := by
  cases b
  · exact qdim_mul_zigzagAmplitude_mul_star j
  · simp [loopPhase]

/-- The object of a loop's point is that of the label of its edge. -/
theorem pointObj_loopSeen : ∀ (b : Bool) (j : M), pointObj T (loopSeen T b j) = simpleObj T j
  | true, _ => rfl
  | false, j => congrArg (simpleObj T) (T.dual_dual j)

/-- The object of the opposite point is that of the dual label. -/
theorem pointObj_opposite_loopSeen : ∀ (b : Bool) (j : M),
    pointObj T (opposite (loopSeen T b j)) = simpleObj T (T.dual j)
  | true, _ => rfl
  | false, _ => rfl

variable (T) in
/-- A loop's point as the label of its edge. -/
noncomputable def loopIso (b : Bool) (j : M) : pointObj T (loopSeen T b j) ≅ simpleObj T j :=
  eqToIso (pointObj_loopSeen b j)

variable (T) in
/-- The opposite point as the dual label, with the phase of the loop. -/
noncomputable def loopBackIso (b : Bool) (j : M) :
    pointObj T (opposite (loopSeen T b j)) ≅ simpleObj T (T.dual j) where
  hom := loopPhase T b j • eqToHom (pointObj_opposite_loopSeen b j)
  inv := star (loopPhase T b j) • eqToHom (pointObj_opposite_loopSeen b j).symm
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, loopPhase_mul_star, one_smul,
      eqToHom_trans, eqToHom_refl]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, loopPhase_mul_star, one_smul,
      eqToHom_trans, eqToHom_refl]

/-- The passage to the label is unitary. -/
theorem adjointHom_loopIso (b : Bool) (j : M) :
    adjointHom (loopIso T b j).hom = (loopIso T b j).inv :=
  adjointHom_eqToHom (pointObj_loopSeen b j)

/-- The passage to the dual label is unitary. -/
theorem adjointHom_loopBackIso (b : Bool) (j : M) :
    adjointHom (loopBackIso T b j).hom = (loopBackIso T b j).inv := by
  simp only [loopBackIso, adjointHom_smul, adjointHom_eqToHom]

/-- **The creation at a loop's point is that of its label.** -/
theorem cup_loopSeen : ∀ (b : Bool) (j : M),
    cup (loopSeen T b j) ≫ ((loopIso T b j).hom ⊗ₘ (loopBackIso T b j).hom) = labelCoevaluation j
  | true, j => by
    change labelCoevaluation j ≫ (𝟙 (simpleObj T j) ⊗ₘ
      (1 : ℂ) • 𝟙 (simpleObj T (T.dual j))) = _
    rw [one_smul, id_tensorHom_id, Category.comp_id]
  | false, j => by
    have key : ∀ (y : M) (hy : y = j) (i : T.V y (T.dual j) T.one),
        splitting i ≫ (eqToHom (congrArg (simpleObj T) hy) ⊗ₘ 𝟙 (simpleObj T (T.dual j))) =
          splitting (T.cup j) := by
      intro y hy i
      subst hy
      have := T.subsingleton_V_one y (T.dual y)
      rw [eqToHom_refl, id_tensorHom_id, Category.comp_id, Subsingleton.elim i (T.cup y)]
    change adjointHom (labelEvaluation (T.dual j)) ≫
      (eqToHom (congrArg (simpleObj T) (T.dual_dual j)) ⊗ₘ
        ((T.qdim j : ℂ) * zigzagAmplitude T j) • 𝟙 (simpleObj T (T.dual j))) = _
    rw [labelEvaluation, labelCoevaluation, adjointHom_smul, adjointHom_adjointHom,
      tensorHom_def _ (_ • _), MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      ← tensorHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul]
    refine (congrArg (_ • ·) (key _ (T.dual_dual j) _)).trans ?_
    congr 1
    rw [qdim_dual, zigzagAmplitude_dual, star_inv₀, star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal]
    have hs : (√(T.qdim j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos j))
    have hz := zigzagAmplitude_ne_zero (T := T) j
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt (T.qdim_pos j).le]

/-- **The creation at the opposite point is the adjoint annihilation of the label.** -/
theorem cup_opposite_loopSeen : ∀ (b : Bool) (j : M),
    cup (opposite (loopSeen T b j)) ≫
        ((loopBackIso T b j).hom ⊗ₘ eqToHom ((congrArg (pointObj T)
          (show opposite (opposite (loopSeen T b j)) = loopSeen T b j by
            cases b <;> rfl)).trans (pointObj_loopSeen b j))) =
      adjointHom (labelEvaluation j)
  | true, j => by
    change adjointHom (labelEvaluation j) ≫ ((1 : ℂ) • 𝟙 (simpleObj T (T.dual j)) ⊗ₘ
      𝟙 (simpleObj T j)) = _
    rw [one_smul, id_tensorHom_id, Category.comp_id]
  | false, j => by
    have key : ∀ (y : M) (hy : y = j) (i : T.V (T.dual j) y T.one),
        splitting i ≫ (𝟙 (simpleObj T (T.dual j)) ⊗ₘ eqToHom (congrArg (simpleObj T) hy)) =
          splitting (T.cupRev j) := by
      intro y hy i
      subst hy
      have := T.subsingleton_V_one (T.dual y) y
      rw [eqToHom_refl, id_tensorHom_id, Category.comp_id, Subsingleton.elim i (T.cupRev y)]
    change labelCoevaluation (T.dual j) ≫
      (((T.qdim j : ℂ) * zigzagAmplitude T j) • 𝟙 (simpleObj T (T.dual j)) ⊗ₘ
        eqToHom (congrArg (simpleObj T) (T.dual_dual j))) = _
    rw [labelEvaluation, labelCoevaluation, adjointHom_smul, adjointHom_adjointHom,
      tensorHom_def (_ • _), MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
      ← tensorHom_def, Linear.comp_smul, smul_smul]
    refine (congrArg (_ • ·) (key _ (T.dual_dual j) _)).trans ?_
    congr 1
    rw [qdim_dual, star_inv₀, star_mul']
    have hs : (√(T.qdim j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos j))
    have h1 := qdim_mul_zigzagAmplitude_mul_star (T := T) j
    have h2 : (√(T.qdim j) : ℂ) * √(T.qdim j) = T.qdim j := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (T.qdim_pos j).le]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at h1
    simp only [Complex.star_def, Complex.conj_ofReal]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination h1 + (T.qdim j : ℂ) * zigzagAmplitude T j *
      (starRingEnd ℂ) (zigzagAmplitude T j) * h2

end LatticeConjectures.Modular
