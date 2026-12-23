import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Coaction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.RowComplex

/-!
# The row complex of a matrix coaction

For an algebra acting on a representation through a matrix coaction, the slices of the one-operator
complex of rows are modules, and the sequences are exact by the cycles of the shift.

## Main definitions

* `GarsideBaxter.FiniteGeneration.rowComplex`: the row complex in degree `q * p`.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits
open scoped ModuleCat Kronecker

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]
  {H : Type u} [Ring H] [HopfAlgebra k H] {O : Type u} [CommRing O] [Bialgebra k O]
  (c : MatrixCoaction k H O m) {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The degree and the weight of a variable of the rows. -/
def rowVarWeight (z : m × Fin p) : ℕ × ℕ :=
  (1, (z.2 : ℕ))

omit [Fintype m] [DecidableEq m] [Fact p.Prime] [CharP k p] in
/-- A slice is the polynomials of one degree and weight. -/
theorem mem_rowPiece_iff {q n : ℕ} {f : MvPolynomial (m × Fin p) k} :
    f ∈ rowPiece k m p q n ↔ IsWeightedHomogeneous rowVarWeight f (q * p, position p n) := by
  have hw : ∀ d : m × Fin p →₀ ℕ, Finsupp.weight rowVarWeight d =
      (Finsupp.weight (1 : m × Fin p → ℕ) d, Finsupp.weight (fun z : m × Fin p => (z.2 : ℕ)) d) :=
    fun d => by
      simp only [Finsupp.weight_apply, Finsupp.sum, rowVarWeight, Prod.ext_iff, Prod.fst_sum,
        Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Pi.one_apply, and_self]
  refine ⟨fun h d hd => ?_, fun h => ⟨fun d hd => ?_, fun d hd => ?_⟩⟩
  · rw [hw]; exact Prod.ext (h.1 hd) (h.2 hd)
  · have := h hd; rw [hw, Prod.ext_iff] at this; exact this.1
  · have := h hd; rw [hw, Prod.ext_iff] at this; exact this.2

omit [Fact p.Prime] [CharP k p] in
/-- An operator that shifts weights commutes with the projections up to the shift. -/
theorem weightedHomogeneousComponent_shift {σ W : Type*} [AddCommMonoid W]
    [IsRightCancelAdd W] {w : σ → W} (T : MvPolynomial σ k →ₗ[k] MvPolynomial σ k) (e : W)
    (hT : ∀ μ q, IsWeightedHomogeneous w q μ → IsWeightedHomogeneous w (T q) (μ + e)) (μ : W)
    (f : MvPolynomial σ k) :
    weightedHomogeneousComponent w (μ + e) (T f) = T (weightedHomogeneousComponent w μ f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have hd : IsWeightedHomogeneous w (monomial d a) (Finsupp.weight w d) :=
      isWeightedHomogeneous_monomial w d a rfl
    by_cases h : Finsupp.weight w d = μ
    · subst h
      rw [hd.weightedHomogeneousComponent_same, (hT _ _ hd).weightedHomogeneousComponent_same]
    · rw [hd.weightedHomogeneousComponent_ne _ (Ne.symm h),
        (hT _ _ hd).weightedHomogeneousComponent_ne _ (fun h' => h (add_right_cancel h').symm),
        map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]

omit [DecidableEq m] [CharP k p] in
/-- An iterate of the shift raises the weight by the number of iterations. -/
theorem isWeightedHomogeneous_shift_iterate [DecidableEq m] (s : ℕ) {μ : ℕ × ℕ}
    {f : MvPolynomial (m × Fin p) k} (hf : IsWeightedHomogeneous rowVarWeight f μ) :
    IsWeightedHomogeneous rowVarWeight ((shiftDerivation k p m)^[s] f) (μ + (0, s)) := by
  induction s with
  | zero => simpa [Prod.mk_zero_zero] using hf
  | succ s ih =>
    rw [Function.iterate_succ_apply', show ((0, s + 1) : ℕ × ℕ) = (0, s) + 1 • (0, 1) by simp,
      ← add_assoc]
    refine isWeightedHomogeneous_expOp p (fun y x h => ?_) 1 ih
    by_cases e : y.1 = x.1 ∧ (y.2 : ℕ) = x.2 + 1
    · simp [rowVarWeight, e.2]
    · simp [shiftMatrix, e] at h

omit [CharP k p] in
/-- The action commutes with the iterates of the shift. -/
theorem act_shift_iterate (h : H) (s : ℕ) (f : MvPolynomial (m × Fin p) k) :
    c.act (Fin p) h ((shiftDerivation k p m)^[s] f) =
      (shiftDerivation k p m)^[s] (c.act (Fin p) h f) := by
  have e : shiftMatrix (k := k) (ι := m) p =
      (1 : Matrix m m k) ⊗ₖ Matrix.of fun w u : Fin p => if (w : ℕ) = u + 1 then 1 else 0 := by
    ext y x
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, shiftMatrix, Matrix.of_apply, Matrix.of_apply]
    by_cases h : y.1 = x.1 <;> simp [h]
  have hc : Commute (c.act (Fin p) h) (expOp p (shiftMatrix (k := k) (ι := m) p) 1) := by
    rw [e]
    exact c.commute_act_expOp (Fin p) p _ 1 h
  rw [expDerivation_iterate, expDerivation_iterate]
  exact LinearMap.congr_fun (hc.pow_right s) f

/-- The polynomials as a module through the coaction. -/
def rowModule : ModuleCat.{u} H :=
  (ModuleCat.restrictScalars (c.act (Fin p)).toRingHom).obj
    (ModuleCat.of (Module.End k (MvPolynomial (m × Fin p) k)) (MvPolynomial (m × Fin p) k))

/-- An element of the module as a polynomial. -/
abbrev toPoly (f : rowModule (p := p) c) : MvPolynomial (m × Fin p) k :=
  f

variable (p) in
/-- The slice as a submodule. -/
def rowSubmodule (q n : ℕ) : Submodule H (rowModule (p := p) c) where
  carrier := {f | toPoly c f ∈ rowPiece k m p q n}
  add_mem' := fun ha hb => (rowPiece k m p q n).add_mem ha hb
  zero_mem' := zero_mem (rowPiece k m p q n)
  smul_mem' h _ hf :=
    ⟨c.isWeightedHomogeneous_act (Fin p) (fun _ => 1) h hf.1,
      c.isWeightedHomogeneous_act (Fin p) (fun u => (u : ℕ)) h hf.2⟩

omit [CharP k p] [Fact p.Prime] in
/-- An element lies in a slice exactly when its polynomial does. -/
theorem mem_rowSubmodule {q n : ℕ} {f : rowModule (p := p) c} :
    f ∈ rowSubmodule c p q n ↔ toPoly c f ∈ rowPiece k m p q n :=
  Iff.rfl

variable (p) in
/-- The cycles of a slice. -/
def rowCycles (q n : ℕ) : Submodule H (rowModule (p := p) c) where
  carrier := {f | f ∈ rowSubmodule c p q n ∧ (shiftDerivation k p m)^[rowStep p n]
    (toPoly c f) = 0}
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
    show (shiftDerivation k p m)^[rowStep p n]
      ((toPoly c a) + (toPoly c b)) = 0
    rw [iterate_map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, iterate_map_zero _ _⟩
  smul_mem' h f hf := ⟨Submodule.smul_mem _ h hf.1, by
    show (shiftDerivation k p m)^[rowStep p n]
      (c.act (Fin p) h (toPoly c f)) = 0
    rw [← act_shift_iterate, hf.2, map_zero]⟩

omit [CharP k p] in
/-- The iterates leaving consecutive slices add up to `p`. -/
theorem rowStep_succ_add (n : ℕ) : rowStep p (n + 1) + rowStep p n = p := by
  have := (Fact.out : p.Prime).one_le
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [rowStep, rowStep, if_pos h, if_neg (by omega)]; omega
  · rw [rowStep, rowStep, if_neg (by omega : ¬n % 2 = 0), if_pos (by omega)]; omega

omit [CharP k p] in
/-- The weights of consecutive slices. -/
theorem position_add_rowStep (n : ℕ) : position p n + rowStep p n = position p (n + 1) := by
  simp only [position_succ, rowStep, Nat.even_iff]

variable (p) in
/-- The map of a slice onto the next cycles. -/
def rowDifferential (q n : ℕ) : rowSubmodule c p q n →ₗ[H] rowCycles c p q (n + 1) where
  toFun f := ⟨(shiftDerivation k p m)^[rowStep p n] (toPoly c f.1),
    (mem_rowSubmodule c).2 <| mem_rowPiece_iff.2 (by
      have h := isWeightedHomogeneous_shift_iterate (rowStep p n)
        (mem_rowPiece_iff.1 ((mem_rowSubmodule c).1 f.2))
      rwa [Prod.mk_add_mk, add_zero, position_add_rowStep] at h), by
      show (shiftDerivation k p m)^[rowStep p (n + 1)] ((shiftDerivation k p m)^[rowStep p n] _) = 0
      have h := expOp_pow_char (k := k) p (shiftMatrix_pow_char (k := k) (ι := m) p) 0
      rw [pow_zero] at h
      rw [← Function.iterate_add_apply, rowStep_succ_add, expDerivation_iterate, h,
        LinearMap.zero_apply]⟩
  map_add' a b := Subtype.ext (iterate_map_add (shiftDerivation k p m) _ _ _)
  map_smul' h a := Subtype.ext (act_shift_iterate c h _ _).symm

/-- The inclusion of the cycles of a slice. -/
def rowInclusion (q n : ℕ) : rowCycles c p q n →ₗ[H] rowSubmodule c p q n :=
  Submodule.inclusion fun _ hf => hf.1

/-- The cycles of a positive slice are boundaries. -/
theorem rowDifferential_surjective (q n : ℕ) :
    Function.Surjective (rowDifferential c p q n) := by
  intro f
  obtain ⟨f, hf, hf0⟩ := f
  have hp := (Fact.out : p.Prime).one_le
  obtain ⟨u, g, e⟩ : ∃ u g, (toPoly c f) =
      (shiftDerivation k p m)^[rowStep p n] u + frobeniusZero k p m g := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [rowStep, if_neg (by omega : ¬(n + 1) % 2 = 0)] at hf0
      rw [rowStep, if_pos h, Function.iterate_one]
      exact exists_eq_shiftDerivation_add p hf0
    · rw [rowStep, if_pos (by omega : (n + 1) % 2 = 0), Function.iterate_one] at hf0
      rw [rowStep, if_neg (by omega : ¬n % 2 = 0)]
      exact exists_eq_shiftDerivation_iterate_add p hf0
  have hT : ∀ μ w, IsWeightedHomogeneous rowVarWeight w μ → IsWeightedHomogeneous rowVarWeight
      ((expOp p (shiftMatrix (k := k) (ι := m) p) 1 ^ rowStep p n) w) (μ + (0, rowStep p n)) :=
    fun μ w hw => by
      rw [← expDerivation_iterate]
      exact isWeightedHomogeneous_shift_iterate _ hw
  have hfrob : weightedHomogeneousComponent rowVarWeight (q * p, position p (n + 1))
      (frobeniusZero k p m g) = 0 := by
    classical
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_weightedHomogeneousComponent, coeff_zero]
    split_ifs with hd
    · by_contra hc
      have h0 : IsWeightedHomogeneous (fun z : m × Fin p => (z.2 : ℕ))
          (frobeniusZero k p m g) 0 := by
        clear e hc
        induction g using MvPolynomial.induction_on with
        | C a =>
          rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
          exact isWeightedHomogeneous_C _ a
        | add f g hf hg => rw [map_add]; exact hf.add hg
        | mul_X f z hf =>
          have h := hf.mul ((isWeightedHomogeneous_X k (fun z : m × Fin p => (z.2 : ℕ))
            (z, (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p))).pow p)
          rw [smul_zero, add_zero] at h
          simpa [frobeniusZero] using h
      have hw := h0 hc
      have hd2 : Finsupp.weight (fun z : m × Fin p => (z.2 : ℕ)) d = position p (n + 1) := by
        have h := congrArg Prod.snd hd
        simpa [Finsupp.weight_apply, Finsupp.sum, rowVarWeight, Prod.snd_sum] using h
      rw [hw] at hd2
      have := position_add_rowStep (p := p) n
      have h1 : 1 ≤ rowStep p n := by
        rw [rowStep]
        split_ifs
        · exact le_rfl
        · have := (Fact.out : p.Prime).two_le; omega
      omega
    · rfl
  refine ⟨⟨weightedHomogeneousComponent rowVarWeight (q * p, position p n) u,
    (mem_rowSubmodule c).2 (mem_rowPiece_iff.2
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _))⟩, Subtype.ext ?_⟩
  show (shiftDerivation k p m)^[rowStep p n] _ = (toPoly c f)
  have h := congrArg
    (weightedHomogeneousComponent rowVarWeight ((q * p, position p n) + (0, rowStep p n))) e
  rw [Prod.mk_add_mk, add_zero, position_add_rowStep, map_add, hfrob, add_zero,
    (mem_rowPiece_iff.1 ((mem_rowSubmodule c).1 hf)).weightedHomogeneousComponent_same] at h
  rw [h, expDerivation_iterate, expDerivation_iterate,
    ← weightedHomogeneousComponent_shift _ _ hT, Prod.mk_add_mk, add_zero, position_add_rowStep]

variable (π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H)
  (hentry : ∀ A i j, c.functional (π (UniversalEnvelopingAlgebra.ι k A)) (c.matrix i j) = A i j)
  (hprim : ∀ A a b, c.functional (π (UniversalEnvelopingAlgebra.ι k A)) (a * b) =
    c.functional (π (UniversalEnvelopingAlgebra.ι k A)) a * Coalgebra.counit (R := k) b +
      Coalgebra.counit (R := k) a * c.functional (π (UniversalEnvelopingAlgebra.ι k A)) b)

omit [Fact p.Prime] [CharP k p] in
include hentry hprim in
/-- The Lie algebra acts by rows. -/
theorem act_eq_rowAction (A : Matrix m m k) (f : MvPolynomial (m × Fin p) k) :
    c.act (Fin p) (π (UniversalEnvelopingAlgebra.ι k A)) f = rowAction k m (Fin p) A f := by
  set L := c.act (Fin p) (π (UniversalEnvelopingAlgebra.ι k A))
  have hmul : ∀ f f', L (f * f') = f * L f' + f' * L f :=
    c.act_mul_of_primitive (Fin p) _ (hprim A)
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : L 1 = 0 := by simpa using hmul 1 1
    rw [show (C a : MvPolynomial (m × Fin p) k) = a • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
      h1, smul_zero, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f z hf =>
    obtain ⟨i, u⟩ := z
    have hX : L (X (i, u)) = ∑ a, A a i • X (a, u) := by
      simp only [L, c.act_X, hentry]
    rw [hmul, Derivation.leibniz, hf, rowAction_X, hX, smul_eq_mul, smul_eq_mul]

variable (p) in
include hentry hprim in
/-- **The row complex of a matrix coaction.** -/
def rowComplex (q : ℕ) : RowComplex p π q where
  T n := ModuleCat.of H (rowSubmodule c p q n)
  Z n := ModuleCat.of H (rowCycles c p q n)
  i n := ModuleCat.ofHom (rowInclusion c q n)
  d n := ModuleCat.ofHom (rowDifferential c p q n)
  w n := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext f.2.2)
  shortExact n := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun f => ?_
      refine ⟨fun h => ⟨⟨f.1, f.2, congrArg Subtype.val h⟩, rfl⟩, ?_⟩
      rintro ⟨g, rfl⟩
      exact Subtype.ext g.2.2
    · exact (ModuleCat.mono_iff_injective _).2 fun a b hab =>
        Subtype.ext (congrArg Subtype.val hab :)
    · exact (ModuleCat.epi_iff_surjective _).2 (rowDifferential_surjective c q n)
  inc n :=
    { toFun := fun f => (toPoly c f.1)
      map_add' := fun a b => rfl
      map_smul' := fun r a => by
        show c.act (Fin p) (algebraMap k H r) (toPoly c a.1) =
          r • (toPoly c a.1)
        rw [AlgHom.commutes]
        rfl }
  inc_injective n a b h := Subtype.ext h
  range_inc n := by
    refine le_antisymm ?_ fun f hf => ⟨⟨f, (mem_rowSubmodule c).2 hf⟩, rfl⟩
    rintro _ ⟨f, rfl⟩
    exact (mem_rowSubmodule c).1 f.2
  inc_smul n A f := act_eq_rowAction c π hentry hprim A _
  inc_d n f := rfl

end GarsideBaxter.FiniteGeneration
