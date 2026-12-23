/-
The first-order form of the relations of a closed braid with all parallels killed.
-/
import Canon.Lemmas.Lescop.CycleRows
import Canon.Lemmas.Lescop.ExpSeries
import Mathlib.Data.Matrix.Mul

/-!
# The first-order form on the kernel of the linking matrix

Let the strands of a braid word carry the labels `g` of the cycles, with slots `f`, and colour the
generators by `-a (g p)`, `a` real.  The matrix `W a` of the free differentials of the Artin
relators, with the row at each slot replaced by that of its loop word, has as constant term the
tree of the cycles and the linking matrix `E`, and annihilates, and is annihilated by, vectors
that are zero at `1`.  So its first-order term gives on the kernel of `E` a form `T x y u` that is
alternating in `x` and `y`.

## Main definitions

* `Lescop.colourChar`, `Lescop.loopMatrix`, `Lescop.loopDependency`, `Lescop.kernelForm`

## Main results

* `Lescop.kernelForm_swap`: the form alternates.
-/

noncomputable section

namespace Lescop

open AddMonoidAlgebra Alexander
open scoped BigOperators Matrix

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : List (Fin (m + 1 - 1) × Bool)} {g : Fin (m + 1) → ι} {f : ι → Fin (m + 1)}
  {E : Matrix ι ι ℝ} {a b : ι → ℝ}

/-- The colours `-a` of the labels on the generators. -/
def colourChar (g : Fin (m + 1) → ι) (a : ι → ℝ) :
    FreeGroup (Fin (m + 1)) →* Multiplicative ℝ :=
  FreeGroup.lift fun p => Multiplicative.ofAdd (-a (g p))

omit [Fintype ι] [DecidableEq ι] in
theorem colourChar_of (g : Fin (m + 1) → ι) (a : ι → ℝ) (p : Fin (m + 1)) :
    colourChar g a (FreeGroup.of p) = Multiplicative.ofAdd (-a (g p)) :=
  FreeGroup.lift_apply_of

omit [Fintype ι] [DecidableEq ι] in
theorem colourChar_add (g : Fin (m + 1) → ι) (a b : ι → ℝ) :
    colourChar g (a + b) = colourChar g a * colourChar g b :=
  FreeGroup.ext_hom _ _ fun p => by
    simp [colourChar_of, mul_comm]

/-- The closed labelled braid: the labels are those of the cycles, with a slot in each, and the
loop words have the rows of `E` as exponent sums. -/
structure IsLabelledWord (w : List (Fin (m + 1 - 1) × Bool)) (g : Fin (m + 1) → ι)
    (f : ι → Fin (m + 1)) (E : Matrix ι ι ℝ) : Prop where
  label_perm : ∀ p, g (Braid.strandPerm w p) = g p
  label_slot : ∀ i, g (f i) = i
  sameCycle_slot : ∀ p, (Braid.strandPerm w).SameCycle (f (g p)) p
  loop : ∀ i a, (colourChar g a (Dichromatic.loopWord w (f i))).toAdd = -(E *ᵥ a) i

namespace IsLabelledWord

variable (h : IsLabelledWord w g f E)
include h

omit [DecidableEq ι] in
theorem injective_slot : Function.Injective f :=
  Function.LeftInverse.injective h.label_slot

omit [DecidableEq ι] in
theorem colourChar_relator (a : ι → ℝ) (k : Fin (m + 1)) :
    colourChar g a (Braid.artinRelator w k) = 1 := by
  rw [Braid.artinRelator, map_mul, map_inv, Braid.map_artinWordEquiv_of, colourChar_of,
    colourChar_of, h.label_perm, inv_mul_cancel]

omit [DecidableEq ι] in
theorem label_eq_of_sameCycle {p q : Fin (m + 1)} (hpq : (Braid.strandPerm w).SameCycle p q) :
    g p = g q := by
  obtain ⟨i, hi⟩ := hpq.exists_nat_pow_eq
  rw [← hi]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h.label_perm, ← ih]

omit [DecidableEq ι] in
theorem loopCoeff_eq_zero_of_ne (χ : FreeGroup (Fin (m + 1)) →* Multiplicative ℝ) {i : ι}
    {j : Fin (m + 1)} (hij : g j ≠ i) : loopCoeff w χ (f i) j = 0 :=
  Lescop.loopCoeff_eq_zero fun hc =>
    hij ((h.label_eq_of_sameCycle hc).symm.trans (h.label_slot i))

omit [DecidableEq ι] in
/-- Along a cycle the coefficient is a monomial. -/
theorem exists_loopCoeff_eq_single (χ : FreeGroup (Fin (m + 1)) →* Multiplicative ℝ)
    (j : Fin (m + 1)) : ∃ t, loopCoeff w χ (f (g j)) j = single t 1 := by
  set σ := Braid.strandPerm w
  set k := f (g j)
  have hk : k ∈ Function.periodicPts σ := (Equiv.injective _).mem_periodicPts k
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hk
  obtain ⟨i₀, hi₀⟩ := (h.sameCycle_slot j).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, ← Function.iterate_mod_minimalPeriod_eq] at hi₀
  refine ⟨(χ (FreeGroup.of k)).toAdd +
    (χ (partialLoop w k (i₀ % Function.minimalPeriod σ k))).toAdd, ?_⟩
  rw [loopCoeff, Finset.sum_eq_single (i₀ % Function.minimalPeriod σ k)]
  · rw [if_pos hi₀]
  · intro i hi hne
    exact if_neg fun hc => hne (Function.iterate_injOn_Iio_minimalPeriod
      (Finset.mem_range.1 hi) (Nat.mod_lt _ hpos) (hc.trans hi₀.symm))
  · exact fun hc => absurd (Finset.mem_range.2 (Nat.mod_lt _ hpos)) hc

end IsLabelledWord

/-- The free differentials of the relators with the rows at the slots replaced by those of the
loop words. -/
def loopMatrix (w : List (Fin (m + 1 - 1) × Bool)) (g : Fin (m + 1) → ι) (f : ι → Fin (m + 1))
    (a : ι → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (AddMonoidAlgebra ℤ ℝ) :=
  replaceRows (multiMatrix (Braid.artinRelator w) (colourChar g a)) f fun i =>
    multiRow (colourChar g a) (Dichromatic.loopWord w (f i))

omit [Fintype ι] [DecidableEq ι] in
theorem loopMatrix_slot (hf : Function.Injective f) (a : ι → ℝ) (i : ι) :
    loopMatrix w g f a (f i) = multiRow (colourChar g a) (Dichromatic.loopWord w (f i)) := by
  unfold loopMatrix replaceRows
  exact hf.extend_apply _ _ i

omit [Fintype ι] [DecidableEq ι] in
theorem loopMatrix_of_forall_ne (a : ι → ℝ) {r : Fin (m + 1)} (hr : ¬ ∃ i, f i = r) :
    loopMatrix w g f a r = multiMatrix (Braid.artinRelator w) (colourChar g a) r := by
  unfold loopMatrix replaceRows
  exact Function.extend_apply' _ _ _ hr

/-- The coefficient of the rows of the relators of the cycle of `i` in the dependency. -/
def cycleFactor (g : Fin (m + 1) → ι) (f : ι → Fin (m + 1)) (a : ι → ℝ) (i : ι) :
    AddMonoidAlgebra ℤ ℝ :=
  artinLeftNull (colourChar g a) (f i) *
    single (-(colourChar g a (FreeGroup.of (f i))).toAdd) 1

/-- A dependency of the rows of `loopMatrix`, with multiples of `1 - τ` at the slots. -/
def loopDependency (w : List (Fin (m + 1 - 1) × Bool)) (g : Fin (m + 1) → ι)
    (f : ι → Fin (m + 1)) (a : ι → ℝ) : Fin (m + 1) → AddMonoidAlgebra ℤ ℝ :=
  Function.extend f
    (fun i => cycleFactor g f a i *
      (1 - single (colourChar g a (FreeGroup.of (f i))).toAdd 1))
    fun j => artinLeftNull (colourChar g a) j -
      cycleFactor g f a (g j) * loopCoeff w (colourChar g a) (f (g j)) j

/-- The first-order coefficients of the dependency. -/
def formRow (w : List (Fin (m + 1 - 1) × Bool)) (g : Fin (m + 1) → ι) (f : ι → Fin (m + 1))
    (a : ι → ℝ) (r : Fin (m + 1)) : ℝ :=
  PowerSeries.coeff 1 (expSeries (loopDependency w g f a r))

/-- The coefficient of degree `d` of the series of the loop matrix. -/
def loopTerm (w : List (Fin (m + 1 - 1) × Bool)) (g : Fin (m + 1) → ι) (f : ι → Fin (m + 1))
    (a : ι → ℝ) (d : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r k => PowerSeries.coeff d (expSeries (loopMatrix w g f a r k))

/-- The first-order form on the kernel of the linking matrix. -/
def kernelForm (w : List (Fin (m + 1 - 1) × Bool)) (g : Fin (m + 1) → ι) (f : ι → Fin (m + 1))
    (x y u : ι → ℝ) : ℝ :=
  formRow w g f x ⬝ᵥ loopTerm w g f u 1 *ᵥ (y ∘ g)

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_expSeries_multiHom_add (g : Fin (m + 1) → ι) (a b : ι → ℝ)
    (z : MonoidAlgebra ℤ (FreeGroup (Fin (m + 1)))) :
    PowerSeries.coeff 0 (expSeries (multiHom (colourChar g a) z)) =
        PowerSeries.coeff 0 (expSeries (multiHom (colourChar g b) z)) ∧
      PowerSeries.coeff 1 (expSeries (multiHom (colourChar g (a + b)) z)) =
        PowerSeries.coeff 1 (expSeries (multiHom (colourChar g a) z)) +
          PowerSeries.coeff 1 (expSeries (multiHom (colourChar g b) z)) := by
  induction z using MonoidAlgebra.induction_on with
  | of x =>
    simp only [multiHom_of, coeff_zero_expSeries_single, coeff_one_expSeries_single,
      colourChar_add, MonoidHom.mul_apply, toAdd_mul, true_and]
    ring
  | add x y hx hy =>
    simp only [map_add]
    exact ⟨by rw [hx.1, hy.1], by rw [hx.2, hy.2]; ring⟩
  | smul c x hx =>
    simp only [map_zsmul]
    exact ⟨by rw [hx.1], by rw [hx.2, smul_add]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The constant term does not depend on the colours and the next one is additive in them. -/
theorem loopTerm_add (a b : ι → ℝ) :
    loopTerm w g f a 0 = loopTerm w g f b 0 ∧
      loopTerm w g f (a + b) 1 = loopTerm w g f a 1 + loopTerm w g f b 1 := by
  classical
  have key : ∀ r k, ∃ z, ∀ c, loopMatrix w g f c r k = multiHom (colourChar g c) z := fun r k => by
    by_cases hr : ∃ i, f i = r
    · exact ⟨_, fun c => congrFun ((Function.extend_def f
        (fun i => multiRow (colourChar g c) (Dichromatic.loopWord w (f i)))
        (multiMatrix (Braid.artinRelator w) (colourChar g c)) r).trans (dif_pos hr)) k⟩
    · exact ⟨_, fun c => congrFun (loopMatrix_of_forall_ne c hr) k⟩
  constructor <;> ext r k <;> obtain ⟨z, hz⟩ := key r k <;>
    simp only [loopTerm, Matrix.of_apply, Matrix.add_apply, hz]
  · exact (coeff_expSeries_multiHom_add g a b z).1
  · exact (coeff_expSeries_multiHom_add g a b z).2

namespace IsLabelledWord

variable (h : IsLabelledWord w g f E)
include h

omit [DecidableEq ι] in
theorem coeff_zero_loopDependency (a : ι → ℝ) (r : Fin (m + 1)) :
    PowerSeries.coeff 0 (expSeries (loopDependency w g f a r)) = 0 := by
  classical
  unfold loopDependency
  by_cases hr : ∃ i, f i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [h.injective_slot.extend_apply]
    simp
  · rw [Function.extend_apply' _ _ _ hr]
    obtain ⟨t, ht⟩ := h.exists_loopCoeff_eq_single (colourChar g a) r
    simp [cycleFactor, ht, artinLeftNull_apply, single_mul_single]

omit [DecidableEq ι] in
theorem formRow_slot (a : ι → ℝ) (i : ι) : formRow w g f a (f i) = -a i := by
  rw [formRow, loopDependency, h.injective_slot.extend_apply, cycleFactor, artinLeftNull_apply]
  simp [coeff_one_mul_eq, coeff_zero_expSeries_single, coeff_one_expSeries_single,
    colourChar_of, h.label_slot]

omit [DecidableEq ι] in
theorem formRow_add (a b : ι → ℝ) :
    formRow w g f (a + b) = formRow w g f a + formRow w g f b := by
  classical
  funext r
  by_cases hr : ∃ i, f i = r
  · obtain ⟨i, rfl⟩ := hr
    simp [h.formRow_slot]
    ring
  · have key : ∀ c, formRow w g f c r =
        -((colourChar g c (Braid.initialProd (m + 1) r)).toAdd +
          (colourChar g c (FreeGroup.of r)).toAdd) +
        ((colourChar g c (Braid.initialProd (m + 1) (f (g r)))).toAdd *
            PowerSeries.coeff 0 (expSeries (loopCoeff w (colourChar g c) (f (g r)) r)) +
          PowerSeries.coeff 1 (expSeries (loopCoeff w (colourChar g c) (f (g r)) r))) := fun c => by
      rw [formRow, loopDependency, Function.extend_apply' _ _ _ hr, cycleFactor]
      simp [artinLeftNull_apply, single_mul_single, coeff_one_mul_eq,
        coeff_zero_expSeries_single, coeff_one_expSeries_single]
      ring
    have hu : ∀ c, PowerSeries.coeff 0
        (expSeries (loopCoeff w (colourChar g c) (f (g r)) r)) = 1 := fun c => by
      obtain ⟨t, ht⟩ := h.exists_loopCoeff_eq_single (colourChar g c) r
      simp [ht, coeff_zero_expSeries_single]
    have hu1 : ∀ c, PowerSeries.coeff 1
        (expSeries (loopCoeff w (colourChar g c) (f (g r)) r)) =
          ∑ i ∈ Finset.range (Function.minimalPeriod (Braid.strandPerm w) (f (g r))),
            if (Braid.strandPerm w)^[i] (f (g r)) = r then
              (colourChar g c (FreeGroup.of (f (g r)))).toAdd +
                (colourChar g c (partialLoop w (f (g r)) i)).toAdd else 0 := fun c => by
      rw [loopCoeff, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [coeff_one_expSeries_single]
    simp only [Pi.add_apply, key, hu, hu1]
    simp only [colourChar_add, MonoidHom.mul_apply, toAdd_mul, mul_one]
    have : ∀ (p : Prop) [Decidable p] (s t : ℝ),
        (if p then s + t else 0) = (if p then s else 0) + if p then t else 0 := fun p _ s t => by
      split_ifs <;> simp
    simp only [this, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
/-- The rows of the loop matrix annihilate the vector of the colours less one, up to the loops. -/
theorem loopMatrix_mulVec_augVec (a : ι → ℝ) :
    loopMatrix w g f a *ᵥ augVec (colourChar g a) =
      Function.extend f (fun i => single (-(E *ᵥ a) i) 1 - 1) 0 := by
  funext r
  rw [Matrix.mulVec]
  by_cases hr : ∃ i, f i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [loopMatrix_slot h.injective_slot, h.injective_slot.extend_apply,
      multiRow_dotProduct_augVec, h.loop]
  · rw [loopMatrix_of_forall_ne a hr, Function.extend_apply' _ _ _ hr]
    exact congrFun (multiMatrix_mulVec_augVec _ _ (h.colourChar_relator a)) r

omit [DecidableEq ι] in
/-- The constant term on a vector constant on the cycles. -/
theorem loopTerm_zero_mulVec (a : ι → ℝ) :
    loopTerm w g f a 0 *ᵥ (a ∘ g) = Function.extend f (E *ᵥ a) 0 := by
  classical
  funext r
  have h1 := congrArg (fun x => PowerSeries.coeff 1 (expSeries x))
    (congrFun (h.loopMatrix_mulVec_augVec a) r)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, coeff_one_mul_eq, augVec, map_sub,
    map_one, colourChar_of, toAdd_ofAdd, coeff_zero_expSeries_single,
    coeff_one_expSeries_single, PowerSeries.coeff_one, one_ne_zero, if_true, if_false,
    Int.cast_one, one_mul, sub_zero, sub_self, mul_zero, add_zero] at h1
  simp only [Matrix.mulVec, dotProduct, loopTerm, Matrix.of_apply, Function.comp_apply]
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  simp only [← mul_neg]
  rw [h1]
  by_cases hr : ∃ i, f i = r
  · obtain ⟨i, rfl⟩ := hr
    simp [h.injective_slot.extend_apply, coeff_one_expSeries_single, Matrix.mulVec, dotProduct]
  · simp [Function.extend_apply' _ _ _ hr]

omit [DecidableEq ι] in
theorem loopDependency_vecMul (ha : E *ᵥ a = 0) :
    loopDependency w g f a ᵥ* loopMatrix w g f a = 0 := by
  classical
  set χ := colourChar g a with hχdef
  have hrel := h.colourChar_relator a
  have hv : ∀ i, (1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ)) •
      multiRow χ (Dichromatic.loopWord w (f i)) =
        ∑ j, loopCoeff w χ (f i) j • multiMatrix (Braid.artinRelator w) χ j := fun i =>
    smul_multiRow_loopWord hrel (f i) (Multiplicative.toAdd.injective
      ((h.loop i a).trans (by rw [ha]; simp)))
  set S := Finset.univ.image f
  have hsplit : ∀ F : Fin (m + 1) → AddMonoidAlgebra ℤ ℝ,
      ∑ r, F r = ∑ i, F (f i) + ∑ r ∈ Sᶜ, F r := fun F => by
    rw [← Finset.sum_add_sum_compl S, Finset.sum_image h.injective_slot.injOn]
  funext k
  rw [Matrix.vecMul, dotProduct, hsplit]
  have hslot : ∀ i, loopDependency w g f a (f i) * loopMatrix w g f a (f i) k =
      cycleFactor g f a i * ∑ j, loopCoeff w χ (f i) j *
        multiMatrix (Braid.artinRelator w) χ j k := fun i => by
    have := congrFun (hv i) k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    rw [loopDependency, loopMatrix_slot h.injective_slot, h.injective_slot.extend_apply,
      mul_assoc, this]
  have hkept : ∀ r ∈ Sᶜ, loopDependency w g f a r * loopMatrix w g f a r k =
      (artinLeftNull χ r - cycleFactor g f a (g r) * loopCoeff w χ (f (g r)) r) *
        multiMatrix (Braid.artinRelator w) χ r k := fun r hr => by
    have hr' : ¬ ∃ i, f i = r := fun ⟨i, hi⟩ => Finset.mem_compl.1 hr
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    rw [loopDependency, loopMatrix_of_forall_ne a hr', Function.extend_apply' _ _ _ hr']
  rw [Finset.sum_congr rfl fun i _ => hslot i, Finset.sum_congr rfl hkept]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => Finset.sum_eq_single (g j)
    (fun i _ hi => by rw [h.loopCoeff_eq_zero_of_ne χ hi.symm, zero_mul, mul_zero]) (by simp),
    hsplit, add_assoc, ← Finset.sum_add_distrib]
  have hν := congrFun (artinLeftNull_vecMul hrel) k
  rw [Matrix.vecMul, dotProduct, hsplit] at hν
  rw [Finset.sum_congr rfl fun i _ => show cycleFactor g f a (g (f i)) *
      (loopCoeff w χ (f (g (f i))) (f i) * multiMatrix (Braid.artinRelator w) χ (f i) k) =
        artinLeftNull χ (f i) * multiMatrix (Braid.artinRelator w) χ (f i) k by
      rw [h.label_slot, loopCoeff_self, cycleFactor, ← hχdef, mul_assoc,
        ← mul_assoc (single _ 1) (single _ 1), single_mul_single, neg_add_cancel, mul_one,
        ← one_def, one_mul],
    Finset.sum_congr rfl fun r _ => show
      cycleFactor g f a (g r) * (loopCoeff w χ (f (g r)) r *
          multiMatrix (Braid.artinRelator w) χ r k) +
        (artinLeftNull χ r - cycleFactor g f a (g r) * loopCoeff w χ (f (g r)) r) *
          multiMatrix (Braid.artinRelator w) χ r k =
        artinLeftNull χ r * multiMatrix (Braid.artinRelator w) χ r k by ring]
  exact hν

omit [DecidableEq ι] in
/-- The coefficients of the left relation. -/
theorem formRow_vecMul (ha : E *ᵥ a = 0) :
    formRow w g f a ᵥ* loopTerm w g f a 0 = 0 ∧
      formRow w g f a ᵥ* loopTerm w g f a 1 +
        (fun r => PowerSeries.coeff 2 (expSeries (loopDependency w g f a r))) ᵥ*
          loopTerm w g f a 0 = 0 := by
  constructor <;> funext k
  · have h1 := congrArg (fun x => PowerSeries.coeff 1 (expSeries x))
      (congrFun (h.loopDependency_vecMul ha) k)
    simpa [Matrix.vecMul, dotProduct, coeff_one_mul_eq, h.coeff_zero_loopDependency, formRow,
      loopTerm] using h1
  · have h2 := congrArg (fun x => PowerSeries.coeff 2 (expSeries x))
      (congrFun (h.loopDependency_vecMul ha) k)
    simpa [Matrix.vecMul, dotProduct, coeff_two_mul_eq, h.coeff_zero_loopDependency, formRow,
      loopTerm, ← Finset.sum_add_distrib] using h2

omit [DecidableEq ι] in
/-- The form vanishes when the first argument is the colour. -/
theorem kernelForm_colour_left {y u : ι → ℝ} (hy : E *ᵥ y = 0) (hu : E *ᵥ u = 0) :
    kernelForm w g f u y u = 0 := by
  classical
  have h2 := congrArg (· ⬝ᵥ (y ∘ g)) (h.formRow_vecMul hu).2
  simp only [add_dotProduct, zero_dotProduct, ← Matrix.dotProduct_mulVec] at h2
  rw [(loopTerm_add u y).1, h.loopTerm_zero_mulVec, hy] at h2
  have : Function.extend f (0 : ι → ℝ) 0 = 0 := by
    funext r
    by_cases hr : ∃ i, f i = r <;> simp [Function.extend_def, hr]
  simpa [kernelForm, this] using h2

omit [DecidableEq ι] in
/-- The form vanishes when the second argument is the colour. -/
theorem kernelForm_colour_right {x u : ι → ℝ} (hx : E *ᵥ x = 0) (hu : E *ᵥ u = 0) :
    kernelForm w g f x u u = 0 := by
  classical
  have hs : loopTerm w g f u 1 *ᵥ (u ∘ g) =
      loopTerm w g f u 0 *ᵥ fun k => u (g k) ^ 2 / 2 := by
    funext r
    have h2 := congrArg (fun x => PowerSeries.coeff 2 (expSeries x))
      (congrFun (h.loopMatrix_mulVec_augVec u) r)
    have hrhs : PowerSeries.coeff 2 (expSeries
        (Function.extend f (fun i => single (-(E *ᵥ u) i) (1 : ℤ) - 1) 0 r)) = 0 := by
      by_cases hr : ∃ i, f i = r <;>
        simp [Function.extend_def, hr, hu, coeff_two_expSeries_single, PowerSeries.coeff_one]
    rw [hrhs] at h2
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, coeff_two_mul_eq, augVec, map_sub,
      map_one, colourChar_of, toAdd_ofAdd, coeff_zero_expSeries_single,
      coeff_one_expSeries_single, coeff_two_expSeries_single, PowerSeries.coeff_one, one_ne_zero,
      OfNat.ofNat_ne_zero, if_true, if_false, Int.cast_one, one_mul, sub_zero, sub_self,
      mul_zero, add_zero, neg_sq, Finset.sum_add_distrib,
      mul_neg, Finset.sum_neg_distrib] at h2
    simp only [Matrix.mulVec, dotProduct, loopTerm, Matrix.of_apply, Function.comp_apply]
    linarith
  rw [kernelForm, hs, Matrix.dotProduct_mulVec, (loopTerm_add u x).1, (h.formRow_vecMul hx).1,
    zero_dotProduct]

omit [DecidableEq ι] in
theorem kernelForm_self {x u : ι → ℝ} (hx : E *ᵥ x = 0) (hu : E *ᵥ u = 0) :
    kernelForm w g f x x u = 0 := by
  classical
  have hxu : E *ᵥ (x + u) = 0 := by rw [Matrix.mulVec_add, hx, hu, add_zero]
  have e := h.kernelForm_colour_left hx hxu
  have e1 := h.kernelForm_colour_left hx hx
  have e2 := h.kernelForm_colour_left hx hu
  have e3 := h.kernelForm_colour_right hu hx
  simp only [kernelForm, h.formRow_add, (loopTerm_add x u).2, Matrix.add_mulVec, dotProduct_add,
    add_dotProduct] at e e1 e2 e3 ⊢
  linarith

omit [DecidableEq ι] in
/-- **The form alternates in its first two arguments.** -/
theorem kernelForm_swap {x y u : ι → ℝ} (hx : E *ᵥ x = 0) (hy : E *ᵥ y = 0) (hu : E *ᵥ u = 0) :
    kernelForm w g f y x u = -kernelForm w g f x y u := by
  have hxy : E *ᵥ (x + y) = 0 := by rw [Matrix.mulVec_add, hx, hy, add_zero]
  have e := h.kernelForm_self hxy hu
  have e1 := h.kernelForm_self hx hu
  have e2 := h.kernelForm_self hy hu
  simp only [kernelForm, h.formRow_add, show (x + y) ∘ g = x ∘ g + y ∘ g from rfl,
    Matrix.mulVec_add, dotProduct_add, add_dotProduct] at e e1 e2 ⊢
  linarith

end IsLabelledWord

end Lescop

end
