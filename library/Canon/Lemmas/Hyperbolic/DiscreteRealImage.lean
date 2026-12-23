/-
Homomorphisms to `PSL(2, ℂ)` with real or discrete image: translations, a Klein four group and the
group of the torus with one puncture.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.ProjectiveLift
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.Matrix

/-!
# Real and discrete subgroups of `PSL(2, ℂ)`

* `Hyperbolic.pslTranslationHom`: the homomorphism of translations given by complex numbers.
* `Hyperbolic.realTranslations`, `Hyperbolic.integerTranslations b`.
* `Hyperbolic.kleinFour`: the classes of `1`, `diag (i, -i)`, the quarter turn and their product,
  a finite group that has no injective homomorphism to `PSL(2, ℝ)`.
* `Hyperbolic.torusInclusion`: the group of the torus with one puncture in `PSL(2, ℂ)`, with
  discrete image.
-/

noncomputable section

namespace Hyperbolic

open Matrix Topology Filter
open scoped MatrixGroups

/-! ### The centre -/

/-- The centre of `SL(2, ℂ)` is closed, so that `PSL(2, ℂ)` is Hausdorff. -/
theorem isClosed_center_sl : IsClosed (Subgroup.center SL(2, ℂ) : Set SL(2, ℂ)) := by
  refine (((Set.finite_singleton (-1 : SL(2, ℂ))).insert 1).subset fun g hg => ?_).isClosed
  have h : ((1 : SL(2, ℂ)) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = g := by
    rw [QuotientGroup.eq]
    simpa using hg
  rcases (Pleated.coe_eq_coe_iff 1 g).1 h with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

/-- A real matrix with the class of a complex one is real up to sign. -/
theorem map_eq_or_eq_neg {M : SL(2, ℝ)} {A : SL(2, ℂ)}
    (h : (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      = A) : A = SpecialLinearGroup.map (algebraMap ℝ ℂ) M ∨
        A = -SpecialLinearGroup.map (algebraMap ℝ ℂ) M :=
  (Pleated.coe_eq_coe_iff _ _).1 h

/-! ### Translations -/

/-- The translations by the values of `f`. -/
def pslTranslationHom {A : Type*} [AddCommGroup A] (f : A →+ ℂ) :
    Multiplicative A →* ProjectiveSpecialLinearGroup (Fin 2) ℂ where
  toFun a := (translationMatrix (f a.toAdd) : ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  map_one' := by rw [toAdd_one, map_zero, translationMatrix_zero_eq]; rfl
  map_mul' a b := by rw [toAdd_mul, map_add, translationMatrix_add_eq_mul, QuotientGroup.mk_mul]

/-- A translation is determined by its class. -/
theorem translationMatrix_coe_injective {v w : ℂ}
    (h : (translationMatrix v : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = translationMatrix w) :
    v = w := by
  rcases (Pleated.coe_eq_coe_iff _ _).1 h with h | h
  · exact (congrArg (fun g : SL(2, ℂ) => g 0 1) h).symm
  · have h0 : (1 : ℂ) = -1 := congrArg (fun g : SL(2, ℂ) => g 0 0) h
    norm_num at h0

/-- An injective map to the numbers gives injective translations. -/
theorem pslTranslationHom_injective {A : Type*} [AddCommGroup A] {f : A →+ ℂ}
    (hf : Function.Injective f) : Function.Injective (pslTranslationHom f) := fun _ _ h =>
  Multiplicative.toAdd.injective (hf (translationMatrix_coe_injective h))

/-- The translations by the multiples of `b`. -/
def integerTranslations (b : ℂ) : Multiplicative ℤ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  pslTranslationHom (zmultiplesHom ℂ b)

/-- The translation of an integer. -/
theorem integerTranslations_apply (b : ℂ) (n : ℤ) :
    integerTranslations b (Multiplicative.ofAdd n) =
      (translationMatrix ((n : ℂ) * b) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  simp [integerTranslations, pslTranslationHom, zsmul_eq_mul]

/-- Multiples of a non-zero number give distinct translations. -/
theorem integerTranslations_injective {b : ℂ} (hb : b ≠ 0) :
    Function.Injective (integerTranslations b) :=
  pslTranslationHom_injective fun m n h => by
    simpa [hb, zsmul_eq_mul] using h

/-- Multiples of zero give the trivial representation. -/
theorem integerTranslations_zero : integerTranslations 0 = 1 := MonoidHom.ext fun n => by
  simp [integerTranslations, pslTranslationHom, translationMatrix_zero_eq]

/-- The translations by real numbers. -/
def realTranslations : Multiplicative ℝ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  pslTranslationHom Complex.ofRealHom.toAddMonoidHom

/-- Real translations are distinct. -/
theorem realTranslations_injective : Function.Injective realTranslations :=
  pslTranslationHom_injective Complex.ofReal_injective

/-- A translation by a real number has a real matrix. -/
theorem exists_map_eq_translationMatrix (t : ℝ) : ∃ M : SL(2, ℝ),
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      translationMatrix t :=
  ⟨⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩, congrArg _ (Subtype.ext (by
    show (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = !![1, (t : ℂ); 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp))⟩

/-- The translation by `i` has no real matrix. -/
theorem map_ne_translationMatrix_I (M : SL(2, ℝ)) :
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ≠
      translationMatrix Complex.I := by
  intro h
  rcases map_eq_or_eq_neg h with e | e <;>
  · have h1 := congrArg (fun g : SL(2, ℂ) => (g 0 1).im) e
    simp [translationMatrix] at h1

/-- Translations depend continuously on the number. -/
theorem continuous_coe_translationMatrix : Continuous fun b : ℂ =>
    (translationMatrix b : ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;> fun_prop

/-- The representations depend continuously on the number. -/
theorem continuous_integerTranslations : Continuous fun b : ℂ => ⇑(integerTranslations b) :=
  continuous_pi fun n => (continuous_coe_translationMatrix.comp
      (continuous_const.mul continuous_id : Continuous fun b : ℂ => (n.toAdd : ℂ) * b)).congr
    fun b => (integerTranslations_apply b n.toAdd).symm

/-- The translations by non-zero multiples form a connected set of injective homomorphisms. -/
theorem isPreconnected_integerTranslations :
    IsPreconnected ((fun b : ℂ => ⇑(integerTranslations b)) '' {0}ᶜ) :=
  ((isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected).image _
    continuous_integerTranslations.continuousOn

/-- A non-zero step gives an injective representation. -/
theorem integerTranslations_mem {b : ℂ} (hb : b ≠ 0) :
    ⇑(integerTranslations b) ∈ {f | ∃ s : Multiplicative ℤ →*
      ProjectiveSpecialLinearGroup (Fin 2) ℂ, Function.Injective s ∧ ⇑s = f} :=
  ⟨_, integerTranslations_injective hb, rfl⟩

/-- A point of `PSL(2, ℂ)` is isolated in a set if near one of its matrices only that matrix and
no other one has its class in the set. -/
theorem discreteTopology_range {G : Type*} [Group G]
    (r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ g, ∃ A : SL(2, ℂ), (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g ∧
      ∃ U ∈ 𝓝 A, ∀ B ∈ U, (B : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ r.range → B = A) :
    DiscreteTopology r.range := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨x, g, rfl⟩ := x
  show IsOpen {(⟨r g, g, rfl⟩ : r.range)}
  obtain ⟨A, hA, U, hU, hUA⟩ := h g
  obtain ⟨V, hVU, hV, hAV⟩ := mem_nhds_iff.1 hU
  refine isOpen_induced_iff.2 ⟨QuotientGroup.mk '' V, QuotientGroup.isOpenMap_coe _ hV, ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact Subtype.ext ((congrArg QuotientGroup.mk (hUA B (hVU hB) hy)).trans hA)
  · intro e
    exact ⟨A, hAV, hA.trans (congrArg Subtype.val (Set.mem_singleton_iff.1 e)).symm⟩

/-- The matrices with all entries near those of a given one. -/
theorem entries_lt_mem_nhds (A : SL(2, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    {B : SL(2, ℂ) | ∀ i j, ‖B i j - A i j‖ < ε} ∈ 𝓝 A := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  have hc : Continuous fun B : SL(2, ℂ) => ‖B i j - A i j‖ := by fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)

/-- An integral image is discrete. -/
theorem discreteTopology_range_of_int {G : Type*} [Group G]
    {r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ g, ∃ A : SL(2, ℤ), (SpecialLinearGroup.map (Int.castRingHom ℂ) A :
      ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) : DiscreteTopology r.range := by
  refine discreteTopology_range r fun g => ?_
  obtain ⟨A, hA⟩ := h g
  refine ⟨_, hA, _, entries_lt_mem_nhds _ one_pos, fun B hB ⟨g', hg'⟩ => ?_⟩
  obtain ⟨A', hA'⟩ := h g'
  obtain ⟨C, rfl⟩ : ∃ C : SL(2, ℤ), B = SpecialLinearGroup.map (Int.castRingHom ℂ) C := by
    rcases (Pleated.coe_eq_coe_iff _ B).1 (hA'.trans hg') with h | h
    · exact ⟨A', h⟩
    · exact ⟨-A', h.trans (Subtype.ext (by ext i j; simp))⟩
  refine congrArg _ (Subtype.ext (Matrix.ext fun i j => ?_))
  have := hB i j
  simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, ← Int.cast_sub, Complex.norm_intCast] at this
  have h1 : |C i j - A i j| < 1 := by exact_mod_cast this
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)

/-- Integer translations are discrete. -/
theorem discreteTopology_integerTranslations :
    DiscreteTopology (integerTranslations 1).range :=
  discreteTopology_range_of_int fun n => ⟨⟨!![1, n.toAdd; 0, 1], by simp [Matrix.det_fin_two]⟩, by
    refine (congrArg _ (Subtype.ext ?_)).trans (integerTranslations_apply 1 n.toAdd).symm
    show (!![1, n.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ) =
      !![1, ((n.toAdd : ℤ) : ℂ) * 1; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Integer translations are real. -/
theorem exists_map_eq_integerTranslations (n : Multiplicative ℤ) : ∃ M : SL(2, ℝ),
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      integerTranslations 1 n := by
  obtain ⟨M, hM⟩ := exists_map_eq_translationMatrix (n.toAdd : ℝ)
  exact ⟨M, hM.trans (by rw [← ofAdd_toAdd n, integerTranslations_apply]; simp)⟩

/-- An injective homomorphism of an uncountable group to `PSL(2, ℂ)` has no discrete image. -/
theorem not_discreteTopology_range {G : Type*} [Group G] [Uncountable G]
    {r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hr : Function.Injective r) :
    ¬ DiscreteTopology r.range := fun h => by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology SL(2, ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology r.range := TopologicalSpace.Subtype.secondCountableTopology _
  have : Countable r.range := countable_of_Lindelof_of_discrete
  exact not_countable (Function.Injective.countable (f := r.rangeRestrict)
    fun a b e => hr (congrArg Subtype.val e))

/-! ### A Klein four group -/

/-- The matrix `diag (i, -i)`. -/
def halfTurnDiag : SL(2, ℂ) :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two, Complex.I_mul_I]⟩

/-- The quarter turn. -/
def halfTurnOff : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- The classes of the four matrices `1`, `diag (i, -i)`, the quarter turn and their product. -/
def kleinFourHom : Multiplicative (ZMod 2 × ZMod 2) →* ProjectiveSpecialLinearGroup (Fin 2) ℂ where
  toFun a := (halfTurnDiag : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ a.toAdd.1.val *
    (halfTurnOff : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ a.toAdd.2.val
  map_one' := by simp
  map_mul' a b := by
    have hJ : (halfTurnDiag : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow]
      refine ((Pleated.coe_eq_coe_iff 1 _).2 (Or.inr (Subtype.ext ?_))).symm
      rw [pow_two]
      show (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![Complex.I, 0; 0, -Complex.I] = -1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hK : (halfTurnOff : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow]
      refine ((Pleated.coe_eq_coe_iff 1 _).2 (Or.inr (Subtype.ext ?_))).symm
      rw [pow_two]
      show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] = -1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hc : Commute (halfTurnDiag : ProjectiveSpecialLinearGroup (Fin 2) ℂ) halfTurnOff := by
      show _ * _ = _ * _
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      refine (Pleated.coe_eq_coe_iff _ _).2 (Or.inr (Subtype.ext ?_))
      show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![Complex.I, 0; 0, -Complex.I] =
        -(!![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0])
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hp : ∀ {x : ProjectiveSpecialLinearGroup (Fin 2) ℂ}, x ^ 2 = 1 → ∀ i j : ZMod 2,
        x ^ (i + j).val = x ^ i.val * x ^ j.val := fun {x} hx i j => by
      rw [← pow_add, ZMod.val_add, ← pow_mod_two_of_sq_eq_one hx]
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, hp hJ, hp hK]
    exact mul_mul_mul_comm' _ _ _ _ (hc.pow_pow _ _)
where
  pow_mod_two_of_sq_eq_one {x : ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hx : x ^ 2 = 1) {n : ℕ} :
      x ^ n = x ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hx, one_pow, one_mul]
  mul_mul_mul_comm' (a b c d : ProjectiveSpecialLinearGroup (Fin 2) ℂ) (h : Commute b c) :
      a * b * (c * d) = a * c * (b * d) := by
    rw [mul_assoc a b, ← mul_assoc b, h.eq, mul_assoc c, ← mul_assoc a]

/-- The Klein group is embedded. -/
theorem kleinFourHom_injective : Function.Injective kleinFourHom := by
  refine (injective_iff_map_eq_one _).2 fun a => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ : ∃ x, Multiplicative.ofAdd x = a := ⟨a.toAdd, rfl⟩
  intro h
  have hj : ∀ {A : SL(2, ℂ)}, (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1 →
      A 0 0 = A 1 1 ∧ A 0 1 = 0 := fun {A} hA => by
    rcases (Pleated.coe_eq_coe_iff 1 A).1 hA.symm with rfl | rfl <;> simp
  change (halfTurnDiag : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ i.val *
    (halfTurnOff : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ j.val = 1 at h
  obtain rfl | rfl := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) i
  all_goals obtain rfl | rfl := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) j
  · rfl
  · rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at h
    exact absurd (hj h).2 (one_ne_zero (α := ℂ))
  · rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at h
    have e : Complex.I = -Complex.I := (hj h).1
    simp [Complex.ext_iff] at e
    norm_num at e
  · rw [ZMod.val_one, pow_one, pow_one, ← QuotientGroup.mk_mul] at h
    have e := (hj h).2
    change ((!![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0] :
      Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 at e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e

/-- The Klein group is discrete. -/
theorem discreteTopology_kleinFourHom : DiscreteTopology kleinFourHom.range := by
  have := isClosed_center_sl
  have : Finite kleinFourHom.range := Set.finite_range kleinFourHom
  infer_instance

/-- A real matrix of determinant `1` whose square is `1` or `-1`, and which is neither, has square
`-1` and so trace `0`. -/
theorem trace_eq_zero_of_sq {A : SL(2, ℝ)} (h : A * A = 1 ∨ A * A = -1) (h1 : A ≠ 1)
    (h2 : A ≠ -1) : A 0 0 + A 1 1 = 0 := by
  by_contra ht
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  have e : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j, (A * A) i j = s * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, fun i j => by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, fun i j => by simp [h]⟩
  obtain ⟨s, hs, e⟩ := e
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hb : A 0 1 = 0 := (mul_eq_zero.1 (show A 0 1 * (A 0 0 + A 1 1) = 0 by linarith)).resolve_right ht
  have hc : A 1 0 = 0 := (mul_eq_zero.1 (show A 1 0 * (A 0 0 + A 1 1) = 0 by linarith)).resolve_right ht
  rw [hb, zero_mul, sub_zero] at hdet
  rw [hb, hc] at e00 e11
  have had : A 0 0 = A 1 1 := by
    rcases mul_eq_zero.1 (show (A 0 0 - A 1 1) * (A 0 0 + A 1 1) = 0 by nlinarith) with h | h
    · linarith
    · exact absurd h ht
  have ha : A 0 0 * A 0 0 = 1 := by rw [← had] at hdet; exact hdet
  rcases mul_self_eq_one_iff.1 ha with ha | ha
  · exact h1 (Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [hb, hc, ← had, ha]))
  · exact h2 (Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [hb, hc, ← had, ha]))

/-- Two real traceless matrices of determinant `1` whose products in the two orders agree up to
sign are equal up to sign. -/
theorem eq_or_eq_neg_of_traceless {A B : SL(2, ℝ)} (hA : A 0 0 + A 1 1 = 0)
    (hB : B 0 0 + B 1 1 = 0) (h : B * A = A * B ∨ B * A = -(A * B)) : A = B ∨ A = -B := by
  have hd := A.2
  have hd' := B.2
  rw [Matrix.det_fin_two] at hd hd'
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set a' := B 0 0
  set b' := B 0 1
  set c' := B 1 0
  have ea : A 1 1 = -a := by linarith
  have ea' : B 1 1 = -a' := by linarith
  rw [ea] at hd
  rw [ea'] at hd'
  have hb : b ≠ 0 := fun hb => by rw [hb] at hd; nlinarith [mul_self_nonneg a]
  have hb' : b' ≠ 0 := fun hb => by rw [hb] at hd'; nlinarith [mul_self_nonneg a']
  rcases h with h | h
  · have e01 := congrArg (fun g : SL(2, ℝ) => g 0 1) h
    have e00 := congrArg (fun g : SL(2, ℝ) => g 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two, ea, ea'] at e00 e01
    obtain ⟨t, ht⟩ : ∃ t, b' = t * b := ⟨b' / b, by field_simp⟩
    have hta : a' = t * a := by
      refine mul_right_cancel₀ hb ?_
      linear_combination (1 / 2 : ℝ) * e01 + a * ht
    have htc : c' = t * c := by
      refine mul_left_cancel₀ hb ?_
      linear_combination (-1 : ℝ) * e00 + c * ht
    rw [ht, hta, htc] at hd'
    have h2 : t * t = 1 := by linear_combination hd' - t * t * hd
    rcases mul_self_eq_one_iff.1 h2 with rfl | rfl
    · left
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j
      · simpa using hta.symm
      · simpa using ht.symm
      · simpa using htc.symm
      · show A 1 1 = B 1 1
        rw [ea, ea', hta, one_mul]
    · right
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j
      · show a = -a'
        rw [hta]; ring
      · show b = -b'
        rw [ht]; ring
      · show c = -c'
        rw [htc]; ring
      · show A 1 1 = -B 1 1
        rw [ea, ea', hta]; ring
  · exfalso
    have e00 := congrArg (fun g : SL(2, ℝ) => g 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00
    have key : (a * b' - a' * b) ^ 2 + b ^ 2 + b' ^ 2 = 0 := by
      linear_combination (-b * b') * e00 - b' ^ 2 * hd - b ^ 2 * hd'
    exact hb (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
      (by nlinarith [sq_nonneg (a * b' - a' * b), sq_nonneg b']) (sq_nonneg b)))

/-- The Klein four group has no injective homomorphism with real values. -/
theorem not_real_kleinFour {s : Multiplicative (ZMod 2 × ZMod 2) →*
      ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hs : Function.Injective s)
    (hreal : ∀ g, ∃ M : SL(2, ℝ),
      (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s g) :
    False := by
  let x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let y : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  obtain ⟨A, hA⟩ := hreal x
  obtain ⟨B, hB⟩ := hreal y
  let f := SpecialLinearGroup.map (n := Fin 2) (algebraMap ℝ ℂ)
  have hf : Function.Injective f := fun M N h => Subtype.ext (Matrix.ext fun i j =>
    Complex.ofReal_injective (congrArg (fun g : SL(2, ℂ) => g i j) h))
  have hneg : ∀ M : SL(2, ℝ), f (-M) = -f M := fun M =>
    Subtype.ext (Matrix.ext fun i j => by simp [f])
  have key : ∀ {M N : SL(2, ℝ)}, (f M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = f N →
      N = M ∨ N = -M := fun {M N} h => by
    rcases (Pleated.coe_eq_coe_iff _ _).1 h with h | h
    · exact Or.inl (hf h)
    · exact Or.inr (hf (by rw [h, hneg]))
  have hne : ∀ {M : SL(2, ℝ)} {g}, (f M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s g → g ≠ 1 →
      M ≠ 1 ∧ M ≠ -1 := fun {M g} hM hg => by
    refine ⟨fun h => hg (hs ?_), fun h => hg (hs ?_)⟩
    · rw [← hM, h, map_one f, map_one]; rfl
    · rw [← hM, h, hneg, map_one f, map_one]
      exact (Pleated.coe_eq_coe_iff _ _).2 (Or.inr (neg_neg _).symm)
  have hsq : ∀ {M : SL(2, ℝ)} {g}, (f M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s g →
      g * g = 1 → M * M = 1 ∨ M * M = -1 := fun {M g} hM hg => by
    refine key ?_
    rw [map_one f, map_mul f, QuotientGroup.mk_mul, hM, ← map_mul, hg, map_one]
    rfl
  have hx : x * x = 1 := Multiplicative.toAdd.injective
    (show ((1, 0) : ZMod 2 × ZMod 2) + (1, 0) = 0 by decide)
  have hy : y * y = 1 := Multiplicative.toAdd.injective
    (show ((0, 1) : ZMod 2 × ZMod 2) + (0, 1) = 0 by decide)
  have hx1 : x ≠ 1 := fun h => absurd (congrArg Multiplicative.toAdd h) (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0)
  have hy1 : y ≠ 1 := fun h => absurd (congrArg Multiplicative.toAdd h) (by decide : ((0, 1) : ZMod 2 × ZMod 2) ≠ 0)
  have hxy1 : x ≠ y := fun h => absurd (congrArg Multiplicative.toAdd h) (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1))
  have hxy : B * A = A * B ∨ B * A = -(A * B) := by
    refine key ?_
    rw [map_mul f, map_mul f, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hA, hB, ← map_mul s,
      ← map_mul s, mul_comm x y]
  rcases eq_or_eq_neg_of_traceless
      (trace_eq_zero_of_sq (hsq hA hx) (hne hA hx1).1 (hne hA hx1).2)
      (trace_eq_zero_of_sq (hsq hB hy) (hne hB hy1).1 (hne hB hy1).2) hxy
    with h | h
  · exact absurd (hs (hA.symm.trans ((congrArg (fun M => (f M :
      ProjectiveSpecialLinearGroup (Fin 2) ℂ)) h).trans hB))) hxy1
  · have : (f A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = f B :=
      (Pleated.coe_eq_coe_iff _ _).2 (Or.inr (by rw [h, hneg, neg_neg]))
    exact absurd (hs (hA.symm.trans (this.trans hB))) hxy1

/-! ### The torus with one puncture -/

open FareySet in
/-- The group of the torus with one puncture in `PSL(2, ℂ)`. -/
def torusInclusion : Modular.torusGroup →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  (QuotientGroup.mk' _).comp ((SpecialLinearGroup.map (Int.castRingHom ℂ)).comp
    Modular.torusGroup.subtype)

open FareySet in
/-- The torus group is embedded. -/
theorem torusInclusion_injective : Function.Injective torusInclusion := by
  refine (injective_iff_map_eq_one _).2 fun g hg => Subtype.ext ?_
  have hg' : ((SpecialLinearGroup.map (Int.castRingHom ℂ) g.1 : SL(2, ℂ)) :
      ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1 := hg
  have hm : Function.Injective (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)) :=
    fun M N h => Subtype.ext (Matrix.ext fun i j =>
      Int.cast_injective (α := ℂ) (congrArg (fun g : SL(2, ℂ) => g i j) h))
  rcases (Pleated.coe_eq_coe_iff _ _).1 hg'.symm with h | h
  · exact hm (h.trans (map_one _).symm)
  · exfalso
    have h' : g.1 = -1 := hm (h.trans (Subtype.ext (Matrix.ext fun i j => by simp)))
    obtain ⟨-, h4⟩ := g.2
    rw [h'] at h4
    revert h4
    simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    decide

open FareySet in
/-- The torus group is discrete. -/
theorem discreteTopology_torusInclusion : DiscreteTopology torusInclusion.range :=
  discreteTopology_range_of_int fun g => ⟨g.1, rfl⟩

open FareySet in
/-- The torus group is real. -/
theorem exists_map_eq_torusInclusion (g : Modular.torusGroup) : ∃ M : SL(2, ℝ),
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      torusInclusion g :=
  ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) g.1, congrArg _ (Subtype.ext (Matrix.ext fun i j =>
    by simp))⟩

end Hyperbolic

end
