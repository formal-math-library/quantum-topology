/-
The datum of finite Cartan type of a quantum group with both of its halves.
-/
import Canon.Lemmas.Links3.Hopf.CartanTypeExamples
import Canon.Lemmas.Links3.Hopf.LinkedAlgebra
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Mathlib.Data.Sum.Order

/-!
# The datum of a quantum group

The quantum group of a semisimple Lie algebra is the algebra `U(D, λ)` of a datum whose Dynkin
diagram consists of two copies of the diagram of the Lie algebra, with each vertex linked to its
copy.

## Main definitions

* `Published3.Links.QuantumGroupDatum.doubleDatum`: the datum.
* `Published3.Links.QuantumGroupDatum.linking`: the linking parameters.
* `Published3.Links.QuantumGroupDatum.equivUq`: the isomorphism.
-/

namespace Published3.Links.QuantumGroupDatum

open _root_.QuantumGroup CartanDatum CartanTypeDatum.LinkedAlgebra

variable {k I Λ : Type*} [Field k] [AddCommGroup Λ] {C : CartanDatum I}

/-- The orthogonal sum of two copies of a Cartan datum. -/
def double (C : CartanDatum I) : CartanDatum (I ⊕ₗ I) :=
  FiniteTypes.sum C C

/-- The character of the lattice that belongs to a vertex. -/
def latticeCharacter (v : kˣ) (R : LatticeDatum C Λ) (i : I) : Multiplicative Λ →* kˣ :=
  (zpowersHom kˣ v).comp (R.pairing i).toMultiplicative

theorem latticeCharacter_apply (v : kˣ) (R : LatticeDatum C Λ) (i : I) (μ : Λ) :
    latticeCharacter v R i (.ofAdd μ) = v ^ R.pairing i μ :=
  rfl

theorem latticeCharacter_root (v : kˣ) (R : LatticeDatum C Λ) (i j : I) :
    latticeCharacter v R j (.ofAdd (R.root i)) = v ^ C.pairing i j := by
  rw [latticeCharacter_apply, R.pairing_root, CartanDatum.pairing]

/-- The elements and characters of the two halves of a quantum group. -/
def halves (v : kˣ) (R : LatticeDatum C Λ) : DiagonalDatum k (Multiplicative Λ) (I ⊕ₗ I) where
  g := Sum.elim (fun i => .ofAdd (R.root i)) (fun i => .ofAdd (R.root i))
  χ := Sum.elim (latticeCharacter v R) fun i => (latticeCharacter v R i)⁻¹

section Braiding

variable (v : kˣ) (R : LatticeDatum C Λ) (i j : I)

theorem braiding_inl_inl : (halves v R).braiding (.inlₗ i) (.inlₗ j) = v ^ C.pairing i j :=
  latticeCharacter_root v R i j

theorem braiding_inr_inl : (halves v R).braiding (.inrₗ i) (.inlₗ j) = v ^ C.pairing i j :=
  latticeCharacter_root v R i j

theorem braiding_inl_inr : (halves v R).braiding (.inlₗ i) (.inrₗ j) = v⁻¹ ^ C.pairing i j :=
  (congrArg _ (latticeCharacter_root v R i j)).trans (inv_zpow _ _).symm

theorem braiding_inr_inr : (halves v R).braiding (.inrₗ i) (.inrₗ j) = v⁻¹ ^ C.pairing i j :=
  (congrArg _ (latticeCharacter_root v R i j)).trans (inv_zpow _ _).symm

end Braiding

/-- The **datum of a quantum group**, with both of its halves. -/
def doubleDatum [Fintype I] (hC : C.IsFiniteType) (v : kˣ) (hv : ∀ i, v ^ C.pairing i i ≠ 1)
    (R : LatticeDatum C Λ) : CartanTypeDatum k (Multiplicative Λ) (double C) where
  toDiagonalDatum := halves v R
  isFiniteType := (FiniteTypes.isFiniteType_sum_iff C C).2 ⟨hC, hC⟩
  ne_one := by
    rintro (i | i)
    · exact (braiding_inl_inl v R i i).trans_ne (hv i)
    · exact fun h => hv i (inv_eq_one.1 ((inv_zpow _ _).symm.trans
        ((braiding_inr_inr v R i i).symm.trans h)))
  cartan := by
    have h0 : ∀ i j, v ^ C.pairing i j * v⁻¹ ^ C.pairing j i = 1 := fun i j => by
      rw [inv_zpow, show C.pairing j i = C.pairing i j from C.symm j i, mul_inv_cancel]
    have h1 := fun v : kˣ => Links.CartanType.cartanCondition_pairing (C := C) v
    rintro (i | i) (j | j)
    · exact (congrArg₂ (· * ·) (braiding_inl_inl v R i j) (braiding_inl_inl v R j i)).trans
        ((h1 v i j).trans (congrArg (· ^ C.cartan i j) (braiding_inl_inl v R i i).symm))
    · exact (congrArg₂ (· * ·) (braiding_inl_inr v R i j) (braiding_inr_inl v R j i)).trans
        ((mul_comm _ _).trans ((h0 j i).trans (zpow_zero _).symm))
    · exact (congrArg₂ (· * ·) (braiding_inr_inl v R i j) (braiding_inl_inr v R j i)).trans
        ((h0 i j).trans (zpow_zero _).symm)
    · exact (congrArg₂ (· * ·) (braiding_inr_inr v R i j) (braiding_inr_inr v R j i)).trans
        ((h1 v⁻¹ i j).trans (congrArg (· ^ C.cartan i j) (braiding_inr_inr v R i i).symm))

/-- The two copies of the Dynkin diagram have no component in common. -/
theorem component_inl_ne (i j : I) :
    (double C).component (.inlₗ i) ≠ (double C).component (.inrₗ j) := fun h => by
  have h1 := congrArg (Quot.lift (fun i : I ⊕ₗ I => (ofLex i).isLeft) ?_) h
  · exact absurd h1 (by simp [component])
  · rintro (a | a) (b | b) hab
    exacts [rfl, absurd rfl hab, absurd rfl hab, rfl]

/-- The iterated commutators of the quantum Serre relations of a quantum group. -/
theorem iteratedQCommutator_eq_qSerre {A : Type*} [Ring A] [Algebra k A] (v : kˣ) {i j : I}
    (hij : i ≠ j) (a b : A) :
    Published3.QuantumGroup.iteratedQCommutator ((v ^ C.pairing i i : kˣ) : k)
      (v ^ C.pairing i j : kˣ) a b (C.serreExp i j) =
      qSerre k (v ^ C.d i) (C.serreExp i j) a b := by
  have h0 := C.cartan_nonpos i j hij
  have h1 : ((v ^ C.d i) ^ (2 : ℤ) : kˣ) = v ^ C.pairing i i := by
    rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
  have h2 : ((v ^ C.d i) ^ (1 - (C.serreExp i j : ℤ)) : kˣ) = v ^ C.pairing i j := by
    rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, CartanDatum.serreExp,
      Int.toNat_of_nonneg (by omega), sub_sub_cancel]
  rw [qSerre_eq_twAd, h1, h2]
  rfl

theorem qSerre_inv {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (n : ℕ) (a b : A) :
    qSerre k v⁻¹ n a b = qSerre k v n a b := by
  simp only [qSerre, qBinomial_inv]

variable [Fintype I] [LinearOrder I] (hC : C.IsFiniteType) (v : kˣ)
  (hv : ∀ i, v ^ C.pairing i i ≠ 1) (R : LatticeDatum C Λ)

/-- The **linking parameters of a quantum group**: each vertex is linked to its copy. -/
def linking : (doubleDatum hC v hv R).LinkingParameters where
  scalar := Sum.elim (fun i => Sum.elim 0 fun j =>
    if i = j then (((v ^ C.d i)⁻¹ : kˣ) - ((v ^ C.d i : kˣ) : k))⁻¹ else 0) 0
  eq_zero_of_le := by
    rintro (i | i) (j | j) h
    exacts [rfl, absurd h Sum.Lex.not_inr_le_inl, rfl, rfl]
  eq_zero_of_component_eq := by
    rintro (i | i) (j | j) h
    exacts [rfl, absurd h (component_inl_ne i j), rfl, rfl]
  eq_zero_of_g_mul_eq_one := by
    rintro (i | i) (j | j) h
    · rfl
    · refine if_neg ?_
      rintro rfl
      have h1 : R.root i + R.root i = 0 := h
      have h2 := congrArg (R.pairing i) h1
      rw [map_add, R.pairing_root, C.cartan_diag, map_zero] at h2
      have h3 := C.d_pos i
      omega
    · rfl
    · rfl
  eq_zero_of_χ_mul_ne_one := by
    rintro (i | i) (j | j) h
    · rfl
    · refine if_neg ?_
      rintro rfl
      exact h (mul_inv_cancel (latticeCharacter v R i))
    · rfl
    · rfl

/-- The generator of the first half that belongs to a vertex. -/
noncomputable def e (i : I) : (doubleDatum hC v hv R).LinkedAlgebra (linking hC v hv R) :=
  x _ (.inlₗ i)

/-- The generator of the second half that belongs to a vertex. -/
noncomputable def f (i : I) : (doubleDatum hC v hv R).LinkedAlgebra (linking hC v hv R) :=
  x _ (.inrₗ i)

/-- The group element that belongs to an element of the lattice. -/
noncomputable def t (μ : Λ) : (doubleDatum hC v hv R).LinkedAlgebra (linking hC v hv R) :=
  ofGroup _ (.ofAdd μ)

theorem t_zero : t hC v hv R 0 = 1 :=
  map_one _

theorem t_mul_t (μ ν : Λ) : t hC v hv R μ * t hC v hv R ν = t hC v hv R (μ + ν) :=
  (map_mul (ofGroup _) _ _).symm

theorem t_mul_e (μ : Λ) (i : I) : t hC v hv R μ * e hC v hv R i =
    ((v ^ R.pairing i μ : kˣ) : k) • (e hC v hv R i * t hC v hv R μ) :=
  ofGroup_mul_x _ _

theorem t_mul_f (μ : Λ) (i : I) : t hC v hv R μ * f hC v hv R i =
    ((v ^ (-R.pairing i μ) : kˣ) : k) • (f hC v hv R i * t hC v hv R μ) := by
  rw [zpow_neg]
  exact ofGroup_mul_x _ _

theorem e_mul_f (i j : I) : e hC v hv R i * f hC v hv R j -
    ((v⁻¹ ^ C.pairing i j : kˣ) : k) • (f hC v hv R j * e hC v hv R i) =
      (if i = j then (((v ^ C.d i)⁻¹ : kˣ) - ((v ^ C.d i : kˣ) : k))⁻¹ else 0) •
        (1 - t hC v hv R (R.root i + R.root j)) := by
  rw [← braiding_inl_inr v R i j]
  exact CartanTypeDatum.LinkedAlgebra.linking (Sum.Lex.inl_lt_inr i j) (component_inl_ne i j)

theorem qSerre_e {i j : I} (hij : i ≠ j) :
    qSerre k (v ^ C.d i) (C.serreExp i j) (e hC v hv R i) (e hC v hv R j) = 0 := by
  rw [← iteratedQCommutator_eq_qSerre v hij, ← braiding_inl_inl v R i i, ← braiding_inl_inl v R i j]
  exact LinkedAlgebra.serre_of_scalar_eq_zero (fun h => hij (Sum.inl_injective h)) rfl rfl

theorem qSerre_f {i j : I} (hij : i ≠ j) :
    qSerre k (v ^ C.d i) (C.serreExp i j) (f hC v hv R i) (f hC v hv R j) = 0 := by
  rw [← qSerre_inv, ← inv_pow, ← iteratedQCommutator_eq_qSerre v⁻¹ hij, ← braiding_inr_inr v R i i,
    ← braiding_inr_inr v R i j]
  exact LinkedAlgebra.serre_of_scalar_eq_zero (fun h => hij (Sum.inr_injective h)) rfl rfl

/-- The commutator of the generators `Eᵢ` and `Fⱼ` of the quantum group. -/
theorem commutator (i j : I) : e hC v hv R i * (f hC v hv R j * t hC v hv R (-R.root j)) -
    f hC v hv R j * t hC v hv R (-R.root j) * e hC v hv R i =
      (if i = j then (((v ^ C.d i)⁻¹ : kˣ) - ((v ^ C.d i : kˣ) : k))⁻¹ else 0) •
        (t hC v hv R (-R.root j) - t hC v hv R (R.root i)) := by
  have h1 : R.pairing i (-R.root j) = -C.pairing i j := by
    rw [map_neg, R.pairing_root]
    exact congrArg Neg.neg (C.symm j i)
  have h2 : R.root i + R.root j + -R.root j = R.root i := by abel
  rw [mul_assoc (f hC v hv R j), t_mul_e, h1, zpow_neg, ← inv_zpow, mul_smul_comm, ← mul_assoc,
    ← mul_assoc, ← smul_mul_assoc, ← sub_mul, e_mul_f, smul_mul_assoc, sub_mul, one_mul, t_mul_t,
    h2]

/-- The homomorphism from the quantum group. -/
noncomputable def ofUq :
    Uq k v R →ₐ[k] (doubleDatum hC v hv R).LinkedAlgebra (linking hC v hv R) :=
  Uq.lift (e hC v hv R) (fun i => f hC v hv R i * t hC v hv R (-R.root i)) (t hC v hv R)
    (t_zero hC v hv R) (t_mul_t hC v hv R) (t_mul_e hC v hv R)
    (fun μ i => by
      rw [← mul_assoc, t_mul_f, smul_mul_assoc, mul_assoc, mul_assoc, t_mul_t, t_mul_t, add_comm])
    (fun i => by
      rw [commutator, if_pos rfl, ← neg_sub, ← neg_sub (t hC v hv R (R.root i)), inv_neg,
        neg_smul_neg])
    (fun i j hij => by
      rw [← sub_eq_zero, commutator, if_neg hij, zero_smul])
    (fun i j => qSerre_e hC v hv R)
    (fun i j hij => by
      refine qSerre_mul_right_eq_zero _ _ (t_mul_f _ _ _ _ _ _) (t_mul_f _ _ _ _ _ _) ?_ ?_
        (qSerre_f hC v hv R hij)
      · rw [t_mul_f, map_neg, map_neg, R.pairing_root, R.pairing_root, C.symm]
      · rw [t_mul_t, t_mul_t, add_comm])

/-- The generators of the second half in the quantum group. -/
noncomputable def fK (v : kˣ) (R : LatticeDatum C Λ) (i : I) : Uq k v R :=
  Uq.F k v R i * Uq.K k v R (R.root i)

omit [Fintype I] [LinearOrder I] in
theorem K_mul_fK (μ : Λ) (i : I) : Uq.K k v R μ * fK v R i =
    ((v ^ (-R.pairing i μ) : kˣ) : k) • (fK v R i * Uq.K k v R μ) := by
  rw [fK, ← mul_assoc, Uq.K_mul_F, smul_mul_assoc, mul_assoc, mul_assoc, Uq.K_comm]

omit [Fintype I] [LinearOrder I] in
theorem serre_E {i j : I} (hij : i ≠ j) : Published3.QuantumGroup.iteratedQCommutator
    ((halves v R).braiding (.inlₗ i) (.inlₗ i) : k) ((halves v R).braiding (.inlₗ i) (.inlₗ j))
      (Uq.E k v R i) (Uq.E k v R j) (C.serreExp i j) = 0 := by
  rw [braiding_inl_inl, braiding_inl_inl, iteratedQCommutator_eq_qSerre v hij, Uq.qSerre_E hij]

omit [Fintype I] [LinearOrder I] in
theorem serre_fK {i j : I} (hij : i ≠ j) : Published3.QuantumGroup.iteratedQCommutator
    ((halves v R).braiding (.inrₗ i) (.inrₗ i) : k) ((halves v R).braiding (.inrₗ i) (.inrₗ j))
      (fK v R i) (fK v R j) (C.serreExp i j) = 0 := by
  rw [braiding_inr_inr, braiding_inr_inr, iteratedQCommutator_eq_qSerre v⁻¹ hij, inv_pow,
    qSerre_inv]
  refine qSerre_mul_right_eq_zero _ _ (Uq.K_mul_F _ _) (Uq.K_mul_F _ _) ?_ (Uq.K_comm _ _)
    (Uq.qSerre_F hij)
  rw [Uq.K_mul_F, R.pairing_root, R.pairing_root, C.symm]

omit [Fintype I] in
theorem E_mul_fK (i j : I) : Uq.E k v R i * fK v R j -
    ((halves v R).braiding (.inlₗ i) (.inrₗ j) : k) • (fK v R j * Uq.E k v R i) =
      (if i = j then (((v ^ C.d i)⁻¹ : kˣ) - ((v ^ C.d i : kˣ) : k))⁻¹ else 0) •
        (1 - Uq.K k v R (R.root i + R.root j)) := by
  have h1 : R.pairing i (R.root j) = C.pairing i j := (R.pairing_root j i).trans (C.symm j i)
  have h2 : ((v⁻¹ ^ C.pairing i j : kˣ) : k) * (v ^ C.pairing i j : kˣ) = 1 := by
    rw [← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one]
  rw [braiding_inl_inr, fK, mul_assoc (Uq.F k v R j), Uq.K_mul_E, h1, mul_smul_comm, smul_smul, h2,
    one_smul, ← mul_assoc, ← mul_assoc, ← sub_mul]
  by_cases hij : i = j
  · subst hij
    rw [Uq.E_mul_F_sub, smul_mul_assoc, sub_mul, Uq.K_neg_mul_K, Uq.K_mul_K, if_pos rfl, ← neg_sub,
      ← neg_sub (1 : Uq k v R), inv_neg, neg_smul_neg]
  · rw [Uq.E_mul_F_comm hij, sub_self, zero_mul, if_neg hij, zero_smul]

/-- The homomorphism to the quantum group. -/
noncomputable def toUq :
    (doubleDatum hC v hv R).LinkedAlgebra (linking hC v hv R) →ₐ[k] Uq k v R :=
  CartanTypeDatum.LinkedAlgebra.lift (Sum.elim (Uq.E k v R) (fK v R))
    { toFun := fun μ => Uq.K k v R μ.toAdd
      map_one' := Uq.K_zero
      map_mul' := fun μ ν => (Uq.K_mul_K μ.toAdd ν.toAdd).symm }
    (by
      rintro μ (i | i)
      · exact Uq.K_mul_E _ _
      · exact (K_mul_fK v R μ.toAdd i).trans (by rw [zpow_neg]; rfl))
    (by
      rintro (i | i) (j | j) hij hc
      · exact serre_E v R fun h => hij (congrArg _ h)
      · exact absurd hc (component_inl_ne i j)
      · exact absurd hc.symm (component_inl_ne j i)
      · exact serre_fK v R fun h => hij (congrArg _ h))
    (by
      have h1 : ∀ {i j}, C.cartan i j = 0 → C.serreExp i j = 1 := fun h => by
        rw [serreExp, h, sub_zero, Int.toNat_one]
      rintro (i | i) (j | j) hij hc
      · have h := serre_E v R fun h => hij.ne (congrArg _ h)
        rw [h1 (cartan_eq_zero_of_component_ne (C := double C) hc),
          LinkedAlgebra.iteratedQCommutator_one] at h
        exact h.trans (zero_smul _ _).symm
      · exact E_mul_fK v R i j
      · exact absurd hij Sum.Lex.not_inr_lt_inl
      · have h := serre_fK v R fun h => hij.ne (congrArg _ h)
        rw [h1 (cartan_eq_zero_of_component_ne (C := double C) hc),
          LinkedAlgebra.iteratedQCommutator_one] at h
        exact h.trans (zero_smul _ _).symm)

@[simp] theorem ofUq_E (i : I) : ofUq hC v hv R (Uq.E k v R i) = e hC v hv R i :=
  Uq.lift_E ..

@[simp] theorem ofUq_F (i : I) :
    ofUq hC v hv R (Uq.F k v R i) = f hC v hv R i * t hC v hv R (-R.root i) :=
  Uq.lift_F ..

@[simp] theorem ofUq_K (μ : Λ) : ofUq hC v hv R (Uq.K k v R μ) = t hC v hv R μ :=
  Uq.lift_K ..

@[simp] theorem toUq_e (i : I) : toUq hC v hv R (e hC v hv R i) = Uq.E k v R i :=
  CartanTypeDatum.LinkedAlgebra.lift_x ..

@[simp] theorem toUq_f (i : I) : toUq hC v hv R (f hC v hv R i) = fK v R i :=
  CartanTypeDatum.LinkedAlgebra.lift_x ..

@[simp] theorem toUq_t (μ : Λ) : toUq hC v hv R (t hC v hv R μ) = Uq.K k v R μ :=
  CartanTypeDatum.LinkedAlgebra.lift_ofGroup ..

theorem ofUq_toUq_f (i : I) : ofUq hC v hv R (toUq hC v hv R (f hC v hv R i)) = f hC v hv R i := by
  rw [toUq_f, fK, map_mul, ofUq_F, ofUq_K, mul_assoc, t_mul_t, neg_add_cancel, t_zero, mul_one]

/-- The quantum group is the algebra `U(D, λ)` of its datum. -/
noncomputable def equivUq :
    Uq k v R ≃ₐ[k] (doubleDatum hC v hv R).LinkedAlgebra (linking hC v hv R) :=
  AlgEquiv.ofAlgHom (ofUq hC v hv R) (toUq hC v hv R)
    (CartanTypeDatum.LinkedAlgebra.hom_ext (by
      rintro (i | i)
      · exact (congrArg _ (toUq_e hC v hv R i)).trans (ofUq_E hC v hv R i)
      · exact ofUq_toUq_f hC v hv R i)
      fun μ => (congrArg _ (toUq_t hC v hv R μ.toAdd)).trans (ofUq_K hC v hv R μ.toAdd))
    (Uq.hom_ext (fun i => by simp) (fun i => by simp [fK, mul_assoc]) fun μ => by simp)

end Published3.Links.QuantumGroupDatum
