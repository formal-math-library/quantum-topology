/-
Semisimple quotients of the Kauffman skein category are tensor categories with a parity.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Closing
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowCases
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.Grading

/-!
# The category of a Kauffman quotient

Let the object `V` of a semisimple abelian braided category make it a quotient of the Kauffman
skein category.

* `TubaWenzl.IsKauffmanQuotient.exists_retract_lpow`: every simple object is a retract of a power
  of `V`.
* `TubaWenzl.IsKauffmanQuotient.isTensor`: the category is a tensor category.
* `TubaWenzl.IsKauffmanQuotient.exists_powerTower_of_sq`: the endomorphisms of the powers of `V`
  form a
  power tower reached by its generators, whose trace kills no nonzero right ideal.
* `TubaWenzl.IsKauffmanQuotient.exists_parity`: there is a parity in which a simple summand of the
  `n`th power of `V` has degree `n mod 2`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl.IsKauffmanQuotient

universe w v u

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {V : D} {z r d : k}

/-- Powers of different parity have no morphisms between them. -/
theorem eq_zero_of_not_modEq (h : IsKauffmanQuotient k V z r d) {n m : ℕ}
    (hnm : ¬ n ≡ m [MOD 2]) (f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m) : f = 0 := by
  obtain ⟨p, -, -, -, -, hspan⟩ := h.exists_pairing_span
  have h0 : Submodule.span k {f | IsTangleValue p n m f} = ⊥ :=
    Submodule.span_eq_bot.2 fun f hf => absurd (IsTangleValue.modEq hf) hnm
  exact (Submodule.mem_bot k).1 (h0 ▸ (hspan n m).symm ▸ Submodule.mem_top)

/-- Left-normed powers of different parity have no morphisms between them. -/
theorem lpow_eq_zero_of_not_modEq (h : IsKauffmanQuotient k V z r d) (n m : ℕ)
    (hnm : ¬ n ≡ m [MOD 2]) (f : lpow V n ⟶ lpow V m) : f = 0 := by
  have h0 : toTensorPow f = 0 := h.eq_zero_of_not_modEq hnm _
  simpa [toTensorPow] using
    congrArg (fun g => (lpowTensorPowIso V n).hom ≫ g ≫ (lpowTensorPowIso V m).inv) h0

/-- Every simple object is a retract of a power of the generator. -/
theorem exists_retract_tensorPow (h : IsKauffmanQuotient k V z r d) (S : D) [Simple S] :
    ∃ m, Nonempty (Retract S (BraidRep.tensorPow V m)) := by
  obtain ⟨l, e, ι, π, hsum⟩ := h.exists_retract S
  obtain ⟨j, hj⟩ : ∃ j, ι j ≫ π j ≠ 0 := by
    by_contra! hne
    exact id_nonzero S (by rw [← hsum, Finset.sum_eq_zero fun j _ => hne j])
  have := isIso_of_hom_simple hj
  exact ⟨e j, ⟨{ i := inv (ι j ≫ π j) ≫ ι j, r := π j, retract := by simp }⟩⟩

/-- Every simple object is a retract of a left-normed power of the generator. -/
theorem exists_retract_lpow (h : IsKauffmanQuotient k V z r d) (S : D) (hS : Simple S) :
    ∃ m, Nonempty (Retract S (lpow V m)) := by
  obtain ⟨m, ⟨R⟩⟩ := h.exists_retract_tensorPow S
  exact ⟨m, ⟨R.trans (Retract.ofIso (lpowTensorPowIso V m).symm)⟩⟩

/-- A quotient category is rigid. -/
theorem nonempty_rigidCategory (h : IsKauffmanQuotient k V z r d) :
    Nonempty (RigidCategory D) := by
  obtain ⟨p, -⟩ := h.exists_pairing_span
  let := p
  let hr : HasRightDual V := ⟨V⟩
  let hl : HasLeftDual V := ⟨V⟩
  have hpow : ∀ n, Nonempty (HasRightDual (BraidRep.tensorPow V n)) ∧
      Nonempty (HasLeftDual (BraidRep.tensorPow V n)) := by
    intro n
    induction n with
    | zero => exact ⟨⟨inferInstanceAs (HasRightDual (𝟙_ D))⟩, ⟨inferInstanceAs (HasLeftDual (𝟙_ D))⟩⟩
    | succ n ih =>
      obtain ⟨⟨_⟩, ⟨_⟩⟩ := ih
      exact ⟨⟨hasRightDualTensor (X := V) (Y := BraidRep.tensorPow V n)⟩,
        ⟨hasLeftDualTensor (X := V) (Y := BraidRep.tensorPow V n)⟩⟩
  have := Abelian.hasFiniteBiproducts (C := D)
  refine nonempty_rigidCategory_of_retract fun Y => ?_
  obtain ⟨l, e, ι, π, hsum⟩ := h.exists_retract Y
  refine ⟨⨁ fun j => BraidRep.tensorPow V (e j), biproduct.lift ι, biproduct.desc π,
    by rw [biproduct.lift_desc, hsum], ?_, ?_⟩
  · let _ : ∀ j, HasRightDual (BraidRep.tensorPow V (e j)) := fun j => (hpow (e j)).1.some
    obtain ⟨ex⟩ := PrTensorLemmas.nonempty_exactPairing_biproduct
      (fun j => BraidRep.tensorPow V (e j)) fun j => (BraidRep.tensorPow V (e j))ᘁ
    exact ⟨⟨⨁ fun j => (BraidRep.tensorPow V (e j))ᘁ⟩⟩
  · let _ : ∀ j, HasLeftDual (BraidRep.tensorPow V (e j)) := fun j => (hpow (e j)).2.some
    obtain ⟨ex⟩ := PrTensorLemmas.nonempty_exactPairing_biproduct
      (fun j => ᘁ(BraidRep.tensorPow V (e j))) fun j => BraidRep.tensorPow V (e j)
    exact ⟨⟨⨁ fun j => ᘁ(BraidRep.tensorPow V (e j))⟩⟩

/-- The morphism spaces are finite dimensional when those between the powers are. -/
theorem finite_hom (h : IsKauffmanQuotient k V z r d)
    (hfin : ∀ n m, Module.Finite k (lpow V n ⟶ lpow V m)) (Y Z : D) :
    Module.Finite k (Y ⟶ Z) := by
  obtain ⟨l, e, ι, π, hY⟩ := h.exists_retract Y
  obtain ⟨l', e', ι', π', hZ⟩ := h.exists_retract Z
  let a := fun j => (lpowTensorPowIso V (e j)).hom ≫ π j
  let b := fun j => ι' j ≫ (lpowTensorPowIso V (e' j)).inv
  refine Module.Finite.of_injective
    (LinearMap.pi fun i : Fin l => LinearMap.pi fun j : Fin l' =>
      (Linear.leftComp k (lpow V (e' j)) (a i)).comp (Linear.rightComp k Y (b j)))
    fun f g hfg => ?_
  have key : ∀ f : Y ⟶ Z, f = ∑ i, ∑ j, (ι i ≫ (lpowTensorPowIso V (e i)).inv) ≫
      (a i ≫ f ≫ b j) ≫ (lpowTensorPowIso V (e' j)).hom ≫ π' j := fun f => by
    simp only [a, b, Category.assoc, Iso.inv_hom_id_assoc]
    simp only [← Preadditive.comp_sum, hZ, Category.comp_id]
    conv_lhs => rw [← Category.id_comp f, ← hY, Preadditive.sum_comp]
    simp only [Category.assoc]
  rw [key f, key g]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := congrFun (congrFun hfg i) j
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, Linear.leftComp_apply,
    Linear.rightComp_apply] at e
  rw [e]

variable {q : k}

/-- **The tower of a quotient.** Its parameters are those of the quotient times a sign `γ`, its
generators reach every level, and in a semisimple tensor category its trace kills no nonzero right
ideal. -/
theorem exists_powerTower_of_sq (h : IsKauffmanQuotient k V (q - q⁻¹) r d)
    (hq : q ≠ 0) (hd : d ≠ 0) {γ : k} (hγ : γ ^ 2 = 1) :
    ∃ (P : Param k) (p : ExactPairing V V) (T : Tower P fun n => End (lpow V n)),
      (P.q : k) = γ * q ∧ (P.r : k) = γ * r ∧ P.d = d ∧
      T.IsPowerTower p γ ∧
      (∀ n m, Submodule.span k {f | IsTangleValue p n m f} = ⊤) ∧
      (∀ n, Function.Surjective (T.genHom n)) ∧
      ∀ [IsAlgClosed k] [IsTensor k D] [IsSemisimple D],
        Function.Bijective (algebraMap k (End (lpow V 0))) ∧
          ∀ n (x : End (lpow V n)), (∀ y, T.trace n (x * y) = 0) → x = 0 := by
  obtain ⟨p, hsk, hk1, hk2, hloop, hspan⟩ := h.exists_pairing_span
  let := p
  have cd : SelfDual.CrossingData (k := k) V q (-q⁻¹) r⁻¹ d :=
    IsKauffmanQuotient.crossingData p hq h.kink_ne_zero h.loop_relation hsk hk1 hk2 hloop
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by rw [← sq, hγ])
  obtain ⟨γ, rfl⟩ : ∃ u : kˣ, (u : k) = γ := ⟨Units.mk0 γ hγ0, rfl⟩
  have hsq : (γ : k) ^ 2 = -(q * -q⁻¹) := by
    rw [mul_neg, neg_neg, mul_inv_cancel₀ hq, hγ]
  have hT := cd.isPowerTower_tower hd hsq
  refine ⟨cd.param hd hsq, p, cd.tower hd hsq, ?_, ?_, ?_, hT, hspan,
    hT.genHom_surjective_of_span γ.ne_zero fun n => hspan n n,
    cd.trace_tower_nondegenerate hd hsq⟩
  · simp [SelfDual.CrossingData.param, hγi, mul_comm]
  · simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam]
  · simp [SelfDual.CrossingData.param, hγ]

/-- **A semisimple quotient is a tensor category.** -/
theorem isTensor [IsSemisimple D] (h : IsKauffmanQuotient k V (q - q⁻¹) r d)
    (hq : q ≠ 0) (hd : d ≠ 0) :
    IsTensor k D := by
  obtain ⟨P, p, T, -, -, -, hT, hspan, -, -⟩ := h.exists_powerTower_of_sq hq hd (one_pow 2)
  have := Abelian.hasFiniteBiproducts (C := D)
  exact
    { abelian := ⟨‹Abelian D›, rfl⟩
      finite_hom := h.finite_hom (hT.finite_hom_of_span one_ne_zero hspan)
      hasFiniteLength := fun X => (IsSemisimple.isSemisimpleObject X).hasFiniteLength
      rigid := h.nonempty_rigidCategory
      monoidalPreadditiveB := ‹MonoidalPreadditive D›
      monoidalLinear := ‹MonoidalLinear k D›
      unit_end := by
        have h1 : Module.finrank k (End (𝟙_ D)) = 1 := h.finrank_unit
        have : Nontrivial (End (𝟙_ D)) := Module.nontrivial_of_finrank_eq_succ h1
        refine ⟨(algebraMap k (End (𝟙_ D))).injective, fun x => ?_⟩
        obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : End (𝟙_ D)) one_ne_zero).1 h1 x
        exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩ }

omit [Abelian D] [MonoidalPreadditive D] [BraidedCategory D] in
/-- The tensor product of two powers is a power. -/
theorem nonempty_tensorPow_add (V : D) (a b : ℕ) :
    Nonempty (BraidRep.tensorPow V a ⊗ BraidRep.tensorPow V b ≅ BraidRep.tensorPow V (a + b)) :=
  ⟨((lpowTensorPowIso V a).symm ⊗ᵢ (lpowTensorPowIso V b).symm) ≪≫ lpowAdd V a b ≪≫
    lpowTensorPowIso V (a + b)⟩

/-- **The parity.** A simple summand of the `n`th power has degree `n mod 2`. -/
theorem exists_parity [IsSemisimple D] (h : IsKauffmanQuotient k V z r d) :
    ∃ γ : Grading (Multiplicative (ZMod 2)) D, γ.component (Multiplicative.ofAdd 1) V ∧
      ∀ (W : D) (n : ℕ), Simple W → Nontrivial (W ⟶ BraidRep.tensorPow V n) →
        γ.component (Multiplicative.ofAdd (n : ZMod 2)) W := by
  classical
  let P : Multiplicative (ZMod 2) → ObjectProperty D := fun g Y =>
    ∀ n : ℕ, Multiplicative.ofAdd (n : ZMod 2) ≠ g → ∀ f : BraidRep.tensorPow V n ⟶ Y, f = 0
  have hpow : ∀ m : ℕ, P (Multiplicative.ofAdd (m : ZMod 2)) (BraidRep.tensorPow V m) :=
    fun m n hne f => h.eq_zero_of_not_modEq (fun e => hne (congrArg Multiplicative.ofAdd
      ((ZMod.natCast_eq_natCast_iff _ _ 2).2 e))) f
  have hret : ∀ {g} {Y Z : D}, Retract Y Z → P g Z → P g Y := fun {g Y Z} R hZ n hne f => by
    rw [← Category.comp_id f, ← R.retract, ← Category.assoc, hZ n hne (f ≫ R.i), zero_comp]
  have hdec : ∀ {g} {Y : D}, P g Y → ∀ {l : ℕ} (e : Fin l → ℕ)
      (ι : ∀ j, Y ⟶ BraidRep.tensorPow V (e j)) (π : ∀ j, BraidRep.tensorPow V (e j) ⟶ Y),
      ∀ j, Multiplicative.ofAdd (e j : ZMod 2) ≠ g → π j = 0 :=
    fun hY _ e _ π j hne => hY (e j) hne (π j)
  have htens : ∀ {g g' : Multiplicative (ZMod 2)} {Y Z : D}, P g Y → P g' Z →
      P (g * g') (Y ⊗ Z) := by
    intro g g' Y Z hY hZ n hne f
    obtain ⟨l, e, ι, π, hYs⟩ := h.exists_retract Y
    obtain ⟨l', e', ι', π', hZs⟩ := h.exists_retract Z
    rw [← Category.comp_id f, ← id_tensorHom_id, ← hYs, ← hZs, sum_tensor, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [tensor_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hg : Multiplicative.ofAdd (e j : ZMod 2) = g
    · by_cases hg' : Multiplicative.ofAdd (e' j' : ZMod 2) = g'
      · obtain ⟨φ⟩ := nonempty_tensorPow_add V (e j) (e' j')
        have h0 : f ≫ (ι j ⊗ₘ ι' j') = 0 := by
          rw [← cancel_mono φ.hom, zero_comp]
          refine h.eq_zero_of_not_modEq (fun hmod => hne ?_) _
          rw [← hg, ← hg', ← ofAdd_add, ← Nat.cast_add]
          exact congrArg Multiplicative.ofAdd ((ZMod.natCast_eq_natCast_iff _ _ 2).2 hmod)
        rw [← tensorHom_comp_tensorHom, ← Category.assoc, h0, zero_comp]
      · rw [hdec hZ e' ι' π' j' hg', comp_zero, MonoidalPreadditive.tensor_zero, comp_zero]
    · rw [hdec hY e ι π j hg, comp_zero, MonoidalPreadditive.zero_tensor, comp_zero]
  refine ⟨Grading.ofTensorAdditive P htens ?_ ?_ ?_, ?_, ?_⟩
  · intro g g' hne Y Z hY hZ f
    obtain ⟨l, e, ι, π, hYs⟩ := h.exists_retract Y
    rw [← Category.id_comp f, ← hYs, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hg : Multiplicative.ofAdd (e j : ZMod 2) = g
    · rw [Category.assoc, hZ (e j) (hg ▸ hne) (π j ≫ f), comp_zero]
    · rw [hdec hY e ι π j hg, comp_zero, zero_comp]
  · intro Y
    obtain ⟨n, S, b, hS, hb, he⟩ := IsSemisimple.isSemisimpleObject Y
    choose m hm using fun i => (have := hS i; h.exists_retract_tensorPow (S i))
    exact ⟨n, fun i => Multiplicative.ofAdd (m i : ZMod 2), S, b,
      fun i => hret (hm i).some (hpow (m i)), hb, he⟩
  · intro g n Y b hb hY m hne f
    rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Category.assoc, hY i m hne (f ≫ b.π i), zero_comp]
  · refine hret (Retract.ofIso (ρ_ V).symm) ?_
    simpa using hpow 1
  · intro W n hW hne
    obtain ⟨m, ⟨R⟩⟩ := h.exists_retract_tensorPow W
    obtain ⟨f, hf⟩ := exists_ne (0 : W ⟶ BraidRep.tensorPow V n)
    have hmn : m ≡ n [MOD 2] := by
      by_contra hmn
      refine hf ?_
      rw [← Category.id_comp f, ← R.retract, Category.assoc, h.eq_zero_of_not_modEq hmn (R.r ≫ f),
        comp_zero]
    rw [← (ZMod.natCast_eq_natCast_iff _ _ 2).2 hmn]
    exact hret R (hpow m)

end TubaWenzl.IsKauffmanQuotient
