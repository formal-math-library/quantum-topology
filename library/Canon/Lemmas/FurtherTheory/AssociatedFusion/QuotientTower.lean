/-
The power tower of a quotient of the Kauffman skein category.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusion.Closing
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.TensorCat.Dual.ProductExistence

/-!
# The power tower of a Kauffman quotient

Let an object `V` make a semisimple braided category a quotient of the Kauffman skein category.

* `FurtherTheory.AssociatedFusion.exists_powerTower`: the endomorphisms of the powers of `V` form a
  power tower that is reached by its generators and whose trace kills no nonzero right ideal.
* `FurtherTheory.AssociatedFusion.isTensor_of_quotient`: the category is a tensor category.
* `FurtherTheory.AssociatedFusion.exists_retract_lpow`: every simple object is a retract of a power
  of `V`.
* `FurtherTheory.AssociatedFusion.lpow_eq_zero`: powers of different parity have no morphisms
  between them.
-/

namespace FurtherTheory.AssociatedFusion

open CategoryTheory CategoryTheory.Limits KazhdanWenzl MonoidalCategory TensorCat TubaWenzl

universe w v u

/-- The braiding of the generator satisfies the relations of the Kauffman polynomial. -/
theorem crossingData_of_skein {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [BraidedCategory D] {V : D} {q r d : k} (p : ExactPairing V V) (hq : q ≠ 0) (hr : r ≠ 0)
    (hrel : r - r⁻¹ = (q - q⁻¹) * (d - 1))
    (hsk : (β_ V V).hom - (β_ V V).inv =
      (q - q⁻¹) • (𝟙 (V ⊗ V) - p.evaluation' ≫ p.coevaluation'))
    (hk1 : p.coevaluation' ≫ (β_ V V).hom = r⁻¹ • p.coevaluation')
    (hk2 : (β_ V V).hom ≫ p.evaluation' = r⁻¹ • p.evaluation')
    (hloop : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ D)) :
    SelfDual.CrossingData (k := k) V q (-q⁻¹) r⁻¹ d where
  mu_ne_zero := inv_ne_zero hr
  mul_sq_eq_one := by rw [mul_neg, mul_inv_cancel₀ hq]; norm_num
  loop := hloop
  loop_relation := by
    linear_combination r⁻¹ * hrel + (1 - r⁻¹ * (q - q⁻¹) * d) * mul_inv_cancel₀ hq -
      mul_inv_cancel₀ hr
  coev_braiding := hk1
  braiding_ev := hk2
  quadratic := by
    have h := congrArg ((β_ V V).hom ≫ ·) hsk
    simp only [Preadditive.comp_sub, Iso.hom_inv_id, Linear.comp_smul, Category.comp_id,
      reassoc_of% hk2, Linear.smul_comp] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    show (q - q⁻¹) • ((β_ V V).hom - r⁻¹ • (p.evaluation' ≫ p.coevaluation')) + 𝟙 (V ⊗ V) =
      (q + -q⁻¹) • (β_ V V).hom - (q * -q⁻¹) • 𝟙 (V ⊗ V) +
        (r⁻¹ * (q * -q⁻¹) * (q + -q⁻¹)) • (p.evaluation' ≫ p.coevaluation')
    match_scalars
    all_goals field_simp
    all_goals ring

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {V : D} {z r d q : k}

/-- Powers of different parity have no morphisms between them. -/
theorem lpow_eq_zero (h : IsKauffmanQuotient k V z r d) {n m : ℕ} (hnm : ¬ n ≡ m [MOD 2])
    (f : lpow V n ⟶ lpow V m) : f = 0 := by
  obtain ⟨p, -, -, -, -, hspan⟩ := h.exists_pairing_span
  exact eq_zero_of_span (hspan n m) hnm f

/-- Every simple object is a retract of a power of the generator. -/
theorem exists_retract_lpow (h : IsKauffmanQuotient k V z r d) (S : D) [Simple S] :
    ∃ m, Nonempty (Retract S (lpow V m)) := by
  obtain ⟨l, e, ι, π, hsum⟩ := h.exists_retract S
  obtain ⟨j, hj⟩ : ∃ j, ι j ≫ π j ≠ 0 := by
    by_contra! hne
    exact id_nonzero S (by rw [← hsum, Finset.sum_eq_zero fun j _ => hne j])
  have := isIso_of_hom_simple hj
  have R : Retract S (BraidRep.tensorPow V (e j)) :=
    { i := inv (ι j ≫ π j) ≫ ι j, r := π j, retract := by simp }
  exact ⟨e j, ⟨R.trans (Retract.ofIso (lpowTensorPowIso V (e j)).symm)⟩⟩

/-- A Kauffman quotient is rigid. -/
theorem nonempty_rigidCategory_of_quotient (h : IsKauffmanQuotient k V z r d) :
    Nonempty (RigidCategory D) := by
  obtain ⟨p, -⟩ := h.exists_pairing_span
  let := p
  let _ : HasRightDual V := ⟨V⟩
  let _ : HasLeftDual V := ⟨V⟩
  have hpow : ∀ n, Nonempty (HasRightDual (BraidRep.tensorPow V n)) ∧
      Nonempty (HasLeftDual (BraidRep.tensorPow V n)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨⟨inferInstanceAs (HasRightDual (𝟙_ D))⟩, ⟨inferInstanceAs (HasLeftDual (𝟙_ D))⟩⟩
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
theorem finite_hom_of_quotient (h : IsKauffmanQuotient k V z r d)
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

/-- **The tower of a quotient.** Its parameters are those of the quotient times a sign `γ`, its
generators reach every level, and in a semisimple tensor category its trace kills no nonzero right
ideal. -/
theorem exists_powerTower (h : IsKauffmanQuotient k V (q - q⁻¹) r d) (hq : q ≠ 0) (hd : d ≠ 0)
    {γ : k} (hγ : γ ^ 2 = 1) :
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
    crossingData_of_skein p hq h.kink_ne_zero h.loop_relation hsk hk1 hk2 hloop
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by rw [← sq, hγ])
  obtain ⟨γ, rfl⟩ : ∃ u : kˣ, (u : k) = γ := ⟨Units.mk0 γ hγ0, rfl⟩
  have hsq : (γ : k) ^ 2 = -(q * -q⁻¹) := by
    rw [mul_neg, neg_neg, mul_inv_cancel₀ hq, hγ]
  have hT := cd.isPowerTower_tower hd hsq
  refine ⟨cd.param hd hsq, p, cd.tower hd hsq, ?_, ?_, ?_, hT, hspan,
    genHom_surjective_of_span hT γ.ne_zero fun n => hspan n n,
    cd.trace_tower_nondegenerate hd hsq⟩
  · simp [SelfDual.CrossingData.param, hγi, mul_comm]
  · simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam]
  · simp [SelfDual.CrossingData.param, hγ]

/-- **A semisimple quotient is a tensor category.** -/
theorem isTensor_of_quotient [IsSemisimple D] (h : IsKauffmanQuotient k V (q - q⁻¹) r d)
    (hq : q ≠ 0) (hd : d ≠ 0) : IsTensor k D := by
  obtain ⟨P, p, T, -, -, -, hT, hspan, -, -⟩ := exists_powerTower h hq hd (one_pow 2)
  have := Abelian.hasFiniteBiproducts (C := D)
  exact
    { abelian := ⟨‹Abelian D›, rfl⟩
      finite_hom := finite_hom_of_quotient h (finite_hom_of_span hT one_ne_zero hspan)
      hasFiniteLength := fun X => (IsSemisimple.isSemisimpleObject X).hasFiniteLength
      rigid := nonempty_rigidCategory_of_quotient h
      monoidalPreadditiveB := ‹MonoidalPreadditive D›
      monoidalLinear := ‹MonoidalLinear k D›
      unit_end := by
        have h1 : Module.finrank k (End (𝟙_ D)) = 1 := h.finrank_unit
        have : Nontrivial (End (𝟙_ D)) := Module.nontrivial_of_finrank_eq_succ h1
        refine ⟨(algebraMap k (End (𝟙_ D))).injective, fun x => ?_⟩
        obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : End (𝟙_ D)) one_ne_zero).1 h1 x
        exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one]; exact ha⟩ }

end FurtherTheory.AssociatedFusion
