import Canon.Lemmas.QuantumGroup.LusztigIntegralWords
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Relabel
import Canon.QuantumGroup.LusztigCanonicalBasis

/-!
# Lusztig's algebra of a subdatum

Let `ι : J → I` be injective. Lusztig's algebra `f` of a Cartan datum on `I` contains the algebra of
the datum restricted to `J`, with its form, its integral form and its signed basis: it is the part
of `f` in the weights with support in the range of `ι`.

## Main definitions

* `FurtherTheorems.CanonicalBasis.subHom C ι hι`: the inclusion, `θ_j ↦ θ_(ι j)`.

## Main results

* `FurtherTheorems.CanonicalBasis.form_subHom`: the inclusion preserves Lusztig's form.
* `FurtherTheorems.CanonicalBasis.subHom_mem_signedBasis_iff`: it preserves and reflects the signed
  basis.
* `FurtherTheorems.CanonicalBasis.exists_subHom_eq`: its image.
-/

open scoped RatFunc

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB PositivityRoute Function

variable {I J : Type*} (C : CartanDatum I) {ι : J → I} (hι : Injective ι)

/-- The homomorphism of free algebras with `θ_(ι j) ↦ θ_j` and `θ_i ↦ 0` for the other letters. -/
noncomputable def restrictFree (ι : J → I) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) J :=
  FreeAlgebra.lift (RatFunc ℚ) (extend ι (FreeAlgebra.ι (RatFunc ℚ)) 0)

/-- The skew derivation of a letter vanishes on the words without this letter. -/
theorem der_relabelFree_of_notMem {i : I} (hi : i ∉ Set.range ι) (x : FreeAlgebra (RatFunc ℚ) J) :
    LusztigFree.der C i (relabelFree ι x) = 0 := by
  induction x using LusztigFree.induction_word with
  | hw w =>
    rw [relabelFree_word, LusztigFree.der_word]
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [List.map_cons, LusztigFree.derWord, ih, if_neg fun h => hi ⟨j, h⟩, mul_zero, smul_zero,
        add_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hsmul c x hx => rw [map_smul, map_smul, hx, smul_zero]

/-- For Lusztig's forms the restriction to the letters of a subdatum is adjoint to the inclusion. -/
theorem form_relabelFree (x : FreeAlgebra (RatFunc ℚ) I) (y : FreeAlgebra (RatFunc ℚ) J) :
    LusztigFree.form C x (relabelFree ι y) =
      LusztigFree.form (C.comap ι hι) (restrictFree ι x) y := by
  induction x using LusztigFree.induction_word with
  | hw w =>
    induction w generalizing y with
    | nil =>
      rw [LusztigFree.word_nil, map_one (restrictFree ι), LusztigFree.form_one,
        LusztigFree.form_one, ← AlgHom.comp_apply]
      congr 1
      ext j
      simp [relabelFree, FreeAlgebra.algebraMapInv]
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul (restrictFree ι), LusztigFree.form_ι_mul]
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hi
        rw [← relabelFree_der C hι, ih, restrictFree, FreeAlgebra.lift_ι_apply, hι.extend_apply,
          LusztigFree.form_ι_mul]
        rfl
      · rw [der_relabelFree_of_notMem C hi, map_zero, restrictFree, FreeAlgebra.lift_ι_apply,
          extend_apply' _ _ _ hi, Pi.zero_apply, zero_mul, map_zero, LinearMap.zero_apply, mul_zero]
  | hadd x x' hx hx' => rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hx',
      LinearMap.add_apply]
  | hsmul c x hx => rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, hx,
      LinearMap.smul_apply]

variable (ι) in
/-- The inclusion of the algebra `f` of a subdatum, with `θ_j ↦ θ_(ι j)`. -/
noncomputable def subHom : LusztigAlgebraB (C.comap ι hι) →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical (C.comap ι hι)) ((mk C).comp (relabelFree ι))
    fun x hx => (mk_eq_zero_iff C _).2 fun y =>
      (LusztigFree.form_symm C _ _).trans <| (form_relabelFree C hι y x).trans <|
        (LusztigFree.form_symm _ _ _).trans (hx _)

variable (ι) in
/-- The homomorphism onto the algebra `f` of a subdatum that sends the other generators to `0`. -/
noncomputable def restrictHom : LusztigAlgebraB C →ₐ[RatFunc ℚ] LusztigAlgebraB (C.comap ι hι) :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) ((mk (C.comap ι hι)).comp (restrictFree ι))
    fun x hx => (mk_eq_zero_iff _ _).2 fun y => (form_relabelFree C hι x y).symm.trans (hx _)

theorem subHom_mk (x : FreeAlgebra (RatFunc ℚ) J) :
    subHom C ι hι (mk _ x) = mk C (relabelFree ι x) := rfl

theorem restrictHom_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    restrictHom C ι hι (mk _ x) = mk _ (restrictFree ι x) := rfl

theorem subHom_word (w : List J) :
    subHom C ι hι (mk _ (LusztigFree.word w)) = mk C (LusztigFree.word (w.map ι)) := by
  rw [subHom_mk, relabelFree_word]

theorem restrictHom_subHom (x : LusztigAlgebraB (C.comap ι hι)) :
    restrictHom C ι hι (subHom C ι hι x) = x := by
  induction x using induction_on with
  | h x =>
    have h : (restrictFree ι).comp (relabelFree ι) = AlgHom.id (RatFunc ℚ) _ :=
      FreeAlgebra.hom_ext (funext fun j => by simp [restrictFree, relabelFree, hι.extend_apply])
    exact congrArg (mk _) (DFunLike.congr_fun h x)

theorem subHom_injective : Injective (subHom C ι hι) :=
  LeftInverse.injective (restrictHom_subHom C hι)

/-- The inclusion is adjoint to the restriction. -/
theorem form_subHom_right (x : LusztigAlgebraB C) (y : LusztigAlgebraB (C.comap ι hι)) :
    form C x (subHom C ι hι y) = form (C.comap ι hι) (restrictHom C ι hι x) y := by
  induction x using induction_on with
  | h x =>
    induction y using induction_on with
    | h y => exact form_relabelFree C hι x y

/-- **The inclusion preserves Lusztig's form.** -/
theorem form_subHom (x y : LusztigAlgebraB (C.comap ι hι)) :
    form C (subHom C ι hι x) (subHom C ι hι y) = form (C.comap ι hι) x y := by
  rw [form_subHom_right, restrictHom_subHom]

theorem bar_subHom (x : LusztigAlgebraB (C.comap ι hι)) :
    bar C (subHom C ι hι x) = subHom C ι hι (bar _ x) := by
  induction x using induction_on with
  | h x =>
    rw [subHom_mk, bar_mk, bar_mk, subHom_mk]
    congr 1
    induction x using LusztigFree.induction_word with
    | hw w => rw [relabelFree_word, LusztigFree.bar_word, LusztigFree.bar_word, relabelFree_word]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | hsmul c x hx => rw [map_smul, LusztigFree.bar_smul, hx, LusztigFree.bar_smul, map_smul]

/-- A homomorphism that maps the divided powers into the integral form maps the integral form into
it. -/
theorem map_mem_integralForm {C' : CartanDatum J}
    (g : LusztigAlgebraB C →ₐ[RatFunc ℚ] LusztigAlgebraB C')
    (hg : ∀ i n, g (dividedPowerB (genericParameter ℚ ^ C.d i) (theta C i) n) ∈ integralForm C')
    {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) : g x ∈ integralForm C' := by
  have h : integralForm C ≤
      (integralForm C').comap (g.restrictScalars (laurentSubalgebra ℤ ℚ)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, n, rfl⟩
    exact hg i n
  exact h hx

/-- **The inclusion preserves and reflects the integral form.** -/
theorem subHom_mem_integralForm_iff {x : LusztigAlgebraB (C.comap ι hι)} :
    subHom C ι hι x ∈ integralForm C ↔ x ∈ integralForm (C.comap ι hι) := by
  refine ⟨fun h => ?_, map_mem_integralForm _ _ fun j n => ?_⟩
  · rw [← restrictHom_subHom C hι x]
    refine map_mem_integralForm _ _ (fun i n => ?_) h
    rw [map_dividedPower, ← mk_ι, restrictHom_mk, restrictFree, FreeAlgebra.lift_ι_apply]
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [hι.extend_apply]
      exact dividedPower_theta_mem_integralForm (C.comap ι hι) _ j n
    · rw [extend_apply' _ _ _ hi, Pi.zero_apply, map_zero]
      cases n with
      | zero => rw [dividedPower_zero]; exact one_mem _
      | succ n => rw [dividedPowerB, zero_pow n.succ_ne_zero, smul_zero]; exact zero_mem _
  · rw [map_dividedPower, ← mk_ι, subHom_mk, relabelFree, FreeAlgebra.lift_ι_apply]
    exact dividedPower_theta_mem_integralForm C _ (ι j) n

/-- The letters of a word lie in the support of its weight. -/
theorem mem_support_weight {w : List I} {i : I} (hi : i ∈ w) :
    i ∈ (LusztigFree.weight w).support := by
  induction w with
  | nil => simp at hi
  | cons k w ih =>
    rw [LusztigFree.weight_cons, Finsupp.mem_support_iff, Finsupp.add_apply]
    rcases List.mem_cons.1 hi with rfl | hi
    · simp
    · exact fun h => Finsupp.mem_support_iff.1 (ih hi) (Nat.eq_zero_of_add_eq_zero_left h)

/-- **The image of the inclusion** contains the elements of the weights of the subdatum. -/
theorem exists_subHom_eq {ν : I →₀ ℕ} (hν : ∀ i ∈ ν.support, i ∈ Set.range ι)
    {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) : ∃ y, subHom C ι hι y = x := by
  have h : weightSpace C ν ≤ LinearMap.range (subHom C ι hι).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl, rfl⟩
    obtain ⟨w, rfl⟩ : w ∈ Set.range (List.map ι) := by
      rw [Set.range_list_map]
      exact fun i hi => hν i (mem_support_weight hi)
    exact ⟨mk _ (LusztigFree.word w), subHom_word C hι w⟩
  exact h hx

/-- The weight of a relabelled word. -/
theorem weight_map (w : List J) :
    LusztigFree.weight (w.map ι) = (LusztigFree.weight w).mapDomain ι := by
  induction w with
  | nil => simp [LusztigFree.weight_nil]
  | cons j w ih =>
    rw [List.map_cons, LusztigFree.weight_cons, ih, LusztigFree.weight_cons, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]

/-- The inclusion preserves and reflects the elements of one weight. -/
theorem exists_subHom_mem_weightSpace_iff {x : LusztigAlgebraB (C.comap ι hι)} :
    (∃ ν, subHom C ι hι x ∈ weightSpace C ν) ↔ ∃ ν, x ∈ weightSpace (C.comap ι hι) ν := by
  constructor
  · rintro ⟨ν, h⟩
    refine ⟨ν.comapDomain ι hι.injOn, restrictHom_subHom C hι x ▸
      (Submodule.span_le (p := (weightSpace _ _).comap (restrictHom C ι hι).toLinearMap)).2 ?_ h⟩
    rintro _ ⟨w, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
    by_cases hw : ∀ i ∈ w, i ∈ Set.range ι
    · obtain ⟨w, rfl⟩ : w ∈ Set.range (List.map ι) := Set.range_list_map ι ▸ hw
      rw [← subHom_word C hι, restrictHom_subHom, weight_map, Finsupp.comapDomain_mapDomain _ hι]
      exact Submodule.subset_span ⟨w, rfl, rfl⟩
    · push Not at hw
      obtain ⟨i, hi, h⟩ := hw
      rw [restrictHom_mk, LusztigFree.word, map_list_prod, List.prod_eq_zero, map_zero]
      · exact zero_mem _
      · refine List.mem_map.2 ⟨_, List.mem_map_of_mem hi, ?_⟩
        rw [restrictFree, FreeAlgebra.lift_ι_apply, extend_apply' _ _ _ h, Pi.zero_apply]
  · rintro ⟨ν, h⟩
    refine ⟨ν.mapDomain ι,
      (Submodule.span_le (p := (weightSpace _ _).comap (subHom C ι hι).toLinearMap)).2 ?_ h⟩
    rintro _ ⟨w, rfl, rfl⟩
    exact Submodule.subset_span ⟨w.map ι, weight_map w, subHom_word C hι w⟩

/-- **The inclusion preserves and reflects the signed basis.** -/
theorem subHom_mem_signedBasis_iff {x : LusztigAlgebraB (C.comap ι hι)} :
    subHom C ι hι x ∈ signedBasis C ↔ x ∈ signedBasis (C.comap ι hι) := by
  refine and_congr (exists_subHom_mem_weightSpace_iff C hι)
    (and_congr (subHom_mem_integralForm_iff C hι) (and_congr ?_ ?_))
  · rw [bar_subHom, (subHom_injective C hι).eq_iff]
  · simp only [IsAlmostOrthonormal, Set.mem_singleton_iff, forall_eq, form_subHom]

end FurtherTheorems.CanonicalBasis
