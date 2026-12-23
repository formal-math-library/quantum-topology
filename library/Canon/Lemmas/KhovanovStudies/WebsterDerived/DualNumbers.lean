/-
The dual numbers as a block: resolutions in C↑ and a periodic resolution of the trivial module.
-/
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.Homology.ZeroDifferential
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The block of the dual numbers

With one red strand of weight two and one black strand the block of `T^λ` is `k[y]/(y²)`, the
dot `y` of degree `2 d_i`. Every module that vanishes up to `m` has a minimal free cover whose
kernel vanishes up to `m + 2 d_i`, so the block has resolutions in `C↑`; the trivial module has the
resolution by one free module in each homological degree `≤ 0`, with the differentials `y`.

## Main results

* `KhovanovStudies.WebsterDerived.hasUpperResolutions_dual`: the block has resolutions in `C↑`.
* `KhovanovStudies.WebsterDerived.scaledQuasiIso_augmentation`: the periodic resolution resolves the
  trivial module.
-/

universe u

open CategoryTheory Limits MulOpposite

noncomputable section

namespace KhovanovStudies.WebsterDerived

open KLR KLR.CupCap KLR.TensorProductAlgebra QuantumGroup FoamCat.Webster GradedModuleCatB
open FloerLinks.Webster (IsLow HasUpperResolutions)

variable {I : Type u} (C : CartanDatum I) {k : Type u} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)

/-- The block `T^λ` of the dual numbers. -/
abbrev DualBlock {k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    (lam : Fin 1 → I → ℕ) (i : I) : Type u :=
  TensorProductAlgebra Q lam ({i} : Multiset I)

/-- The degree of the dot, in units of `1 / D`. -/
def dotDegree : ℤ := 2 * symmetrizer C D i

omit [Fact (IsParameterPolynomials C Q)] in
/-- The dot has degree at least `D`. -/
theorem le_dotDegree : (D : ℤ) ≤ dotDegree C D i := by
  have := C.d_pos i
  unfold dotDegree symmetrizer
  nlinarith

/-- The dot has nonzero degree. -/
theorem dotDegree_pos [NeZero D] : 0 < dotDegree C D i :=
  lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_neZero D) (le_dotDegree C D i)

section Algebra

omit [Fact (IsParameterPolynomials C Q)]

include hlam in
/-- The square of the dot is zero. -/
theorem dot_mul_dot : (oneDot Q lam i : DualBlock Q lam i) * oneDot Q lam i = 0 := by
  rw [← pow_two, ← hlam]
  exact oneDot_pow Q lam i

/-- The constant term of a scalar. -/
theorem dualTrace_algebraMap (r : k) :
    dualTrace Q lam i hlam (algebraMap k (DualBlock Q lam i) r) = r := by
  show TrivSqZeroExt.fst (dualRep Q lam i hlam (algebraMap k (DualBlock Q lam i) r)) = r
  rw [AlgHom.commutes]
  rfl

/-- The dot on the dual numbers. -/
theorem dualRep_oneDot :
    dualRep Q lam i hlam (oneDot Q lam i : DualBlock Q lam i) = DualNumber.eps := by
  rw [oneDot, dualRep_dot Q lam i hlam _ rfl]

/-- The constant term of the dot. -/
theorem dualTrace_dot : dualTrace Q lam i hlam (oneDot Q lam i : DualBlock Q lam i) = 0 := by
  show TrivSqZeroExt.fst (dualRep Q lam i hlam (oneDot Q lam i : DualBlock Q lam i)) = 0
  rw [dualRep_oneDot, DualNumber.fst_eps]

/-- Every element is a constant and a multiple of the dot. -/
theorem exists_eq_add (a : DualBlock Q lam i) :
    ∃ c : k, a =
      algebraMap k (DualBlock Q lam i) (dualTrace Q lam i hlam a) + c • (oneDot Q lam i : DualBlock Q lam i) := by
  let b := (dotBasis Q lam i).reindex (finCongr hlam)
  have hb : ∀ j : Fin 2, b j = (oneDot Q lam i : DualBlock Q lam i) ^ (j : ℕ) := fun j => by
    rw [Module.Basis.reindex_apply, dotBasis_apply]
    rfl
  have ha : a =
      algebraMap k (DualBlock Q lam i) (b.repr a 0) + b.repr a 1 • (oneDot Q lam i : DualBlock Q lam i) := by
    conv_lhs => rw [← b.sum_repr a]
    rw [Fin.sum_univ_two, hb, hb, Algebra.algebraMap_eq_smul_one]
    simp
  have h0 : dualTrace Q lam i hlam a = b.repr a 0 := by
    conv_lhs => rw [ha, map_add, dualTrace_algebraMap Q lam i hlam, Algebra.smul_def, map_mul,
      dualTrace_dot Q lam i hlam, mul_zero, add_zero]
  exact ⟨b.repr a 1, by rw [h0]; exact ha⟩

include hlam in
/-- The dot is central. -/
theorem mul_dot_comm (a : DualBlock Q lam i) : a * oneDot Q lam i = (oneDot Q lam i) * a := by
  obtain ⟨c, hc⟩ := exists_eq_add Q lam i hlam a
  rw [hc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Algebra.commutes]

/-- An element killed by the dot has constant term zero. -/
theorem dualTrace_eq_zero_of_mul_dot {a : DualBlock Q lam i} (h : a * oneDot Q lam i = 0) :
    dualTrace Q lam i hlam a = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_add Q lam i hlam a
  rw [hc, add_mul, smul_mul_assoc, dot_mul_dot Q lam i hlam, smul_zero, add_zero] at h
  have h' := congrArg (fun z => TrivSqZeroExt.snd (dualRep Q lam i hlam z)) h
  simpa [dualRep_oneDot, TrivSqZeroExt.algebraMap_eq_inl] using h'

/-- An element with constant term zero is a multiple of the dot. -/
theorem exists_mul_dot_of_dualTrace_eq_zero {a : DualBlock Q lam i}
    (h : dualTrace Q lam i hlam a = 0) :
    ∃ b : (DualBlock Q lam i), b * oneDot Q lam i = a := by
  obtain ⟨c, hc⟩ := exists_eq_add Q lam i hlam a
  refine ⟨algebraMap k (DualBlock Q lam i) c, ?_⟩
  rw [hc, h, map_zero, zero_add, Algebra.smul_def]

/-- The reflection fixes the dot. -/
theorem flipHom_dot : unop (flipHom Q lam (oneDot Q lam i : DualBlock Q lam i)) =
    (oneDot Q lam i : DualBlock Q lam i) := by
  rw [oneDot, ← flip_apply, flip_mk, StendhalAlgebra.flip_dot]

end Algebra

omit [Fact (IsParameterPolynomials C Q)] in
/-- The dot is homogeneous of degree `2 d_i`. -/
theorem dot_mem_grading :
    (oneDot Q lam i : DualBlock Q lam i) ∈
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
      (dotDegree C D i) := by
  simpa [dotDegree] using oneDot_pow_mem_grading Q lam i (form C D) (symmetrizer C D) 1

omit [Fact (IsParameterPolynomials C Q)] in
include hlam in
/-- A nonzero homogeneous element is a constant or has the degree of the dot. -/
theorem eq_zero_or_eq_dotDegree {n : ℤ} {a : DualBlock Q lam i}
    (ha : a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I) n)
    (h0 : a ≠ 0) : n = 0 ∨ n = dotDegree C D i := by
  by_contra hn
  rw [not_or] at hn
  have h := dualRep_mem_dualGrading Q lam i hlam (form C D) (symmetrizer C D) ha
  obtain ⟨c, hc⟩ := exists_eq_add Q lam i hlam a
  have h1 : dualTrace Q lam i hlam a = 0 := h.1 hn.1
  rw [h1, map_zero, zero_add] at hc
  have h2 := h.2 hn.2
  rw [hc] at h2
  simp only [map_smul, dualRep_oneDot, TrivSqZeroExt.snd_smul, DualNumber.snd_eps,
    smul_eq_mul, mul_one] at h2
  exact h0 (by rw [hc, h2, zero_smul])

omit [Fact (IsParameterPolynomials C Q)] in
/-- A homogeneous element of degree `0` is a constant. -/
theorem eq_algebraMap_of_mem_zero [NeZero D] {a : DualBlock Q lam i}
    (ha : a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
      0) : a = algebraMap k (DualBlock Q lam i) (dualTrace Q lam i hlam a) := by
  obtain ⟨c, hc⟩ := exists_eq_add Q lam i hlam a
  have h := (dualRep_mem_dualGrading Q lam i hlam (form C D) (symmetrizer C D) ha).2
    (dotDegree_pos C D i).ne
  rw [hc] at h
  simp only [map_add, map_smul, dualRep_oneDot, AlgHom.commutes, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_smul,
    DualNumber.snd_eps, smul_eq_mul, mul_one, zero_add] at h
  conv_lhs => rw [hc, h, zero_smul, add_zero]

/-! ### Minimal covers -/

section Covers

variable [NeZero D]

include hlam in
/-- A module that vanishes up to `m` is covered by a projective one vanishing up to `m` with a
kernel that vanishes up to `m + D`. -/
theorem exists_minimal_cover (m : ℤ) (M : Mod C Q D lam ({i} : Multiset I))
    (hM : IsLow C Q D lam _ m M) :
    ∃ (P : Mod C Q D lam ({i} : Multiset I)) (π : P ⟶ M), Projective P ∧
      IsLow C Q D lam _ m P ∧ Epi π ∧ IsLow C Q D lam _ (m + D) (kernel π) := by
  classical
  let 𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
  let Gen : ℕ → Prop := fun t => ∃ (d : Fin t → ℤ) (x : Fin t → M.obj), (∀ a, m < d a) ∧
    (∀ a, x a ∈ M.obj.deg (d a)) ∧ Submodule.span (DualBlock Q lam i) (Set.range x) = ⊤
  have hex : ∃ t, Gen t := by
    have hfin : Module.Finite (DualBlock Q lam i) M.obj :=
      (FloerLinks.Webster.finiteModules_iff_finite C Q D lam _ _).1 M.2
    have hspan : Submodule.span (DualBlock Q lam i)
        {x : M.obj | ∃ j, m < j ∧ x ∈ M.obj.deg j} = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.obj.isInternal x
      rw [← hs]
      refine sum_mem fun j _ => ?_
      have hj := GradedModule.component_mem M.obj.isInternal j x
      rcases lt_or_ge m j with hlt | hle
      · exact Submodule.subset_span ⟨j, hlt, hj⟩
      · rw [hM j hle, AddSubgroup.mem_bot] at hj
        rw [hj]
        exact zero_mem _
    obtain ⟨t, htsub, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
      (hspan ▸ hfin.fg_top)
    choose d hd hx using fun a => htsub (t.equivFin.symm a).2
    refine ⟨t.card, d, fun a => (t.equivFin.symm a : M.obj), hd, hx, ?_⟩
    rw [← hspan, ht]
    congr 1
    ext z
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (t.equivFin.symm a).2,
      fun hz => ⟨t.equivFin ⟨z, hz⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩⟩
  obtain ⟨d, x, hd, hx, hspan⟩ := Nat.find_spec hex
  have hfree : Module.Finite (DualBlock Q lam i) (free 𝒜 d) :=
    (inferInstance : Module.Finite (DualBlock Q lam i) (Fin (Nat.find hex) → DualBlock Q lam i))
  let P : Mod C Q D lam ({i} : Multiset I) :=
    ⟨free 𝒜 d, (FloerLinks.Webster.finiteModules_iff_finite C Q D lam _ _).2 hfree⟩
  let f : P.obj ⟶ M.obj := GradedModuleCatB.ofLinearMap
    (Fintype.linearCombination (DualBlock Q lam i) x)
    fun j g hg => by
      change (∑ a, (show Fin (Nat.find hex) → (DualBlock Q lam i) from g) a • x a) ∈ _
      exact sum_mem fun a _ => by
        have h := M.obj.smul_mem (GradedModuleCatB.mem_free_deg.1 hg a) (hx a)
        rwa [sub_add_cancel] at h
  have hP : Module.Projective (DualBlock Q lam i) P.obj :=
    (inferInstance : Module.Projective (DualBlock Q lam i) (Fin (Nat.find hex) → DualBlock Q lam i))
  let π : P ⟶ M := ObjectProperty.homMk f
  refine ⟨P, π, (FloerLinks.Webster.projective_mod_iff C Q D lam _ P).2 hP, ?_,
    GradedModuleCatB.epi_of_surjective π fun z => ?_, ?_⟩
  · refine fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun g hg => funext fun a => ?_
    by_contra h0
    have := eq_zero_or_eq_dotDegree C Q D lam i hlam (GradedModuleCatB.mem_free_deg.1 hg a) h0
    have := hd a
    have := dotDegree_pos C D i
    omega
  · have hz : z ∈ Submodule.span (DualBlock Q lam i) (Set.range x) := hspan ▸ Submodule.mem_top
    rwa [Submodule.mem_span_range_iff_exists_fun] at hz
  refine fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  have hinj : Function.Injective (kernel.ι π).hom.1 := by
    have := FloerLinks.Webster.preservesHomology_forget C Q D lam ({i} : Multiset I)
    exact (ModuleCat.mono_iff_injective
      ((FMod.forget (form C D) (symmetrizer C D) Q lam _).map (kernel.ι π))).1 inferInstance
  refine hinj ?_
  rw [map_zero]
  let g : Fin (Nat.find hex) → (DualBlock Q lam i) := (kernel.ι π).hom.1 z
  have hg : ∀ a, g a ∈ 𝒜 (j - d a) := GradedModuleCatB.mem_free_deg.1 ((kernel.ι π).hom.2 j z hz)
  have hsum : ∑ a, g a • x a = 0 :=
    congrArg (fun q : kernel π ⟶ M => q.hom.1 z) (kernel.condition π)
  refine funext fun a => ?_
  show g a = 0
  by_contra h0
  rcases eq_zero_or_eq_dotDegree C Q D lam i hlam (hg a) h0 with h | h
  · -- a constant coefficient removes a generator
    have ha := eq_algebraMap_of_mem_zero C Q D lam i hlam (h ▸ hg a)
    have hc : dualTrace Q lam i hlam (g a) ≠ 0 := fun hc => h0 (by rw [ha, hc, map_zero])
    have hxa : x a ∈ Submodule.span (DualBlock Q lam i) (x '' {b | b ≠ a}) := by
      have h1 : g a • x a = -∑ b ∈ Finset.univ.erase a, g b • x b := by
        rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ (fun b => g b • x b)
          (Finset.mem_univ a)]
        exact hsum
      have h2 : g a • x a ∈ Submodule.span (DualBlock Q lam i) (x '' {b | b ≠ a}) := by
        rw [h1]
        exact neg_mem (sum_mem fun b hb => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨b, Finset.ne_of_mem_erase hb, rfl⟩))
      have h3 := Submodule.smul_mem _
        (algebraMap k (DualBlock Q lam i) (dualTrace Q lam i hlam (g a))⁻¹) h2
      rwa [ha, ← mul_smul, ← map_mul, dualTrace_algebraMap, inv_mul_cancel₀ hc, map_one,
        one_smul] at h3
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fin.pos a))
    let e : Fin t → Fin (Nat.find hex) :=
      fun b => (finCongr ht).symm ((finCongr ht a).succAbove b)
    refine Nat.find_min hex (show t < Nat.find hex by omega)
      ⟨d ∘ e, x ∘ e, fun b => hd _, fun b => hx _, eq_top_iff.2 ?_⟩
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have himage : x '' {b | b ≠ a} ⊆ Set.range (x ∘ e) := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq
        (show finCongr ht b ≠ finCongr ht a from fun h => hb ((finCongr ht).injective h))
      exact ⟨c, by simp only [Function.comp_apply, e, hc, Equiv.symm_apply_apply]⟩
    by_cases hb : b = a
    · exact hb ▸ Submodule.span_mono himage hxa
    · exact Submodule.subset_span (himage ⟨b, hb, rfl⟩)
  · have := hd a
    have := le_dotDegree C D i
    omega

include hlam in
/-- **The dual numbers have resolutions in `C↑`.** -/
theorem hasUpperResolutions_dual : HasUpperResolutions C Q D lam ({i} : Multiset I) :=
  ⟨0, fun m M hM => ⟨fun n X => IsLow C Q D lam _ n X, by rwa [sub_zero],
    fun n Y hY => exists_minimal_cover C Q D lam i hlam n Y hY⟩⟩

end Covers

/-! ### The periodic resolution -/

/-- One generator in each homological degree `≤ 0`. -/
def generatorCount (n : ℤ) : ℕ := if n ≤ 0 then 1 else 0

/-- The free module in homological degree `n`, its generator in degree `-2 d_i n`. -/
def periodicTerm (n : ℤ) : Mod C Q D lam ({i} : Multiset I) :=
  ⟨free (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I))
      (fun _ : Fin (generatorCount n) => -(dotDegree C D i * n)),
    (FloerLinks.Webster.finiteModules_iff_finite C Q D lam _ _).2
      (inferInstance : Module.Finite (DualBlock Q lam i)
        (Fin (generatorCount n) → DualBlock Q lam i))⟩

/-- The sum of the coordinates times the dot, at every coordinate. -/
def dotMap (a b : ℕ) :
    (Fin a → DualBlock Q lam i) →ₗ[DualBlock Q lam i] (Fin b → DualBlock Q lam i) where
  toFun f := fun _ => (∑ c, f c) * oneDot Q lam i
  map_add' f g := funext fun _ => by simp [Finset.sum_add_distrib, add_mul]
  map_smul' c f := funext fun _ =>
    (congrArg (· * oneDot Q lam i) (Finset.mul_sum _ _ _).symm).trans (mul_assoc c _ _)

include hlam in
/-- Two such maps compose to zero. -/
theorem dotMap_dotMap (a b c : ℕ) (f : Fin a → DualBlock Q lam i) :
    dotMap Q lam i b c (dotMap Q lam i a b f) = 0 := by
  funext _
  show (∑ _d : Fin b, (∑ e, f e) * oneDot Q lam i) * oneDot Q lam i = (0 : DualBlock Q lam i)
  simp [mul_assoc, dot_mul_dot Q lam i hlam]

/-- Multiplication by the dot, from one homological degree to the next. -/
def periodicMap (p q : ℤ) (hpq : p + 1 = q) :
    periodicTerm C Q D lam i p ⟶ periodicTerm C Q D lam i q :=
  ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    (dotMap Q lam i (generatorCount p) (generatorCount q))
    fun j f hf _ => by
      have h : (∑ a, (show Fin (generatorCount p) → (DualBlock Q lam i) from f) a) ∈
          TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
            (j - -(dotDegree C D i * p)) :=
        Submodule.sum_mem _ fun a _ => GradedModuleCatB.mem_free_deg.1 hf a
      have h' := SetLike.mul_mem_graded h (dot_mem_grading C Q D lam i)
      rw [show j - -(dotDegree C D i * p) + dotDegree C D i =
        j - -(dotDegree C D i * q) by rw [← hpq]; ring] at h'
      exact h')

/-- The periodic resolution of the trivial module, as a complex. -/
def periodicComplex : CochainComplex (Mod C Q D lam ({i} : Multiset I)) ℤ where
  X := periodicTerm C Q D lam i
  d p q := if h : p + 1 = q then periodicMap C Q D lam i p q h else 0
  shape p q h := dif_neg h
  d_comp_d' p q r hpq hqr := by
    rw [dif_pos (show p + 1 = q from hpq), dif_pos (show q + 1 = r from hqr)]
    exact ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun f =>
      dotMap_dotMap Q lam i hlam _ _ _ f)

/-- The differential of the periodic complex multiplies by the dot. -/
theorem periodicComplex_d {p q : ℤ} (h : p + 1 = q)
    (f : Fin (generatorCount p) → DualBlock Q lam i) :
    ((periodicComplex C Q D lam i hlam).d p q).hom.1 f =
      dotMap Q lam i (generatorCount p) (generatorCount q) f :=
  congrArg (fun φ : periodicTerm C Q D lam i p ⟶ periodicTerm C Q D lam i q => φ.hom.1 f)
    (dif_pos h : (periodicComplex C Q D lam i hlam).d p q = periodicMap C Q D lam i p q h)

/-- An element of a term of the periodic complex above degree zero is zero. -/
theorem periodicTerm_subsingleton {n : ℤ} (hn : 0 < n) :
    Subsingleton (periodicTerm C Q D lam i n).obj := by
  have : IsEmpty (Fin (generatorCount n)) := by
    rw [generatorCount, if_neg (by omega)]
    exact Fin.isEmpty
  exact (inferInstance : Subsingleton (Fin (generatorCount n) → DualBlock Q lam i))

include hlam in
/-- The periodic complex lies in `C↑`. -/
theorem scaledComplexes_periodic :
    scaledComplexes C Q D lam ({i} : Multiset I) (periodicComplex C Q D lam i hlam) := by
  refine ⟨-1, 1, fun n j h => (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => ?_⟩
  rcases le_or_gt n 0 with hn | hn
  · refine funext fun a => ?_
    by_contra h0
    have h1 := eq_zero_or_eq_dotDegree C Q D lam i hlam (GradedModuleCatB.mem_free_deg.1 hf a) h0
    have h2 := le_dotDegree C D i
    rcases h with h | h
    · omega
    · rcases h1 with h1 | h1 <;> nlinarith
  · exact @Subsingleton.elim _ (periodicTerm_subsingleton C Q D lam i hn) _ _

/-- The periodic resolution, as an object of `C↑`. -/
def periodicCplx : Cplx C Q D lam ({i} : Multiset I) :=
  ⟨periodicComplex C Q D lam i hlam, scaledComplexes_periodic C Q D lam i hlam⟩

/-- The terms of the periodic resolution are projective. -/
theorem isProjectiveCplx_periodic :
    FloerLinks.Webster.IsProjectiveCplx (periodicCplx C Q D lam i hlam) := fun n =>
  (FloerLinks.Webster.projective_mod_iff C Q D lam _ _).2
    (inferInstance : Module.Projective (DualBlock Q lam i)
      (Fin (generatorCount n) → DualBlock Q lam i))

/-- The trivial module in homological degree `0`. -/
def trivialComplex : CochainComplex (Mod C Q D lam ({i} : Multiset I)) ℤ :=
  CochainComplex.zeroDiff fun n : ℤ =>
    if n = 0 then trivialOne (form C D) (symmetrizer C D) Q lam i hlam else fdZero k _

/-- The sum of the coordinates. -/
def coordSum (a : ℕ) : (Fin a → DualBlock Q lam i) →ₗ[DualBlock Q lam i] (DualBlock Q lam i) where
  toFun f := ∑ b, f b
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm

/-- The augmentation of the generator in degree `0`. -/
def augmentationZero :
    periodicTerm C Q D lam i 0 ⟶ trivialOne (form C D) (symmetrizer C D) Q lam i hlam :=
  ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    ((trivialModuleπ (form C D) (symmetrizer C D) Q lam i hlam).comp
      (coordSum Q lam i (generatorCount 0)))
    fun j f hf => by
      show trivialModuleπ (form C D) (symmetrizer C D) Q lam i hlam (∑ a, f a) ∈ _
      have h : (∑ a, (show Fin (generatorCount 0) → (DualBlock Q lam i) from f) a) ∈
          TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
            j :=
        Submodule.sum_mem _ fun a _ => by simpa using GradedModuleCatB.mem_free_deg.1 hf a
      rcases eq_or_ne j 0 with rfl | hj
      · exact GradedModule.mem_concentratedAt_self (G := k) 0 _
      · refine (GradedModule.mem_concentratedAt_of_ne hj).2 ?_
        exact (trivialModuleπ_apply (form C D) (symmetrizer C D) Q lam i hlam _).trans
          (dualTrace_eq_zero_of_mem_grading (form C D) (symmetrizer C D) Q lam i hlam hj h))

/-- The augmentation, as a map of complexes. -/
def augmentation : periodicComplex C Q D lam i hlam ⟶ trivialComplex C Q D lam i hlam where
  f n := if h : n = 0 then
      eqToHom (congrArg (periodicTerm C Q D lam i) h) ≫ augmentationZero C Q D lam i hlam ≫
        eqToHom (if_pos h).symm
    else 0
  comm' a b hab := by
    refine comp_zero.trans ?_
    by_cases h : b = 0
    · subst h
      obtain rfl : a = -1 := by
        change a + 1 = 0 at hab
        omega
      rw [dif_pos rfl]
      refine Eq.trans ?_ (congrArg (fun z => (periodicComplex C Q D lam i hlam).d (-1) 0 ≫ z)
        (Category.id_comp _)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans zero_comp.symm (congrArg (· ≫ _) ?_)
      symm
      refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun f => ?_)
      refine (congrArg (fun z => (augmentationZero C Q D lam i hlam).hom.1 z)
        (periodicComplex_d C Q D lam i hlam (p := -1) (q := 0) rfl f)).trans ?_
      refine (trivialModuleπ_apply (form C D) (symmetrizer C D) Q lam i hlam _).trans ?_
      show dualTrace Q lam i hlam (∑ _a : Fin (generatorCount 0),
        (∑ c, (show Fin (generatorCount (-1)) → (DualBlock Q lam i) from f) c) * oneDot Q lam i) = 0
      simp [map_mul, dualTrace_dot Q lam i hlam]
    · rw [dif_neg h, comp_zero]

/-- The vector of a term of the periodic complex with the value `a` at every generator. -/
def constTerm (n : ℤ) (a : DualBlock Q lam i) : (periodicTerm C Q D lam i n).obj :=
  (fun _ => a : Fin (generatorCount n) → DualBlock Q lam i)

/-- **The periodic complex resolves the trivial module.** -/
theorem scaledQuasiIso_augmentation (h : scaledComplexes C Q D lam ({i} : Multiset I)
    (trivialComplex C Q D lam i hlam)) :
    scaledQuasiIso C Q D lam ({i} : Multiset I)
      (ObjectProperty.homMk (augmentation C Q D lam i hlam) :
        periodicCplx C Q D lam i hlam ⟶ ⟨trivialComplex C Q D lam i hlam, h⟩) := by
  let Φ := FMod.forget (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
  -- the kernel of a differential below degree zero
  have hker : ∀ n : ℤ, n ≤ 0 →
      ∀ f : Fin (generatorCount n) → (DualBlock Q lam i), ∑ a, f a = 0 → f = 0 := by
    intro n hn f hf
    have : Subsingleton (Fin (generatorCount n)) := by
      rw [generatorCount, if_pos hn]
      infer_instance
    funext a
    exact (Fintype.sum_subsingleton f a).symm.trans hf
  have hsum : ∀ n : ℤ, n ≤ 0 → ∀ (a : DualBlock Q lam i), ∑ _b : Fin (generatorCount n), a = a := by
    intro n hn a
    rw [Finset.sum_const, Finset.card_fin, generatorCount, if_pos hn, one_smul]
  refine ⟨fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros']
    rotate_left
    · show Φ.map ((periodicComplex C Q D lam i hlam).d 0 1) = 0
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      exact @Subsingleton.elim _ (periodicTerm_subsingleton C Q D lam i Int.zero_lt_one) _ _
    · exact Φ.map_zero _ _
    · exact Φ.map_zero _ _
    refine ⟨?_, ?_⟩
    · rw [ShortComplex.moduleCat_exact_iff]
      intro f hf
      change Fin (generatorCount 0) → (DualBlock Q lam i) at f
      have hf' : dualTrace Q lam i hlam (∑ a, f a) = 0 := by
        refine (trivialModuleπ_apply (form C D) (symmetrizer C D) Q lam i hlam _).symm.trans ?_
        have : trivialModuleπ (form C D) (symmetrizer C D) Q lam i hlam
          ((coordSum Q lam i (generatorCount 0)) f) = 0 := by
          exact hf
        exact this
      obtain ⟨b, hb⟩ := exists_mul_dot_of_dualTrace_eq_zero Q lam i hlam hf'
      refine ⟨constTerm C Q D lam i (-1) b, ?_⟩
      refine (periodicComplex_d C Q D lam i hlam (p := -1) (q := 0) rfl (fun _ => b)).trans ?_
      refine sub_eq_zero.1 (hker _ le_rfl _ ?_)
      show ∑ a, ((∑ _c : Fin (generatorCount (-1)), b) * oneDot Q lam i - f a) = 0
      rw [hsum (-1) (by omega), hb]
      exact (Finset.sum_sub_distrib _ _).trans (sub_eq_zero.2 (hsum 0 le_rfl _))
    · rw [ModuleCat.epi_iff_surjective]
      intro z
      obtain ⟨a, ha⟩ := trivialModuleπ_surjective (form C D) (symmetrizer C D) Q lam i hlam z
      refine ⟨constTerm C Q D lam i 0 a, ?_⟩
      show trivialModuleπ (form C D) (symmetrizer C D) Q lam i hlam
        ((coordSum Q lam i (generatorCount 0)) fun _ => a) = z
      exact (congrArg _ (hsum 0 le_rfl a)).trans ha
  · rw [quasiIsoAt_iff_exactAt']
    swap
    · refine ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.2 ?_)
      show Subsingleton (if n = 0 then trivialOne (form C D) (symmetrizer C D) Q lam i hlam
        else fdZero k _).obj
      rw [if_neg hn]
      exact (inferInstance : Subsingleton PUnit)
    rcases lt_or_gt_of_ne hn with hn | hn
    swap
    · exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.2
        (periodicTerm_subsingleton C Q D lam i hn))
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro f hf
    change Fin (generatorCount n) → (DualBlock Q lam i) at f
    replace hf : dotMap Q lam i (generatorCount n) (generatorCount (n + 1)) f = 0 :=
      (periodicComplex_d C Q D lam i hlam rfl f).symm.trans hf
    have hfirst : Nonempty (Fin (generatorCount (n + 1))) := by
      rw [generatorCount, if_pos (by omega)]
      infer_instance
    have hy : (∑ a, f a) * oneDot Q lam i = 0 :=
      congrFun hf hfirst.some
    obtain ⟨b, hb⟩ := exists_mul_dot_of_dualTrace_eq_zero Q lam i hlam
      (dualTrace_eq_zero_of_mul_dot Q lam i hlam hy)
    refine ⟨constTerm C Q D lam i (n - 1) b, ?_⟩
    refine (periodicComplex_d C Q D lam i hlam (p := n - 1) (q := n) (by omega)
      (fun _ => b)).trans ?_
    refine sub_eq_zero.1 (hker _ hn.le _ ?_)
    show ∑ a, ((∑ _c : Fin (generatorCount (n - 1)), b) * oneDot Q lam i - f a) = 0
    rw [hsum (n - 1) (by omega), hb]
    exact (Finset.sum_sub_distrib _ _).trans (sub_eq_zero.2 (hsum _ hn.le _))

end KhovanovStudies.WebsterDerived

end
