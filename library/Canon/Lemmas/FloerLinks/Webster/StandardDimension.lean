/-
Finite projective dimension of the quotients of a standard stratification.
-/
import Canon.Lemmas.FloerLinks.Webster.MinusculeGlobalDimension
import Canon.Lemmas.Stratified.RegularFiltration
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The quotients of a standard stratification have finite projective dimension

In a standard stratification of a ring `A` the layers are projective over the quotients by the
ideals of the chain, so the `i`-th quotient `A / Jᵢ` has projective dimension at most `i` over
`A`, and so has every module that is projective over it, in particular the standard bimodule of
the stratum `i`.

## Main results

* `FloerLinks.Webster.hasProjectiveDimensionLT_quotient_ideal`
* `FloerLinks.Webster.hasProjectiveDimensionLT_standardBimodule`
-/

universe u

open CategoryTheory MulOpposite

noncomputable section

namespace FloerLinks.Webster

variable {A : Type u} [Ring A]

/-- A retract of a module of projective dimension `< n` has projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_retract {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (s : M →ₗ[A] N) (r : N →ₗ[A] M) (h : ∀ x, r (s x) = x) (n : ℕ)
    (hN : HasProjectiveDimensionLT (ModuleCat.of A N) n) :
    HasProjectiveDimensionLT (ModuleCat.of A M) n :=
  (⟨ModuleCat.ofHom s, ModuleCat.ofHom r, ModuleCat.hom_ext (LinearMap.ext h)⟩ :
    Retract (ModuleCat.of A M) (ModuleCat.of A N)).hasProjectiveDimensionLT n

/-- A projective module has projective dimension `< n + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_projective (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Projective A M] (n : ℕ) : HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1) :=
  have : HasProjectiveDimensionLT (ModuleCat.of A M) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.1
      ((IsProjective.iff_projective (R := A) M).1 ‹_›)
  hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)

/-- A direct sum of copies of a projective module is projective. -/
theorem projective_finsupp (X M : Type u) [AddCommGroup M] [Module A M] [Module.Projective A M] :
    Module.Projective A (X →₀ M) := by
  classical
  exact Module.Projective.of_equiv' (finsuppLequivDFinsupp A).symm

/-- The kernel of a map of direct sums of copies is a retract of the direct sum of the kernels. -/
theorem hasProjectiveDimensionLT_ker_mapRange {X M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of A (X →₀ LinearMap.ker f)) n) :
    HasProjectiveDimensionLT
      (ModuleCat.of A (LinearMap.ker (Finsupp.mapRange.linearMap (α := X) f))) n := by
  classical
  let g : (X →₀ M) →ₗ[A] (X →₀ N) := Finsupp.mapRange.linearMap f
  have hmem : ∀ (x : LinearMap.ker g) (a : X), x.1 a ∈ LinearMap.ker f := fun x a => by
    rw [LinearMap.mem_ker]
    exact DFunLike.congr_fun (LinearMap.mem_ker.1 x.2) a
  let e : LinearMap.ker g →ₗ[A] (X →₀ LinearMap.ker f) :=
    { toFun := fun x => Finsupp.onFinset x.1.support (fun a => ⟨x.1 a, hmem x a⟩) fun a ha => by
        rw [Finsupp.mem_support_iff]
        exact fun h0 => ha (Subtype.ext h0)
      map_add' := fun x y => Finsupp.ext fun a => Subtype.ext rfl
      map_smul' := fun c x => Finsupp.ext fun a => Subtype.ext rfl }
  let i : (X →₀ LinearMap.ker f) →ₗ[A] LinearMap.ker g :=
    (Finsupp.mapRange.linearMap (LinearMap.ker f).subtype).codRestrict _ fun x => by
      rw [LinearMap.mem_ker]
      exact Finsupp.ext fun a => LinearMap.mem_ker.1 (x a).2
  exact hasProjectiveDimensionLT_of_retract e i
    (fun x => Subtype.ext (Finsupp.ext fun a => rfl)) n h

/-- The inductive step: from a projective cover the bound passes to direct sums of copies. -/
private theorem step (X : Type u) (n : ℕ) (M F : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup F] [Module A F] [Module.Projective A F] (f : F →ₗ[A] M)
    (hf : Function.Surjective f) (h : HasProjectiveDimensionLT (ModuleCat.of A M) (n + 2))
    (ih : ∀ (K : Type u) [AddCommGroup K] [Module A K],
      HasProjectiveDimensionLT (ModuleCat.of A K) (n + 1) →
        HasProjectiveDimensionLT (ModuleCat.of A (X →₀ K)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A (X →₀ M)) (n + 2) := by
  have hK : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.ker f)) (n + 1) :=
    (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ (n + 1)
      (hasProjectiveDimensionLT_succ_of_projective F n) h
  have hproj := projective_finsupp (A := A) X F
  exact hasProjectiveDimensionLT_of_surjective (Finsupp.mapRange.linearMap (α := X) f)
    (Finsupp.mapRange_surjective f f.map_zero hf) (n + 1)
    (hasProjectiveDimensionLT_ker_mapRange f (n + 1) (ih (LinearMap.ker f) hK))
    (hasProjectiveDimensionLT_succ_of_projective (X →₀ F) (n + 1))

/-- A direct sum of copies of a module of projective dimension `< n` has projective
dimension `< n`. -/
theorem hasProjectiveDimensionLT_finsupp (X : Type u) (n : ℕ) (M : Type u) [AddCommGroup M]
    [Module A M] (h : HasProjectiveDimensionLT (ModuleCat.of A M) n) :
    HasProjectiveDimensionLT (ModuleCat.of A (X →₀ M)) n := by
  induction n generalizing M with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero (isZero_of_hasProjectiveDimensionLT_zero
      (ModuleCat.of A M))
    exact hasProjectiveDimensionLT_of_subsingleton (X →₀ M) 0
  | succ n ih =>
    rcases n with _ | n
    · have : Module.Projective A M := (IsProjective.iff_projective (R := A) M).2
        (projective_iff_hasProjectiveDimensionLT_one.2 h)
      have := projective_finsupp (A := A) X M
      exact hasProjectiveDimensionLT_succ_of_projective (X →₀ M) 0
    · exact step X n M (M →₀ A) (Finsupp.linearCombination A id)
        (Finsupp.linearCombination_id_surjective A M) h ih

/-- A module that is projective over the quotient by an ideal of projective dimension `< n` has
projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_projective_quotient (J : Ideal A) [J.IsTwoSided] (n : ℕ)
    (hJ : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ J)) n) (M : Type u) [AddCommGroup M]
    [Module A M] [Module (A ⧸ J) M] [IsScalarTower A (A ⧸ J) M] [Module.Projective (A ⧸ J) M] :
    HasProjectiveDimensionLT (ModuleCat.of A M) n := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective (A ⧸ J) M)
  exact hasProjectiveDimensionLT_of_retract (s.restrictScalars A)
    ((Finsupp.linearCombination (A ⧸ J) id).restrictScalars A)
    (fun x => LinearMap.congr_fun hs x) n (hasProjectiveDimensionLT_finsupp M n (A ⧸ J) hJ)

variable (S : StandardStratification A)

/-- In a standard stratification the `i`-th quotient has projective dimension at most `i`. -/
theorem hasProjectiveDimensionLT_quotient_ideal : ∀ i : ℕ, i ≤ S.length →
    HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ S.ideal i)) (i + 1)
  | 0, _ => by
    have h0 : S.ideal 0 = ⊥ := StandardStratification.chainIdeal_zero S.idem
    have : Module.Projective A (A ⧸ S.ideal 0) :=
      Module.Projective.of_equiv' ((Submodule.quotEquivOfEqBot _ h0).symm)
    exact projective_iff_hasProjectiveDimensionLT_one.1
      ((IsProjective.iff_projective (R := A) (A ⧸ S.ideal 0)).1 this)
  | i + 1, hi => by
    have ih := hasProjectiveDimensionLT_quotient_ideal i (by omega)
    have := S.projective ⟨i, by omega⟩
    have hle : S.ideal i ≤ S.ideal (i + 1) :=
      StandardStratification.chainIdeal_mono S.idem (Nat.le_succ i)
    let f : (A ⧸ S.ideal i) →ₗ[A] A ⧸ S.ideal (i + 1) := Submodule.factor hle
    have hf : Function.Surjective f := Submodule.factor_surjective hle
    refine hasProjectiveDimensionLT_of_surjective f hf (i + 1) ?_
      (hasProjectiveDimensionLT_of_ge _ (i + 1) _ (by omega))
    let L : Ideal (A ⧸ S.ideal i) := (S.ideal (i + 1)).map (Ideal.Quotient.mk (S.ideal i))
    have hL : HasProjectiveDimensionLT (ModuleCat.of A L) (i + 1) :=
      hasProjectiveDimensionLT_of_projective_quotient (S.ideal i) (i + 1) ih L
    have hker : ∀ x, x ∈ LinearMap.ker f ↔ x ∈ L := fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · exact fun h => ⟨a, Ideal.Quotient.eq_zero_iff_mem.1 h, rfl⟩
      · rintro ⟨b, hb, h⟩
        rw [← h]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hb
    exact hasProjectiveDimensionLT_of_retract
      (N := L)
      ({ toFun := fun x => ⟨x.1, (hker _).1 x.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : LinearMap.ker f →ₗ[A] L)
      { toFun := fun x => ⟨x.1, (hker _).2 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun _ => rfl) _ hL

/-- The bimodule of the `i`-th stratum has projective dimension at most `i`. -/
theorem hasProjectiveDimensionLT_standardBimodule (i : Fin S.length) :
    HasProjectiveDimensionLT (ModuleCat.of A (S.standardBimodule i)) (i + 1) :=
  hasProjectiveDimensionLT_of_retract (S.standardBimodule i).subtype
    { toFun := fun x => ⟨x * S.stratumIdem i, by
        show x * S.stratumIdem i * S.stratumIdem i = x * S.stratumIdem i
        rw [mul_assoc, (S.isIdempotentElem_stratumIdem i).eq]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun a x => Subtype.ext (smul_mul_assoc a x _) }
    (fun x => Subtype.ext x.2) _ (hasProjectiveDimensionLT_quotient_ideal S i i.2.le)

/-- The tensor product of a bimodule with a projective module is a retract of a direct sum of
copies of the bimodule, so it has no larger projective dimension. -/
theorem hasProjectiveDimensionLT_balancedTensor {C N P : Type u} [Ring C] [AddCommGroup N]
    [Module A N] [Module Cᵐᵒᵖ N] [SMulCommClass A Cᵐᵒᵖ N] [AddCommGroup P] [Module C P]
    [Module.Projective C P] (n : ℕ) (h : HasProjectiveDimensionLT (ModuleCat.of A N) n) :
    HasProjectiveDimensionLT (ModuleCat.of A (Bimodule.balancedTensor A C N P)) n := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective C P)
  let act (m : N) : C →+ N :=
    AddMonoidHom.mk' (fun c => op c • m) fun c d => add_smul (op c) (op d) m
  let fwdAux : N →+ P →+ (P →₀ N) :=
    { toFun := fun m => (Finsupp.mapRange.addMonoidHom (act m)).comp s.toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun p => Finsupp.ext fun q => smul_zero (op (s p q))
      map_add' := fun m m' =>
        AddMonoidHom.ext fun p => Finsupp.ext fun q => smul_add (op (s p q)) m m' }
  have hbal : ∀ (b : C) (m : N) (p : P), fwdAux (op b • m) p = fwdAux m (b • p) := fun b m p => by
    refine Finsupp.ext fun q => ?_
    show op (s p q) • op b • m = op (s (b • p) q) • m
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, op_mul, mul_smul]
  have hlin : ∀ (a : A) (m : N) (p : P), fwdAux (a • m) p = a • fwdAux m p := fun a m p =>
    Finsupp.ext fun q => (smul_comm a (op (s p q)) m).symm
  let back : (P →₀ N) →ₗ[A] Bimodule.balancedTensor A C N P :=
    Finsupp.lsum ℕ fun q =>
      { toFun := fun m => Bimodule.balancedTensor.tmul A C m q
        map_add' := fun m m' => Bimodule.balancedTensor.add_tmul m m' q
        map_smul' := fun a m => (Bimodule.balancedTensor.smul_tmul a m q).symm }
  refine hasProjectiveDimensionLT_of_retract
    (Bimodule.balancedTensor.lift fwdAux hbal hlin) back (fun t => ?_) n
    (hasProjectiveDimensionLT_finsupp P n N h)
  induction t using Bimodule.balancedTensor.induction_on with
  | zero => simp
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']
  | tmul m p =>
    have key : ∀ l : P →₀ C, back (Finsupp.mapRange.addMonoidHom (act m) l) =
        Bimodule.balancedTensor.tmul A C m (Finsupp.linearCombination C id l) := by
      intro l
      induction l using Finsupp.induction_linear with
      | zero => simp [Bimodule.balancedTensor.tmul_zero]
      | add l l' hl hl' =>
        rw [map_add, map_add, map_add, Bimodule.balancedTensor.tmul_add, hl, hl']
      | single q c =>
        simp only [act, back, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
          Finsupp.linearCombination_single, Finsupp.lsum_single, id_eq]
        exact Bimodule.balancedTensor.op_smul_tmul c m q
    show back (Finsupp.mapRange.addMonoidHom (act m) (s p)) = _
    rw [key]
    exact congrArg _ (LinearMap.congr_fun hs p)

end FloerLinks.Webster

end
