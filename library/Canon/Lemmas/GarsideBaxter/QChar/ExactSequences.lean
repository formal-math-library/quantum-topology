/-
The Grothendieck group of category O, by exact sequences and by multiplicities.
-/
import Canon.Lemmas.GarsideBaxter.QChar.AbelianCategory
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckGroup
import Mathlib.Data.Nat.Nth

/-!
# The Grothendieck group of the abelian category `O`

The objects of category `O` of a Borel algebra can have infinite length.  Their classes, the
formal sums of simple modules with multiplicities, are nevertheless those of the Grothendieck group
of the abelian category `O`: the group on the objects in which the class of the middle term of a
short exact sequence is the sum of the classes of its ends.

For an object `V` take its simple factors out one after the other.  With `X n` for what is left
after `n` steps, the class of `X n` is that of `X (n + 1)` and of the factor `L n`.  Each weight
occurs in finitely many of the `X n`, so their direct sum lies in `O`, and comparing it with the sum
of the `X (n + 1)` shows that the class of `V` is that of the direct sum of the `L n`.

## Main statements

* `GarsideBaxter.QChar.classO_eq_of_grothendieckClass_eq`: objects with the same multiplicities
  have the same class.
* `GarsideBaxter.QChar.exists_grothendieckClassGroup_addEquiv`: the Grothendieck group of the
  abelian category `O` is the group of the formal sums.
-/

open Module QuantumGroup CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open QuantumGroup.QuantumAffine.Borel hiding grothendieckClass
open QuantumGroup.QuantumAffine (borel)
open GarsideBaxter.Borel hiding grothendieckClass
open scoped ModuleCat ZeroObject

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Direct sums of exact sequences are exact. -/
theorem exact_dfinsupp_mapRange {R κ : Type*} [Ring R] {A B D : κ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, Module R (A k)] [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)]
    [∀ k, AddCommGroup (D k)] [∀ k, Module R (D k)] {f : ∀ k, A k →ₗ[R] B k}
    {g : ∀ k, B k →ₗ[R] D k} (h : ∀ k, Function.Exact (f k) (g k)) :
    Function.Exact (DFinsupp.mapRange.linearMap f) (DFinsupp.mapRange.linearMap g) := by
  classical
  rw [LinearMap.exact_iff, DFinsupp.ker_mapRangeLinearMap, DFinsupp.range_mapRangeLinearMap]
  simp only [fun k => LinearMap.exact_iff.1 (h k)]

/-- The direct sum of a sequence of modules is that of its first member and of the others. -/
theorem exists_exact_lsingle_zero {R : Type*} [Ring R] (M : ℕ → Type*) [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] : ∃ g : (Π₀ n, M n) →ₗ[R] Π₀ n, M (n + 1), Function.Surjective g ∧
      Function.Exact (DFinsupp.lsingle (R := R) (M := M) 0) g := by
  classical
  let g : (Π₀ n, M n) →ₗ[R] Π₀ n, M (n + 1) :=
    { toFun := DFinsupp.comapDomain Nat.succ Nat.succ_injective
      map_add' := DFinsupp.comapDomain_add Nat.succ Nat.succ_injective
      map_smul' := DFinsupp.comapDomain_smul Nat.succ Nat.succ_injective }
  have hg (v n) : g v n = v (n + 1) := DFinsupp.comapDomain_apply _ Nat.succ_injective v n
  refine ⟨g, fun w => ?_, fun v => ⟨fun hv => ⟨v 0, DFinsupp.ext fun n => ?_⟩, ?_⟩⟩
  · induction w using DFinsupp.induction with
    | h0 => exact ⟨0, map_zero g⟩
    | ha n b w _ _ ih =>
      obtain ⟨v, rfl⟩ := ih
      refine ⟨DFinsupp.single (n + 1) b + v, ?_⟩
      rw [map_add]
      congr 1
      exact DFinsupp.comapDomain_single Nat.succ Nat.succ_injective n b
  · cases n with
    | zero => simp
    | succ n => simp [← hg v n, hv]
  · rintro ⟨a, rfl⟩
    exact DFinsupp.ext fun n => by simp [hg]

/-- The class of a direct sum is additive on exact sequences of the summands. -/
theorem classO_dfinsupp_add_of_exact {A B D : ℕ → ModuleCat.{0} (borel C q)}
    (hB : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, B n)))
    {f : ∀ n, A n →ₗ[borel C q] B n} {g : ∀ n, B n →ₗ[borel C q] D n}
    (hf : ∀ n, Function.Injective (f n)) (hg : ∀ n, Function.Surjective (g n))
    (h : ∀ n, Function.Exact (f n) (g n)) :
    ∃ (hA : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, A n)))
      (hD : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, D n))),
      classO hB = classO hA + classO hD := by
  have hf' := (DFinsupp.mapRange_injective (fun n => f n) fun n => map_zero (f n)).2 hf
  have hg' := (DFinsupp.mapRange_surjective (fun n => g n) fun n => map_zero (g n)).2 hg
  have hA : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, A n)) :=
    isCategoryO_of_injective hB (f := DFinsupp.mapRange.linearMap f) hf'
  have hD : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, D n)) :=
    isCategoryO_of_surjective hB (f := DFinsupp.mapRange.linearMap g) hg'
  exact ⟨hA, hD, classO_add_of_exact hA hB hD (DFinsupp.mapRange.linearMap f)
    (DFinsupp.mapRange.linearMap g) hf' hg' (exact_dfinsupp_mapRange h)⟩

/-- The first summand splits off the class of a direct sum. -/
theorem classO_dfinsupp_succ {M : ℕ → ModuleCat.{0} (borel C q)} (h0 : IsCategoryO C q (M 0))
    (hM : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, M n))) :
    ∃ hs : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, M (n + 1))),
      classO hM = classO h0 + classO hs := by
  obtain ⟨g, hg, hex⟩ := exists_exact_lsingle_zero (R := borel C q) fun n => M n
  have hs : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, M (n + 1))) :=
    isCategoryO_of_surjective hM hg
  exact ⟨hs, classO_add_of_exact h0 hM hs _ g
    (DFinsupp.single_injective (β := fun n => M n) (i := 0)) hg hex⟩

/-- **Telescoping.** In a sequence of objects `X n` with submodules `B n ≤ A n` for which
`X (n + 1)` is an extension of `X n / A n` by `B n`, the class of `X 0` is that of the direct sum of
the `A n / B n`. -/
theorem exists_classO_eq_of_exact {X A B D L : ℕ → ModuleCat.{0} (borel C q)}
    (h0 : IsCategoryO C q (X 0)) (hX : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, X n)))
    {a : ∀ n, A n →ₗ[borel C q] X n} {d : ∀ n, X n →ₗ[borel C q] D n}
    (ha : ∀ n, Function.Injective (a n)) (hd : ∀ n, Function.Surjective (d n))
    (had : ∀ n, Function.Exact (a n) (d n))
    {b : ∀ n, B n →ₗ[borel C q] A n} {l : ∀ n, A n →ₗ[borel C q] L n}
    (hb : ∀ n, Function.Injective (b n)) (hl : ∀ n, Function.Surjective (l n))
    (hbl : ∀ n, Function.Exact (b n) (l n))
    {i : ∀ n, B n →ₗ[borel C q] X (n + 1)} {p : ∀ n, X (n + 1) →ₗ[borel C q] D n}
    (hi : ∀ n, Function.Injective (i n)) (hp : ∀ n, Function.Surjective (p n))
    (hip : ∀ n, Function.Exact (i n) (p n)) :
    ∃ hL : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, L n)),
      classO h0 = classO hL := by
  obtain ⟨hs, h₁⟩ := classO_dfinsupp_succ h0 hX
  obtain ⟨hA, hD, h₂⟩ := classO_dfinsupp_add_of_exact hX ha hd had
  obtain ⟨hB, hL, h₃⟩ := classO_dfinsupp_add_of_exact hA hb hl hbl
  obtain ⟨hB', hD', h₄⟩ := classO_dfinsupp_add_of_exact hs hi hp hip
  refine ⟨hL, ?_⟩
  rw [h₂, h₃, h₄] at h₁
  have h : classO h0 + (classO hB + classO hD) =
      classO hL + (classO hB + classO hD) := by rw [← h₁]; abel
  exact add_right_cancel h

/-- An object with a simple factor of highest ℓ-weight `Ψ` has one between two submodules. -/
theorem exists_simple_subquotient (M : ModuleCat.{0} (borel C q)) (Ψ : I → PowerSeries ℂ) :
    ∃ N U : Submodule (borel C q) M, N ≤ U ∧
      (Borel.grothendieckClass C q M Ψ ≠ 0 →
        IsSimpleOfLWeight C q (↥U ⧸ N.submoduleOf U) Ψ) ∧
      (Borel.grothendieckClass C q M Ψ = 0 → N = U) := by
  by_cases h : Borel.grothendieckClass C q M Ψ = 0
  · exact ⟨⊥, ⊥, le_rfl, fun h' => absurd h h', fun _ => rfl⟩
  · obtain ⟨s, r, hr⟩ := exists_of_compositionMultiplicity_ne_zero (V := M) (Ψ := Ψ) fun h0 =>
      h (by rw [Borel.grothendieckClass, h0]; rfl)
    exact ⟨s r.castSucc, s r.succ, (s.step r).le, fun _ => hr, fun h' => absurd h' h⟩

/-- The lower end of a simple factor of `M` of highest ℓ-weight `Ψ`. -/
noncomputable def factorLower (M : ModuleCat.{0} (borel C q)) (Ψ : I → PowerSeries ℂ) :
    Submodule (borel C q) M := (exists_simple_subquotient M Ψ).choose

/-- The upper end of a simple factor of `M` of highest ℓ-weight `Ψ`. -/
noncomputable def factorUpper (M : ModuleCat.{0} (borel C q)) (Ψ : I → PowerSeries ℂ) :
    Submodule (borel C q) M := (exists_simple_subquotient M Ψ).choose_spec.choose

/-- What is left of `V` when simple factors of the highest ℓ-weights `Ψ 0, …, Ψ (n - 1)` are taken
out, one after the other. -/
noncomputable def factorRemainder (V : ModuleCat.{0} (borel C q)) (Ψ : ℕ → I → PowerSeries ℂ) :
    ℕ → ModuleCat.{0} (borel C q)
  | 0 => V
  | n + 1 => ModuleCat.of (borel C q) (factorLower (factorRemainder V Ψ n) (Ψ n) ×
      (factorRemainder V Ψ n ⧸ factorUpper (factorRemainder V Ψ n) (Ψ n)))

/-- The simple factor of highest ℓ-weight `Ψ n` that is taken out, or zero. -/
noncomputable def removedFactor (V : ModuleCat.{0} (borel C q)) (Ψ : ℕ → I → PowerSeries ℂ)
    (n : ℕ) : ModuleCat.{0} (borel C q) :=
  ModuleCat.of (borel C q) (↥(factorUpper (factorRemainder V Ψ n) (Ψ n)) ⧸
    (factorLower (factorRemainder V Ψ n) (Ψ n)).submoduleOf
      (factorUpper (factorRemainder V Ψ n) (Ψ n)))

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A weight of an object of category `O` lies below the weight of a simple factor. -/
theorem exists_grothendieckClass_ne_zero {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    {ω : I → ℂˣ} (hω : weightSpace C q V ω ≠ ⊥) : ∃ Ψ, AboveAt C q ω Ψ ∧
      Borel.grothendieckClass C q V Ψ ≠ 0 := by
  have hφ := fun i (m : ℕ) => Borel.phi_mem_borel hC hind hq i m
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, weightSpace C q V ω ⊓ lWeightSpace C q V Φ ≠ ⊥ := by
    by_contra! h
    exact hω (by rw [← iSup_weightSpace_inf_lWeightSpace hφ hV ω]; simp [h])
  have h0 : Borel.qCharacter C q V Φ ≠ 0 := fun h => by
    have := finite_lWeightSpace hφ hV Φ
    exact hΦ (eq_bot_iff.2 (inf_le_right.trans
      (Submodule.finrank_eq_zero.1 (Int.natCast_eq_zero.1 h)).le))
  rw [← expansion_grothendieckClass hC hind hq hV, expansion] at h0
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Borel.grothendieckClass C q V Ψ *
      simpleCharacter C q Ψ Φ ≠ 0 := by
    by_contra! h
    exact h0 (by simp [h])
  obtain ⟨ν, hν, hab⟩ := aboveAt_of_simpleCharacter_ne_zero hC hind hq (right_ne_zero_of_mul hΨ)
  obtain rfl := weight_unique hν ((weightSpace_inf_lWeightSpace hφ hV).resolve_left hΦ)
  exact ⟨Ψ, hab, left_ne_zero_of_mul hΨ⟩

/-- The weight of a simple factor of an object of category `O` is one of its weights. -/
theorem exists_weight_of_grothendieckClass_ne_zero {V : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (h : Borel.grothendieckClass C q V Ψ ≠ 0) :
    ∃ ω : I → ℂˣ, (∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) ∧
      weightSpace C q V ω ≠ ⊥ := by
  have hφ := fun i (m : ℕ) => Borel.phi_mem_borel hC hind hq i m
  have hne : lWeightSpace C q V Ψ ≠ ⊥ := fun h0 =>
    qCharacter_ne_zero_of_grothendieckClass_ne_zero hC hind hq hV h
      (by rw [Borel.qCharacter, h0, finrank_bot, Nat.cast_zero])
  obtain ⟨ω, hω, hle⟩ := exists_weight_of_lWeightSpace_ne_bot hφ hV hne
  exact ⟨ω, hω, fun h0 => hne (eq_bot_iff.2 (h0 ▸ hle))⟩

/-- An object of category `O` has simple factors of countably many highest ℓ-weights. -/
theorem countable_support_grothendieckClass {V : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) :
    (Function.support (Borel.grothendieckClass C q V)).Countable := by
  obtain ⟨S, hS⟩ := hV.2.2
  have hw : {ω | weightSpace C q V ω ≠ ⊥}.Countable :=
    (S.countable_toSet.biUnion fun top _ => Set.countable_range fun n : I → ℕ =>
      top * ∏ i, (weightCharacter C q (fun j => C.cartan j i) ^ n i)⁻¹).mono fun ω hω => by
        obtain ⟨top, htop, n, rfl⟩ := hS ω hω
        exact Set.mem_biUnion htop ⟨n, rfl⟩
  refine (hw.biUnion fun ω _ =>
    ((grothendieckClass_mem_admissible hC hind hq hV).2 ω).countable).mono fun Ψ hΨ => ?_
  obtain ⟨ω, hω, hne⟩ := exists_weight_of_grothendieckClass_ne_zero hC hind hq hV hΨ
  exact Set.mem_biUnion hne ⟨hΨ, ω, Below.refl ω, hω⟩

omit hC hind hq in
/-- The remainders lie in category `O`. -/
theorem isCategoryO_factorRemainder {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (Ψ : ℕ → I → PowerSeries ℂ) (n : ℕ) : IsCategoryO C q (factorRemainder V Ψ n) := by
  induction n with
  | zero => exact hV
  | succ n ih =>
    exact isCategoryO_of_prod
      (N := ModuleCat.of (borel C q) (factorLower (factorRemainder V Ψ n) (Ψ n)))
      (P := ModuleCat.of (borel C q)
        (factorRemainder V Ψ n ⧸ factorUpper (factorRemainder V Ψ n) (Ψ n)))
      (isCategoryO_of_injective ih (f := (factorLower _ _).subtype)
        (factorLower _ _).injective_subtype)
      (isCategoryO_of_surjective ih (f := (factorUpper _ _).mkQ) (factorUpper _ _).mkQ_surjective)

/-- The class of a remainder is that of the next one and of the factor taken out. -/
theorem grothendieckClass_factorRemainder {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (Ψ : ℕ → I → PowerSeries ℂ) (n : ℕ) :
    Borel.grothendieckClass C q (factorRemainder V Ψ n) =
      Borel.grothendieckClass C q (factorRemainder V Ψ (n + 1)) +
        Borel.grothendieckClass C q (removedFactor V Ψ n) := by
  have hX := isCategoryO_factorRemainder hV Ψ n
  set X := factorRemainder V Ψ n
  set N := factorLower X (Ψ n)
  set U := factorUpper X (Ψ n)
  have hNU : N ≤ U := (exists_simple_subquotient X (Ψ n)).choose_spec.choose_spec.1
  have hU : IsCategoryO C q (ModuleCat.of (borel C q) U) :=
    isCategoryO_of_injective hX (f := U.subtype) U.injective_subtype
  have h₁ := grothendieckClass_add_of_exact hC hind hq hX (N := ModuleCat.of (borel C q) U)
    (P := ModuleCat.of (borel C q) (X ⧸ U)) U.subtype U.mkQ U.injective_subtype U.mkQ_surjective
    (LinearMap.exact_subtype_mkQ U)
  have h₂ := grothendieckClass_add_of_exact hC hind hq hU (N := ModuleCat.of (borel C q) N)
    (P := ModuleCat.of (borel C q) (↥U ⧸ N.submoduleOf U)) (Submodule.inclusion hNU)
    (N.submoduleOf U).mkQ
    (Submodule.inclusion_injective hNU) (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_inclusion]; rfl))
  have h₃ := grothendieckClass_add_of_exact hC hind hq (isCategoryO_factorRemainder hV Ψ (n + 1))
    (N := ModuleCat.of (borel C q) N) (P := ModuleCat.of (borel C q) (X ⧸ U))
    (LinearMap.inl (borel C q) N (X ⧸ U)) (LinearMap.snd (borel C q) N (X ⧸ U))
    LinearMap.inl_injective LinearMap.snd_surjective .inl_snd
  rw [h₁, h₂, h₃, add_right_comm]
  rfl

omit hC hind hq in
/-- The factor taken out is simple, or zero when there is none. -/
theorem removedFactor_spec (V : ModuleCat.{0} (borel C q)) (Ψ : ℕ → I → PowerSeries ℂ) (n : ℕ) :
    (Borel.grothendieckClass C q (factorRemainder V Ψ n) (Ψ n) ≠ 0 →
      IsSimpleOfLWeight C q (removedFactor V Ψ n) (Ψ n)) ∧
    (Borel.grothendieckClass C q (factorRemainder V Ψ n) (Ψ n) = 0 →
      Subsingleton (removedFactor V Ψ n)) := by
  obtain ⟨-, h₁, h₂⟩ :=
    (exists_simple_subquotient (factorRemainder V Ψ n) (Ψ n)).choose_spec.choose_spec
  refine ⟨h₁, fun h => Submodule.Quotient.subsingleton_iff.2 ?_⟩
  have h' : factorLower (factorRemainder V Ψ n) (Ψ n) =
      factorUpper (factorRemainder V Ψ n) (Ψ n) := h₂ h
  rw [h', Submodule.submoduleOf_self]

open scoped Classical in
/-- The multiplicities in the remainders go down by one with each factor taken out. -/
theorem toNat_grothendieckClass_factorRemainder {V : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) (Ψ : ℕ → I → PowerSeries ℂ) (n : ℕ) (Φ : I → PowerSeries ℂ) :
    (Borel.grothendieckClass C q (factorRemainder V Ψ n) Φ).toNat =
      (Borel.grothendieckClass C q V Φ).toNat - Nat.count (fun m => Ψ m = Φ) n := by
  induction n with
  | zero => simp [factorRemainder]
  | succ n ih =>
    have hnn (X : ModuleCat.{0} (borel C q)) :
        0 ≤ Borel.grothendieckClass C q X Φ := Int.natCast_nonneg _
    have h := congrFun (grothendieckClass_factorRemainder hC hind hq hV Ψ n) Φ
    obtain ⟨h₁, h₂⟩ := removedFactor_spec V Ψ n
    have hO : IsCategoryO C q (removedFactor V Ψ n) :=
      isCategoryO_subquotient (isCategoryO_factorRemainder hV Ψ n) _ _
    rw [Pi.add_apply] at h
    have h0 := hnn (factorRemainder V Ψ n)
    have h0' := hnn (factorRemainder V Ψ (n + 1))
    rw [Nat.count_succ, ← Nat.sub_sub, ← ih]
    by_cases hn : Borel.grothendieckClass C q (factorRemainder V Ψ n) (Ψ n) = 0
    · have := h₂ hn
      have hz : Borel.grothendieckClass C q (removedFactor V Ψ n) = 0 := by
        have := grothendieckClass_add_of_exact hC hind hq hO LinearMap.id LinearMap.id
          Function.injective_id Function.surjective_id fun v => by simp [Subsingleton.elim v 0]
        simpa using this
      rw [hz, Pi.zero_apply, add_zero] at h
      split_ifs with hΦ
      · subst hΦ
        rw [← h, hn]
        rfl
      · rw [← h, Nat.sub_zero]
    · rw [grothendieckClass_simple hC hind hq hO (h₁ hn), lClass] at h
      split_ifs at h ⊢ with hΦ hΦ' hΦ'
      · omega
      · exact absurd hΦ.symm hΦ'
      · exact absurd hΦ'.symm hΦ
      · omega

/-- The direct sum of the remainders lies in category `O` when every simple factor is taken out. -/
theorem isCategoryO_dfinsupp_factorRemainder {V : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) {Ψ : ℕ → I → PowerSeries ℂ}
    (hΨ : ∀ Φ, Borel.grothendieckClass C q V Φ ≠ 0 → {n | Ψ n = Φ}.Infinite) :
    IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, factorRemainder V Ψ n)) := by
  classical
  have hO := isCategoryO_factorRemainder hV Ψ
  have hcount := toNat_grothendieckClass_factorRemainder hC hind hq hV Ψ
  have hnn (X : ModuleCat.{0} (borel C q)) (Φ : I → PowerSeries ℂ) :
      0 ≤ Borel.grothendieckClass C q X Φ := Int.natCast_nonneg _
  have hle (n Φ) (h : Borel.grothendieckClass C q (factorRemainder V Ψ n) Φ ≠ 0) :
      Borel.grothendieckClass C q V Φ ≠ 0 := fun h0 => by
    have := hcount n Φ
    have := hnn (factorRemainder V Ψ n) Φ
    omega
  obtain ⟨S, hS⟩ := exists_tops hV
  refine isCategoryO_dfinsupp hO S (fun n ω hω => ?_) fun ω => ?_
  · obtain ⟨Φ, ⟨ν, hων, hν⟩, hΦ⟩ := exists_grothendieckClass_ne_zero hC hind hq (hO n) hω
    obtain ⟨μ, hμ, hne⟩ :=
      exists_weight_of_grothendieckClass_ne_zero hC hind hq hV (hle n Φ hΦ)
    obtain rfl := weight_unique hν hμ
    obtain ⟨top, htop, h⟩ := hS ν hne
    exact ⟨top, htop, hων.trans h⟩
  · refine (((grothendieckClass_mem_admissible hC hind hq hV).2 ω).biUnion fun Φ _ =>
      Set.finite_lt_nat (Nat.nth (fun n => Ψ n = Φ)
        (Borel.grothendieckClass C q V Φ).toNat)).subset fun n hn => ?_
    obtain ⟨Φ, hab, hΦ⟩ := exists_grothendieckClass_ne_zero hC hind hq (hO n) hn
    refine Set.mem_biUnion (x := Φ) ⟨hle n Φ hΦ, hab⟩ ?_
    rw [Set.mem_ofPred_eq, ← not_le]
    refine fun hn' => hΦ ?_
    have h₁ := Nat.count_nth_of_infinite (hΨ Φ (hle n Φ hΦ))
      (Borel.grothendieckClass C q V Φ).toNat
    have h₂ := Nat.count_monotone (fun n => Ψ n = Φ) hn'
    have h₃ := hcount n Φ
    have h₄ := hnn (factorRemainder V Ψ n) Φ
    omega

/-- **The class of an object of category `O` is that of the direct sum of its simple factors.** -/
theorem exists_classO_eq {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    {Ψ : ℕ → I → PowerSeries ℂ}
    (hΨ : ∀ Φ, Borel.grothendieckClass C q V Φ ≠ 0 → {n | Ψ n = Φ}.Infinite) :
    ∃ h : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ n, removedFactor V Ψ n)),
      classO hV = classO h := by
  have hNU (n : ℕ) : factorLower (factorRemainder V Ψ n) (Ψ n) ≤
      factorUpper (factorRemainder V Ψ n) (Ψ n) :=
    (exists_simple_subquotient (factorRemainder V Ψ n) (Ψ n)).choose_spec.choose_spec.1
  exact exists_classO_eq_of_exact (X := factorRemainder V Ψ)
    (A := fun n => ModuleCat.of (borel C q) (factorUpper (factorRemainder V Ψ n) (Ψ n)))
    (B := fun n => ModuleCat.of (borel C q) (factorLower (factorRemainder V Ψ n) (Ψ n)))
    (D := fun n => ModuleCat.of (borel C q)
      (factorRemainder V Ψ n ⧸ factorUpper (factorRemainder V Ψ n) (Ψ n)))
    (L := fun n => ModuleCat.of (borel C q) (↥(factorUpper (factorRemainder V Ψ n) (Ψ n)) ⧸
      (factorLower (factorRemainder V Ψ n) (Ψ n)).submoduleOf
        (factorUpper (factorRemainder V Ψ n) (Ψ n)))) hV
    (isCategoryO_dfinsupp_factorRemainder hC hind hq hV hΨ)
    (a := fun n => (factorUpper (factorRemainder V Ψ n) (Ψ n)).subtype)
    (d := fun n => (factorUpper (factorRemainder V Ψ n) (Ψ n)).mkQ)
    (fun n => Submodule.injective_subtype _) (fun n => Submodule.mkQ_surjective _)
    (fun n => LinearMap.exact_subtype_mkQ _)
    (b := fun n => Submodule.inclusion (hNU n))
    (l := fun n => ((factorLower (factorRemainder V Ψ n) (Ψ n)).submoduleOf
      (factorUpper (factorRemainder V Ψ n) (Ψ n))).mkQ)
    (fun n => Submodule.inclusion_injective (hNU n)) (fun n => Submodule.mkQ_surjective _)
    (fun n => LinearMap.exact_iff.2 (by
      rw [Submodule.range_inclusion]; exact Submodule.ker_mkQ _))
    (i := fun n => LinearMap.inl (borel C q) _ _) (p := fun n => LinearMap.snd (borel C q) _ _)
    (fun n => LinearMap.inl_injective) (fun n => LinearMap.snd_surjective) (fun n => .inl_snd)

/-- Objects of category `O` with the same multiplicities have the same class. -/
theorem classO_eq_of_grothendieckClass_eq {V W : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) (hW : IsCategoryO C q W)
    (h : Borel.grothendieckClass C q V =
      Borel.grothendieckClass C q W) : classO hV = classO hW := by
  classical
  obtain ⟨f, hf⟩ := ((countable_support_grothendieckClass hC hind hq hV).insert 0).exists_eq_range
    (Set.insert_nonempty 0 _)
  let Ψ (n : ℕ) := f n.unpair.1
  have hΨ (Φ) (hΦ : Borel.grothendieckClass C q V Φ ≠ 0) :
      {n | Ψ n = Φ}.Infinite := by
    obtain ⟨m, rfl⟩ : Φ ∈ Set.range f := hf ▸ Set.mem_insert_of_mem 0 hΦ
    exact (Set.infinite_range_of_injective (f := Nat.pair m) fun a b hab =>
      (Nat.pair_eq_pair.1 hab).2).mono (Set.range_subset_iff.2 fun j => by simp [Ψ])
  obtain ⟨hV', hVV'⟩ := exists_classO_eq hC hind hq hV hΨ
  obtain ⟨hW', hWW'⟩ := exists_classO_eq hC hind hq hW fun Φ hΦ => hΨ Φ (h ▸ hΦ)
  have he (n : ℕ) : Nonempty (removedFactor V Ψ n ≃ₗ[borel C q] removedFactor W Ψ n) := by
    have hV₁ := toNat_grothendieckClass_factorRemainder hC hind hq hV Ψ n (Ψ n)
    have hW₁ := toNat_grothendieckClass_factorRemainder hC hind hq hW Ψ n (Ψ n)
    rw [← h, ← hV₁] at hW₁
    have hnn (X : ModuleCat.{0} (borel C q)) :
        0 ≤ Borel.grothendieckClass C q X (Ψ n) := Int.natCast_nonneg _
    have h₁ := hnn (factorRemainder V Ψ n)
    have h₂ := hnn (factorRemainder W Ψ n)
    by_cases h0 : Borel.grothendieckClass C q (factorRemainder V Ψ n) (Ψ n) = 0
    · have := (removedFactor_spec V Ψ n).2 h0
      have := (removedFactor_spec W Ψ n).2 (by omega)
      exact ⟨0⟩
    · exact IsSimpleOfLWeight.nonempty_equiv hC hind hq ((removedFactor_spec V Ψ n).1 h0)
        ((removedFactor_spec W Ψ n).1 (by omega))
  rw [hVV', hWW']
  exact grothendieckClass_of_iso ((borelCategoryO C q).isoMk (X := ⟨_, hV'⟩) (Y := ⟨_, hW'⟩)
    (DFinsupp.mapRange.linearEquiv fun n => (he n).some).toModuleIso)

omit hC hind hq in
/-- Every element of the Grothendieck group of an abelian category is a difference of classes. -/
theorem exists_grothendieckClass_sub {A : Type*} [Category* A] [Abelian A]
    (x : GrothendieckClassGroup A) : ∃ X Y : A, x = grothendieckClass X - grothendieckClass Y := by
  have hb (X Y : A) : grothendieckClass (X ⊞ Y) = grothendieckClass X + grothendieckClass Y :=
    grothendieckClass_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
  have hx : x ∈ AddSubgroup.closure (Set.range (grothendieckClass (C := A))) :=
    GrothendieckClassGroup.closure_range (C := A) ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    exact ⟨X, 0, by rw [grothendieckClass_of_isZero (isZero_zero A), sub_zero]⟩
  | zero => exact ⟨0, 0, (sub_self _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨X, Y, rfl⟩ := hx
    obtain ⟨Z, W, rfl⟩ := hy
    exact ⟨X ⊞ Z, Y ⊞ W, by rw [hb, hb]; abel⟩
  | neg x _ hx =>
    obtain ⟨X, Y, rfl⟩ := hx
    exact ⟨Y, X, neg_sub _ _⟩

/-- **The Grothendieck group of the abelian category `O`** is the group of the formal sums of
simple modules with multiplicities. -/
theorem exists_grothendieckClassGroup_addEquiv :
    ∃ e : GrothendieckClassGroup (borelCategoryO C q).FullSubcategory ≃+ grothendieckGroup C q,
      ∀ V : (borelCategoryO C q).FullSubcategory,
        (e (grothendieckClass V) : (I → PowerSeries ℂ) → ℤ) =
          Borel.grothendieckClass C q V.obj := by
  let φ : GrothendieckClassGroup (borelCategoryO C q).FullSubcategory →+ grothendieckGroup C q :=
    GrothendieckClassGroup.lift (fun V : (borelCategoryO C q).FullSubcategory =>
      ⟨Borel.grothendieckClass C q V.obj,
        AddSubgroup.subset_closure ⟨V.obj, V.property, rfl⟩⟩)
      fun S hS => Subtype.ext <|
        have h := hS.map_of_exact (borelCategoryO C q).ι
        grothendieckClass_add_of_exact hC hind hq S.X₂.property S.f.hom.hom S.g.hom.hom
          h.moduleCat_injective_f h.moduleCat_surjective_g
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact)
  have hφ (V : (borelCategoryO C q).FullSubcategory) : (φ (grothendieckClass V) :
      (I → PowerSeries ℂ) → ℤ) = Borel.grothendieckClass C q V.obj :=
    congrArg Subtype.val (GrothendieckClassGroup.lift_grothendieckClass _ _ V)
  refine ⟨AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, ?_⟩, hφ⟩
  · obtain ⟨V, W, rfl⟩ := exists_grothendieckClass_sub x
    rw [map_sub, sub_eq_zero] at hx
    exact sub_eq_zero.2 (classO_eq_of_grothendieckClass_eq hC hind hq V.property W.property
      ((hφ V).symm.trans ((congrArg Subtype.val hx).trans (hφ W))))
  · rintro ⟨c, hc⟩
    induction hc using AddSubgroup.closure_induction with
    | mem c hc =>
      obtain ⟨V, hV, rfl⟩ := hc
      exact ⟨grothendieckClass ⟨V, hV⟩, Subtype.ext (hφ ⟨V, hV⟩)⟩
    | zero => exact ⟨0, map_zero φ⟩
    | add c d _ _ hc hd =>
      obtain ⟨x, hx⟩ := hc
      obtain ⟨y, hy⟩ := hd
      exact ⟨x + y, (map_add φ x y).trans (by rw [hx, hy]; rfl)⟩
    | neg c _ hc =>
      obtain ⟨x, hx⟩ := hc
      exact ⟨-x, (map_neg φ x).trans (by rw [hx]; rfl)⟩

end GarsideBaxter.QChar
