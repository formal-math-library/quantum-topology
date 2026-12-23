/-
Chain complexes of modules cut out of one module by a family of submodules, and finiteness of
direct sums.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Prod

/-!
# Chain complexes of submodules

Given a module `M` over a ring `R`, an endomorphism `φ` of `M` with `φ ∘ φ = 0` and submodules
`S n` of `M`, one for every integer `n`, with `φ (S (n + 1)) ⊆ S n`, the submodules `S n` with the
restrictions of `φ` form a chain complex of `R`-modules, `ChainComplex.ofSubmodules`.  This file
describes its terms and its homology in terms of `φ` and `S`, and gives two families of examples:
`ChainComplex.supported M P`, the module `M` in the degrees `n` with `P n` and zero
differentials, and `ChainComplex.mulRight a`, the complex `R → R` in degrees `1` and `0` whose
differential is right multiplication by `a`.  It also proves that a direct sum of modules is
finitely generated exactly when all summands are and all but finitely many of them vanish.
-/

universe u

open CategoryTheory CategoryTheory.Limits DirectSum

section DirectSumFinite

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (A : ι → Type*)
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-- If a direct sum of modules is finitely generated, all but finitely many summands vanish. -/
theorem DirectSum.exists_finset_of_finite [Module.Finite R (⨁ i, A i)] :
    ∃ s : Finset ι, ∀ i ∉ s, Subsingleton (A i) := by
  classical
  obtain ⟨t, ht⟩ := (Module.finite_def (R := R) (M := ⨁ i, A i)).1 inferInstance
  refine ⟨t.biUnion fun g => DFinsupp.support g, fun i hi => ⟨fun x y => ?_⟩⟩
  have hker : (⊤ : Submodule R (⨁ i, A i)) ≤ LinearMap.ker (DirectSum.component R ι A i) := by
    rw [← ht, Submodule.span_le]
    intro g hg
    have : i ∉ DFinsupp.support g := fun h => hi (Finset.mem_biUnion.2 ⟨g, hg, h⟩)
    exact DFinsupp.notMem_support_iff.1 this
  have h0 : ∀ z : A i, z = 0 := fun z => by
    have := hker (Submodule.mem_top (x := DirectSum.lof R ι A i z))
    simpa using this
  rw [h0 x, h0 y]

/-- Every summand of a finitely generated direct sum of modules is finitely generated. -/
theorem DirectSum.finite_summand [Module.Finite R (⨁ i, A i)] (i : ι) : Module.Finite R (A i) :=
  Module.Finite.of_surjective (DirectSum.component R ι A i) fun z =>
    ⟨DirectSum.lof R ι A i z, by simp⟩

/-- A direct sum of finitely generated modules that vanish outside a finite set of indices is
finitely generated. -/
theorem DirectSum.finite_of_finset (s : Finset ι) (hs : ∀ i ∉ s, Subsingleton (A i))
    (hf : ∀ i ∈ s, Module.Finite R (A i)) : Module.Finite R (⨁ i, A i) := by
  classical
  have : ∀ i : s, Module.Finite R (A i) := fun i => hf i i.2
  refine Module.Finite.of_surjective
    (DirectSum.toModule R s (⨁ i, A i) fun i => DirectSum.lof R ι A i) fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i z =>
    by_cases hi : i ∈ s
    · exact ⟨DirectSum.lof R s (fun j : s => A j) ⟨i, hi⟩ z, by
        rw [DirectSum.toModule_lof]; rfl⟩
    · have := hs i hi
      exact ⟨0, by rw [map_zero, Subsingleton.elim z 0, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

/-- A direct sum of modules is finitely generated exactly when every summand is and all
summands outside some finite set of indices vanish. -/
theorem DirectSum.finite_iff :
    Module.Finite R (⨁ i, A i) ↔
      (∃ s : Finset ι, ∀ i ∉ s, Subsingleton (A i)) ∧ ∀ i, Module.Finite R (A i) :=
  ⟨fun _ => ⟨DirectSum.exists_finset_of_finite (R := R) A, DirectSum.finite_summand (R := R) A⟩,
    fun ⟨⟨s, hs⟩, hf⟩ => DirectSum.finite_of_finset A s hs fun i _ => hf i⟩

end DirectSumFinite

namespace ChainComplex

section OfSubmodules

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The chain complex whose module in degree `n` is the submodule `S n` of `M` and whose
differential from degree `n + 1` to degree `n` is the restriction of the endomorphism `φ` of
`M`, where `φ ∘ φ = 0` and `φ` maps `S (n + 1)` into `S n`. -/
noncomputable def ofSubmodules (φ : M →ₗ[R] M) (S : ℤ → Submodule R M)
    (hS : ∀ n, ∀ x ∈ S (n + 1), φ x ∈ S n) (hφ : ∀ x, φ (φ x) = 0) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R (S n)
  d i j := if h : i = j + 1 then
      ModuleCat.ofHom ((φ.domRestrict (S i)).codRestrict (S j) fun x => hS j x (h ▸ x.2))
    else 0
  shape i j h := dif_neg fun h' => h (by simp [h'])
  d_comp_d' i j k hij hjk := by
    obtain rfl : i = j + 1 := by simpa using hij.symm
    obtain rfl : j = k + 1 := by simpa using hjk.symm
    ext x
    simp only [dif_pos, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    exact hφ _

variable (φ : M →ₗ[R] M) (S : ℤ → Submodule R M)
  (hS : ∀ n, ∀ x ∈ S (n + 1), φ x ∈ S n) (hφ : ∀ x, φ (φ x) = 0)

/-- The differential of `ofSubmodules` from degree `i = j + 1` to degree `j` is the restriction
of `φ`. -/
theorem ofSubmodules_d_apply (i j : ℤ) (h : i = j + 1) (x : S i) :
    (S j).subtype (((ofSubmodules φ S hS hφ).d i j).hom x) = φ x := by
  subst h
  simp [ofSubmodules]
  rfl

/-- The term of `ofSubmodules` in degree `n` is zero exactly when `S n` is the zero
submodule. -/
theorem isZero_ofSubmodules_X_iff (n : ℤ) :
    IsZero ((ofSubmodules φ S hS hφ).X n) ↔ S n = ⊥ := by
  change IsZero (ModuleCat.of R (S n)) ↔ _
  rw [ModuleCat.isZero_of_iff_subsingleton, Submodule.subsingleton_iff_eq_bot]

/-- The complex `ofSubmodules` is exact in degree `n` exactly when every element of `S n` that
`φ` kills is the image under `φ` of an element of `S (n + 1)`. -/
theorem exactAt_ofSubmodules_iff (n : ℤ) :
    (ofSubmodules φ S hS hφ).ExactAt n ↔
      ∀ x ∈ S n, φ x = 0 → ∃ y ∈ S (n + 1), φ y = x := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1) n (n - 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have hn : n = n - 1 + 1 := by omega
  have key1 : ∀ x : S n, (S (n - 1)).subtype
      ((HomologicalComplex.sc' (ofSubmodules φ S hS hφ) (n + 1) n (n - 1)).g.hom x) = φ x :=
    fun x => ofSubmodules_d_apply φ S hS hφ n (n - 1) hn x
  have key2 : ∀ y : S (n + 1), (S n).subtype
      ((HomologicalComplex.sc' (ofSubmodules φ S hS hφ) (n + 1) n (n - 1)).f.hom y) = φ y :=
    fun y => ofSubmodules_d_apply φ S hS hφ (n + 1) n rfl y
  constructor
  · intro h x hx hφx
    obtain ⟨y, hy⟩ := h (⟨x, hx⟩ : S n) (Subtype.ext ((key1 ⟨x, hx⟩).trans hφx))
    exact ⟨(show S (n + 1) from y).1, (show S (n + 1) from y).2,
      (key2 y).symm.trans (congrArg Subtype.val hy)⟩
  · intro h x hx
    have hx' : φ (show S n from x).1 = 0 := (key1 x).symm.trans (congrArg Subtype.val hx)
    obtain ⟨y, hy, hyx⟩ := h _ (show S n from x).2 hx'
    exact ⟨(⟨y, hy⟩ : S (n + 1)), Subtype.ext ((key2 ⟨y, hy⟩).trans hyx)⟩

/-- The homology of `ofSubmodules` in degree `n` vanishes exactly when every element of `S n`
that `φ` kills is the image under `φ` of an element of `S (n + 1)`. -/
theorem isZero_homology_ofSubmodules_iff (n : ℤ) :
    IsZero ((ofSubmodules φ S hS hφ).homology n) ↔
      ∀ x ∈ S n, φ x = 0 → ∃ y ∈ S (n + 1), φ y = x := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, exactAt_ofSubmodules_iff]

end OfSubmodules

section Supported

variable (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]
  (P : ℤ → Prop) [DecidablePred P]

/-- The chain complex of `R`-modules with the module `M` in every degree `n` such that `P n`,
the zero module in the other degrees, and zero differentials. -/
noncomputable def supported : ChainComplex (ModuleCat.{u} R) ℤ :=
  ofSubmodules (0 : M →ₗ[R] M) (fun n => if P n then ⊤ else ⊥) (fun _ _ _ => by simp)
    fun _ => by simp

/-- The module of `supported R M P` in a degree `n` with `P n` is `M`. -/
noncomputable def supportedXEquiv {n : ℤ} (h : P n) : (supported R M P).X n ≃ₗ[R] M :=
  (LinearEquiv.ofEq _ _ (if_pos h)).trans Submodule.topEquiv

variable {R M P}

/-- The module of `supported R M P` in degree `n` is zero exactly when `P n` fails or `M` is
zero. -/
theorem isZero_supported_X_iff (n : ℤ) :
    IsZero ((supported R M P).X n) ↔ ¬ P n ∨ Subsingleton M := by
  rw [supported, isZero_ofSubmodules_X_iff]
  by_cases h : P n
  · simp only [h, if_true, not_true, false_or]
    rw [← Submodule.subsingleton_iff_eq_bot]
    exact ⟨fun _ => (Submodule.topEquiv (R := R) (M := M)).symm.injective.subsingleton,
      fun _ => inferInstance⟩
  · simp [h]

/-- The module of `supported R M P` in a degree `n` where `P n` fails is zero. -/
theorem subsingleton_supported_X {n : ℤ} (h : ¬ P n) : Subsingleton ((supported R M P).X n) :=
  ModuleCat.subsingleton_of_isZero ((isZero_supported_X_iff n).2 (Or.inl h))

/-- The homology of `supported R M P` in degree `n` is zero exactly when `P n` fails or `M` is
zero: the differentials vanish, so the homology is the complex itself. -/
theorem isZero_homology_supported_iff (n : ℤ) :
    IsZero ((supported R M P).homology n) ↔ ¬ P n ∨ Subsingleton M := by
  rw [← isZero_supported_X_iff (R := R) (M := M) (P := P) n]
  unfold supported
  rw [isZero_homology_ofSubmodules_iff, isZero_ofSubmodules_X_iff]
  constructor
  · intro h
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨y, -, hy⟩ := h x hx rfl
    simpa using hy.symm
  · intro h x hx _
    rw [h] at hx
    exact ⟨0, zero_mem _, by simpa using hx.symm⟩

/-- Every module of `supported R M P` is free when `M` is. -/
theorem free_supported_X [Module.Free R M] (n : ℤ) : Module.Free R ((supported R M P).X n) := by
  by_cases h : P n
  · exact Module.Free.of_equiv (supportedXEquiv R M P h).symm
  · have := subsingleton_supported_X (R := R) (M := M) h
    exact Module.Free.of_subsingleton R _

/-- If a module of `supported R M P` in a degree `n` with `P n` is free, then `M` is free. -/
theorem free_of_free_supported_X {n : ℤ} (h : P n) [Module.Free R ((supported R M P).X n)] :
    Module.Free R M :=
  Module.Free.of_equiv (supportedXEquiv R M P h)

/-- Every module of `supported R M P` is projective when `M` is. -/
theorem projective_supported_X [Module.Projective R M] (n : ℤ) :
    Module.Projective R ((supported R M P).X n) := by
  by_cases h : P n
  · exact Module.Projective.of_equiv (supportedXEquiv R M P h).symm
  · have := subsingleton_supported_X (R := R) (M := M) h
    exact Module.Projective.of_free

/-- If a module of `supported R M P` in a degree `n` with `P n` is projective, then `M` is
projective. -/
theorem projective_of_projective_supported_X {n : ℤ} (h : P n)
    [Module.Projective R ((supported R M P).X n)] : Module.Projective R M :=
  Module.Projective.of_equiv (supportedXEquiv R M P h)

/-- The direct sum of the modules of `supported R M P` is finitely generated when `M` is and
`P` holds for finitely many integers only. -/
theorem finite_directSum_supported (hP : {n | P n}.Finite) [Module.Finite R M] :
    Module.Finite R (⨁ n : ℤ, (supported R M P).X n) := by
  refine DirectSum.finite_of_finset _ hP.toFinset (fun n hn => ?_) fun n hn => ?_
  · exact subsingleton_supported_X (by simpa using hn)
  · exact Module.Finite.equiv (supportedXEquiv R M P (by simpa using hn)).symm

/-- The direct sum of the modules of `supported R M P` is not finitely generated when `M` is
not zero and `P` holds for infinitely many integers. -/
theorem not_finite_directSum_supported (hP : {n | P n}.Infinite) [Nontrivial M] :
    ¬ Module.Finite R (⨁ n : ℤ, (supported R M P).X n) := by
  intro h
  obtain ⟨s, hs⟩ := DirectSum.exists_finset_of_finite (R := R) fun n : ℤ => (supported R M P).X n
  refine hP (s.finite_toSet.subset fun n hn => ?_)
  by_contra hns
  have := hs n hns
  exact not_subsingleton M (supportedXEquiv R M P hn).symm.injective.subsingleton

/-- If the direct sum of the modules of `supported R M P` is finitely generated and `P` holds
somewhere, then `M` is finitely generated. -/
theorem finite_of_finite_directSum_supported {n : ℤ} (h : P n)
    [Module.Finite R (⨁ n : ℤ, (supported R M P).X n)] : Module.Finite R M :=
  have := DirectSum.finite_summand (R := R) (fun n : ℤ => (supported R M P).X n) n
  Module.Finite.equiv (supportedXEquiv R M P h)

end Supported

section MulRight

variable {R : Type u} [Ring R] (a : R)

/-- The endomorphism `(x, y) ↦ (0, x * a)` of the `R`-module `R × R`. -/
def mulRightMap : R × R →ₗ[R] R × R :=
  (LinearMap.inr R R R).comp ((LinearMap.toSpanSingleton R R a).comp (LinearMap.fst R R R))

/-- The submodules of `R × R` in the complex `mulRight a`: the first factor in degree `1`, the
second factor in degree `0`, zero in the other degrees. -/
def mulRightSubmodule (R : Type u) [Ring R] (n : ℤ) : Submodule R (R × R) :=
  if n = 1 then LinearMap.ker (LinearMap.snd R R R)
  else if n = 0 then LinearMap.ker (LinearMap.fst R R R) else ⊥

/-- The map `mulRightMap a` sends `(x, y)` to `(0, x * a)`. -/
theorem mulRightMap_apply (p : R × R) : mulRightMap a p = (0, p.1 * a) := by
  simp [mulRightMap]

/-- A pair lies in the submodule of degree `1` exactly when its second entry is `0`. -/
theorem mem_mulRightSubmodule_one (p : R × R) : p ∈ mulRightSubmodule R 1 ↔ p.2 = 0 := by
  simp [mulRightSubmodule]

/-- A pair lies in the submodule of degree `0` exactly when its first entry is `0`. -/
theorem mem_mulRightSubmodule_zero (p : R × R) : p ∈ mulRightSubmodule R 0 ↔ p.1 = 0 := by
  simp [mulRightSubmodule]

/-- In the degrees other than `0` and `1` the submodule is zero. -/
theorem mulRightSubmodule_eq_bot {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    mulRightSubmodule R n = ⊥ := by
  simp [mulRightSubmodule, h0, h1]

/-- The chain complex `R → R` of `R`-modules, with `R` in degrees `1` and `0` and zero
elsewhere, whose differential is right multiplication by `a`.  It is realised inside `R × R`:
the term of degree `1` is the first factor and the term of degree `0` is the second. -/
noncomputable def mulRight : ChainComplex (ModuleCat.{u} R) ℤ :=
  ofSubmodules (mulRightMap a) (mulRightSubmodule R)
    (fun n x hx => by
      rw [mulRightMap_apply]
      by_cases h0 : n = 0
      · subst h0
        exact (mem_mulRightSubmodule_zero _).2 rfl
      · by_cases h1 : n = -1
        · subst h1
          have : x.1 = 0 := (mem_mulRightSubmodule_zero x).1 (by simpa using hx)
          rw [this, zero_mul]
          exact zero_mem _
        · rw [mulRightSubmodule_eq_bot (by omega) (by omega)] at hx
          rw [(Submodule.mem_bot R).1 hx, Prod.fst_zero, zero_mul]
          exact zero_mem _)
    fun x => by simp [mulRightMap_apply]

/-- The modules of `mulRight a` outside the degrees `0` and `1` are zero. -/
theorem isZero_mulRight_X {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : IsZero ((mulRight a).X n) :=
  (isZero_ofSubmodules_X_iff _ _ _ _ n).2 (mulRightSubmodule_eq_bot h0 h1)

/-- The module of `mulRight a` in degree `1` is `R`. -/
noncomputable def mulRightXOneEquiv : (mulRight a).X 1 ≃ₗ[R] R where
  toFun x := (show mulRightSubmodule R 1 from x).1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := (⟨(r, 0), (mem_mulRightSubmodule_one _).2 rfl⟩ : mulRightSubmodule R 1)
  left_inv x := by
    have hx := (mem_mulRightSubmodule_one _).1 (show mulRightSubmodule R 1 from x).2
    exact Subtype.ext (Prod.ext rfl hx.symm)
  right_inv _ := rfl

/-- The module of `mulRight a` in degree `0` is `R`. -/
noncomputable def mulRightXZeroEquiv : (mulRight a).X 0 ≃ₗ[R] R where
  toFun x := (show mulRightSubmodule R 0 from x).1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := (⟨(0, r), (mem_mulRightSubmodule_zero _).2 rfl⟩ : mulRightSubmodule R 0)
  left_inv x := by
    have hx := (mem_mulRightSubmodule_zero _).1 (show mulRightSubmodule R 0 from x).2
    exact Subtype.ext (Prod.ext hx.symm rfl)
  right_inv _ := rfl

/-- Every module of `mulRight a` is free. -/
theorem free_mulRight_X (n : ℤ) : Module.Free R ((mulRight a).X n) := by
  by_cases h1 : n = 1
  · subst h1
    exact Module.Free.of_equiv (mulRightXOneEquiv a).symm
  · by_cases h0 : n = 0
    · subst h0
      exact Module.Free.of_equiv (mulRightXZeroEquiv a).symm
    · have := ModuleCat.subsingleton_of_isZero (isZero_mulRight_X a h0 h1)
      exact Module.Free.of_subsingleton R _

/-- The direct sum of the modules of `mulRight a` is finitely generated. -/
theorem finite_directSum_mulRight : Module.Finite R (⨁ n : ℤ, (mulRight a).X n) := by
  refine DirectSum.finite_of_finset _ {0, 1} (fun n hn => ?_) fun n _ => ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ModuleCat.subsingleton_of_isZero (isZero_mulRight_X a hn.1 hn.2)
  · have := free_mulRight_X a n
    by_cases h1 : n = 1
    · subst h1
      exact Module.Finite.equiv (mulRightXOneEquiv a).symm
    · by_cases h0 : n = 0
      · subst h0
        exact Module.Finite.equiv (mulRightXZeroEquiv a).symm
      · have := ModuleCat.subsingleton_of_isZero (isZero_mulRight_X a h0 h1)
        infer_instance

/-- All homology modules of `mulRight a` vanish exactly when right multiplication by `a` is a
bijection of `R`. -/
theorem isZero_homology_mulRight_iff :
    (∀ n : ℤ, IsZero ((mulRight a).homology n)) ↔
      (∀ r : R, r * a = 0 → r = 0) ∧ ∀ s : R, ∃ r : R, r * a = s := by
  unfold mulRight
  simp only [isZero_homology_ofSubmodules_iff, mulRightMap_apply]
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun s => ?_⟩
    · obtain ⟨y, hy, hyr⟩ := h 1 (r, 0) ((mem_mulRightSubmodule_one _).2 rfl) (by simp [hr])
      rw [mulRightSubmodule_eq_bot (by norm_num) (by norm_num), Submodule.mem_bot] at hy
      subst hy
      simpa using (congrArg Prod.fst hyr).symm
    · obtain ⟨y, -, hys⟩ := h 0 (0, s) ((mem_mulRightSubmodule_zero _).2 rfl) (by simp)
      exact ⟨y.1, by simpa using congrArg Prod.snd hys⟩
  · rintro ⟨h1, h2⟩ n x hx hφ
    by_cases hn1 : n = 1
    · subst hn1
      have hx2 := (mem_mulRightSubmodule_one x).1 hx
      have hx1 : x.1 = 0 := h1 _ (by simpa using congrArg Prod.snd hφ)
      exact ⟨0, zero_mem _, by simp [Prod.ext_iff, hx1, hx2]⟩
    · by_cases hn0 : n = 0
      · subst hn0
        have hx1 := (mem_mulRightSubmodule_zero x).1 hx
        obtain ⟨r, hr⟩ := h2 x.2
        exact ⟨(r, 0), (mem_mulRightSubmodule_one _).2 rfl, by simp [Prod.ext_iff, hr, hx1]⟩
      · rw [mulRightSubmodule_eq_bot hn0 hn1, Submodule.mem_bot] at hx
        exact ⟨0, zero_mem _, by simp [hx]⟩

end MulRight

end ChainComplex

section ProjectiveNotFree

variable (A B : Type*) [CommRing A] [CommRing B]

/-- The ideal `A × 0` of a product `A × B` of commutative rings is a projective module over
`A × B`: it is a direct summand of `A × B`. -/
theorem Ideal.projective_prod_top_bot :
    Module.Projective (A × B) (Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)) := by
  refine Module.Projective.of_split (Submodule.subtype _)
    (LinearMap.codRestrict _ (LinearMap.mulLeft (A × B) ((1, 0) : A × B)) fun x => ?_) ?_
  · simp [Ideal.mem_prod]
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have hx : (x : A × B).2 = 0 := by
      have := (Ideal.mem_prod (I := (⊤ : Ideal A)) (J := (⊥ : Ideal B))).1 x.2
      simpa using this.2
    change ((1, 0) : A × B) * (x : A × B) = (x : A × B)
    exact Prod.ext (by simp) (by simp [hx])

/-- The ideal `A × 0` of a product `A × B` of nontrivial commutative rings is not a free module
over `A × B`: it is not zero, and the element `(0, 1)` annihilates it. -/
theorem Ideal.not_free_prod_top_bot [Nontrivial A] [Nontrivial B] :
    ¬ Module.Free (A × B) (Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)) := by
  intro h
  let b := Module.Free.chooseBasis (A × B) (Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B))
  have hann : ∀ x : Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B), ((0, 1) : A × B) • x = 0 := fun x => by
    have hx : (x : A × B).2 = 0 := by
      have := (Ideal.mem_prod (I := (⊤ : Ideal A)) (J := (⊥ : Ideal B))).1 x.2
      simpa using this.2
    exact Subtype.ext (by simp [Prod.ext_iff, hx])
  by_cases hι : Nonempty (Module.Free.ChooseBasisIndex (A × B)
      (Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)))
  · obtain ⟨i⟩ := hι
    have h1 : b.repr (((0, 1) : A × B) • b i) = Finsupp.single i ((0, 1) : A × B) := by
      rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hann, map_zero] at h1
    have h2 : ((0, 1) : A × B) = 0 := by
      simpa using (Finsupp.single_eq_zero.1 h1.symm)
    exact one_ne_zero (congrArg Prod.snd h2)
  · have hsub : Subsingleton (Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)) := by
      have : IsEmpty (Module.Free.ChooseBasisIndex (A × B)
          (Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B))) := not_nonempty_iff.1 hι
      exact b.repr.injective.subsingleton
    have h10 : (⟨((1, 0) : A × B), by simp [Ideal.mem_prod]⟩ :
        Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B)) = 0 := Subsingleton.elim _ _
    exact one_ne_zero (congrArg (fun x : Ideal.prod (⊤ : Ideal A) (⊥ : Ideal B) =>
      (x : A × B).1) h10)

/-- The abelian group `ℤ / 2` is not a projective `ℤ`-module: a projective module embeds into
a free one, which has no torsion. -/
theorem ZMod.not_projective_int_two : ¬ Module.Projective ℤ (ZMod 2) := by
  intro h
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := ℤ) (P := ZMod 2)).1 h
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul]
    have : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have h0 : s 1 = 0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have h1 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun f : ZMod 2 →ₗ[ℤ] ZMod 2 => f 1) hs
    simpa [h0] using this.symm
  exact absurd h1 (by decide)

end ProjectiveNotFree
