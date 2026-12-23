/-
The Cech-de Rham complex of the projective line with coefficients in a module.
-/
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-!
# de Rham cohomology of the projective line with coefficients

For a torsion-free `R`-module `M` let `L = M[t, t⁻¹]`, written `ℤ →₀ M`, so that the functions on
the two charts and on the overlap are `M[t]`, `M[t⁻¹]` and `L`, and their differentials, written
in `dt`, are `M[t]`, `t⁻² M[t⁻¹]` and `L`. The total complex

`M[t] × M[t⁻¹] → M[t] × t⁻² M[t⁻¹] × L → L`

has cohomology `M`, `0`, `M`: the constants, nothing, and the residue of the class `dt/t`
(`ker_first`, `ker_second_eq_range_first`, `quotientEquiv`). These are the homotopy groups of the
tangent complex at the trivial local system on the projective line.
-/

noncomputable section

namespace LanglandsStatement.ProjectiveLineDeRham

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The derivative on the overlap. -/
def deriv : (ℤ →₀ M) →ₗ[R] (ℤ →₀ M) :=
  Finsupp.lsum R fun i ↦ i • Finsupp.lsingle (i - 1)

/-- The coefficients of the derivative. -/
@[simp]
theorem deriv_apply (l : ℤ →₀ M) (j : ℤ) : deriv R M l j = (j + 1) • l (j + 1) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i m =>
    by_cases h : i = j + 1
    · subst h; simp [deriv]
    · simp [deriv, Finsupp.single_eq_of_ne (Ne.symm h),
        Finsupp.single_eq_of_ne (show j ≠ i - 1 by omega)]

/-- Functions on the chart at zero, and also their differentials. -/
abbrev zeroChart : Submodule R (ℤ →₀ M) := Finsupp.supported M R (Set.Ici 0)

/-- Functions on the chart at infinity. -/
abbrev infinityChart : Submodule R (ℤ →₀ M) := Finsupp.supported M R (Set.Iic 0)

/-- Differentials on the chart at infinity. -/
abbrev infinityForms : Submodule R (ℤ →₀ M) := Finsupp.supported M R (Set.Iic (-2))

/-- The derivative keeps the chart at zero. -/
theorem deriv_mem_zeroChart {p : ℤ →₀ M} (hp : p ∈ zeroChart R M) :
    deriv R M p ∈ zeroChart R M := by
  rw [zeroChart, Finsupp.mem_supported'] at hp ⊢
  intro j hj
  rw [Set.mem_Ici, not_le] at hj
  by_cases h : j + 1 = 0
  · simp [h]
  · simp [hp (j + 1) (by simp; omega)]

/-- The derivative sends functions at infinity to differentials there. -/
theorem deriv_mem_infinityForms {q : ℤ →₀ M} (hq : q ∈ infinityChart R M) :
    deriv R M q ∈ infinityForms R M := by
  rw [infinityChart, Finsupp.mem_supported'] at hq
  rw [infinityForms, Finsupp.mem_supported']
  intro j hj
  rw [Set.mem_Iic, not_le] at hj
  by_cases h : j + 1 = 0
  · simp [h]
  · simp [hq (j + 1) (by simp; omega)]

/-- The first differential of the total complex. -/
def first : zeroChart R M × infinityChart R M →ₗ[R]
    zeroChart R M × infinityForms R M × (ℤ →₀ M) :=
  (((deriv R M).restrict fun _ ↦ deriv_mem_zeroChart R M) ∘ₗ LinearMap.fst R _ _).prod
    ((((deriv R M).restrict fun _ ↦ deriv_mem_infinityForms R M) ∘ₗ LinearMap.snd R _ _).prod
      ((infinityChart R M).subtype ∘ₗ LinearMap.snd R _ _ -
        (zeroChart R M).subtype ∘ₗ LinearMap.fst R _ _))

/-- The second differential of the total complex. -/
def second : zeroChart R M × infinityForms R M × (ℤ →₀ M) →ₗ[R] (ℤ →₀ M) :=
  (infinityForms R M).subtype ∘ₗ LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _ -
    (zeroChart R M).subtype ∘ₗ LinearMap.fst R _ _ -
      deriv R M ∘ₗ LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _

/-- The constants, as sections on both charts. -/
def constants : M →ₗ[R] zeroChart R M × infinityChart R M :=
  ((Finsupp.lsingle 0).codRestrict _ fun m ↦ Finsupp.single_mem_supported R m (by simp)).prod
    ((Finsupp.lsingle 0).codRestrict _ fun m ↦ Finsupp.single_mem_supported R m (by simp))

/-- Constants are distinct. -/
theorem injective_constants : Function.Injective (constants R M) := fun _ _ h ↦
  Finsupp.single_injective 0 (congrArg (fun x ↦ (x.1 : ℤ →₀ M)) h)

/-- The composite of the two differentials is zero. -/
theorem second_comp_first : second R M ∘ₗ first R M = 0 := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun j ↦ ?_
  simp [first, second]

/-- **Degree zero: the constants.** -/
theorem ker_first [IsAddTorsionFree M] :
    LinearMap.ker (first R M) = LinearMap.range (constants R M) := by
  refine le_antisymm ?_ ?_
  · rintro ⟨p, q⟩ h
    simp only [LinearMap.mem_ker, first, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sub_apply,
      Submodule.subtype_apply, sub_eq_zero] at h
    obtain ⟨hp, -, hpq⟩ := h
    have hp0 : (p : ℤ →₀ M) = Finsupp.single 0 ((p : ℤ →₀ M) 0) := Finsupp.ext fun j ↦ by
      by_cases hj : j = 0
      · simp [hj]
      · have h1 := DFunLike.congr_fun (congrArg Subtype.val hp) (j - 1)
        simp [LinearMap.restrict_apply, hj] at h1
        simp [Finsupp.single_eq_of_ne hj, h1]
    exact ⟨(p : ℤ →₀ M) 0, Prod.ext (Subtype.ext hp0.symm) (Subtype.ext (hp0.symm.trans hpq.symm))⟩
  · rintro _ ⟨m, rfl⟩
    have hd : deriv R M (Finsupp.single 0 m) = 0 := by simp [deriv]
    simp [constants, first, LinearMap.restrict_apply]
    exact ⟨hd, hd, sub_self _⟩

/-- **Degree one: nothing.** A cocycle is the differential of the two halves of its function. -/
theorem ker_second_eq_range_first : LinearMap.ker (second R M) = LinearMap.range (first R M) := by
  classical
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.2 (second_comp_first R M))
  rintro ⟨a, b, l⟩ h
  simp only [LinearMap.mem_ker, second, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Submodule.subtype_apply] at h
  have h' : ∀ j, (b : ℤ →₀ M) j - (a : ℤ →₀ M) j = (j + 1) • l (j + 1) := fun j ↦
    sub_eq_zero.1 (by simpa using DFunLike.congr_fun h j)
  have hp : -l.filter (0 < ·) ∈ zeroChart R M := (zeroChart R M).neg_mem <| by
    rw [zeroChart, Finsupp.mem_supported']
    exact fun j hj ↦ Finsupp.filter_apply_neg _ _ fun hpos ↦ hj (Set.mem_Ici.2 hpos.le)
  have hq : l.filter (fun j ↦ ¬0 < j) ∈ infinityChart R M := by
    rw [infinityChart, Finsupp.mem_supported']
    exact fun j hj ↦ Finsupp.filter_apply_neg _ _ fun hn ↦ hj (Set.mem_Iic.2 (not_lt.1 hn))
  refine ⟨(⟨_, hp⟩, ⟨_, hq⟩), Prod.ext (Subtype.ext (Finsupp.ext fun j ↦ ?_))
    (Prod.ext (Subtype.ext (Finsupp.ext fun j ↦ ?_)) ?_)⟩
  · simp only [first, LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.restrict_apply, deriv_apply, Finsupp.neg_apply, Finsupp.filter_apply, smul_neg]
    by_cases hj : 0 ≤ j
    · have hb : (b : ℤ →₀ M) j = 0 := (Finsupp.mem_supported' R _).1 b.2 j (by simp; omega)
      rw [if_pos (by omega), ← h', hb, zero_sub, neg_neg]
    · have ha : (a : ℤ →₀ M) j = 0 := (Finsupp.mem_supported' R _).1 a.2 j (by simp; omega)
      rw [if_neg (by omega), smul_zero, neg_zero, ha]
  · simp only [first, LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.restrict_apply, deriv_apply, Finsupp.filter_apply]
    by_cases hj : j ≤ -2
    · have ha : (a : ℤ →₀ M) j = 0 := (Finsupp.mem_supported' R _).1 a.2 j (by simp; omega)
      rw [if_pos (by omega), ← h', ha, sub_zero]
    · have hb : (b : ℤ →₀ M) j = 0 := (Finsupp.mem_supported' R _).1 b.2 j (by simp; omega)
      rw [hb]
      by_cases hj' : j + 1 = 0
      · simp [hj']
      · rw [if_neg (by omega), smul_zero]
  · simp only [first, LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Submodule.subtype_apply, sub_neg_eq_add]
    rw [add_comm]
    exact Finsupp.filter_add_filter_not l _

/-- The residue: the coefficient of `dt/t`. -/
def residue : (ℤ →₀ M) →ₗ[R] M :=
  Finsupp.lapply (-1)

/-- The residue kills exactly the boundaries. -/
theorem ker_residue : LinearMap.ker (residue R M) = LinearMap.range (second R M) := by
  classical
  refine le_antisymm (fun l hl ↦ ?_) ?_
  · have ha : -l.filter (fun j ↦ 0 ≤ j) ∈ zeroChart R M := (zeroChart R M).neg_mem <| by
      rw [zeroChart, Finsupp.mem_supported']
      exact fun j hj ↦ Finsupp.filter_apply_neg _ _ fun h ↦ hj h
    have hb : l.filter (fun j ↦ ¬0 ≤ j) ∈ infinityForms R M := by
      rw [infinityForms, Finsupp.mem_supported']
      intro j hj
      rw [Set.mem_Iic] at hj
      by_cases h : 0 ≤ j
      · exact Finsupp.filter_apply_neg _ _ (not_not_intro h)
      · obtain rfl : j = -1 := by omega
        rw [Finsupp.filter_apply_pos (fun i : ℤ ↦ ¬0 ≤ i) l h]
        exact hl
    refine ⟨(⟨_, ha⟩, ⟨_, hb⟩, 0), ?_⟩
    have hl' := Finsupp.filter_add_filter_not l (fun j : ℤ ↦ 0 ≤ j)
    simp only [second, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Submodule.subtype_apply, map_zero, sub_zero, sub_neg_eq_add]
    rw [add_comm]
    exact hl'
  · rintro _ ⟨⟨a, b, l⟩, rfl⟩
    have ha : (a : ℤ →₀ M) (-1) = 0 := (Finsupp.mem_supported' R _).1 a.2 _ (by simp)
    have hb : (b : ℤ →₀ M) (-1) = 0 := (Finsupp.mem_supported' R _).1 b.2 _ (by simp)
    simp [residue, second, ha, hb]

/-- **Degree two: the residue.** -/
def quotientEquiv : ((ℤ →₀ M) ⧸ LinearMap.range (second R M)) ≃ₗ[R] M :=
  Submodule.quotEquivOfEq _ _ (ker_residue R M).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective (residue R M) fun m ↦
      ⟨Finsupp.single (-1) m, by simp [residue]⟩

end LanglandsStatement.ProjectiveLineDeRham
