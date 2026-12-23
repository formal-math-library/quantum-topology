import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.GradedModule.Shift
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.ObjectProperty.ShiftAdditive
import Mathlib.Data.Int.LeastGreatest
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Graded modules that are bounded below

Let `𝒜` be a `ℤ`-grading of a ring with no nonzero element of degree less than some `n₀`, as
for the quiver Hecke algebras `R(ν)`: the grading is bounded below. A finitely generated graded
module over `𝒜` is bounded below: its components of sufficiently small degree are zero. A
nonzero graded module that is bounded below is not isomorphic to a proper shift of itself,
since the least degree in which it is not zero moves with the shift.

The last statement is the hypothesis under which the split Grothendieck group of the finitely
generated projective graded modules is free over the Laurent polynomials: the shift acts freely
on the isomorphism classes of the nonzero modules.

## Main results

* `GradedModuleCatB.exists_deg_eq_bot_of_forall_eq_zero`,
  `GradedModuleCatB.exists_deg_eq_bot_of_finite`: a finitely generated graded module is bounded
  below, for a grading by additive subgroups and for a grading by submodules.
* `GradedModuleCatB.eq_zero_of_iso_shift`: `M ≅ M.shift s` forces `s = 0` for a nonzero graded
  module `M` that is bounded below.
* `GradedModuleCatB.eq_zero_of_iso_shift_of_isFGProjective`: the same in the category of
  finitely generated projective graded modules, `P ≅ P⟦s⟧` forces `s = 0`.
-/

universe u w

open CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The sum of the components of degree at least `d` of a graded module decreases with `d`. -/
theorem iSup_deg_ge_anti (M : GradedModuleCatB 𝒜) {a b : ℤ} (hab : a ≤ b) :
    (⨆ m, ⨆ (_ : b ≤ m), M.deg m) ≤ ⨆ m, ⨆ (_ : a ≤ m), M.deg m :=
  iSup_mono fun _ => iSup_le fun hm => le_iSup_of_le (hab.trans hm) le_rfl

/-- Every element of a graded module lies in the sum of the components of degree at least `d`,
for some `d`. -/
theorem exists_mem_iSup_deg_ge (M : GradedModuleCatB 𝒜) (x : M) :
    ∃ d : ℤ, x ∈ ⨆ m, ⨆ (_ : d ≤ m), M.deg m := by
  have hx : x ∈ ⨆ n, M.deg n := by
    rw [((GradedModule.isInternal_addSubgroup_iff M.deg).1 M.isInternal).2]; trivial
  refine AddSubgroup.iSup_induction M.deg (C := fun x => ∃ d : ℤ, x ∈ ⨆ m, ⨆ (_ : d ≤ m), M.deg m)
    hx (fun n y hy => ?_) ⟨0, zero_mem _⟩ ?_
  · exact ⟨n, AddSubgroup.mem_iSup_of_mem n (AddSubgroup.mem_iSup_of_mem le_rfl hy)⟩
  · rintro y z ⟨d, hd⟩ ⟨e, he⟩
    exact ⟨min d e, add_mem (M.iSup_deg_ge_anti (min_le_left d e) hd)
      (M.iSup_deg_ge_anti (min_le_right d e) he)⟩

/-- Over a graded ring with no nonzero element of degree less than `n₀`, the product of a ring
element and a sum of homogeneous elements of degree at least `d` is a sum of homogeneous
elements of degree at least `n₀ + d`. -/
theorem smul_mem_iSup_deg_ge {n₀ : ℤ} (h𝒜 : ∀ n < n₀, ∀ a ∈ 𝒜 n, a = 0)
    (M : GradedModuleCatB 𝒜) (a : A) {d : ℤ} {x : M} (hx : x ∈ ⨆ m, ⨆ (_ : d ≤ m), M.deg m) :
    a • x ∈ ⨆ m, ⨆ (_ : n₀ + d ≤ m), M.deg m := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul]
  refine sum_mem fun i _ => ?_
  by_cases hi : i < n₀
  · rw [h𝒜 i hi _ (SetLike.coe_mem _), zero_smul]
    exact zero_mem _
  · refine AddSubgroup.iSup_induction (fun m => ⨆ (_ : d ≤ m), M.deg m)
      (C := fun x => ((DirectSum.decompose 𝒜 a i : 𝒜 i) : A) • x ∈
        ⨆ m, ⨆ (_ : n₀ + d ≤ m), M.deg m) hx (fun m y hy => ?_) (by simp) ?_
    · by_cases hm : d ≤ m
      · rw [iSup_pos hm] at hy
        exact AddSubgroup.mem_iSup_of_mem (i + m) (AddSubgroup.mem_iSup_of_mem
          (add_le_add (not_lt.1 hi) hm) (M.smul_mem (SetLike.coe_mem _) hy))
      · rw [iSup_neg hm] at hy
        rw [(AddSubgroup.mem_bot).1 hy, smul_zero]
        exact zero_mem _
    · intro y z hy hz
      rw [smul_add]
      exact add_mem hy hz

/-- A finitely generated graded module over a graded ring with no nonzero element of degree
less than `n₀` is bounded below: its components of sufficiently small degree are zero. -/
theorem exists_deg_eq_bot_of_forall_eq_zero (h𝒜 : ∃ n₀ : ℤ, ∀ n < n₀, ∀ a ∈ 𝒜 n, a = 0)
    (M : GradedModuleCatB 𝒜) [Module.Finite A M] : ∃ d₀ : ℤ, ∀ n < d₀, M.deg n = ⊥ := by
  classical
  obtain ⟨n₀, h𝒜⟩ := h𝒜
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
  -- a common lower bound for the degrees of the generators
  have hd : ∃ d : ℤ, ∀ s ∈ S, s ∈ ⨆ m, ⨆ (_ : d ≤ m), M.deg m := by
    clear hS
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert s S _ ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨e, he⟩ := M.exists_mem_iSup_deg_ge s
      refine ⟨min d e, fun t ht => ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact M.iSup_deg_ge_anti (min_le_right d e) he
      · exact M.iSup_deg_ge_anti (min_le_left d e) (hd t ht)
  obtain ⟨d, hd⟩ := hd
  -- every element is a sum of homogeneous elements of degree at least `n₀ + d`
  have key : ∀ x : M, ∀ b : A, b • x ∈ ⨆ m, ⨆ (_ : n₀ + d ≤ m), M.deg m := by
    intro x
    have hx : x ∈ Submodule.span A (S : Set M) := by rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem s hs => exact fun b => M.smul_mem_iSup_deg_ge h𝒜 b (hd s hs)
    | zero => exact fun b => by simp
    | add y z _ _ hy hz => exact fun b => by rw [smul_add]; exact add_mem (hy b) (hz b)
    | smul a y _ hy => exact fun b => by rw [smul_smul]; exact hy (b * a)
  refine ⟨n₀ + d, fun n hn => ?_⟩
  have hind := ((GradedModule.isInternal_addSubgroup_iff M.deg).1 M.isInternal).1
  have hle : M.deg n ≤ ⨆ (j : ℤ) (_ : j ≠ n), M.deg j := fun x _ => by
    have h := key x 1
    rw [one_smul] at h
    have hmono : (⨆ m, ⨆ (_ : n₀ + d ≤ m), M.deg m) ≤ ⨆ (j : ℤ) (_ : j ≠ n), M.deg j :=
      iSup_mono fun m => iSup_le fun hm => le_iSup_of_le (fun hmn : m = n => by omega) le_rfl
    exact hmono h
  exact (hind n).eq_bot_of_le hle

/-- Isomorphic graded modules have the same zero components. -/
theorem deg_eq_bot_iff_of_iso {M N : GradedModuleCatB 𝒜} (e : M ≅ N) (n : ℤ) :
    M.deg n = ⊥ ↔ N.deg n = ⊥ := by
  simp only [AddSubgroup.eq_bot_iff_forall]
  constructor
  · intro h y hy
    have hy' : (linearEquivOfIso e) ((linearEquivOfIso e).symm y) ∈ N.deg n := by
      rwa [LinearEquiv.apply_symm_apply]
    have := h _ ((linearEquivOfIso_mem_deg e n _).2 hy')
    rwa [LinearEquiv.map_eq_zero_iff] at this
  · intro h x hx
    have := h _ ((linearEquivOfIso_mem_deg e n x).1 hx)
    rwa [LinearEquiv.map_eq_zero_iff] at this

/-- A nonzero graded module that is bounded below is not isomorphic to a proper shift of
itself. -/
theorem eq_zero_of_iso_shift {M : GradedModuleCatB 𝒜} (h0 : ∃ x : M, x ≠ 0)
    (hM : ∃ d : ℤ, ∀ n < d, M.deg n = ⊥) {s : ℤ} (e : M ≅ M.shift s) : s = 0 := by
  obtain ⟨d₀, hd₀⟩ := hM
  -- the degrees in which the module is not zero have a least element
  have hne : ∃ n : ℤ, M.deg n ≠ ⊥ := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := h0
    have htop := ((GradedModule.isInternal_addSubgroup_iff M.deg).1 M.isInternal).2
    have hx' : x ∈ (⨆ n, M.deg n : AddSubgroup M) := by rw [htop]; trivial
    rw [show (⨆ n, M.deg n : AddSubgroup M) = ⊥ from by simp [h]] at hx'
    exact hx ((AddSubgroup.mem_bot).1 hx')
  obtain ⟨n₁, hn₁, hmin⟩ := Int.exists_least_of_bdd (P := fun n => M.deg n ≠ ⊥)
    ⟨d₀, fun z hz => not_lt.1 fun h => hz (hd₀ z h)⟩ hne
  have hiff : ∀ n : ℤ, M.deg n = ⊥ ↔ M.deg (n - s) = ⊥ := fun n => deg_eq_bot_iff_of_iso e n
  have h1 : n₁ ≤ n₁ - s := hmin _ fun h => hn₁ ((hiff n₁).2 h)
  have h2 : n₁ ≤ n₁ + s := hmin _ fun h => hn₁ (by
    have := (hiff (n₁ + s)).1 h
    rwa [add_sub_cancel_right] at this)
  omega

end GradedModuleCatB

namespace GradedModuleCatB

variable {k : Type*} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- A finitely generated graded module over a graded algebra that is bounded below is bounded
below: its components of sufficiently small degree are zero. -/
theorem exists_deg_eq_bot_of_finite (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (M : GradedModuleCatB 𝒜) [Module.Finite A M] : ∃ d : ℤ, ∀ n < d, M.deg n = ⊥ := by
  obtain ⟨m₀, h⟩ := hbdd
  exact exists_deg_eq_bot_of_forall_eq_zero
    ⟨m₀, fun m hm a ha => by rwa [h m hm, Submodule.mem_bot] at ha⟩ M

/-- A nonzero finitely generated projective graded module over a graded algebra that is bounded
below is not isomorphic to a proper shift of itself, in the category of finitely generated
projective graded modules with its shift. -/
theorem eq_zero_of_iso_shift_of_isFGProjective (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (P : (isFGProjective 𝒜).FullSubcategory) (hP : ¬ Limits.IsZero P) {s : ℤ} (e : P ≅ P⟦s⟧) :
    s = 0 := by
  have : Module.Finite A P.obj := P.property.1
  refine eq_zero_of_iso_shift ?_ (exists_deg_eq_bot_of_finite hbdd P.obj)
    ((isFGProjective 𝒜).ι.mapIso e ≪≫ ((isFGProjective 𝒜).ι.commShiftIso s).app P)
  by_contra h
  push Not at h
  refine hP ((Limits.IsZero.iff_id_eq_zero P).2
    (ObjectProperty.hom_ext _ (hom_ext_apply fun x => ?_)))
  rw [h x]
  exact (h _).symm

end GradedModuleCatB
