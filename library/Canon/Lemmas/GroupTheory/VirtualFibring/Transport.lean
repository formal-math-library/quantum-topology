/-
Moving characters with finitely generated kernel to a group containing a subgroup of finite index.
-/
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Ring

/-!
# Characters with finitely generated kernel along finite index

A surjection onto the integers with finitely generated kernel restricts on a subgroup of finite
index to a positive multiple of such a surjection.  So if a group has a subgroup of finite index on
which these surjections approximate every real character, then so has every group in which it
has finite index, with a normal subgroup.

* `VirtualFibring.exists_surjective_fg_ker_comp`
* `VirtualFibring.exists_normal_fg_ker_of_injective`
-/

namespace VirtualFibring

/-- A surjection onto the integers with finitely generated kernel is on a subgroup of finite index
a positive multiple of one. -/
theorem exists_surjective_fg_ker_comp {A B : Type*} [Group A] [Group B] (j : B →* A)
    (hj : Function.Injective j) (hfin : j.range.FiniteIndex) {ψ : A →* Multiplicative ℤ}
    (hψ : Function.Surjective ψ) (hfg : ψ.ker.FG) :
    ∃ (d : ℤ) (χ : B →* Multiplicative ℤ), 0 < d ∧ Function.Surjective χ ∧ χ.ker.FG ∧
      ∀ g, (ψ (j g)).toAdd = d * (χ g).toAdd := by
  obtain ⟨a, ha⟩ := hψ (Multiplicative.ofAdd 1)
  obtain ⟨n, hn, -, hna⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero a
  obtain ⟨b, hb⟩ := hna
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (MonoidHom.range (ψ.comp j)).toAddSubgroup'
  have hdvd : ∀ g, |d| ∣ (ψ (j g)).toAdd := fun g => by
    have : (ψ (j g)).toAdd ∈ (MonoidHom.range (ψ.comp j)).toAddSubgroup' := ⟨g, rfl⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at this
    obtain ⟨k, hk⟩ := this
    exact (abs_dvd _ _).2 ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
  have hd0 : 0 < |d| := abs_pos.2 fun h0 => by
    obtain ⟨k, hk⟩ := hdvd b
    have e : (n : ℤ) = |d| * k := by
      rw [← hk, hb, map_pow, ha]
      simp
    simp [h0] at e
    omega
  let χ : B →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd ((ψ (j g)).toAdd / |d|)) fun g g' => by
      rw [map_mul, map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hdvd g), ofAdd_add]
  have hχ : ∀ g, (ψ (j g)).toAdd = |d| * (χ g).toAdd := fun g =>
    (Int.mul_ediv_cancel' (hdvd g)).symm
  refine ⟨|d|, χ, hd0, fun m => ?_, ?_, hχ⟩
  · have : |d| * m.toAdd ∈ (MonoidHom.range (ψ.comp j)).toAddSubgroup' := by
      rw [hd, AddSubgroup.mem_closure_singleton]
      obtain ⟨e, he⟩ := (dvd_abs d d).2 dvd_rfl
      exact ⟨e * m.toAdd, by rw [smul_eq_mul, he]; ring⟩
    obtain ⟨g, hg⟩ := this
    refine ⟨g, Multiplicative.toAdd.injective (mul_left_cancel₀ hd0.ne' ((hχ g).symm.trans ?_))⟩
    exact congrArg Multiplicative.toAdd hg
  · -- the kernel has finite index in that of `ψ`
    have : Group.FG ψ.ker := (Group.fg_iff_subgroup_fg _).2 hfg
    have : (j.range.subgroupOf ψ.ker).FiniteIndex := inferInstance
    have hS : Group.FG (j.range.subgroupOf ψ.ker) := Subgroup.fg_of_index_ne_zero _
    have hker : ∀ g, j g ∈ ψ.ker ↔ g ∈ χ.ker := fun g => by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← toAdd_eq_zero, ← toAdd_eq_zero, hχ]
      simp [hd0.ne']
    let ι : χ.ker →* j.range.subgroupOf ψ.ker :=
      ((j.comp χ.ker.subtype).codRestrict ψ.ker fun g => (hker g).2 g.2).codRestrict _
        fun g => ⟨g, rfl⟩
    have hι : Function.Bijective ι := by
      refine ⟨fun g g' h => Subtype.ext (hj ?_), fun y => ?_⟩
      · exact congrArg (fun z : j.range.subgroupOf ψ.ker => ((z : ψ.ker) : A)) h
      · obtain ⟨⟨x, hx⟩, g, hg⟩ := y
        obtain rfl : j g = x := hg
        exact ⟨⟨g, (hker g).1 hx⟩, rfl⟩
    exact (Group.fg_iff_subgroup_fg _).1
      (Group.fg_of_surjective (f := (MulEquiv.ofBijective ι hι).symm.toMonoidHom)
        (MulEquiv.ofBijective ι hι).symm.surjective)

/-- Enough characters with finitely generated kernel on a normal subgroup of finite index of a
subgroup of finite index give enough on a normal subgroup of finite index of the whole group. -/
theorem exists_normal_fg_ker_of_injective {P Γ : Type*} [Group P] [Group Γ] (f : Γ →* P)
    (hf : Function.Injective f) (hrange : f.range.FiniteIndex) (K : Subgroup Γ) [K.FiniteIndex]
    (hfib : ∃ ψ : K →* Multiplicative ℤ, Function.Surjective ψ ∧ ψ.ker.FG)
    (hlim : ∀ (v : Additive Γ →+ ℝ) (F : Finset K), ∀ ε > (0 : ℝ),
      ∃ (t : ℝ) (ψ : K →* Multiplicative ℤ), 0 < t ∧ Function.Surjective ψ ∧ ψ.ker.FG ∧
        ∀ g ∈ F, |v (Additive.ofMul (g : Γ)) - t * (ψ g).toAdd| < ε) :
    ∃ K' : Subgroup P, K'.Normal ∧ K'.FiniteIndex ∧ K' ≤ f.range ∧
      (∃ ψ : K' →* Multiplicative ℤ, Function.Surjective ψ ∧ ψ.ker.FG) ∧
      ∀ (v : Additive P →+ ℝ) (F : Finset K'), ∀ ε > (0 : ℝ),
        ∃ (t : ℝ) (ψ : K' →* Multiplicative ℤ), 0 < t ∧ Function.Surjective ψ ∧ ψ.ker.FG ∧
          ∀ g ∈ F, |v (Additive.ofMul (g : P)) - t * (ψ g).toAdd| < ε := by
  classical
  have hmap : (K.map f).FiniteIndex := ⟨by
    rw [Subgroup.index_map_of_injective _ hf]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hrange.index_ne_zero⟩
  have hle := (K.map f).normalCore_le
  let e := K.equivMapOfInjective f hf
  let j : (K.map f).normalCore →* K := e.symm.toMonoidHom.comp (Subgroup.inclusion hle)
  have hj : Function.Injective j := e.symm.injective.comp (Subgroup.inclusion_injective hle)
  have hjf : ∀ g, f (j g : Γ) = g := fun g =>
    (Subgroup.coe_equivMapOfInjective_apply K f hf (j g)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply (Subgroup.inclusion hle g)))
  have hjfin : j.range.FiniteIndex := ⟨by
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
    exact fun h => Subgroup.FiniteIndex.index_ne_zero
      ((Subgroup.index_map_equiv _ e.symm).symm.trans h)⟩
  refine ⟨(K.map f).normalCore, inferInstance, inferInstance,
    hle.trans (Subgroup.map_le_range f K), ?_, fun v F ε hε => ?_⟩
  · obtain ⟨ψ, hψ, hψfg⟩ := hfib
    obtain ⟨-, χ, -, hχ, hχfg, -⟩ := exists_surjective_fg_ker_comp j hj hjfin hψ hψfg
    exact ⟨χ, hχ, hχfg⟩
  · obtain ⟨t, ψ, ht, hψ, hψfg, hF⟩ :=
      hlim (v.comp f.toAdditive) (F.image j) ε hε
    obtain ⟨d, χ, hd, hχ, hχfg, hdχ⟩ := exists_surjective_fg_ker_comp j hj hjfin hψ hψfg
    refine ⟨t * d, χ, mul_pos ht (Int.cast_pos.2 hd), hχ, hχfg, fun g hg => ?_⟩
    have := hF (j g) (Finset.mem_image_of_mem j hg)
    simp only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, hjf] at this
    rwa [hdχ, Int.cast_mul, ← mul_assoc] at this

end VirtualFibring
