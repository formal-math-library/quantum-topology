/-
Resolutions in C↑ of modules of finite projective dimension.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.GradedModule.Cokernel
import Canon.Lemmas.GradedModule.Free
import Canon.Lemmas.GradedModule.RetractRegular
import Canon.Lemmas.KLR.TensorProductFinite
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Resolutions in `C↑` of modules of finite projective dimension

A finite-dimensional graded module over a block of `T^λ` is covered by a projective one that
vanishes up to a bounded amount below. A module of finite projective dimension has therefore a
finite projective resolution, which lies in `C↑` whatever the slope; when all modules have
bounded projective dimension, the block has resolutions in `C↑`.

## Main results

* `FloerLinks.Webster.projective_mod_iff`: the projective objects are the projective modules.
* `FloerLinks.Webster.isResolvable_of_hasProjectiveDimensionLT`
* `FloerLinks.Webster.hasUpperResolutions_of_hasProjectiveDimensionLT`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

attribute [local instance] RestrictScalars.moduleOrig

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

include C in
/-- A block is finite-dimensional. -/
theorem finite_block : Module.Finite k (TensorProductAlgebra Q ls ν) :=
  TensorProductAlgebra.finite_of_parameters (Fact.out (p := IsParameterPolynomials C Q)) ls ν

/-- The finite-dimensional graded modules are the finitely generated ones. -/
theorem finiteModules_iff_finite
    (M : GradedModuleCatB (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν)) :
    TensorProductAlgebra.finiteModules (form C D) (symmetrizer C D) Q ls ν M ↔
      Module.Finite (TensorProductAlgebra Q ls ν) M := by
  have := finite_block C Q ls ν
  constructor
  · intro h
    have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) M) := h
    exact Module.Finite.of_restrictScalars_finite k (TensorProductAlgebra Q ls ν)
      (RestrictScalars k (TensorProductAlgebra Q ls ν) M)
  · intro h
    have : Module.Finite (TensorProductAlgebra Q ls ν)
      (RestrictScalars k (TensorProductAlgebra Q ls ν) M) := h
    exact Module.Finite.trans (TensorProductAlgebra Q ls ν)
      (RestrictScalars k (TensorProductAlgebra Q ls ν) M)

/-- The projective objects of a block are the modules projective over it. -/
theorem projective_mod_iff (M : Mod C Q D ls ν) :
    Projective M ↔ Module.Projective (TensorProductAlgebra Q ls ν) M.obj :=
  GradedModuleCatB.projective_iff_of_forall_iff_finite (finiteModules_iff_finite C Q D ls ν) M

/-- The degrees of a block are bounded below. -/
theorem exists_grading_lower_bound : ∃ b : ℕ, ∀ n : ℤ, n < -b →
    TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν n = ⊥ := by
  have := finite_block C Q ls ν
  have : IsNoetherian k (TensorProductAlgebra Q ls ν) :=
    @isNoetherian_of_isNoetherianRing_of_finite k _ _
      (instRingTensorProductAlgebra Q ls ν).toAddCommGroup
      (instAlgebraTensorProductAlgebra Q ls ν).toModule _ this
  obtain ⟨s, hs⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (DirectSum.Decomposition.isInternal
      (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls
        ν)).submodule_iSupIndep).bddBelow
  refine ⟨(-s).toNat, fun n hn => by_contra fun h => ?_⟩
  have := hs h
  omega

/-- A projective module that vanishes up to `m - b` maps onto all degrees above `m`. -/
theorem exists_cover_above {b : ℕ} (hb : ∀ n : ℤ, n < -b →
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν n = ⊥)
    (m : ℤ) (M : Mod C Q D ls ν) :
    ∃ (P : Mod C Q D ls ν) (π : P ⟶ M), Projective P ∧ IsLow C Q D ls ν (m - b) P ∧
      ∀ j, m < j → ∀ x ∈ M.obj.deg j, ∃ y, π.hom.1 y = x := by
  classical
  let 𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν
  have := finite_block C Q ls ν
  have : IsNoetherianRing (TensorProductAlgebra Q ls ν) :=
    IsNoetherianRing.of_finite k (TensorProductAlgebra Q ls ν)
  have hfin : Module.Finite (TensorProductAlgebra Q ls ν) M.obj :=
    (finiteModules_iff_finite C Q D ls ν _).1 M.2
  -- finitely many homogeneous elements span all those of degree above `m`
  obtain ⟨t, htsub, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {x : M.obj | ∃ j, m < j ∧ x ∈ M.obj.deg j}).1
      (IsNoetherian.noetherian (Submodule.span (TensorProductAlgebra Q ls ν)
        {x : M.obj | ∃ j, m < j ∧ x ∈ M.obj.deg j}))
  let e : Fin t.card → M.obj := fun i => (t.equivFin.symm i : M.obj)
  choose d hd hx using fun i => htsub (t.equivFin.symm i).2
  let F := GradedModuleCatB.free 𝒜 d
  let f : F ⟶ M.obj := GradedModuleCatB.ofLinearMap
    (Fintype.linearCombination (TensorProductAlgebra Q ls ν) e)
    fun i a ha => by
      change (∑ x, (show Fin t.card → TensorProductAlgebra Q ls ν from a) x • e x) ∈ _
      exact sum_mem fun x _ => by
        have h := M.obj.smul_mem (GradedModuleCatB.mem_free_deg.1 ha x) (hx x)
        rwa [sub_add_cancel] at h
  have hF : Module.Finite (TensorProductAlgebra Q ls ν) F :=
    inferInstanceAs (Module.Finite (TensorProductAlgebra Q ls ν)
      (Fin t.card → TensorProductAlgebra Q ls ν))
  let P : Mod C Q D ls ν := ⟨F, (finiteModules_iff_finite C Q D ls ν F).2 hF⟩
  refine ⟨P, ObjectProperty.homMk f, (projective_mod_iff C Q D ls ν P).2 ?_, fun i hi => ?_,
    fun j hj x hxj => ?_⟩
  · exact inferInstanceAs (Module.Projective (TensorProductAlgebra Q ls ν)
      (Fin t.card → TensorProductAlgebra Q ls ν))
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun a ha => funext fun x => ?_
    have h : a x ∈ 𝒜 (i - d x) := GradedModuleCatB.mem_free_deg.1 ha x
    rw [show 𝒜 (i - d x) = ⊥ from hb _ (by have := hd x; omega)] at h
    exact (Submodule.mem_bot k).1 h
  · have hrange : LinearMap.range f.1 = Submodule.span (TensorProductAlgebra Q ls ν) ↑t := by
      refine (Fintype.range_linearCombination (TensorProductAlgebra Q ls ν) _).trans ?_
      rw [show Set.range e = ↑t from (EquivLike.range_comp (fun x : t => (x : M.obj))
        t.equivFin.symm).trans (by simp)]
    have hmem : x ∈ LinearMap.range f.1 := by
      rw [hrange, ← ht]
      exact Submodule.subset_span ⟨j, hj, hxj⟩
    exact hmem

/-- A module that vanishes up to `m` is covered by a projective one that vanishes up to `m - b`,
for `b` a bound of the negative degrees of the block. -/
theorem exists_cover_isLow {b : ℕ} (hb : ∀ n : ℤ, n < -b →
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν n = ⊥)
    {m : ℤ} (M : Mod C Q D ls ν) (hM : IsLow C Q D ls ν m M) :
    ∃ (P : Mod C Q D ls ν) (π : P ⟶ M), Projective P ∧ IsLow C Q D ls ν (m - b) P ∧ Epi π := by
  obtain ⟨P, π, hP, hlow, hπ⟩ := exists_cover_above C Q D ls ν hb m M
  refine ⟨P, π, hP, hlow, GradedModuleCatB.epi_of_surjective _ fun x => ?_⟩
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.obj.isInternal x
  change x ∈ Set.range π.hom.1
  rw [← LinearMap.coe_range, SetLike.mem_coe, ← hs]
  refine sum_mem fun j _ => ?_
  have hj := GradedModule.component_mem M.obj.isInternal j x
  rcases lt_or_ge m j with hlt | hle
  · exact hπ j hlt _ hj
  · rw [hM j hle, AddSubgroup.mem_bot] at hj
    rw [hj]
    exact zero_mem _

variable {C Q D ls ν}

/-- A submodule of a module that vanishes up to `m` does too. -/
theorem IsLow.of_mono {m : ℤ} {X Y : Mod C Q D ls ν} (f : X ⟶ Y) [Mono f]
    (hY : IsLow C Q D ls ν m Y) : IsLow C Q D ls ν m X := fun j hj =>
  (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => by
    have hinj : Function.Injective f.hom.1 := by
      have := preservesHomology_forget C Q D ls ν
      exact (ModuleCat.mono_iff_injective ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map f)).1
        inferInstance
    refine hinj ?_
    have h := f.hom.2 j x hx
    rw [hY j hj, AddSubgroup.mem_bot] at h
    rw [h, map_zero]

/-- Vanishing up to a degree implies vanishing up to every lower degree. -/
theorem IsLow.anti {m m' : ℤ} {X : Mod C Q D ls ν} (h : IsLow C Q D ls ν m X) (hm : m' ≤ m) :
    IsLow C Q D ls ν m' X := fun j hj => h j (hj.trans hm)

/-- A module of projective dimension at most `n` that vanishes up to `m` has a resolution of
length `n` and any slope `D`, the bound lowered by `n * (D + b) + b`. -/
theorem isResolvable_of_hasProjectiveDimensionLT {b : ℕ} (hb : ∀ i : ℤ, i < -b →
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν i = ⊥)
    (n : ℕ) (m : ℤ) (M : Mod C Q D ls ν) (hM : IsLow C Q D ls ν m M)
    (hdim : HasProjectiveDimensionLT
      ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).obj M) (n + 1)) :
    FloerLinks.IsResolvable (IsLow C Q D ls ν) D (m - (n * (D + b : ℕ) + b : ℕ)) M := by
  have hexact := preservesHomology_forget C Q D ls ν
  -- the resolvable modules found so far
  refine ⟨fun m' X => IsZero X ∨ ∃ (j : ℕ) (m₀ : ℤ), IsLow C Q D ls ν m₀ X ∧
      HasProjectiveDimensionLT
        ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).obj X) (j + 1) ∧
      m' + (j * (D + b : ℕ) + b : ℕ) ≤ m₀, Or.inr ⟨n, m, hM, hdim, by omega⟩, ?_⟩
  rintro m' X (hX | ⟨j, m₀, hlow, hd, hle⟩)
  · exact ⟨X, 𝟙 X, hX.projective, isLow_of_isZero C Q D ls ν _ X hX, inferInstance,
      Or.inl (isZero_kernel_of_mono (𝟙 X))⟩
  rcases j with _ | j
  · have hP : Projective X := (projective_mod_iff C Q D ls ν X).2
      ((IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 hd))
    exact ⟨X, 𝟙 X, hP, hlow.anti (by omega), inferInstance,
      Or.inl (isZero_kernel_of_mono (𝟙 X))⟩
  obtain ⟨P, π, hP, hPlow, hπ⟩ := exists_cover_isLow C Q D ls ν hb X hlow
  refine ⟨P, π, hP, hPlow.anti (by push_cast at hle ⊢; nlinarith), hπ,
    Or.inr ⟨j, m₀ - b, (hPlow.of_mono (kernel.ι π)), ?_, ?_⟩⟩
  · let S : ShortComplex (Mod C Q D ls ν) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    obtain ⟨_, _⟩ := ((Functor.exact_tfae
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)).out 2 3).1 hexact
    have hS' := hS.map_of_exact
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
    have : Module.Projective (TensorProductAlgebra Q ls ν) P.obj :=
      (projective_mod_iff C Q D ls ν P).1 hP
    have hP' : Projective
        ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).obj P) :=
      (IsProjective.iff_projective _).1 this
    exact (hS'.hasProjectiveDimensionLT_X₃_iff j hP').1 hd
  · push_cast at hle ⊢
    nlinarith

variable (C Q D ls ν)

/-- **Bounded projective dimension gives resolutions in `C↑`.** -/
theorem hasUpperResolutions_of_hasProjectiveDimensionLT (n : ℕ)
    (h : ∀ M : Mod C Q D ls ν, HasProjectiveDimensionLT
      ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).obj M) (n + 1)) :
    HasUpperResolutions C Q D ls ν := by
  obtain ⟨b, hb⟩ := exists_grading_lower_bound C Q D ls ν
  exact ⟨(n * (D + b : ℕ) + b : ℕ), fun m M hM =>
    isResolvable_of_hasProjectiveDimensionLT hb n m M hM (h M)⟩

end FloerLinks.Webster

end
