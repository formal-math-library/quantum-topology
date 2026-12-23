/-
Resolutions in C↑ of a block from Ext into simple modules.
-/
import Canon.Lemmas.FloerLinks.Homology.MinimalCover
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution

/-!
# Upper resolutions from `Ext` into simple modules

A finite-dimensional graded module without maps to the simple modules that vanish above degree
`m` is covered by a projective one that vanishes up to `m - b`, for `b` a bound of the negative
degrees of the block. As finite-dimensional modules have least covers, a block has resolutions in
`C↑` as soon as the `p`-th `Ext` of a module that vanishes up to `m` into the simple modules
vanishing above `m - c + p D` is zero.

## Main definitions

* `FloerLinks.Webster.IsBelow`: the modules that vanish above a degree.

## Main results

* `FloerLinks.Webster.hasUpperResolutions_of_subsingleton_ext`
-/

universe w u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

section Finite

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {σ : Type w} [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Between modules of one dimension a morphism is injective exactly when it is surjective. -/
theorem injective_iff_surjective_of_finrank_eq {X Y : GradedModuleCatB 𝒜} (f : X ⟶ Y)
    (hX : Module.Finite k (RestrictScalars k A X)) (hY : Module.Finite k (RestrictScalars k A Y))
    (h : Module.finrank k (RestrictScalars k A X) = Module.finrank k (RestrictScalars k A Y)) :
    Function.Injective (restrictHom (k := k) f) ↔ Function.Surjective (restrictHom (k := k) f) :=
  let _ : Module k X := Module.compHom X (algebraMap k A)
  let _ : Module k Y := Module.compHom Y (algebraMap k A)
  let g : X →ₗ[k] Y := ⟨⟨f.1, f.1.map_add⟩, fun r x => f.1.map_smul (algebraMap k A r) x⟩
  have : Module.Finite k X := hX
  have : Module.Finite k Y := hY
  have h' : Module.finrank k X = Module.finrank k Y := h
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g) h' :)

end Finite

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- The modules that vanish in all degrees above `m`. -/
def IsBelow (m : ℤ) : ObjectProperty (Mod C Q D ls ν) := fun N => ∀ j, m < j → N.obj.deg j = ⊥

/-- The simple modules that vanish above `m`. -/
def IsSimpleBelow (m : ℤ) : ObjectProperty (Mod C Q D ls ν) := fun N =>
  Simple N ∧ IsBelow C Q D ls ν m N

variable {C Q D ls ν}

/-- A proper submodule has smaller dimension. -/
theorem finrank_lt_of_mono {X Y : Mod C Q D ls ν} (f : X ⟶ Y) [Mono f] (hf : ¬IsIso f) :
    Module.finrank k (RestrictScalars k (TensorProductAlgebra Q ls ν) X.obj) <
      Module.finrank k (RestrictScalars k (TensorProductAlgebra Q ls ν) Y.obj) := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) Y.obj) := Y.2
  have := preservesHomology_forget C Q D ls ν
  have hinj : Function.Injective (restrictHom (k := k) f.hom) :=
    (ModuleCat.mono_iff_injective
      ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map f)).1 inferInstance
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun h => hf ?_
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) X.obj) := X.2
  have : Epi f := GradedModuleCatB.epi_of_surjective f
    ((injective_iff_surjective_of_finrank_eq f.hom X.2 Y.2 h).1 hinj)
  exact isIso_of_mono_of_epi f

/-- A proper quotient has smaller dimension. -/
theorem finrank_lt_of_epi {X Y : Mod C Q D ls ν} (f : X ⟶ Y) [Epi f] (hf : ¬IsIso f) :
    Module.finrank k (RestrictScalars k (TensorProductAlgebra Q ls ν) Y.obj) <
      Module.finrank k (RestrictScalars k (TensorProductAlgebra Q ls ν) X.obj) := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) X.obj) := X.2
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) Y.obj) := Y.2
  have := preservesHomology_forget C Q D ls ν
  have hsurj : Function.Surjective (restrictHom (k := k) f.hom) :=
    (ModuleCat.epi_iff_surjective
      ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map f)).1 inferInstance
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective hsurj) fun h => hf ?_
  have : Mono f := ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2
      ((injective_iff_surjective_of_finrank_eq f.hom X.2 Y.2 h.symm).2 hsurj)))
  exact isIso_of_mono_of_epi f

variable (C Q D ls ν)

/-- **Covers from maps to simple modules.** A module without maps to the simple modules that
vanish above `m` is covered by a projective one that vanishes up to `m - b`. -/
theorem exists_cover_of_hom_eq_zero {b : ℕ} (hb : ∀ n : ℤ, n < -b →
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν n = ⊥)
    (m : ℤ) (M : Mod C Q D ls ν)
    (hM : ∀ N, IsSimpleBelow C Q D ls ν m N → ∀ f : M ⟶ N, f = 0) :
    ∃ (P : Mod C Q D ls ν) (π : P ⟶ M),
      Projective P ∧ IsLow C Q D ls ν (m - b) P ∧ Epi π := by
  obtain ⟨P, π, hP, hlow, hπ⟩ := exists_cover_above C Q D ls ν hb m M
  refine ⟨P, π, hP, hlow, Abelian.epi_of_cokernel_π_eq_zero π (IsZero.eq_of_tgt ?_ _ _)⟩
  by_contra hZ
  obtain ⟨N, g, hN, hg⟩ := exists_simple_quotient
    (fun X : Mod C Q D ls ν =>
      Module.finrank k (RestrictScalars k (TensorProductAlgebra Q ls ν) X.obj))
    (fun f _ hf => finrank_lt_of_epi f hf) hZ
  have := preservesHomology_forget C Q D ls ν
  have hsurj : Function.Surjective (cokernel.π π ≫ g).hom.1 :=
    (ModuleCat.epi_iff_surjective
      ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map (cokernel.π π ≫ g))).1 inferInstance
  refine Simple.not_isZero N ((IsZero.iff_id_eq_zero _).2 ((cancel_epi (cokernel.π π ≫ g)).1 ?_))
  rw [Category.comp_id, comp_zero]
  refine hM N ⟨hN, fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => ?_⟩ _
  obtain ⟨x, hx⟩ := hsurj y
  obtain ⟨z, hz⟩ := hπ j hj _ (GradedModule.component_mem M.obj.isInternal j x)
  rw [← GradedModule.component_of_mem N.obj.isInternal hy, ← hx,
    GradedModuleCatB.component_hom_apply, ← hz]
  exact congrArg (fun f : P ⟶ N => f.hom.1 z)
    (show π ≫ cokernel.π π ≫ g = 0 by simp)

/-- **Slope from `Ext` into simple modules.** If the `p`-th `Ext` of every module that vanishes
up to `m` into the simple modules vanishing above `m - c + p D` is zero, the block has resolutions
in `C↑`. -/
theorem hasUpperResolutions_of_subsingleton_ext [HasExt.{w} (Mod C Q D ls ν)] (c : ℤ)
    (h : ∀ (m : ℤ) (M : Mod C Q D ls ν), IsLow C Q D ls ν m M → ∀ (p : ℕ) N,
      IsSimpleBelow C Q D ls ν (m - c + p * D) N → Subsingleton (Abelian.Ext M N p)) :
    HasUpperResolutions C Q D ls ν := by
  obtain ⟨b, hb⟩ := exists_grading_lower_bound C Q D ls ν
  refine ⟨c + b, fun m M hM => ?_⟩
  rw [← sub_sub]
  exact isResolvable_of_subsingleton_ext
    (fun X : Mod C Q D ls ν =>
      Module.finrank k (RestrictScalars k (TensorProductAlgebra Q ls ν) X.obj))
    (fun f _ hf => finrank_lt_of_mono f hf) (fun f _ hf => finrank_lt_of_epi f hf)
    (fun _ {_ _} f _ hY => hY.of_mono f) (fun _ _ hN => hN.1)
    (fun n X hX => exists_cover_of_hom_eq_zero C Q D ls ν hb n X hX) (h m M hM)

end FloerLinks.Webster

end
