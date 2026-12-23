/-
A bijective product of graded modules, degree by degree.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Bijective products, degree by degree

If a product of graded modules is bijective on the tensor product and adds degrees, then for every
degree `c` the products of degrees `a` and `c - a` together give the degree `c`.

## Main results

* `KhovanovStudies.LasagnaKuenneth.injective_toModule_of_addsDegrees`,
  `surjective_toModule_of_addsDegrees`: the two halves.
* `KhovanovStudies.LasagnaKuenneth.bijective_toModule_of_addsDegrees`: **the decomposition.**
-/

open scoped DirectSum TensorProduct

namespace KhovanovStudies.LasagnaKuenneth

variable {k V V' V'' W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] [AddCommGroup V''] [Module k V''] [AddCommGroup W] [Module k W]
  {col : ℤ → Submodule k V} {col' : ℤ → Submodule k V'} {col'' : ℤ → Submodule k V''}

/-- The projection of a graded module to one degree. -/
noncomputable def degreeProjection (h : DirectSum.IsInternal col) (a : ℤ) : V →ₗ[k] col a :=
  DirectSum.component k ℤ _ a ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap col) h).symm.toLinearMap

/-- The projection of an element of one degree. -/
theorem degreeProjection_coe (h : DirectSum.IsInternal col) {a b : ℤ} (x : col b) :
    degreeProjection h a (x : V) = if e : b = a then e ▸ x else 0 := by
  have hx : (LinearEquiv.ofBijective (DirectSum.coeLinearMap col) h).symm (x : V) =
      DirectSum.lof k ℤ (fun i => col i) b x := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of col b x).symm
  simp only [degreeProjection, LinearMap.comp_apply, LinearEquiv.coe_coe, hx,
    DirectSum.component.of]

/-- **An injective product is injective in every degree.** -/
theorem injective_toModule_of_addsDegrees (hI : DirectSum.IsInternal col)
    (hI' : DirectSum.IsInternal col') (m : V →ₗ[k] V' →ₗ[k] V'')
    (hm : Function.Injective (TensorProduct.lift m)) (c : ℤ) (ι : W →ₗ[k] V'')
    (g : ∀ a, col a →ₗ[k] col' (c - a) →ₗ[k] W) (hg : ∀ a x y, ι (g a x y) = m x.1 y.1) :
    Function.Injective
      (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a) :
        (⨁ a : ℤ, col a ⊗[k] col' (c - a)) →ₗ[k] W) := by
  set G : (⨁ a : ℤ, col a ⊗[k] col' (c - a)) →ₗ[k] W :=
    DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a) with hG
  let Φ : (⨁ a : ℤ, col a ⊗[k] col' (c - a)) →ₗ[k] V ⊗[k] V' :=
    DirectSum.toModule k ℤ _ fun a => TensorProduct.map (col a).subtype (col' (c - a)).subtype
  let Λ : V ⊗[k] V' →ₗ[k] ⨁ a : ℤ, col a ⊗[k] col' (c - a) :=
    TensorProduct.lift <| (DirectSum.toModule k ℤ _ fun a =>
      ((TensorProduct.mk k (col a) (col' (c - a))).compl₂ (degreeProjection hI' (c - a))).compr₂
        (DirectSum.lof k ℤ (fun a => col a ⊗[k] col' (c - a)) a)) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap col) hI).symm.toLinearMap
  have hΛ : ∀ a (x : col a) (y : V'), Λ (x.1 ⊗ₜ y) =
      DirectSum.lof k ℤ (fun a => col a ⊗[k] col' (c - a)) a
        (x ⊗ₜ degreeProjection hI' (c - a) y) := fun a x y => by
    have hx : (LinearEquiv.ofBijective (DirectSum.coeLinearMap col) hI).symm x.1 =
        DirectSum.lof k ℤ (fun i => col i) a x := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of col a x).symm
    simp [Λ, hx]
  have hΛΦ : Λ ∘ₗ Φ = LinearMap.id :=
    DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, Φ, DirectSum.toModule_lof, TensorProduct.map_tmul,
        Submodule.subtype_apply, hΛ, degreeProjection_coe, dif_pos, LinearMap.id_apply]
  have hιG : ι ∘ₗ G = TensorProduct.lift m ∘ₗ Φ :=
    DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun x y => by
      simp [G, Φ, hg]
  refine Function.Injective.of_comp (f := ι) ?_
  rw [← LinearMap.coe_comp, hιG]
  exact hm.comp (Function.LeftInverse.injective (g := Λ) (LinearMap.congr_fun hΛΦ))

/-- **A surjective product that adds degrees is surjective in every degree.** -/
theorem surjective_toModule_of_addsDegrees (hI : DirectSum.IsInternal col)
    (hI' : DirectSum.IsInternal col') (hI'' : DirectSum.IsInternal col'')
    (m : V →ₗ[k] V' →ₗ[k] V'') (hm : Function.Surjective (TensorProduct.lift m))
    (hadd : ∀ a b, ∀ x ∈ col a, ∀ y ∈ col' b, m x y ∈ col'' (a + b)) (c : ℤ) (ι : W →ₗ[k] V'')
    (hι : Function.Injective ι) (hιc : LinearMap.range ι = col'' c)
    (g : ∀ a, col a →ₗ[k] col' (c - a) →ₗ[k] W) (hg : ∀ a x y, ι (g a x y) = m x.1 y.1) :
    Function.Surjective
      (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a) :
        (⨁ a : ℤ, col a ⊗[k] col' (c - a)) →ₗ[k] W) := by
  set G : (⨁ a : ℤ, col a ⊗[k] col' (c - a)) →ₗ[k] W :=
    DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a) with hG
  let Λ : V ⊗[k] V' →ₗ[k] ⨁ a : ℤ, col a ⊗[k] col' (c - a) :=
    TensorProduct.lift <| (DirectSum.toModule k ℤ _ fun a =>
      ((TensorProduct.mk k (col a) (col' (c - a))).compl₂ (degreeProjection hI' (c - a))).compr₂
        (DirectSum.lof k ℤ (fun a => col a ⊗[k] col' (c - a)) a)) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap col) hI).symm.toLinearMap
  have hΛ : ∀ a (x : col a) (y : V'), Λ (x.1 ⊗ₜ y) =
      DirectSum.lof k ℤ (fun a => col a ⊗[k] col' (c - a)) a
        (x ⊗ₜ degreeProjection hI' (c - a) y) := fun a x y => by
    have hx : (LinearEquiv.ofBijective (DirectSum.coeLinearMap col) hI).symm x.1 =
        DirectSum.lof k ℤ (fun i => col i) a x := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of col a x).symm
    simp [Λ, hx]
  have hproj : ι ∘ₗ G ∘ₗ Λ =
      (col'' c).subtype ∘ₗ degreeProjection hI'' c ∘ₗ TensorProduct.lift m := by
    refine TensorProduct.ext (LinearMap.ext_on
      (show Submodule.span k (⋃ a, (col a : Set V)) = ⊤ by
        rw [Submodule.span_iUnion]; simpa using hI.submodule_iSup_eq_top) fun x hx => ?_)
    refine LinearMap.ext_on (show Submodule.span k (⋃ a, (col' a : Set V')) = ⊤ by
      rw [Submodule.span_iUnion]; simpa using hI'.submodule_iSup_eq_top) fun y hy => ?_
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.1 hx
    obtain ⟨b, hyb⟩ := Set.mem_iUnion.1 hy
    show ι (G (Λ (x ⊗ₜ y))) = (degreeProjection hI'' c (m x y)).1
    rw [show x = (⟨x, hxa⟩ : col a).1 from rfl, show y = (⟨y, hyb⟩ : col' b).1 from rfl, hΛ,
      show m (⟨x, hxa⟩ : col a).1 (⟨y, hyb⟩ : col' b).1 =
        (⟨m x y, hadd a b x hxa y hyb⟩ : col'' (a + b)).1 from rfl,
      degreeProjection_coe, degreeProjection_coe, hG, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, hg]
    by_cases h : a + b = c
    · have hb : b = c - a := by omega
      subst hb
      have key : ∀ e (he : e = c) (v : col'' e), ((he ▸ v : col'' c) : V'') = v.1 := by
        rintro e rfl v; rfl
      rw [dif_pos h, dif_pos rfl, key _ h]
    · rw [dif_neg h, dif_neg fun e : b = c - a => h (by omega)]
      simp
  intro w
  obtain ⟨t, ht⟩ := hm (ι w)
  refine ⟨Λ t, hι ((LinearMap.congr_fun hproj t).trans ?_)⟩
  show (degreeProjection hI'' c (TensorProduct.lift m t)).1 = ι w
  have hw : ι w ∈ col'' c := hιc ▸ LinearMap.mem_range_self ι w
  rw [ht, show ι w = (⟨ι w, hw⟩ : col'' c).1 from rfl, degreeProjection_coe, dif_pos rfl]

/-- **A bijective product that adds degrees is bijective in every degree.** -/
theorem bijective_toModule_of_addsDegrees (hI : DirectSum.IsInternal col)
    (hI' : DirectSum.IsInternal col') (hI'' : DirectSum.IsInternal col'')
    (m : V →ₗ[k] V' →ₗ[k] V'') (hm : Function.Bijective (TensorProduct.lift m))
    (hadd : ∀ a b, ∀ x ∈ col a, ∀ y ∈ col' b, m x y ∈ col'' (a + b)) (c : ℤ) (ι : W →ₗ[k] V'')
    (hι : Function.Injective ι) (hιc : LinearMap.range ι = col'' c)
    (g : ∀ a, col a →ₗ[k] col' (c - a) →ₗ[k] W) (hg : ∀ a x y, ι (g a x y) = m x.1 y.1) :
    Function.Bijective
      (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a) :
        (⨁ a : ℤ, col a ⊗[k] col' (c - a)) →ₗ[k] W) :=
  ⟨injective_toModule_of_addsDegrees hI hI' m hm.1 c ι g hg,
    surjective_toModule_of_addsDegrees hI hI' hI'' m hm.2 hadd c ι hι hιc g hg⟩

end KhovanovStudies.LasagnaKuenneth
