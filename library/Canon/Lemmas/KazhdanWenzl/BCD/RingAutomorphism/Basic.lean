/-
Automorphisms of a ring of polynomial representations that keep the simple classes.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.VectorPairing
import Canon.Lemmas.PolynomialRep.Constituents
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Automorphisms of a classical representation ring

* `TubaWenzl.polyIso`, `TubaWenzl.simple_of_forall_submodule`: isomorphisms and simplicity of
  polynomial representations in terms of linear maps.
* `TubaWenzl.exists_map_polyVector`: an automorphism of the ring that keeps the simple classes
  sends the vector representation, when that is simple, to a simple faithful representation of
  the same dimension.
* `TubaWenzl.map_marks_eq`: if it keeps the square of the vector class, it keeps two simple
  classes of different dimension whose sum with one is that square.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace TubaWenzl

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d] {ι : G →* Matrix d d ℂ}

/-- An isomorphism of polynomial representations from an equivariant linear equivalence. -/
noncomputable def polyIso {V W : (FDRep.IsPolynomial ι).FullSubcategory}
    (e : V.obj ≃ₗ[ℂ] W.obj) (he : ∀ g v, e (V.obj.ρ g v) = W.obj.ρ g (e v)) : V ≅ W where
  hom := polyHom e.toLinearMap he
  inv := polyHom e.symm.toLinearMap fun g w => by
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    exact ((he g (e.symm w)).trans (congrArg (W.obj.ρ g) (e.apply_symm_apply w))).symm
  hom_inv_id := polyLin_injective (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := polyLin_injective (LinearMap.ext e.apply_symm_apply)

/-- A polynomial representation without stable subspaces other than zero and the whole is
simple. -/
theorem simple_of_forall_submodule (V : (FDRep.IsPolynomial ι).FullSubcategory)
    (hV : Module.finrank ℂ V.obj ≠ 0)
    (h : ∀ S : Submodule ℂ V.obj, (∀ g, ∀ v ∈ S, V.obj.ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    Simple V where
  mono_isIso_iff_nonzero {Y} f hf := by
    have hinj : Function.Injective (polyLin f) := injective_of_mono f
    have hcomm : ∀ g y, polyLin f (Y.obj.ρ g y) = V.obj.ρ g (polyLin f y) := fun g y =>
      PolynomialRep.fdRep_hom_apply_ρ f.hom g y
    constructor
    · rintro hiso rfl
      obtain ⟨y, hy⟩ : ∃ y : V.obj, y ≠ 0 := by
        by_contra h'
        push Not at h'
        have : Subsingleton V.obj := ⟨fun a c => (h' a).trans (h' c).symm⟩
        exact hV Module.finrank_zero_of_subsingleton
      exact hy (congrArg (fun q : V ⟶ V => polyLin q y) (IsIso.inv_hom_id (0 : Y ⟶ V))).symm
    · intro hf0
      rcases h (LinearMap.range (polyLin f)) (fun g v hv => by
        obtain ⟨y, rfl⟩ := hv
        exact ⟨_, hcomm g y⟩) with hS | hS
      · exact absurd (polyLin_injective (LinearMap.range_eq_bot.1 hS)) hf0
      · let e := LinearEquiv.ofBijective (polyLin f) ⟨hinj, LinearMap.range_eq_top.1 hS⟩
        have : f = (polyIso e hcomm).hom := polyLin_injective rfl
        rw [this]
        infer_instance

/-- A simple class has a simple representative of the dimension given by the ring. -/
theorem exists_simple_finrankHom {b : GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory}
    (hb : b ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory) :
    ∃ U : (FDRep.IsPolynomial ι).FullSubcategory, Simple U ∧ b = GrothendieckRing.mk U ∧
      FDRep.IsPolynomial.finrankHom ι b = (Module.finrank ℂ U.obj : ℤ) := by
  obtain ⟨U, hU, rfl⟩ := hb
  exact ⟨U, hU, rfl, FDRep.IsPolynomial.finrankHom_mk ι U⟩

variable (σ : GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory ≃+*
  GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory)
  (hσ : σ '' GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory =
    GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
include hσ

/-- The image of the vector representation is simple, faithful and of the same dimension. -/
theorem exists_map_polyVector [Simple (polyVector ι)] (hι : Function.Injective ι) :
    ∃ V' : (FDRep.IsPolynomial ι).FullSubcategory, Simple V' ∧
      σ (GrothendieckRing.mk (polyVector ι)) = GrothendieckRing.mk V' ∧
      Module.finrank ℂ V'.obj = Fintype.card d ∧ Function.Injective V'.obj.ρ := by
  obtain ⟨V', hV', h⟩ : σ (GrothendieckRing.mk (polyVector ι)) ∈
      GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory :=
    hσ.subset (Set.mem_image_of_mem σ ⟨polyVector ι, inferInstance, rfl⟩)
  refine ⟨V', hV', h, ?_, fun g₁ g₂ hg => ?_⟩
  · rw [← FDRep.IsPolynomial.finrank_eq_of_ringEquiv σ hσ (polyVector ι) V' h]
    exact Module.finrank_fintype_fun_eq_card ℂ
  · have hker : V'.obj.ρ (g₂⁻¹ * g₁) = 1 := by
      rw [map_mul, hg, ← map_mul, inv_mul_cancel, map_one]
    have h1 := FDRep.IsPolynomial.apply_eq_one_of_map_eq σ hσ V' h _ hker (polyVector ι)
    have h2 : ι (g₂⁻¹ * g₁) = 1 :=
      Matrix.toLinAlgEquiv'.injective (h1.trans (map_one Matrix.toLinAlgEquiv').symm)
    exact (inv_mul_eq_one.1 (hι (h2.trans (map_one ι).symm))).symm

/-- If the square of the vector class is fixed, so are two simple classes of different dimension
whose sum with one it is. -/
theorem map_marks_eq (x e s : GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory)
    (he : e ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
    (hs : s ∈ GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
    (hx : σ x * σ x = x * x) (hsum : x * x = 1 + s + e)
    (hdim : FDRep.IsPolynomial.finrankHom ι e ≠ FDRep.IsPolynomial.finrankHom ι s) :
    σ e = e ∧ σ s = s := by
  have hadd : σ e + [σ s].sum = [s, e].sum := by
    rw [hsum] at hx
    rw [← map_mul, hsum, map_add, map_add, map_one, add_assoc, add_assoc] at hx
    rw [List.sum_singleton, List.sum_cons, List.sum_singleton, add_comm (σ e)]
    exact add_left_cancel hx
  obtain ⟨U, hU, hUe, hUdim⟩ := exists_simple_finrankHom (hσ.subset (Set.mem_image_of_mem σ he))
  obtain ⟨U₀, hU₀, hU₀e, hU₀dim⟩ := exists_simple_finrankHom he
  have hmem := FDRep.IsPolynomial.mk_mem_of_add_sum_eq U [σ s] [s, e]
    (fun b hb => List.mem_singleton.1 hb ▸ hσ.subset (Set.mem_image_of_mem σ hs))
    (fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hs
      · exact List.mem_singleton.1 hb ▸ he)
    (hUe ▸ hadd)
  rw [← hUe] at hmem
  rcases List.mem_cons.1 hmem with h | h
  · refine absurd ?_ hdim
    rw [hU₀dim, ← h, hUdim,
      FDRep.IsPolynomial.finrank_eq_of_ringEquiv σ hσ U₀ U (hU₀e ▸ hUe)]
  · have h' := List.mem_singleton.1 h
    refine ⟨h', ?_⟩
    rw [h', List.sum_singleton, List.sum_cons, List.sum_singleton, add_comm e] at hadd
    exact add_right_cancel hadd

end TubaWenzl
