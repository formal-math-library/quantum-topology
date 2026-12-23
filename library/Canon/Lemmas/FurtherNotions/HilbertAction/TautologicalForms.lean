/-
The products with the duals of the tautological bundles on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.LocalIsomorphisms
import Canon.Lemmas.FurtherNotions.HilbertAction.Twists
import Canon.FurtherNotions.HilbertAction.Correspondence

/-!
# Tautological bundles on charts

Over a chart the forms with values in a sheaf are determined by their values on the members of a
basis, which are arbitrary.  So the product with the dual of the tautological bundle is a direct sum
of twists there.

## Main results

* `Supplements.HilbertKTheory.mem_formSubmodule_iff`: it suffices to test a family of sections
  with one basis.
* `Supplements.HilbertKTheory.isoOverForms`: the direct sum.
* `Supplements.HilbertKTheory.IsCoherent.forms`: the product is coherent.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {n : ℕ} {G : Site s ⥤ ModuleCat.{0} ℂ} {A : Site s}

/-- One basis suffices to test whether a family of sections is a form. -/
theorem mem_formSubmodule_iff (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n)
    {ω : ∀ m : ℕ × ℕ, G.obj (A.up (degree m))} :
    ω ∈ formSubmodule n G A ↔ ∀ m, ω m = ∑ b : B.1, G.map (coeffHom A B m b) (ω b) := by
  refine ⟨fun h m => ?_, fun h A' g B' hB' m => ?_⟩
  · have h1 := h A (𝟙 A) B hB m
    simpa only [up_id, G.map_id, ModuleCat.id_apply] using h1
  · have h1 (m : ℕ × ℕ) : G.map (Hom.up g (degree m)) (ω m) =
        ∑ b : B.1, G.map (coeffHom A B m b ≫ Hom.up g (degree m)) (ω b) := by
      rw [h m, map_sum]
      exact Finset.sum_congr rfl fun b _ => map_map _ _ _
    simp only [h1, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_map]
    refine hG.map_sum ?_ _
    have h2 := coeff_eq_sum B' ⟨B, Hom.le g B.2⟩ (hB.trans hB'.symm).le m b
    simp only [comp_fn, up_fn]
    show res (Hom.le g) (coeff B m b) * Hom.fn g = ∑ b' : B'.1,
      res (subset_refl A'.chart) (res (Hom.le g) (coeff B b' b) * Hom.fn g) * coeff B' m b'
    simp only [res_coeff, res_self]
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b' _ => by ring

/-- The form with given values on the members of a basis. -/
theorem exists_form (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n)
    (y : ∀ b : B.1, G.obj (A.up (degree b))) :
    ∃ ω ∈ formSubmodule n G A, ∀ b : B.1, ω b = y b := by
  let ω : ∀ m : ℕ × ℕ, G.obj (A.up (degree m)) := fun m =>
    ∑ b : B.1, G.map (coeffHom A B m b) (y b)
  have h1 (b : B.1) : ω b = y b := by
    refine (Finset.sum_eq_single b (fun b' _ hb => ?_) (by simp)).trans ?_
    · exact hG.map_zero ((coeff_basis B b b').trans (if_neg hb.symm)) _
    · have h2 : coeffHom A B b b = 𝟙 _ := hom_ext ((coeff_basis B b b).trans (if_pos rfl))
      rw [h2, G.map_id]
      rfl
  refine ⟨ω, (mem_formSubmodule_iff hG B hB).2 fun m => ?_, h1⟩
  exact Finset.sum_congr rfl fun b _ => by rw [h1]

/-- The values of forms on the members of a set of monomials. -/
def formValues (B : Finset (ℕ × ℕ)) (n : ℕ) (G : Site s ⥤ ModuleCat.{0} ℂ) :
    forms n G ⟶ piSheaf fun b : B => shift (degree b) ⋙ G where
  app A := ModuleCat.ofHom (LinearMap.pi fun b => LinearMap.proj b.1 ∘ₗ Submodule.subtype _)

theorem bijective_formValues (hG : IsLinear G) (B : A.chart) (hB : B.1.card = n) :
    Function.Bijective ((formValues B.1 n G).app A) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ω hω => Subtype.ext <| funext fun m => ?_,
    fun y => ?_⟩
  · rw [(mem_formSubmodule_iff hG B hB).1 ω.2 m]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h : ω.1 b = 0 := congrFun hω b
    rw [h, map_zero]
  · obtain ⟨ω, hω, h⟩ := exists_form hG B hB y
    exact ⟨⟨ω, hω⟩, funext h⟩

/-- Over a chart the product with the dual of the tautological bundle is a direct sum of twists. -/
def isoOverForms {M : Finset (Finset (ℕ × ℕ))} (hG : IsLinear G) (B : M) (hB : B.1.card = n) :
    IsoOver M (forms n G) (piSheaf fun b : B.1 => shift (degree b) ⋙ G) where
  app A hA := LinearEquiv.ofBijective ((formValues B.1 n G).app A).hom
    (bijective_formValues hG ⟨B, hA B.2⟩ hB)
  naturality f _ _ ω := app_map (f := formValues B.1 n G) f ω

/-- The product of a coherent sheaf with the dual of a tautological bundle is coherent. -/
protected theorem IsCoherent.forms (hG : IsCoherent G) (hn : n ∈ s) : IsCoherent (forms n G) :=
  isCoherent_of_isoOver fun A => by
    obtain ⟨B, hB, hn⟩ := Finset.mem_image.1 (A.image_card.symm ▸ hn)
    exact ⟨_, isCoherent_piSheaf fun b : B => hG.shift (degree b),
      ⟨isoOverForms hG.isLinear ⟨B, hB⟩ hn⟩⟩

theorem IsCoherent.iterate_forms (hG : IsCoherent G) (hn : n ∈ s) (k : ℕ) :
    IsCoherent ((forms n)^[k] G) :=
  Function.Iterate.rec IsCoherent hG (fun _ hG => hG.forms hn) k

end Supplements.HilbertKTheory

end
