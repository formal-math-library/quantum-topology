/-
The regular functions of a projective variety as sections of a structure sheaf.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Pairs

/-!
# Regular functions are sections of the structure sheaf

On an open subscheme of a reduced scheme of finite type over `ℂ`, the functions on the complex
points that are regular at each point are the sections of the structure sheaf.  For the scheme of a
projective variety these are the regular functions of the variety.

## Main results

* `FurtherNotions.ComplexVariety.existsUnique_section`: regular functions are sections.
* `FurtherNotions.exists_homeomorph_pred_pairFunctions_iff`: the regular functions of a projective
  variety.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace StatementNotions.SchemePoints

noncomputable section

namespace FurtherNotions

/-- **Regular functions are sections**: a function that is regular at the complex points of an open
subscheme of a reduced scheme is given by a unique section of the structure sheaf. -/
theorem ComplexVariety.existsUnique_section {X : Over (Spec (CommRingCat.of ℂ))}
    [LocallyOfFiniteType X.hom] [IsReduced X.left] {U : X.left.Opens} {z : analyticPoints X → ℂ}
    (hz : ∀ p ∈ pointsIn U, IsSectionAt z p) :
    ∃! s : Γ(X.left, U), ∀ (p) (hp : p ∈ pointsIn U), evalHom p hp s = z p :=
  existsUnique_of_exists_of_unique (exists_eq_evalHom hz) fun _ _ hs ht =>
    eq_of_evalHom_eq fun p hp => (hs p hp).trans (ht p hp).symm

open Module Module.Grassmannian Topology

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ} {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- **The regular functions of a projective variety are the sections of the structure sheaf** of a
reduced closed subscheme of the product of two Grassmannians, as functions on the complex points. -/
theorem exists_homeomorph_pred_pairFunctions_iff (hS : IsZariskiClosedPair S) :
    ∃ e : S ≃ₜ analyticPoints (reducedSubscheme S),
      (∀ W, toHom (e W) ≫ (pairIdeal S).subschemeι = pairPoint W.1) ∧
      (∀ T : Set S, IsOpen[(pairFunctions S).1] T ↔ ∃ U, e ⁻¹' pointsIn U = T) ∧
      ∀ (T : @Opens S (pairFunctions S).1) (U) (h : e ⁻¹' pointsIn U = T) (z : T → ℂ),
        (pairFunctions S).2.pred z ↔
          ∃! s : Γ((reducedSubscheme S).left, U), ∀ W : T, evalHom (e W) (h.ge W.2) s = z W := by
  obtain ⟨e, he, h⟩ := exists_homeomorph_reducedSubscheme hS
  have hz (z : S → ℂ) (W : S) : IsSectionAt (z ∘ e.symm) (e W) ↔ FurtherNotions.IsRegularAt z W := by
    rw [← isRegularAt_ofScheme, h, WeightFiltration.isRegularAt_ofPair, Function.comp_assoc,
      e.symm_comp_self, Function.comp_id]
  refine ⟨e, he, fun T => ?_, fun T U hT z => ?_⟩
  · have h₁ := (ComplexVariety.ofScheme (reducedSubscheme S)).isGerms.isOpen_iff (e.symm ⁻¹' T)
    rw [isOpen_ofScheme_iff] at h₁
    rw [(isGerms_pairFunctions hS).isOpen_iff]
    refine Iff.trans ?_ (h₁.symm.trans (exists_congr fun U => ?_))
    · rw [e.surjective.forall]
      refine forall_congr' fun W => ?_
      rw [Set.mem_preimage, e.symm_apply_apply, isRegularAt_ofScheme, ← hz]
      rfl
    · rw [← e.image_eq_preimage_symm]
      exact (e.toEquiv.preimage_eq_iff_eq_image _ _).symm
  · obtain ⟨z, rfl⟩ : ∃ w : S → ℂ, (fun W : T => w W) = z :=
      ⟨Function.extend Subtype.val z 0, funext fun W => Subtype.val_injective.extend_apply z 0 W⟩
    have hU (s : Γ((reducedSubscheme S).left, U)) :
        (∀ W : T, evalHom (e W) (hT.ge W.2) s = z W) ↔
          ∀ p hp, evalHom p hp s = (z ∘ e.symm) p := by
      rw [e.surjective.forall, Subtype.forall]
      refine forall_congr' fun W => ?_
      rw [Function.comp_apply, e.symm_apply_apply]
      exact ⟨fun h hp => h (hT.le hp), fun h hW => h _⟩
    simp only [hU, (isGerms_pairFunctions hS).pred_iff, ← hz]
    have : IsReduced (reducedSubscheme S).left :=
      inferInstanceAs (IsReduced (pairIdeal S).subscheme)
    refine ⟨fun h => ComplexVariety.existsUnique_section
      (e.surjective.forall.2 fun W hW => h W (hT.le hW)), ?_⟩
    rintro ⟨s, hs, -⟩ W hW
    exact ⟨U, s, hT.ge hW, fun p hp => (hs p hp).symm⟩

end FurtherNotions
