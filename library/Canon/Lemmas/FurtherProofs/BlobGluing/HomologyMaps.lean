/-
Maps on the homology of chain complexes of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Maps on the homology of chain complexes of modules

Two chain maps of complexes of modules agree on homology if they take each cycle to homologous
cycles.  A map is an isomorphism on homology if it is the first of three maps with isomorphisms on
homology as consecutive composites.

## Main results

* `FurtherProofs.BlobGluing.homologyMap_eq`
* `FurtherProofs.BlobGluing.isIso_homologyMap_of_comp`
-/

open CategoryTheory HomologicalComplex

universe v w

namespace FurtherProofs.BlobGluing

variable {R : Type w} [Ring R] {A B : ChainComplex (ModuleCat.{v} R) ℕ}

/-- Chain maps that take each cycle to homologous ones agree on homology. -/
theorem homologyMap_eq {f g : A ⟶ B} {q : ℕ}
    (h : ∀ z : A.X q, A.d q ((ComplexShape.down ℕ).next q) z = 0 →
      ∃ w : B.X (q + 1), B.d (q + 1) q w = f.f q z - g.f q z) :
    homologyMap f q = homologyMap g q := by
  rw [← cancel_epi (A.homologyπ q), homologyπ_naturality, homologyπ_naturality]
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  have hc : A.d q ((ComplexShape.down ℕ).next q) (A.iCycles q c) = 0 := by
    rw [← ModuleCat.comp_apply, iCycles_d]
    rfl
  obtain ⟨w, hw⟩ := h _ hc
  have h1 : B.toCycles (q + 1) q w = cyclesMap f q c - cyclesMap g q c := by
    refine (ModuleCat.mono_iff_injective (B.iCycles q)).1 inferInstance ?_
    rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      toCycles_i, cyclesMap_i, cyclesMap_i, hw]
    rfl
  change B.homologyπ q (cyclesMap f q c) = B.homologyπ q (cyclesMap g q c)
  rw [← sub_eq_zero, ← map_sub, ← h1, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  rfl

/-- If `α ≫ β` and `β ≫ γ` are isomorphisms on homology, then so is `α`.  Here `β ≫ γ` is the
composite of three maps, one of which may be replaced by `t`. -/
theorem isIso_homologyMap_of_comp {C D E E' : ChainComplex (ModuleCat.{v} R) ℕ} {α : A ⟶ B}
    {β : B ⟶ C} {γ : C ⟶ D} {τ : B ⟶ E} {t e' : E ⟶ E'} {s : E' ⟶ D} {e : E' ⟶ E} {q : ℕ}
    (h : IsIso (homologyMap (α ≫ β) q)) (h' : IsIso (homologyMap (τ ≫ t ≫ s) q))
    (hγ : β ≫ γ = τ ≫ e' ≫ s) (ht : homologyMap (t ≫ e) q = 𝟙 _) (he : e ≫ e' = 𝟙 _) :
    IsIso (homologyMap α q) := by
  have h1 : homologyMap e' q = homologyMap t q := by
    rw [← Category.id_comp (homologyMap e' q), ← ht, ← homologyMap_comp, Category.assoc, he,
      Category.comp_id]
  have h2 : homologyMap (β ≫ γ) q = homologyMap (τ ≫ t ≫ s) q := by
    rw [hγ, homologyMap_comp, homologyMap_comp, h1, ← homologyMap_comp, ← homologyMap_comp]
  rw [← h2, homologyMap_comp] at h'
  rw [homologyMap_comp] at h
  have := mono_of_mono (homologyMap β q) (homologyMap γ q)
  have := epi_of_epi (homologyMap α q) (homologyMap β q)
  have := isIso_of_mono_of_epi (homologyMap β q)
  exact IsIso.of_isIso_comp_right _ (homologyMap β q)

end FurtherProofs.BlobGluing
