/-
Čech cochains of a family of sets with constant coefficients.
-/
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech

/-!
# Čech cochains with constant coefficients

Mathlib's Čech complex of a family `U` of objects with coefficients in a presheaf has in degree `n`
the product, over all lists of `n + 1` members of the family, of the sections over their product.
For a family of sets and the presheaf of constant functions with values in a module `M` these are
the functions of `n + 1` indices with values in `M` that vanish unless the sets have a common point,
and the differential is the alternating sum over the indices left out.

## Main definitions and results

* `Published2.Links.CechCochains.complex`: the Čech complex with constant coefficients.
* `Published2.Links.CechCochains.equiv`: its cochains as functions of indices.
* `Published2.Links.CechCochains.value_d`: its differential.
-/

universe u w

open CategoryTheory Limits Opposite

noncomputable section

namespace Published2.Links.CechCochains

variable {X : Type u} {ι : Type w} (U : ι → Set X) (R : Type w) [CommRing R] (M : Type w)
  [AddCommGroup M] [Module R M]

/-- The presheaf of constant functions with values in `M` on the subsets of `X`: the sections over
a nonempty set are the elements of `M`, and the empty set has one section. -/
def constantPresheaf (X : Type u) : (Set X)ᵒᵖ ⥤ ModuleCat.{w} R where
  obj S := ModuleCat.of R (PLift S.unop.Nonempty → M)
  map f := ModuleCat.ofHom (LinearMap.funLeft R M fun h => ⟨h.down.mono (leOfHom f.unop)⟩)

/-- The Čech complex of a family of sets with constant coefficients. -/
abbrev complex : CochainComplex (ModuleCat.{w} R) ℕ :=
  (cechComplexFunctor U).obj (constantPresheaf R M X)

variable {U} in
/-- The product of sets is nonempty when the sets have a common point. -/
theorem nonempty_product_iff {n : ℕ} (s : Fin (n + 1) → ι) :
    (∏ᶜ (U ∘ s)).Nonempty ↔ (⋂ j, U (s j)).Nonempty :=
  ⟨fun h => h.mono (Set.subset_iInter fun j => leOfHom (Pi.π (U ∘ s) j)),
    fun h => h.mono (leOfHom (Pi.lift fun j => homOfLE (Set.iInter_subset _ j)))⟩

open Classical in
/-- The value of a cochain at a list of indices, zero unless the sets meet. -/
def value {n : ℕ} (s : Fin (n + 1) → ι) : (complex U R M).X n →ₗ[R] M :=
  if h : (⋂ j, U (s j)).Nonempty then
    LinearMap.proj (R := R) (φ := fun _ : PLift (∏ᶜ (U ∘ s)).Nonempty => M)
      ⟨(nonempty_product_iff s).2 h⟩ ∘ₗ
      (Pi.π (fun s : Fin (n + 1) → ι => (constantPresheaf R M X).obj (op (∏ᶜ (U ∘ s)))) s).hom
  else 0

/-- The functions of `n + 1` indices that vanish unless the sets meet. -/
def cochains (n : ℕ) : Submodule R ((Fin (n + 1) → ι) → M) where
  carrier := {x | ∀ s, ¬ (⋂ j, U (s j)).Nonempty → x s = 0}
  add_mem' hx hy s hs := by rw [Pi.add_apply, hx s hs, hy s hs, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a x hx s hs := by rw [Pi.smul_apply, hx s hs, smul_zero]

/-- The sections of the constant presheaf over the products of `n + 1` sets. -/
abbrev sections (n : ℕ) (s : Fin (n + 1) → ι) : ModuleCat.{w} R :=
  (constantPresheaf R M X).obj (op (∏ᶜ (U ∘ s)))

/-- Where the sets meet, the value is that of the component of the cochain. -/
theorem value_eq {n : ℕ} {s : Fin (n + 1) → ι} (hs : (⋂ j, U (s j)).Nonempty)
    (x : (complex U R M).X n) : value U R M s x =
      (Pi.π (sections U R M n) s).hom x ⟨(nonempty_product_iff s).2 hs⟩ := by
  rw [value, dif_pos hs]
  rfl

/-- The components of a cochain. -/
theorem piIsoPi_apply {n : ℕ} (x : (complex U R M).X n) (s : Fin (n + 1) → ι) :
    (ModuleCat.piIsoPi (sections U R M n)).toLinearEquiv x s = (Pi.π (sections U R M n) s).hom x :=
  ModuleCat.piIsoPi_hom_ker_subtype_apply (sections U R M n) s x

/-- **The cochains are functions.** The Čech cochains of degree `n` with constant coefficients are
the functions of `n + 1` indices that vanish unless the sets meet. -/
def equiv (n : ℕ) : (complex U R M).X n ≃ₗ[R] cochains U R M n :=
  LinearEquiv.ofBijective (LinearMap.codRestrict (cochains U R M n)
    (LinearMap.pi fun s => value U R M s) fun x s hs => by
      rw [LinearMap.pi_apply, value, dif_neg hs, LinearMap.zero_apply]) <| by
    constructor
    · intro x y h
      refine (ModuleCat.piIsoPi (sections U R M n)).toLinearEquiv.injective
        (funext fun s => funext fun hs => ?_)
      have h' := congrFun (congrArg Subtype.val h) s
      have hs' := (nonempty_product_iff s).1 hs.down
      change value U R M s x = value U R M s y at h'
      rw [value_eq U R M hs', value_eq U R M hs'] at h'
      rw [piIsoPi_apply, piIsoPi_apply]
      exact h'
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ : ∃ x : (complex U R M).X n,
          (ModuleCat.piIsoPi (sections U R M n)).toLinearEquiv x = fun s _ => y s :=
        (ModuleCat.piIsoPi (sections U R M n)).toLinearEquiv.surjective _
      refine ⟨x, Subtype.ext (funext fun s => ?_)⟩
      change value U R M s x = y s
      by_cases hs : (⋂ j, U (s j)).Nonempty
      · rw [value_eq U R M hs, ← piIsoPi_apply, hx]
      · rw [value, dif_neg hs, hy s hs, LinearMap.zero_apply]

/-- The function of a cochain has the values of the cochain. -/
theorem equiv_apply {n : ℕ} (x : (complex U R M).X n) (s : Fin (n + 1) → ι) :
    (equiv U R M n x).1 s = value U R M s x := rfl

/-- The cosimplicial module of the Čech complex. -/
abbrev cosimplicial : CosimplicialObject (ModuleCat.{w} R) :=
  (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj
    (constantPresheaf R M X)

/-- The coface maps leave out an index. -/
theorem π_δ {n : ℕ} (s : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    (cosimplicial U R M).δ j ≫ Pi.π (sections U R M (n + 1)) s =
      Pi.π (sections U R M n) (s ∘ j.succAbove) ≫ (constantPresheaf R M X).map
        (Pi.lift fun i => Pi.π (U ∘ s) (j.succAbove i) :
          ∏ᶜ (U ∘ s) ⟶ ∏ᶜ (U ∘ s ∘ j.succAbove)).op :=
  limit.lift_π _ _

/-- **The differential** is the alternating sum over the indices left out, where the sets meet. -/
theorem value_d {n : ℕ} (x : (complex U R M).X n) (s : Fin (n + 2) → ι)
    (hs : (⋂ j, U (s j)).Nonempty) :
    value U R M s ((complex U R M).d n (n + 1) x) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • value U R M (s ∘ j.succAbove) x := by
  have h : (complex U R M).d n (n + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (cosimplicial U R M) n := CochainComplex.of_d
        (fun n => (cosimplicial U R M).obj (SimplexCategory.mk n))
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial U R M)) n
  let φ : ((complex U R M).X n ⟶ sections U R M (n + 1) s) →+ M :=
    { toFun := fun f => f.hom x ⟨(nonempty_product_iff s).2 hs⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h' : (complex U R M).d n (n + 1) ≫ Pi.π (sections U R M (n + 1)) s =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        ((cosimplicial U R M).δ j ≫ Pi.π (sections U R M (n + 1)) s) := by
    rw [h]
    refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact Preadditive.zsmul_comp ..
  refine (value_eq U R M hs _).trans ((congrArg φ h').trans ((map_sum φ _ _).trans ?_))
  refine Finset.sum_congr rfl fun j _ => (map_zsmul φ _ _).trans (congrArg _ ?_)
  refine (congrArg φ (π_δ U R M s j)).trans (value_eq U R M (hs.mono fun _ hx =>
    Set.mem_iInter.2 fun i => Set.mem_iInter.1 hx (j.succAbove i)) x).symm

end Published2.Links.CechCochains
