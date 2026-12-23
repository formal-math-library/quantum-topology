import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Families
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The fibres of the families of rational vector spaces

The fibre of the families of vector spaces over `ℚ` over the pointed set with `n` points is the
nerve of the category of `n`-tuples of vector spaces; in particular the underlying
infinity-category is the nerve of the category of vector spaces.

## Main definitions

* `RatVect.fam`, `RatVect.single`: tuples and single spaces as families.
* `RatVect.fibreIso`, `RatVect.underlyingIso`: the fibres are nerves.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

/-- A tuple of vector spaces as a family. -/
def fam (n : ℕ) : (Fin n → Vect) ⥤ Fam where
  obj X := ⟨n, X⟩
  map φ := ⟨some, fun j => ofUnique ⟨j, rfl⟩ (fun i => Subtype.ext (Option.some.inj i.2))
    (φ j).hom⟩

/-- One vector space as each member of a tuple with one member. -/
def diag : Vect ⥤ (Fin 1 → Vect) :=
  Functor.pi' fun _ => 𝟭 _

/-- A vector space as the family with that one member. -/
abbrev single : Vect ⥤ Fam :=
  diag ⋙ fam 1

/-- A vertex of the fibre over `n` points is a tuple. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve Fam) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ X : Fin n → Vect, x = ComposableArrows.mk₀ ((fam n).obj X) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨⟨n', X⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : n' = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) hφ).symm
  exact ⟨X, rfl⟩

/-- An edge of the fibre over `n` points is a tuple of linear maps. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve Fam) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (X Y : Fin n → Vect) (φ : X ⟶ Y), e = ComposableArrows.mk₁ ((fam n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨⟨n₁, X⟩, ⟨n₂, Y⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{1}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
    (h1.symm.trans (hψ.trans (nerveMap_app_mk₁ index f)))
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have hf' : f.index = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ index.map f ≫ b) (eqToHom_refl _ h₁)
      (eqToHom_refl _ h₂.symm)).trans ((Category.id_comp _).trans (Category.comp_id _)))).symm
  obtain ⟨α, φ⟩ := f
  obtain rfl : α = some := hf'
  have hu : ∀ (j : Fin n) (i : Over (some : Fin n → Option (Fin n)) j), i = ⟨j, rfl⟩ :=
    fun j i => Subtype.ext (Option.some.inj i.2)
  classical
  refine ⟨X, Y, fun j => ModuleCat.ofHom ((φ j).toLinearMap 0 ⟨j, rfl⟩),
    congrArg ComposableArrows.mk₁ (hom_ext rfl fun j x => ?_)⟩
  exact congrArg (φ j) (funext fun i => by obtain rfl := hu j i; simp)

/-- The nerve of tuples takes values in the fibre. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → Vect) (FinPtd.of.{1} n))

/-- Tuples are families injectively. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam n).obj := fun _ _ h =>
  eq_of_heq (Fam.mk.inj h).2

/-- Tuples of linear maps are morphisms of families faithfully. -/
instance fam_faithful (n : ℕ) : (fam n).Faithful where
  map_injective {X Y} φ ψ h := by
    funext j
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    classical
    have h2 := eq_of_heq (Hom.mk.inj (show (⟨some, fun j => ofUnique ⟨j, rfl⟩
      (fun i => Subtype.ext (Option.some.inj i.2)) (φ j).hom⟩ :
        Hom ((fam n).obj X) ((fam n).obj Y)) = ⟨some, fun j => ofUnique ⟨j, rfl⟩
      (fun i => Subtype.ext (Option.some.inj i.2)) (ψ j).hom⟩ from h)).2
    have h3 := congrArg (fun F : MultilinearMap ℚ _ _ =>
      F (Function.update 0 ⟨j, rfl⟩ a)) (congrFun h2 j)
    have hs := Function.update_self (β := fun i : Over (some : Fin n → Option (Fin n)) j =>
      (X i.1 : Type)) ⟨j, rfl⟩ a 0
    exact ((congrArg (φ j).hom hs).symm.trans h3).trans (congrArg (ψ j).hom hs)

/-- The nerve of the category of `n`-tuples is the fibre over `n` points. -/
def fibreIso (n : ℕ) : nerve (Fin n → Vect) ≅ (fibre proj (NFin.pt n) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ X, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The isomorphism to the fibre, followed by the inclusion, is the nerve of `fam n`. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- Tuples with one member are vector spaces. -/
theorem eval_comp_diag :
    Pi.eval (fun _ : Fin 1 => Vect) 0 ⋙ diag = 𝟭 (Fin 1 → Vect) :=
  Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The nerve of the category of vector spaces is the underlying infinity-category. -/
def underlyingIso : nerve Vect ≅ (underlying proj : SSet.{1}) :=
  { hom := nerveMap diag
    inv := nerveMap (Pi.eval (fun _ : Fin 1 => Vect) 0)
    hom_inv_id := (nerveMap_comp' _ _).symm
    inv_hom_id := (nerveMap_comp' _ _).symm.trans (congrArg nerveMap eval_comp_diag) } ≪≫
  fibreIso 1

/-- The isomorphism to the underlying infinity-category, followed by the inclusion, is the nerve
of `single`. -/
theorem underlyingIso_hom_ι : underlyingIso.hom ≫ (underlying proj).ι = nerveMap single :=
  (Category.assoc _ _ _).trans
    ((congrArg (nerveMap diag ≫ ·) (fibreIso_hom_ι 1)).trans (nerveMap_comp' _ _).symm)

end FoundationalLemmas.TensorPresentable.RatVect
