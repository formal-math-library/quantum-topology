import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Covers without torsion

Every sheaf of modules is a quotient of a sheaf without torsion.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_epi_mono_smul`
-/

open CategoryTheory

universe w v u

namespace FurtherNotions.WebsterWilliamson

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [HasSheafify J (ModuleCat.{w} R)]

/-- Let `r` be a number that is not a zero divisor in the ring `R`. Then every sheaf of `R`-modules
is a quotient of a sheaf on which `r` is injective. -/
theorem exists_epi_mono_smul {r : ℕ} (hr : ∀ x : R, r • x = 0 → x = 0)
    (M : Sheaf J (ModuleCat.{w} R)) :
    ∃ (P : Sheaf J (ModuleCat.{w} R)) (p : P ⟶ M), Epi p ∧ Mono (r • 𝟙 P) := by
  let G := M.obj ⋙ forget _ ⋙ ModuleCat.free R
  let π : G ⟶ M.obj := Functor.whiskerLeft M.obj (ModuleCat.adj R).counit
  have (U : Cᵒᵖ) : Epi (π.app U) := (ModuleCat.epi_iff_surjective _).2 fun x ↦
    ⟨_, congr($((ModuleCat.adj R).right_triangle_components (M.obj.obj U)) x)⟩
  have : Epi π := NatTrans.epi_of_epi_app _
  have (U : Cᵒᵖ) : Mono ((r • 𝟙 G : G ⟶ G).app U) := (ModuleCat.mono_iff_injective _).2
    ((injective_iff_map_eq_zero ((r • 𝟙 G : G ⟶ G).app U).hom).2
      fun (x : M.obj.obj U →₀ R) (hx : r • x = 0) ↦
        Finsupp.ext fun a ↦ hr _ (DFunLike.congr_fun hx a))
  have : Mono (r • 𝟙 G) := NatTrans.mono_of_mono_app _
  refine ⟨(presheafToSheaf J _).obj G,
    (presheafToSheaf J _).map π ≫ (sheafificationAdjunction J _).counit.app M, inferInstance, ?_⟩
  rw [← (presheafToSheaf J _).map_id, ← Functor.map_nsmul]
  infer_instance

end FurtherNotions.WebsterWilliamson
