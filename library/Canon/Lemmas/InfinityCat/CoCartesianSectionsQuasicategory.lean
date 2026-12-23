import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The coCartesian sections form a quasicategory

For an inner fibration `q : X ⟶ B`, any map `g : K ⊗ T ⟶ B` and a quasicategory `T`, the
simplicial set of coCartesian sections of `q` over `g` is a quasicategory: an inner horn is
filled in `T` and then, relative to `q`, in the maps out of `K`; the vertices of the filler are
those of the horn.

## Main results

* `InfinityCat.quasicategory_coCartesianSections_of_innerFibration`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X B T K : SSet.{u}}

/-- The coCartesian sections of an inner fibration over a quasicategory of parameters form a
quasicategory. -/
theorem quasicategory_coCartesianSections_of_innerFibration (q : X ⟶ B) [InnerFibration q]
    [Quasicategory T] (g : K ⊗ T ⟶ B) :
    Quasicategory (coCartesianSections q g : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨c, hc⟩ := Quasicategory.hornFilling h0 hn
      (σ₀ ≫ coCartesianSectionsProj q g)
    have w : (σ₀ ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫ (ihom K).map q =
        Λ[n + 2, i].ι ≫ c ≫ MonoidalClosed.curry g := by
      rw [Category.assoc, Category.assoc, coCartesianSectionsFamily_comp, ← reassoc_of% hc]
      simp only [coCartesianSectionsProj, Category.assoc]
    obtain ⟨l, hl, hlq⟩ := exists_inner_horn_lift _ h0 hn _ _ w
    have hr : Subcomplex.range (lift l c) ≤ coCartesianSections q g := by
      rintro Δ _ ⟨x, rfl⟩
      refine ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app hlq Δ) x :), ?_⟩
      refine range_le_fullSubcomplex l (fun y => ?_) Δ ⟨x, rfl⟩
      have hy : y ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [SSet.horn_obj_zero]; trivial
      rw [show l.app _ y = _ from ConcreteCategory.congr_hom (NatTrans.congr_app hl _)
        (⟨y, hy⟩ : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌)]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((σ₀.app _ ⟨y, hy⟩).2.2)
    refine ⟨Subcomplex.lift (lift l c) hr, ?_⟩
    rw [← cancel_mono (coCartesianSections q g).ι, Category.assoc, Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, hl]
    · rw [Category.assoc, Category.assoc, lift_snd]
      exact hc

/-- The coCartesian sections of an inner fibration over a single map `K ⟶ B` form a
quasicategory: the parameters are then the point. -/
theorem quasicategory_coCartesianSections_point (q : X ⟶ B) [InnerFibration q]
    (g : K ⊗ Δ[0] ⟶ B) : Quasicategory (coCartesianSections q g : SSet.{u}) :=
  haveI : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  quasicategory_coCartesianSections_of_innerFibration q g

end InfinityCat
