import Canon.FurtherNotions.RTDefect.LineMultimodule
import Canon.Lemmas.TensorCat.BraidedFunctorGenerators

/-!
# Twists and more regions

A braided functor on a product of regions respects the twists if it does so on the regions.  So the
functors to products of more regions do.

## Main results

* `FurtherNotions.RTDefect.map_twist_of_slot`: functors on a product of regions.
* `FurtherNotions.RTDefect.regionInclusion_map_twist`: the functors to products of more regions.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

/-- A braided functor on a product of regions respects the twists if it does so on the regions. -/
theorem map_twist_of_slot {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
    (R : RegionProduct k θ) {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
    [BraidedCategory D] {τ : 𝟭 D ≅ 𝟭 D} (hτ : IsTwist τ) (F : R.carrier ⥤ D) [F.Braided]
    [F.Additive] (h : ∀ i X, F.map (R.twist.hom.app ((R.slot i).obj X)) =
      τ.hom.app (F.obj ((R.slot i).obj X))) (Z : R.carrier) :
    F.map (R.twist.hom.app Z) = τ.hom.app (F.obj Z) := by
  have key {m : ℕ} (X : Fin m → R.carrier)
      (h : ∀ i, F.map (R.twist.hom.app (X i)) = τ.hom.app (F.obj (X i))) :
      F.map (R.twist.hom.app (orderedTensor X)) = τ.hom.app (F.obj (orderedTensor X)) := by
    induction m with
    | zero => exact map_twist_unit R.isTwist hτ
    | succ m ih =>
      have hF (X Y : R.carrier) := Functor.LaxBraided.braided (F := F) X Y
      exact map_twist_tensor R.isTwist hτ (hF _ _) (hF _ _) (h 0) (ih _ fun i => h i.succ)
  refine (generates_familyFunctor R).hom_ext_one fun X s => ?_
  refine ((F.map_comp _ _).symm.trans ((congrArg F.map (R.twist.hom.naturality s)).trans
    (F.map_comp _ _))).trans ?_
  exact (congrArg (· ≫ _) (key _ fun i => h i (X i))).trans (τ.hom.naturality (F.map s)).symm

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The functor to the product of more regions respects the twists. -/
theorem regionInclusion_map_twist {S R : Finset ι} (hR : S ⊆ R) (Z : (regionProduct E S).carrier) :
    (regionInclusion E hR).map ((regionProduct E S).twist.hom.app Z) =
      (regionProduct E R).twist.hom.app ((regionInclusion E hR).obj Z) := by
  let F := regionInclusion E hR
  have key (i : ι) (h : i ∈ S) (X : C i) :
      F.map ((regionProduct E S).twist.hom.app ((regionFunctor E S h).obj X)) =
        (regionProduct E R).twist.hom.app (F.obj ((regionFunctor E S h).obj X)) := by
    let σ := regionInclusionIso E hR i h
    have h₁ : F.map ((regionFunctor E S h).map ((θ i).hom.app X)) ≫ σ.hom.app X =
        σ.hom.app X ≫ (regionFunctor E R (hR h)).map ((θ i).hom.app X) := σ.hom.naturality _
    have h₂ : (regionProduct E R).twist.hom.app _ ≫ σ.hom.app X =
        σ.hom.app X ≫ (regionProduct E R).twist.hom.app _ :=
      ((regionProduct E R).twist.hom.naturality (σ.hom.app X)).symm
    rw [← cancel_mono (σ.hom.app X)]
    exact (congrArg (F.map · ≫ _) (twist_factorFunctor E _ _ _ X)).trans (h₁.trans
      ((congrArg (_ ≫ ·) (twist_factorFunctor E _ _ _ X).symm).trans h₂.symm))
  have key' (a b) (hb : S.toList.get b = S.toList.get a) (X : C (S.toList.get a))
      (h : F.map ((regionProduct E S).twist.hom.app ((factorFunctor E S.toList.get b hb).obj X)) =
        (regionProduct E R).twist.hom.app (F.obj ((factorFunctor E S.toList.get b hb).obj X))) :
      F.map ((regionProduct E S).twist.hom.app (((regionProduct E S).slot a).obj X)) =
        (regionProduct E R).twist.hom.app (F.obj (((regionProduct E S).slot a).obj X)) := by
    obtain rfl := S.nodup_toList.injective_get hb
    exact h
  classical
  exact map_twist_of_slot (regionProduct E S) (regionProduct E R).isTwist F (fun a X =>
    key' a _ (List.idxOf_get _) X (key _ (S.mem_toList.1 (List.get_mem _ _)) X)) Z

end FurtherNotions.RTDefect

end
