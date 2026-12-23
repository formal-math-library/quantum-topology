/-
The product of little cubes inside the product of unions of cubes.
-/
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherNotions.LittleCubes.InertEdges
import Canon.Lemmas.FurtherNotions.LittleCubes.SingleCubes

/-!
# The product of little cubes

The little cubes lie in their symmetric monoidal envelope as the families of single cubes.  There
the product of families of unions of cubes, `FurtherTheory.cubesProduct`, restricts to the bifunctor
of ∞-operads from little `k`-cubes and little `l`-cubes to little `(k + l)`-cubes (Lurie, *Higher
Algebra*, Construction 5.1.2.1).

## Main results

* `FurtherNotions.SingleCube.exists_littleProduct`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat FactorizationHomology
open ChainFactorization FurtherTheory

noncomputable section

namespace FurtherNotions.SingleCube

/-- The two inclusions of the little cubes in their envelope agree. -/
theorem littleToUnions_eq (n : ℕ) :
    littleToUnions n = (LittleCubes.liftNerveIso n).inv ≫ LittleCubes.toFamilies n := by
  rw [LittleCubes.toFamilies, Iso.inv_hom_id_assoc]
  rfl

/-- In every dimension the inclusion of the little cubes in their envelope is injective. -/
theorem littleToUnions_app_injective {n : ℕ} (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((littleToUnions n).app d) := by
  rw [littleToUnions_eq]
  exact (LittleCubes.toFamilies_app_injective d).comp
    ((isIso_iff_bijective ((LittleCubes.liftNerveIso.{1} n).inv.app d)).1 inferInstance).1

instance mono_littleToUnions (n : ℕ) : Mono (littleToUnions n) :=
  have : ∀ d, Mono ((littleToUnions n).app d) := fun d =>
    (mono_iff_injective _).2 (littleToUnions_app_injective d)
  NatTrans.mono_of_mono_app _

/-- The little cubes are the families of single cubes. -/
theorem exists_littleToUnions_eq {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (S : (cubeFamilies.{1} n : SSet.{1}).obj d) :
    (∃ x, (littleToUnions n).app d x = S) ↔ ∀ i c, (S.1.obj i).piece c = Sum.inl 1 := by
  rw [littleToUnions_eq, ← LittleCubes.exists_toFamilies_eq]
  exact (((isIso_iff_bijective ((LittleCubes.liftNerveIso.{1} n).inv.app d)).1
    inferInstance).2.exists (p := fun x => (LittleCubes.toFamilies n).app d x = S)).symm

/-- The inclusion of the little cubes in their envelope lies over the nerve of pointed finite sets.
-/
theorem littleToUnions_comp_proj (n : ℕ) :
    littleToUnions n ≫ cubeFamilies.proj.{1} n = LittleCubesOperad.liftProj.{1} n := by
  rw [littleToUnions_eq, Category.assoc, LittleCubes.toFamilies_comp_proj, Iso.inv_hom_id_assoc]

/-- A map of simplicial sets factors through an injective one if its values are values of that. -/
theorem exists_comp_eq_of_injective {A B C : SSet.{1}} (i : A ⟶ B)
    (hi : ∀ d, Function.Injective (i.app d)) (g : C ⟶ B)
    (hg : ∀ d (x : C.obj d), ∃ y, i.app d y = g.app d x) : ∃ ρ : C ⟶ A, ρ ≫ i = g := by
  choose φ hφ using hg
  refine ⟨⟨fun d => ↾(φ d), fun d d' θ => ?_⟩, ?_⟩
  · ext x
    refine hi d' ?_
    change i.app d' (φ d' (C.map θ x)) = i.app d' (A.map θ (φ d x))
    rw [hφ, NatTrans.naturality_apply, NatTrans.naturality_apply, hφ]
  · ext d x
    exact hφ d x

variable {k l n : ℕ}

/-- The smash product of two inert maps is inert. -/
theorem isInert_smash {a b : FinPtd.{1} × FinPtd.{1}} (f : a ⟶ b) (h₁ : FinPtd.IsInert f.1)
    (h₂ : FinPtd.IsInert f.2) : FinPtd.IsInert (FinPtd.smash.map f) := by
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨i, hi, hiu⟩ := h₁ x
  obtain ⟨j, hj, hju⟩ := h₂ y
  refine ⟨finProdFinEquiv (i, j), ?_, fun w hw => ?_⟩
  · change ((f.1 (finProdFinEquiv.symm _).1).bind fun x => (f.2 (finProdFinEquiv.symm _).2).map
      fun y => finProdFinEquiv (x, y)) = _
    rw [Equiv.symm_apply_apply, hi, hj]
    rfl
  · obtain ⟨x', hx', hw'⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨y', hy', hxy⟩ := Option.map_eq_some_iff.1 hw'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hxy)
    rw [← hiu _ hx', ← hju _ hy']
    exact (finProdFinEquiv.apply_symm_apply w).symm

/-- The product of families of unions of cubes is, on the little cubes in their envelopes, a
bifunctor of ∞-operads. -/
theorem exists_littleProduct (h : k + l = n) :
    ∃ ρ : LittleCubesOperad.lift.{1} k ⊗ LittleCubesOperad.lift.{1} l ⟶
        LittleCubesOperad.lift.{1} n,
      ρ ≫ littleToUnions n = (littleToUnions k ⊗ₘ littleToUnions l) ≫ cubesProduct h ∧
      ρ ≫ LittleCubesOperad.liftProj n =
        smashProj (LittleCubesOperad.liftProj k) (LittleCubesOperad.liftProj l) ∧
      ∀ e e', IsInertEdgeOver (LittleCubesOperad.liftProj k) e →
        IsInertEdgeOver (LittleCubesOperad.liftProj l) e' →
          IsInertEdgeOver (LittleCubesOperad.liftProj n) (ρ.app _ (e, e')) := by
  obtain ⟨ρ, hρ⟩ := exists_comp_eq_of_injective (littleToUnions n) littleToUnions_app_injective
    ((littleToUnions k ⊗ₘ littleToUnions l) ≫ cubesProduct h) fun d x => by
      refine (exists_littleToUnions_eq _).2 fun i c => congrArg Sum.inl ?_
      exact congrArg₂ (fun P Q => cubeCount P * cubeCount Q)
        ((exists_littleToUnions_eq _).1 ⟨x.1, rfl⟩ i (finProdFinEquiv.symm c).1)
        ((exists_littleToUnions_eq _).1 ⟨x.2, rfl⟩ i (finProdFinEquiv.symm c).2)
  have hp : ρ ≫ LittleCubesOperad.liftProj n =
      smashProj (LittleCubesOperad.liftProj k) (LittleCubesOperad.liftProj l) := by
    rw [← littleToUnions_comp_proj, ← Category.assoc, hρ, Category.assoc, cubesProduct_comp_proj,
      smashProj, smashProj, ← Category.assoc, tensorHom_comp_tensorHom, littleToUnions_comp_proj,
      littleToUnions_comp_proj]
  refine ⟨ρ, hρ, hp, fun e e' he he' => (isInertEdgeOver_liftProj_iff _).2 ?_⟩
  refine (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom (NatTrans.congr_app hp _) _)).mpr ?_
  exact isInert_smash _ he.1 he'.1

end FurtherNotions.SingleCube
