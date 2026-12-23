import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Pullbacks of relative nerves

For `b : K ⟶ N(I)` the pullback of the relative nerve of a diagram `F` along `b`, as a simplicial
subset of `K ⊗ N_F(I)`, with its functoriality in `F` and `K`.  A class of edges in every value
of `F` gives the class of *vertical* edges, those over a degenerate edge of `K` whose value lies
in the class.

## Main definitions and results

* `InfinityCat.RelativeLocalization.total`, `InfinityCat.RelativeLocalization.totalMap`,
  `InfinityCat.RelativeLocalization.totalPullback`, `InfinityCat.RelativeLocalization.vertical`.
* `InfinityCat.RelativeLocalization.hom_ext_over_last`: uniqueness of extensions over the last
  vertex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity
open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {K K' A : SSet.{u}}

/-- The pullback of a relative nerve along a map to the nerve. -/
def total (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) : (K ⊗ relativeNerve F : SSet.{u}).Subcomplex where
  obj m := {x | b.app m x.1 = (Export.relativeNerve.proj F).app m x.2}
  map {m m'} θ x hx := by
    change b.app m' (K.map θ x.1) = (Export.relativeNerve.proj F).app m' ((relativeNerve F).map θ x.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg ((nerve I).map θ) hx

/-- The projection to the base. -/
noncomputable abbrev totalBase (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) : (total b F : SSet.{u}) ⟶ K :=
  (total b F).ι ≫ fst _ _

/-- The projection to the relative nerve. -/
noncomputable abbrev totalValue (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) :
    (total b F : SSet.{u}) ⟶ relativeNerve F :=
  (total b F).ι ≫ snd _ _

theorem totalValue_proj (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) :
    totalValue b F ≫ Export.relativeNerve.proj F = totalBase b F ≫ b := by
  ext m x
  exact x.2.symm

/-- The map into a pullback given by its two components. -/
noncomputable def totalLift {b : K ⟶ nerve I} (g : A ⟶ K) (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b) : A ⟶ (total b F : SSet.{u}) :=
  Subcomplex.lift (lift g σ) (by
    rintro m _ ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x).symm)

/-- Maps into a pullback are equal when their components are. -/
theorem total_hom_ext {b : K ⟶ nerve I} {f g : A ⟶ (total b F : SSet.{u})}
    (h₁ : f ≫ totalBase b F = g ≫ totalBase b F)
    (h₂ : f ≫ totalValue b F = g ≫ totalValue b F) : f = g := by
  ext m x
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x :)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m) x :))

/-- The map of pullbacks of a natural transformation. -/
noncomputable def totalMap (α : F ⟶ G) (b : K ⟶ nerve I) :
    (total b F : SSet.{u}) ⟶ (total b G : SSet.{u}) :=
  totalLift (totalBase b F) (totalValue b F ≫ nerveMapNat α)
    ((Category.assoc _ _ _).trans ((congrArg (totalValue b F ≫ ·) (nerveMapNat_proj α)).trans
      (totalValue_proj b F)))

instance mono_totalMap (α : F ⟶ G) [∀ i, Mono (α.app i)] (b : K ⟶ nerve I) :
    Mono (totalMap α b) := by
  refine ⟨fun f g h => ?_⟩
  have hf : (f ≫ totalValue b F) ≫ Export.relativeNerve.proj F =
      (f ≫ totalBase b F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (totalValue_proj b F)).trans
      (Category.assoc _ _ _).symm)
  have hb : f ≫ totalBase b F = g ≫ totalBase b F := congrArg (· ≫ totalBase b G) h
  have hg : (g ≫ totalValue b F) ≫ Export.relativeNerve.proj F =
      (f ≫ totalBase b F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (totalValue_proj b F)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hb.symm)))
  refine total_hom_ext hb (hom_ext hf hg fun k a => ?_)
  refine injective_of_mono ((α.app _).app (op k)) ?_
  rw [← Family.ofHom_nerveMapNat α _ hf k a, ← Family.ofHom_nerveMapNat α _ hg k a]
  have e : (f ≫ totalValue b F) ≫ nerveMapNat α = (g ≫ totalValue b F) ≫ nerveMapNat α :=
    congrArg (· ≫ totalValue b G) h
  simp only [e]

/-- The map of pullbacks of a change of base. -/
noncomputable def totalPullback (f : K' ⟶ K) (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) :
    (total (f ≫ b) F : SSet.{u}) ⟶ (total b F : SSet.{u}) :=
  totalLift (totalBase (f ≫ b) F ≫ f) (totalValue (f ≫ b) F)
    ((totalValue_proj (f ≫ b) F).trans (Category.assoc _ _ _).symm)

theorem totalPullback_totalMap (f : K' ⟶ K) (b : K ⟶ nerve I) (α : F ⟶ G) :
    totalPullback f b F ≫ totalMap α b = totalMap α (f ≫ b) ≫ totalPullback f b G :=
  rfl

/-- Edges over degenerate edges of the base with value in a class. -/
def vertical (W : ∀ i, (F.obj i) _⦋1⦌ → Prop) (b : K ⟶ nerve I)
    (e : (total b F : SSet.{u}) _⦋1⦌) : Prop :=
  (∃ v, e.1.1 = K.σ 0 v) ∧
    W _ ((Family.ofHom (totalValue b F) (totalValue_proj b F)).val ⦋1⦌ e)

/-- A change of base carries vertical edges to vertical edges. -/
theorem vertical_totalPullback (W : ∀ i, (F.obj i) _⦋1⦌ → Prop) (f : K' ⟶ K)
    (b : K ⟶ nerve I) {e : (total (f ≫ b) F : SSet.{u}) _⦋1⦌} (he : vertical W (f ≫ b) e) :
    vertical W b ((totalPullback f b F).app _ e) := by
  obtain ⟨⟨v, hv⟩, h⟩ := he
  exact ⟨⟨f.app _ v, (congrArg (f.app _) hv).trans
    (NatTrans.naturality_apply f (SimplexCategory.σ 0).op v)⟩, h⟩

/-! ### Over a standard simplex -/

variable {n : SimplexCategory} (b : stdSimplex.obj n ⟶ nerve I)

/-- Maps into a relative nerve over a chain that agree on `B` and after pushing to the last value
are equal, if the simplices outside `B` end over the last vertex. -/
theorem hom_ext_over_last (g : A ⟶ stdSimplex.obj n) {B : A.Subcomplex}
    (hB : ∀ (k : SimplexCategory) (a : A.obj (op k)), a ∉ B.obj (op k) →
      (stdSimplex.objEquiv (g.app (op k) a)).toOrderHom (Fin.last k.len) = Fin.last n.len)
    {σ τ : A ⟶ relativeNerve F} (hσ : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (hτ : τ ≫ Export.relativeNerve.proj F = g ≫ b) (hBeq : B.ι ≫ σ = B.ι ≫ τ)
    (hlast : pushLast b g σ hσ = pushLast b g τ hτ) : σ = τ := by
  refine hom_ext hσ hτ fun k a => ?_
  by_cases h : a ∈ B.obj (op k)
  · refine (Family.ofHom_comp σ hσ B.ι k ⟨a, h⟩).symm.trans ?_
    refine Eq.trans ?_ (Family.ofHom_comp τ hτ B.ι k ⟨a, h⟩)
    simp only [hBeq]
  · let t : lastObj (g ≫ b) a ⟶ lastObj b (topSimplex n) := toLast b (g.app (op k) a)
    have : IsIso t := isIso_toLast b (g.app (op k) a) (hB k a h)
    have hinj : Function.Injective ((F.map t).app (op k)) := by
      intro x y hxy
      have e := congrArg (fun z => (F.map (inv t)).app (op k) z) hxy
      simp only [map_map_apply, IsIso.hom_inv_id, F.map_id] at e
      exact e
    apply hinj
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hlast (op k)) a
    rw [pushLast_app, pushLast_app] at e
    exact e

/-- The pullback over a standard simplex, pushed to the value at the last object. -/
noncomputable abbrev totalPush (F : I ⥤ SSet.{u}) :
    (total b F : SSet.{u}) ⟶ F.obj (lastObj b (topSimplex n)) :=
  pushLast b (totalBase b F) (totalValue b F) (totalValue_proj b F)

theorem totalMap_totalPush (α : F ⟶ G) :
    totalMap α b ≫ totalPush b G = totalPush b F ≫ α.app _ :=
  pushLast_nerveMapNat α b (totalBase b F) (totalValue b F) (totalValue_proj b F)
    ((Category.assoc _ _ _).trans ((congrArg (totalValue b F ≫ ·) (nerveMapNat_proj α)).trans
      (totalValue_proj b F)))

end InfinityCat.RelativeLocalization
