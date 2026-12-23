import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# Sheaves with one module for each position of a tuple

Over a tuple of colours a section of the modules over the algebras for each position gives an
object of the family on correspondences: its module at a point over a position is that of the
position at the algebra of the point.  Restriction to some of the colours keeps the modules of the
kept positions.

## Main definitions and results

* `LanglandsStatement.tupleSheaf ω β σ M`: the object, with its values `tupleSheaf_value`.
* `LanglandsStatement.keep_tupleSheaf`: its restriction to kept colours.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement.GrassmannianValueFixtures
open LanglandsSpectral (partAt partAt_map)

noncomputable section

namespace LanglandsStatement

variable {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}}
  {π' : O' ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 0}

/-- Parts of a tuple between which there is a map are equal. -/
theorem eq_of_subOperationHom {x y : SubOperation π σ} (f : x ⟶ y) : x = y := by
  obtain ⟨a, b, c, h₁, h₂, r⟩ := x
  obtain ⟨a', b', c', h₁', h₂', r'⟩ := y
  obtain rfl : a = a' := Fin.ext (by omega)
  obtain rfl : b = b' := Fin.ext (by omega)
  obtain rfl : c = c' := Fin.ext (by omega)
  have h := f.map_root
  rw [show σ.map (homOfLE f.last_le) = 𝟙 _ from σ.map_id _, positionMap_id] at h
  obtain rfl : r' = r := Option.some_injective _ h
  rfl

/-- A part of a tuple has one position. -/
theorem toFinPtd_tuple (σ : ComposableArrows O 0) :
    SubOperation.toFinPtd (π := π) σ = (Functor.const _).obj (FinPtd.of 1) := by
  have hcard : ∀ x : SubOperation π σ, x.leaves.card = 1 := fun x => by
    obtain ⟨f, l, t, h₁, h₂, r⟩ := x
    obtain rfl : l = t := Fin.ext (by omega)
    rw [Finset.card_eq_one]
    refine ⟨r, Finset.ext fun a => ?_⟩
    rw [SubOperation.mem_leaves, Finset.mem_singleton,
      show σ.map (homOfLE (le_refl l)) = 𝟙 _ from σ.map_id _, positionMap_id]
    exact Option.some_inj
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (hcard x)) fun x y f => ?_
  obtain rfl := eq_of_subOperationHom f
  rw [show f = 𝟙 x from Subsingleton.elim (α := SubOperation.Hom x x) _ _,
    CategoryTheory.Functor.map_id]
  exact congr_arg_heq (fun m : FinPtd.{u + 1} => 𝟙 m) (congrArg FinPtd.of (hcard x))

variable {k : Type u} [CommRing k] {W W' : SSet.{u + 1}} (ω : W ⟶ nerve (Operation π))
  (β : W ⟶ DGAlgebra k)

/-- The first vertex of a simplex of points over a tuple determines the part of all. -/
theorem partAt_zero_map (σ : ComposableArrows O 0) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (w : (partPoints ω σ).obj d) :
    partAt ω σ ((partPoints ω σ).map θ w) 0 = partAt ω σ w 0 :=
  (partAt_map ω σ θ w 0).trans (eq_of_subOperationHom
    (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d w).map
      (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm

/-- The module of a part, for a module for each position. -/
abbrev partModule {σ : ComposableArrows O 0}
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) (x : SubOperation π σ) :
    AlgebraSection k :=
  M x.last x.root

/-- The sheaf with a given module for each position, on the points over the parts. -/
def tupleSection (σ : ComposableArrows O 0)
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) :
    partPoints ω σ ⟶ moduleFamily k where
  app d := ↾fun w => (partModule M (partAt ω σ w 0)).map.app d
    ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫ β).app d w)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (partModule M (partAt ω σ w 0)).map θ _)
    refine congrArg₂ (fun x b => (partModule M x).map.app d' b) (partAt_zero_map ω σ θ w) ?_
    exact NatTrans.naturality_apply (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫ β) θ w

/-- It lies over the points and has coCartesian edges. -/
theorem isCorrespondenceSection_tupleSection (σ : ComposableArrows O 0)
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) :
    IsCorrespondenceSection ω β (moduleFamilyProj k) σ (tupleSection ω β σ M) := by
  refine ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
    fun e _ => (partModule M (partAt ω σ e 0)).coCartesian _⟩
  · rw [moduleFamilyProj, Category.assoc, lift_fst, partPoints.base, lift_fst]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (partModule M (partAt ω σ w 0)).toAlgebra d) _
  · rw [moduleFamilyProj, Category.assoc, lift_snd, partPoints.base, lift_snd, toFinPtd_tuple]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (partModule M (partAt ω σ w 0)).toNFin d) _

/-- The object of the family with a given module for each position of a tuple. -/
def tupleSheaf (σ : ComposableArrows O 0)
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) :
    (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌ :=
  ⟨σ, tupleSection ω β σ M, isCorrespondenceSection_tupleSection ω β σ M⟩

/-- Its module at a point over a position is that of the position at the algebra of the point. -/
theorem tupleSheaf_value (σ : ComposableArrows O 0)
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) (w : (partPoints ω σ) _⦋0⦌) :
    (tupleSheaf ω β σ M).2.1.app _ w = (M _ (partAt ω σ w 0).root).map.app _
      (β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ w)) :=
  rfl

variable {ω β} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {ω' : W' ⟶ nerve (Operation π')}
  {β' : W' ⟶ DGAlgebra k} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

include hβ in
/-- The sections of a tuple sheaf over the kept parts. -/
theorem keep_tupleSection (σ : ComposableArrows O 0)
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) :
    partPoints.keep ι α hω σ ≫ tupleSection ω β σ M =
      tupleSection ω' β' (σ ⋙ Φ) fun i a => M i (ι.toFun _ a) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (partPoints.keep_fst ι α hω σ) d) w
  have h₂ : partPoints.keep ι α hω σ ≫ pullback.snd _ _ ≫ β = pullback.snd _ _ ≫ β' := by
    rw [← Category.assoc, partPoints.keep_snd, Category.assoc, hβ, partPoints.toKept,
      pullback.lift_snd_assoc]
  exact congrArg₂ (fun x b => (partModule M x).map.app d b)
    (congrArg (fun z : ComposableArrows (SubOperation π σ) _ => z.obj 0) h₁)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) w)

/-- **Restriction to kept colours keeps their modules**: the module at a kept position is that of
the position in the whole tuple. -/
theorem keep_tupleSheaf (σ : ComposableArrows O 0)
    (M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k) :
    (correspondenceFamily.keep ι (moduleFamilyProj k) α hω hβ).app _ (tupleSheaf ω β σ M) =
      tupleSheaf ω' β' (σ ⋙ Φ) fun i a => M i (ι.toFun _ a) :=
  CorrespondenceSimplex.mk_congr (keep_tupleSection ι α hω hβ σ M) _ _

end LanglandsStatement

end
