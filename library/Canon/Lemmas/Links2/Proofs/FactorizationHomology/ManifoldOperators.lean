/-
The category of operators of the topological category of manifolds, in the proofs and officially.
-/
import Canon.HomologyTheories.Proofs.Model.Iso
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Published2.ManifoldOperad

/-!
# Operators on manifolds

The official category of operators `Published2.ManifoldOperad.Operators n` is about all manifolds of
dimension `n`. The proofs on homology theories use that of the manifolds with a finite good cover.

## Main results

* `Published2.Links.ManifoldOperators.exists_fullyFaithful`: the latter is the full subcategory of
  the former on the families of manifolds with a finite good cover. -/

universe u

open CategoryTheory Topology FactorizationHomology HomologyTheories Published2.ManifoldOperad
open InfinityCat.OperadicNerve ChainFactorization

namespace Published2.Links.ManifoldOperators

variable {n : ℕ}

/-- A manifold with a finite good cover is second countable. -/
theorem secondCountableTopology {M : Type u} [TopologicalSpace M] (h : IsFinitaryManifold n M) :
    SecondCountableTopology M := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  have (i : Fin m) : SecondCountableTopology (U i : Set M) := by
    rcases (U i : Set M).eq_empty_or_nonempty with h | h
    · rw [h]
      infer_instance
    · have hi : (U i : Set M) = ⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M) := by simp
      obtain ⟨e⟩ := hint {i} (Finset.singleton_nonempty i) (hi ▸ h)
      exact ((Homeomorph.setCongr hi).trans e).isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (fun i => (U i).isOpen)
    (by simpa using congrArg (fun V : TopologicalSpace.Opens M => (V : Set M)) hU)

/-- A manifold with a finite good cover is a manifold. -/
theorem isMan {M : Type u} [TopologicalSpace M] (h : IsFinitaryManifold n M) : IsMan n M := by
  have := h.1
  have := h.locallyCompactSpace
  have := secondCountableTopology h
  choose φ hφ using exists_openPartialHomeomorph h
  exact ⟨inferInstance, inferInstance, ⟨{
    atlas := Set.univ
    chartAt := φ
    mem_chart_source := hφ
    chart_mem_atlas _ := trivial }⟩⟩

/-- The manifolds with a finite good cover, as manifolds. -/
def inclusion (n : ℕ) : MfldCat.{u} n ⥤ Man.{u} n where
  obj M := ⟨M.1, isMan M.2⟩
  map f := ⟨f.1, f.isOpenEmbedding⟩

theorem keepsDisjoint (n : ℕ) :
    KeepsDisjoint (MfldCat.forget.{u} n) (Man.points.{u} n) (inclusion n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

theorem continuous_inclusion_map (M N : MfldCat.{u} n) :
    Continuous fun f : M ⟶ N => (inclusion n).map f :=
  (MfldCat.continuous_val M N).subtype_mk _

/-- The functor from the category of operators of the manifolds with a finite good cover to that of
all manifolds. -/
def functor (n : ℕ) : FamCat.{u} n ⥤ Fam (Man.points.{u} n) Man.continuous_comp :=
  familyFunctor (keepsDisjoint n)

/-- What a morphism of families of manifolds with a finite good cover does with a member. -/
def component {X Y : FamCat.{u} n} {i : Fin X.1}
    (c : PUnit.{u + 1} ⊕ Σ j, (inclusion n).obj (X.2 i) ⟶ (inclusion n).obj (Y.2 j)) :
    Fam.Component X Y i :=
  Sum.map id (Sigma.map id fun _ g => ⟨g.1, g.2.isEmbedding⟩) c

theorem continuous_component {X Y : FamCat.{u} n} {i : Fin X.1} :
    Continuous (component : _ → Fam.Component X Y i) :=
  continuous_id.sumMap (Continuous.sigma_map fun _ =>
    MfldCat.continuous_iff.2 continuous_subtype_val)

theorem component_map {X Y : FamCat.{u} n} {i : Fin X.1} (c : Fam.Component X Y i) :
    component (Sum.map id (Sigma.map id fun _ f => (inclusion n).map f) c) = c := by
  rcases c with c | ⟨j, f⟩ <;> rfl

theorem eq_inr_of_component_eq {X Y : FamCat.{u} n} {i : Fin X.1}
    {c : PUnit.{u + 1} ⊕ Σ j, (inclusion n).obj (X.2 i) ⟶ (inclusion n).obj (Y.2 j)} {j : Fin Y.1}
    {f : X.2 i ⟶ Y.2 j} (h : component c = Sum.inr ⟨j, f⟩) :
    c = Sum.inr ⟨j, (inclusion n).map f⟩ := by
  rcases c with c | ⟨j', g⟩
  · exact absurd h nofun
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    rw [← eq_of_heq hg]
    rfl

/-- The functor is a homeomorphism on the spaces of morphisms. -/
def homHomeomorph (X Y : FamCat.{u} n) : (X ⟶ Y) ≃ₜ ((functor n).obj X ⟶ (functor n).obj Y) where
  toFun F := (functor n).map F
  invFun F := ⟨fun i => component (F.1 i), fun _ _ f _ => f.2.injective,
    fun i i' j f f' hii h h' =>
      F.2.2 i i' j _ _ hii (eq_inr_of_component_eq h) (eq_inr_of_component_eq h')⟩
  left_inv F := Subtype.ext <| funext fun i => component_map (F.1 i)
  right_inv F := Subtype.ext <| funext fun i => by
    change componentMap _ (component (F.1 i)) = F.1 i
    rcases F.1 i with c | ⟨j, f⟩ <;> rfl
  continuous_toFun := continuous_familyFunctor_map _ continuous_inclusion_map X Y
  continuous_invFun := (continuous_pi fun i => continuous_component.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

/-- **The category of operators.** That of the manifolds with a finite good cover is the full
subcategory of that of all manifolds on the families of manifolds with a finite good cover. -/
theorem exists_fullyFaithful (n : ℕ) :
    ∃ F : EnrichedFunctor TopCat.{u} (FamCat.{u} n) (Operators.{u} n), Function.Injective F.obj ∧
      Set.range F.obj = {N | ∀ i, IsFinitaryManifold n (N.2 i)} ∧ ∀ X Y, IsIso (F.map X Y) := by
  refine ⟨{
      obj := (functor n).obj
      map := fun X Y => TopCat.ofHom (homHomeomorph X Y)
      map_id := fun X => ?_
      map_comp := fun X Y Z => ?_ }, ?_, ?_, fun X Y => ?_⟩
  · ext
    exact (functor n).map_id X
  · ext p
    exact (functor n).map_comp p.1 p.2
  · rintro ⟨k, X⟩ ⟨_, Y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact congrArg (Sigma.mk k) (funext fun i =>
      Subtype.ext (congrArg (fun M : Man.{u} n => M.1) (congrFun (eq_of_heq h) i)))
  · refine Set.Subset.antisymm ?_ fun N h => ⟨⟨N.1, fun i => ⟨(N.2 i).1, h i⟩⟩, rfl⟩
    rintro _ ⟨X, rfl⟩ i
    exact (X.2 i).2
  · exact (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
      (Y := TopCat.of ((functor n).obj X ⟶ (functor n).obj Y)) (homHomeomorph X Y)).isIso_hom

end Published2.Links.ManifoldOperators
