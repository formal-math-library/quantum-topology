import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentPaths
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Diagrams in a coherent nerve lift along a homwise homotopy equivalence

Let `G` be a simplicial functor, surjective on objects, that has on every mapping object a
retraction which is a homotopy inverse.  The coherent nerve of the paths along `G` maps by trivial
fibrations to those of the source and of the target.  So every diagram in the coherent nerve of
the target is the end of a diagram of paths; its start followed by `G` is naturally equivalent to
it, it has the same image under functors that are constant on edges, and it has coCartesian edges
where the given diagram has them.

See more: Lurie, *Higher topos theory*, 2.2.5.1.

## Main results

* `CoherentNerve.exists_lift_of_retractions`: the lift.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SimplicialCategory MorphismProperty InfinityCat

noncomputable section

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

namespace Paths

/-- The constant path at a simplex. -/
def constMap (X Y : C) : sHom X Y ⟶ space (G := G) ⟨X⟩ ⟨Y⟩ :=
  toSpace (X := (⟨X⟩ : Paths G)) (Y := ⟨Y⟩) (𝟙 (sHom X Y)) (fst _ _ ≫ G.map X Y)
    (by rw [← Category.assoc, ι₀_fst, Category.id_comp])

/-- The simplicial functor to constant paths. -/
def constant : EnrichedFunctor SSet.{v} C (Paths G) where
  obj X := ⟨X⟩
  map := constMap G
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext (Prod.ext rfl (hom_ext_app fun e t => ?_))
    refine Eq.trans ?_ (constPath_app t).symm
    exact ((congrArg ((G.map X X).app e)
      (NatTrans.naturality_apply (eId SSet X) _ PUnit.unit).symm).trans
        (congrArg (fun φ => φ.app e PUnit.unit) (G.map_id X)))
  map_comp X Y Z := by
    ext d ⟨a, b⟩
    refine Subtype.ext (Prod.ext rfl (hom_ext_app fun e t => ?_))
    exact (congrArg ((G.map X Z).app e) (sComp_map _ a b)).trans (map_app_sComp G _ _)

/-- The paths from the objects of their starts: a constant path has the same start and end. -/
theorem constant_comp_source : (constant G).comp SSet (source G) = EnrichedFunctor.id SSet C :=
  rfl

theorem constant_comp_target : (constant G).comp SSet (target G) = G := by
  refine enrichedFunctor_ext_of_sigma fun X Y d x => ?_
  refine congrArg (fun z => (⟨G.obj X, G.obj Y, z⟩ : Σ A B : D, (sHom A B).obj d)) ?_
  exact congrArg ((G.map X Y).app d)
    ((SSet.yonedaEquiv_symm_app_objEquiv_symm x (𝟙 d.unop)).trans ((sHom X Y).map_id_apply d x))

variable {G}

/-- A functor constant on edges takes the same value at both ends of a path. -/
theorem map_target_eq {F : Type*} [Category F] {H : D ⥤ F} (hH : IsConstantOnEdges H)
    {X Y : Paths G} (q : X ⟶ Y) :
    H.map ((underlying (target G)).map q) =
      H.map ((underlying ((source G).comp SSet G)).map q) := by
  rw [underlying_map, underlying_map]
  let z : (SSet.stdSimplex.obj (op ⦋0⦌).unop ⊗ Δ[1] : SSet.{v}) _⦋1⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  let w : Fin 2 → (SSet.stdSimplex.obj (op ⦋0⦌).unop ⊗ Δ[1] : SSet.{v}) _⦋0⦌ := fun i =>
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), SSet.stdSimplex.obj₀Equiv.symm i)
  have hz : (SSet.stdSimplex.obj (op ⦋0⦌).unop ⊗ Δ[1] : SSet.{v}).δ 1 z = w 0 ∧
      (SSet.stdSimplex.obj (op ⦋0⦌).unop ⊗ Δ[1] : SSet.{v}).δ 0 z = w 1 :=
    ⟨Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl),
      Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)⟩
  have hq : homEquiv' X Y q = (show (space X Y) _⦋0⦌ from q) :=
    (SSet.unitHomEquiv (space X Y)).apply_symm_apply q
  have h := hH (q.1.2.app (op ⦋1⦌) z)
  rw [hq]
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hz.1, hz.2] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rfl
  · refine congrArg (fun y => H.map ((homEquiv' _ _).symm y)) ?_
    exact ((congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) q.2).trans
      (SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 ⦋0⦌))).trans ((sHom _ _).map_id_apply _ _)

/-- The ends and the starts of a diagram of paths have the same image under a functor constant
on edges. -/
theorem toNerveApp_target_eq {F : Type*} [Category F] {H : D ⥤ F} (hH : IsConstantOnEdges H)
    (n : ℕ) (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1))))
      (Paths G)) :
    toNerveApp hH n (S.comp SSet (target G)) =
      toNerveApp hH n (S.comp SSet ((source G).comp SSet G)) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change H.map ((underlying (S.comp SSet (target G))).map _) =
    H.map ((underlying (S.comp SSet ((source G).comp SSet G))).map _)
  rw [underlying_comp_map, underlying_comp_map]
  exact map_target_eq hH _

end Paths

open Paths

/-- **Diagrams in the coherent nerve of the target lift to diagrams of paths.** -/
theorem exists_lift_of_retractions [∀ X Y : C, KanComplex (sHom X Y)]
    [∀ X Y : D, KanComplex (sHom X Y)] (hobj : Function.Surjective G.obj)
    (h : ∀ X Y : C, ∃ (ψ : sHom (G.obj X) (G.obj Y) ⟶ sHom X Y)
      (K : sHom (G.obj X) (G.obj Y) ⊗ Δ[1] ⟶ sHom (G.obj X) (G.obj Y)),
      G.map X Y ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ G.map X Y)
    {L : SSet.{max u v}} (s : L ⟶ SimplicialNerve D) :
    ∃ u : L ⟶ SimplicialNerve (Paths G),
      u ≫ mapOfEnriched (target G) = s ∧
      AreNaturallyEquivalent ((u ≫ mapOfEnriched (source G)) ≫ mapOfEnriched G) s := by
  have h₀ := rlp_monomorphisms_mapOfEnriched (source G) (fun X => ⟨⟨X⟩, rfl⟩)
    rlp_monomorphisms_source
  have h₁ := rlp_monomorphisms_mapOfEnriched (target G)
    (fun Y => let ⟨X, hX⟩ := hobj Y; ⟨⟨X⟩, hX⟩)
    fun X Y => rlp_monomorphisms_target X Y (h X.obj Y.obj)
  have t₀ : trivialFibrations (mapOfEnriched (source G)) := h₀
  have t₁ : trivialFibrations (mapOfEnriched (target G)) := h₁
  refine ⟨s ≫ trivialFibrationSection t₁, by
    rw [Category.assoc, trivialFibrationSection_comp, Category.comp_id], ?_⟩
  generalize hu : s ≫ trivialFibrationSection t₁ = u
  have hs : u ≫ mapOfEnriched (target G) = s := by
    rw [← hu, Category.assoc, trivialFibrationSection_comp, Category.comp_id]
  have e := (areNaturallyEquivalent_of_comp_eq t₀ (f := (u ≫ mapOfEnriched (source G)) ≫
    mapOfEnriched (constant G)) (g := u) (by
      rw [Category.assoc, ← mapOfEnriched_comp, constant_comp_source, mapOfEnriched_id,
        Category.comp_id])).comp_right (mapOfEnriched (target G))
  rwa [Category.assoc, ← mapOfEnriched_comp, constant_comp_target, hs] at e

end CoherentNerve
