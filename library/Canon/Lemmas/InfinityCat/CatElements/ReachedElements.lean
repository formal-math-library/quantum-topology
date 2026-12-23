import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.ReachedObjects

/-!
# Elements that come from the source of an edge

If an object of the value of a diagram of infinity-categories at the target of an edge is isomorphic
to a value of the functor of this edge, the element that it is is the end of a coCartesian edge.

## Main definition and results

* `InfinityCat.CatInfty.IsReached`: an object is isomorphic to a value of a functor.
* `InfinityCat.IsAssociatedFunctor.exists_isCoCartesianEdge_of_areIsoObjects`
* `InfinityCat.exists_object_of_element`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- An object is isomorphic to a value of the functor that an edge is. -/
def CatInfty.IsReached {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y)
    (c : (CatInfty.obj y).obj _⦋0⦌) : Prop :=
  ∃ a, AreIsoObjects (CatInfty.obj y).obj ((CatInfty.functor e).hom.app _ a) c

/-- An edge that reaches an object has a functor that reaches it. -/
theorem CatObj.Reaches.isReached {x y : CatInfty.{u} _⦋0⦌} {e : Edge x y}
    {c : (CatInfty.obj y).obj _⦋0⦌}
    (h : CatObj.Reaches (B := (CatInfty.obj y : SSet.QCat.{u})) e.edge c) :
    CatInfty.IsReached e c := by
  obtain ⟨A, f, a, hf, ha⟩ := h
  have h := (CatTransfer.arrowOfEdge_edge e).symm.trans hf
  obtain rfl : EnrichedFunctor.obj x ⟨⟨0⟩⟩ = A := congrArg Comma.left h
  obtain rfl := Arrow.mk_injective _ _ h
  exact ⟨a, ha⟩

/-- An object isomorphic to a value of a functor associated to an edge is the end of a coCartesian
edge over it. -/
theorem IsAssociatedFunctor.exists_isCoCartesianEdge_of_areIsoObjects {X S : SSet.{u}}
    [Quasicategory S] {p : X ⟶ S} (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    {x : (fibre p s : SSet.{u}) _⦋0⦌} {y : (fibre p t : SSet.{u}) _⦋0⦌}
    (h : AreIsoObjects (fibre p t) (F.app _ x) y) :
    ∃ e : X _⦋1⦌, IsCoCartesianEdge p e ∧ p.app _ e = f.edge ∧ X.δ 0 e = y.1 := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have := quasicategory_fibre p t
  obtain ⟨v, hi⟩ := h.exists_edge
  obtain ⟨e, -, he₀, hpe, he⟩ := hF.exists_isCoCartesianEdge x
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_two_simplex_of_innerFibration hp.1 e v.edge.1
    (he₀.trans (congrArg Subtype.val v.src_eq).symm) (S.σ 1 f.edge)
    ((S.δ_comp_σ_succ_apply (1 : Fin 2) _).trans hpe.symm)
    ((S.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans
      ((congrArg (S.σ 0) f.tgt_eq).trans (app_edge_of_fibre v.edge).symm))
  refine ⟨X.δ 1 σ, IsCoCartesianEdge.long_of_triangle hp.1 σ (h₂.symm ▸ he) (h₀.symm ▸ ?_), ?_, ?_⟩
  · exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (v.map (fibre p t).ι)
      (LocalizationExistence.isInvertibleEdge_app (fibre p t).ι hi)
  · rw [δ_naturality_apply, hσ]
    exact S.δ_comp_σ_self_apply (1 : Fin 2) _
  · exact (X.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
      ((congrArg (X.δ 0) h₀).trans (congrArg Subtype.val v.tgt_eq))

/-- If there is an element over a vertex, the value there has an object. -/
theorem nonempty_object_of_element {K : SSet.{u}}
    (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) {t : K _⦋0⦌} {y : (catElements D) _⦋0⦌}
    (hy : (catElements.proj D).app _ y = t) :
    Nonempty ((CatInfty.obj (D.app _ ⟨t⟩)).obj _⦋0⦌) := by
  obtain ⟨β, hβ, -⟩ := exists_fibre_equivalence D
  obtain ⟨-, -, G, -⟩ := hβ t
  exact ⟨G.app _ ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩⟩

/-- **An element of a diagram of infinity-categories is an object of a value.**  If this object is
isomorphic to a value of the functor of an edge, the element is the end of a coCartesian edge. -/
theorem exists_object_of_element {K : SSet.{u}} [Quasicategory K]
    (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) {t : K _⦋0⦌} {y : (catElements D) _⦋0⦌}
    (hy : (catElements.proj D).app _ y = t) :
    ∃ c : (CatInfty.obj (D.app _ ⟨t⟩)).obj _⦋0⦌, ∀ {s : K _⦋0⦌} (a : Edge s t),
      CatInfty.IsReached ((Ulift.edgeUp a).map D) c →
        ∃ ε : (catElements D) _⦋1⦌, IsCoCartesianEdge (catElements.proj D) ε ∧
          (catElements.proj D).app _ ε = a.edge ∧ (catElements D).δ 0 ε = y := by
  have hw := isCoCartesianFibration_catElementsProj D
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  let y' : (fibre (catElements.proj D) t : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  obtain ⟨c, hcy⟩ := (hβ t).exists_areIsoObjects y'
  refine ⟨c, fun {s} a ⟨o, ho⟩ => ?_⟩
  obtain ⟨F, hF⟩ := hw.exists_isAssociatedFunctor a
  have := (hβ s).1
  have := (hβ t).2.1
  exact hF.exists_isCoCartesianEdge_of_areIsoObjects hw (x := (β s).app _ o) (y := y')
    (((hc a F hF).areIsoObjects o).trans ((ho.map (β t)).trans hcy))

end InfinityCat
