import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Squares of homotopies

A homotopy of maps gives a square over every edge of its source, as two triangles on a diagonal,
and in the infinity-category of infinity-categories such a square is a square of functors that
commutes up to natural equivalence.

## Main results

* `InfinityCat.exists_compStruct_of_homotopy`: the square over an edge.
* `InfinityCat.CatInfty.exists_functor_square`: the square of functors.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- The square of a homotopy over an edge gives two triangles. -/
theorem exists_compStruct_of_homotopy {K D : SSet.{u}} {f g : K ⟶ D} (H : K ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) {k l : K _⦋0⦌} (a : Edge k l) :
    ∃ d : Edge (f.app _ k) (g.app _ l),
      Nonempty (Edge.CompStruct (a.map f) (MapEdge.component H h₀ h₁ l) d) ∧
        Nonempty (Edge.CompStruct (MapEdge.component H h₀ h₁ k) (a.map g) d) := by
  have ha : (SSet.yonedaEquiv.symm a.edge).app (op ⦋1⦌)
      (CatTransfer.intervalEdge 0 1 zero_le_one) = a.edge := by
    rw [CatTransfer.intervalEdge_zero_one]
    exact SSet.yonedaEquiv.apply_symm_apply a.edge
  have hself : ∀ (i : Fin 2) (x : K _⦋0⦌),
      (SSet.yonedaEquiv.symm a.edge).app _ (stdSimplex.obj₀Equiv.symm i) = x →
      (SSet.yonedaEquiv.symm a.edge).app (op ⦋1⦌)
        (CatTransfer.intervalEdge i i le_rfl) = K.σ 0 x := by
    intro i x hx
    rw [CatTransfer.intervalEdge_self, σ_naturality_apply, hx]
  have hend : ∀ (i : Fin 2) (z : K _⦋1⦌),
      H.app (op ⦋1⦌) (z, CatTransfer.intervalEdge i i le_rfl) =
        (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H).app (op ⦋1⦌) z := fun i z =>
    congrArg (H.app (op ⦋1⦌)) (Prod.ext rfl
      ((CatTransfer.intervalEdge_self i).trans (CatTransfer.const_app_one _ z).symm))
  have hcomp : ∀ x : K _⦋0⦌, H.app (op ⦋1⦌) (K.σ 0 x, CatTransfer.intervalEdge 0 1 zero_le_one) =
      (MapEdge.component H h₀ h₁ x).edge := fun x =>
    congrArg (H.app (op ⦋1⦌)) (Prod.ext
      (CatTransfer.const_app_one (A := Δ[1]) x (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
      CatTransfer.intervalEdge_zero_one)
  obtain ⟨hk, hl⟩ := CatTransfer.symm_app_vertex a
  refine CatTransfer.exists_compStruct_square ((SSet.yonedaEquiv.symm a.edge ▷ Δ[1]) ≫ H)
    (e₀ := a.map f) (e₁ := MapEdge.component H h₀ h₁ l)
    (f₀ := MapEdge.component H h₀ h₁ k) (f₁ := a.map g) ?_ ?_ ?_ ?_
  · refine (congrArg (fun z => H.app (op ⦋1⦌) (z, _)) ha).trans ?_
    refine (hend 0 _).trans ?_
    exact congrArg (fun φ : K ⟶ D => φ.app (op ⦋1⦌) a.edge) h₀
  · refine (congrArg (fun z => H.app (op ⦋1⦌) (z, _)) (hself 1 l hl)).trans (hcomp l)
  · refine (congrArg (fun z => H.app (op ⦋1⦌) (z, _)) (hself 0 k hk)).trans (hcomp k)
  · refine (congrArg (fun z => H.app (op ⦋1⦌) (z, _)) ha).trans ?_
    refine (hend 1 _).trans ?_
    exact congrArg (fun φ : K ⟶ D => φ.app (op ⦋1⦌) a.edge) h₁

/-- Two triangles of infinity-categories on a diagonal give a square of functors, the vertical
ones being given by their arrows. -/
theorem CatInfty.exists_functor_square {x y x' y' : CatInfty.{u} _⦋0⦌} (a : Edge x y)
    (b : Edge x' y') (p : Edge x x') (q : Edge y y') {d : Edge x y'}
    (s : Edge.CompStruct a q d) (t : Edge.CompStruct p b d) {P Q : CatObj.{u}}
    {R : P ⟶ (EnrichedFunctor.obj x' ⟨⟨0⟩⟩ : CatObj.{u})}
    {S : Q ⟶ (EnrichedFunctor.obj y' ⟨⟨0⟩⟩ : CatObj.{u})}
    (hR : Straightening.arrowOfEdge (C := CatObj.{u}) p.edge = Arrow.mk R)
    (hS : Straightening.arrowOfEdge (C := CatObj.{u}) q.edge = Arrow.mk S) :
    ∃ f : P ⟶ Q, Straightening.arrowOfEdge (C := CatObj.{u}) a.edge = Arrow.mk f ∧
      AreNaturallyEquivalent (X := P.carrier)
        (Y := (EnrichedFunctor.obj y' ⟨⟨0⟩⟩ : CatObj.{u}).carrier) (f ≫ S)
        (R ≫ (show (EnrichedFunctor.obj x' ⟨⟨0⟩⟩ : CatObj.{u}) ⟶ EnrichedFunctor.obj y' ⟨⟨0⟩⟩
          from (CatInfty.functor b).hom)) := by
  rw [CatTransfer.arrowOfEdge_edge] at hR hS
  obtain rfl : (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : CatObj.{u}) = P := congrArg Comma.left hR
  obtain rfl : (EnrichedFunctor.obj y ⟨⟨0⟩⟩ : CatObj.{u}) = Q := congrArg Comma.left hS
  obtain rfl := Arrow.mk_injective _ _ hR
  obtain rfl := Arrow.mk_injective _ _ hS
  refine ⟨(CatInfty.functor a).hom, CatTransfer.arrowOfEdge_edge a, ?_⟩
  have : Quasicategory (CatInfty.obj x).obj := (CatInfty.obj x).property
  have : Quasicategory (CatInfty.obj y').obj := (CatInfty.obj y').property
  exact (CatTransfer.areNaturallyEquivalent_functor_compStruct s).symm.trans
    (CatTransfer.areNaturallyEquivalent_functor_compStruct t)

end InfinityCat
