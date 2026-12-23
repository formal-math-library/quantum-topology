import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality

/-!
# CoCartesian edges over one algebra

A coCartesian edge of the family of single modules that lies over a degenerate edge of algebras
is an equivalence: its end has homology wherever its start has.

## Main results

* `LanglandsTheory.homologyVanishes_of_constantEdge`: vanishing of homology passes along it.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat CommDGAlgCat

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Along a coCartesian edge over one algebra and one position, vanishing of homology in one
degree passes from the start to the end. -/
theorem homologyVanishes_of_constantEdge {x y : (moduleFamily k) _⦋0⦌} (e : SSet.Edge x y)
    (hcc : IsCoCartesianEdge (moduleFamilyProj k) e.edge) {v : (DGAlgebra k) _⦋0⦌}
    (halg : (moduleFamilyToAlgebra k).app _ e.edge = (Edge.id v).edge)
    (hpos : (moduleFamilyToNFin k).app _ e.edge = (Edge.id (NFin.pt.{u + 1} 1)).edge) {n : ℤ}
    (h : ∀ a, ((tupleOf x).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((tupleOf y).obj a).toDGModule.HomologyVanishes n := by
  let w : (singleModules k : SSet.{u + 1}) _⦋1⦌ := ⟨e.edge, (mem_ofSimplex_vertex_iff _ _).2
    (hpos.trans rfl)⟩
  obtain ⟨P, Q, f, hf⟩ := SemifreePair.exists_edge_eq w
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have halg' : (algebraEdge (SemifreePair.algMap f)).edge = (algebraEdge (𝟙 R.1)).edge :=
    ((Prestack.moduleFamilyToAlgebra_edge f).symm.trans
      ((congrArg (fun z => (moduleFamilyToAlgebra k).app _ z) hf).trans halg)).trans
        (congrArg SSet.Edge.edge ((congrArg
          (fun f : SSet.Edge (nerveEquiv.symm (show (semifreeAlgebras k).Obj from R))
              (nerveEquiv.symm (show (semifreeAlgebras k).Obj from R)) =>
            f.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
          ((congrArg nerve.edgeMk (homOfMap_id (X := R))).trans (nerve.edgeMk_id _))).trans
            (SSet.Edge.map_id _ _))).symm
  have h₀ : P.alg = R := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (0 : Fin 2))
    halg'
  have h₁ : Q.alg = R := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (1 : Fin 2))
    halg'
  obtain ⟨_, M⟩ := P
  obtain ⟨_, N⟩ := Q
  subst h₀
  subst h₁
  obtain hid : SemifreePair.algMap f = 𝟙 _ := by
    rw [← simplexMap_algebraEdge (𝟙 _), ← simplexMap_algebraEdge (SemifreePair.algMap f)]
    congr 1
  have hflat : IsFlatMap (SemifreePair.algMap f) :=
    hid ▸ isFlatMap_of_isHomologyBijective (isHomologyBijective_id _)
  have hg := (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange f hflat).1
    (hf ▸ hcc) n
  rw [← e.src_eq, show e.edge = SemifreePair.edge f from hf.symm] at h
  rw [← e.tgt_eq, show e.edge = SemifreePair.edge f from hf.symm]
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (h (0 : Fin 1))
  have hN : N.toDGModule.HomologyVanishes n :=
    (DGModule.homologyVanishes_iff_subsingleton n).2
      (@LinearMap.IsSemilinearBaseChange.subsingleton _ _ _ _ _ _ _ _ _ _ _ _ hg this)
  exact fun _ => hN

end LanglandsTheory

end
