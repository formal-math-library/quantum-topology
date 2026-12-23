/-
Bounds of the domains of triangles on marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.OldClasses

/-!
# Low triangles on marked surfaces

A marking of a surface keeps the multiplicities and the indices of the classes of triangles.  So the
bound of the domains of low triangles between selected generators is one for their images.

## Main results

* `FurtherProofs.FloerNaturality.hasLowTriangleBound_marked`: the bound is kept.
* `FurtherProofs.FloerNaturality.mem_image_markedPoint_of_discClass`: closed sets of generators.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily SymmetricProductSpace
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {N : ℕ}

/-- Generators with discs from selected ones are selected on marked surfaces. -/
theorem mem_image_markedPoint_of_discClass
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    (X : MarkedSurface D.Surface) {i j : Fin 3} (hij : i < j)
    {x y : (markedMulti D X).Generator i j} (hx : x ∈ markedPoint D X i j '' V i j)
    (h : Nonempty ((markedMulti D X).DiscClass x y)) :
    y ∈ markedPoint D X i j '' V i j := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := (markedPoint D X i j).surjective y
  obtain ⟨φ⟩ := h
  exact mem_image_of_mem _ (hV i j hij x hx y
    ⟨((D.pair i j hij.ne).pushClass X.map X.isOrientationPreservingOn x.1 y.1).symm φ⟩)

/-- **The bound of the low triangles** is kept on marked surfaces. -/
theorem hasLowTriangleBound_marked (hk : D.k = 1) (hN : HasLowTriangleBound D V N)
    (X : MarkedSurface D.Surface) :
    HasLowTriangleBound (markedMulti D X) (fun i j => markedPoint D X i j '' V i j) N := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨v, hv, rfl⟩ ψ f μ m hf hμ hm h0 p hp
  have hoff : ∀ p ∉ circleUnion D, X.map p ∉ circleUnion (markedMulti D X) := fun p hp h => hp <| by
    obtain ⟨i, k, t, ht⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨i, k, t, X.map.injective ht⟩
  have key : ∀ (a b c : Fin D.d → Circle → D.Surface)
      (x' y' v' : SymmetricProductSpace D.Surface D.d)
      (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v'),
      a = D.curve 0 → b = D.curve 1 → c = D.curve 2 → x' = x.1 → y' = y.1 → v' = v.1 →
      HS.IsTriangleMultiplicities a b c ψ' (f ∘ X.map) →
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' μ →
      ∀ p ∉ circleUnion D, f (X.map p) + m ≤ (N : ℤ) := by
    rintro _ _ _ _ _ _ ψ' rfl rfl rfl rfl rfl rfl h1 h2
    exact hN x hx y hy v hv ψ' (f ∘ X.map) μ m h1 h2 hm fun p hp => h0 _ (hoff p hp)
  have hor := MOV.isOrientationPreservingOn_symm X.isOrientationPreservingOn
  have hc : ∀ i, (fun k => X.map.symm ∘ (markedMulti D X).curve i k) = D.curve i := fun i =>
    funext fun k => funext fun t => X.map.symm_apply_apply _
  have hoff' : ∀ (i : Fin 3) (q : D.Surface),
      (∀ k, q ∉ range (X.map.symm ∘ (markedMulti D X).curve i k)) → ∀ k,
        X.map q ∉ range ((markedMulti D X).curve i k) := fun i q hq k ⟨t, ht⟩ =>
    hq k ⟨t, (congrArg X.map.symm ht).trans (X.map.symm_apply_apply q)⟩
  have m₀ : Fin D.k := Fin.cast hk.symm 0
  obtain ⟨p, rfl⟩ := X.map.surjective p
  refine key _ _ _ _ _ _ (mapTriangleClass (symmetricMap X.map.symm)
    (mapsTo_torus_carried X.map.symm _) (mapsTo_torus_carried X.map.symm _)
    (mapsTo_torus_carried X.map.symm _) ψ) (hc 0) (hc 1) (hc 2)
    (symmetricMap_symm_apply X.map x.1) (symmetricMap_symm_apply X.map y.1)
    (symmetricMap_symm_apply X.map v.1) (fun q h₀ h₁ h₂ => ?_)
    (isTriangleIndex_mapTriangleClass D.d_pos
      (isPointedTriple_curve (D := markedMulti D X) hk m₀ (by decide) (by decide) (by decide))
      X.map.symm hor hμ) p fun hp' => hp ?_
  · have h := isTriangleMultiplicity_mapTriangleClass (fun p => hor p (mem_univ p))
      (hα := mapsTo_torus_carried X.map.symm _) (hβ := mapsTo_torus_carried X.map.symm _)
      (hγ := mapsTo_torus_carried X.map.symm _)
      (hf (X.map q) (hoff' 0 q h₀) (hoff' 1 q h₁) (hoff' 2 q h₂))
    rwa [X.map.symm_apply_apply] at h
  · obtain ⟨i, k, t, rfl⟩ := mem_iUnion₂.1 hp'
    exact mem_iUnion₂.2 ⟨i, k, t, rfl⟩

end FurtherProofs.FloerNaturality

end
