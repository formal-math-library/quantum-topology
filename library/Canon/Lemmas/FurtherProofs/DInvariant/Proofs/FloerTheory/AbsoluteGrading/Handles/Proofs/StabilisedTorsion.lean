import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinModelInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Handles

/-!
# Torsion and stabilisations

A stabilisation next to the basepoint is, up to a diffeomorphism, a model, on which two generators
differ in degree as on the diagram.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_modelGenerator_carried`: the
  diffeomorphism from a model.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_regionCoordinates`: a disc next to
  the basepoint.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isTorsionAt_of_isStabilisationMap`: the
  generator over one with torsion has torsion. -/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.FlavourLevels

open SymmetricProductSpace (points)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- **A generator over another is carried from the model**: a diffeomorphism of a model next to
the basepoint with the stabilisation carries the generator of the model to it. -/
theorem exists_modelGenerator_carried {E E' : PointedDiagram} {p : E.Surface}
    {f : OpenPartialHomeomorph E.Surface E'.Surface} (hk : E.k = 1)
    (hf : PointedDiagram.IsStabilisationMap E E' p f) (hw : f '' range E.w = range E'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m))
    {c : BoundaryCoordinates E.Surface 1} (hct : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w))
    (hc : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m))
    {x : E.Generator} {y : E'.Generator} (hxy : ∀ a ∈ points x.1, f a ∈ points y.1) :
    ∃ (Φ : (modelDiagram E c hct hdis).Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface)
      (h : E'.d = (modelDiagram E c hct hdis).d)
      (q : Fin (modelDiagram E c hct hdis).d → (modelDiagram E c hct hdis).Surface),
      (modelDiagram E c hct hdis).IsPointedDiffeomorphism E' Φ ∧
        (modelGenerator hct hdis x).1 = SymmetricProductSpace.mk q ∧
        y.1 = SymmetricProductSpace.mk fun i => Φ (q (Fin.cast h i)) := by
  obtain ⟨f₁, hf₁, hold⟩ := exists_isStabilisationMap_modelDiagram E c hct hdis
  have hw₁ : f₁ '' range E.w = range (modelDiagram E c hct hdis).w := by
    show f₁ '' range E.w = range (oldMap c ∘ E.w)
    rw [range_comp (oldMap c) E.w]
    exact EqOn.image_eq fun _ ⟨j, hj⟩ => hj ▸ hold ((notMem_coord_source E c hdis).2.2 j)
  obtain ⟨Φ, hΦ, himg⟩ := exists_modelDiffeomorph (c := c) (hc := hct) (hdis := hdis) hk hf hw
    hp hc hf₁ hw₁
  -- the generator of the model behind `y`
  have hdd : E'.d = (modelDiagram E c hct hdis).d := by
    have hinj : ∀ {X : Type} {n : ℕ} {γ : Fin n → Circle → X},
        (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
        Injective fun i => range (γ i) := fun {X n γ} hγ i j e => by
      by_contra hij
      exact disjoint_left.1 (hγ hij) (mem_range_self 1)
        ((show range (γ i) = range (γ j) from e) ▸ mem_range_self 1)
    obtain ⟨-, hl', -, -⟩ := id hΦ
    have h2 : Injective fun i => range (Φ ∘ (modelDiagram E c hct hdis).lower i) :=
      fun i j e => hinj (modelDiagram E c hct hdis).lower_disjoint <| by
        simp only [range_comp] at e
        exact image_injective.2 Φ.injective e
    calc E'.d = Nat.card (range (range ∘ E'.lower)) := by
          rw [show range ∘ E'.lower = fun i => range (E'.lower i) from rfl,
            Nat.card_range_of_injective (hinj E'.lower_disjoint), Nat.card_fin]
      _ = _ := by rw [← hl', Nat.card_range_of_injective h2, Nat.card_fin]
  obtain ⟨q, -, hyq⟩ := y.2.1
  set y₁v : SymmetricProductSpace (modelDiagram E c hct hdis).Surface
      (modelDiagram E c hct hdis).d :=
    SymmetricProductSpace.mk fun i => Φ.symm (q (Fin.cast hdd.symm i))
  have hyq' : y.1 = SymmetricProductSpace.mk q := hyq.symm
  have hroundtrip : y.1 = SymmetricProductSpace.mk
      (fun i => Φ (Φ.symm (q (Fin.cast hdd.symm (Fin.cast hdd i))))) := by
    simpa using hyq'
  have hback : ∀ {γ : Fin (modelDiagram E c hct hdis).d → Circle →
      (modelDiagram E c hct hdis).Surface} {γ' : Fin E'.d → Circle → E'.Surface},
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Pairwise (fun i j => Disjoint (range (γ' i)) (range (γ' j))) →
      range (fun i => range (Φ ∘ γ i)) = range (range ∘ γ') → y.1 ∈ torus (range ∘ γ') →
      y₁v ∈ torus (range ∘ γ) := fun h1 h2 h3 h4 =>
    mk_mem_torus_of_carried hdd.symm h1 h2 h3 (hroundtrip ▸ h4)
  obtain ⟨-, hlΦ, huΦ, -⟩ := id hΦ
  let y₁ : (modelDiagram E c hct hdis).Generator :=
    ⟨y₁v, hback (modelDiagram E c hct hdis).lower_disjoint E'.lower_disjoint hlΦ y.2.1,
      hback (modelDiagram E c hct hdis).upper_disjoint E'.upper_disjoint huΦ y.2.2⟩
  -- it lies over the generator
  have hS := isStabilisedSet_stabilisedSet hf {x}
  have hS₁ := isStabilisedSet_stabilisedSet hf₁ {x}
  have hy₁ : y₁ ∈ stabilisedSet (modelDiagram E c hct hdis) f₁ {x} :=
    (himg _ _ hS _ hS₁ hdd y₁ y _ rfl hroundtrip).2 ⟨x, rfl, hxy⟩
  obtain ⟨x', hx'⟩ := (modelGenerator hct hdis).surjective y₁
  rw [← hx', ← hS₁.mem_iff_modelGenerator hold] at hy₁
  rw [mem_singleton_iff] at hy₁
  subst hy₁
  refine ⟨Φ, hdd, fun i => Φ.symm (q (Fin.cast hdd.symm i)), hΦ, ?_, hroundtrip⟩
  rw [hx']

/-- A coordinate disc next to the basepoint, off the circles and the basepoints. -/
theorem exists_regionCoordinates (E : PointedDiagram) (m : Fin E.k) :
    ∃ c : BoundaryCoordinates E.Surface 1, (c.coord 0).target = ball 0 4 ∧
      Disjoint (c.coord 0).source
        (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w) ∧
      c.point 0 ∈
        connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m) := by
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  set U : Set E.Surface := ⋃ j, range (E.lower j) ∪ range (E.upper j) with hU
  have hUopen : IsOpen Uᶜ := (isClosed_iUnion_of_finite fun j =>
    (E.isClosed_circles j).1.union (E.isClosed_circles j).2).isOpen_compl
  have hw : E.w m ∈ connectedComponentIn Uᶜ (E.w m) :=
    mem_connectedComponentIn fun h => E.w_notMem m (iUnion_union_distrib _ _ ▸ h)
  obtain ⟨p, hp⟩ : (connectedComponentIn Uᶜ (E.w m) \ range E.w).Nonempty := by
    obtain ⟨e, he, het, hes⟩ := exists_coordinates (hUopen.connectedComponentIn.sdiff
      ((finite_range E.w).subset sdiff_subset).isClosed) (show E.w m ∈
        connectedComponentIn Uᶜ (E.w m) \ (range E.w \ {E.w m}) from ⟨hw, fun h => h.2 rfl⟩)
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ ball (0 : ℂ) 4, v ≠ e.coord 0 (E.w m) := by
      by_cases h : e.coord 0 (E.w m) = 0
      · exact ⟨1, by norm_num [mem_ball_iff_norm], h ▸ one_ne_zero⟩
      · exact ⟨0, mem_ball_self four_pos, Ne.symm h⟩
    refine ⟨(e.coord 0).symm v, (hes ((e.coord 0).map_target (het ▸ hv))).1, fun h => ?_⟩
    have hv' := (e.coord 0).right_inv (show v ∈ (e.coord 0).target from het ▸ hv)
    exact (hes ((e.coord 0).map_target (het ▸ hv))).2
      ⟨h, fun h' => hne (hv'.symm.trans (congrArg _ h'))⟩
  obtain ⟨c, hcp, hct, hcR⟩ := exists_coordinates
    (hUopen.connectedComponentIn.sdiff (finite_range E.w).isClosed) hp
  exact ⟨c, hct, disjoint_left.2 fun z hz h => h.elim
      (fun h => connectedComponentIn_subset _ _ (hcR hz).1 (hU ▸ iUnion_union_distrib _ _ ▸ h))
      (hcR hz).2, hcp.symm ▸ hp.1⟩

/-- **The generator over a generator with torsion has torsion.** -/
theorem isTorsionAt_of_isStabilisationMap {E E' : PointedDiagram} {p : E.Surface}
    {f : OpenPartialHomeomorph E.Surface E'.Surface} (hk : E.k = 1)
    (hf : PointedDiagram.IsStabilisationMap E E' p f) (hw : f '' range E.w = range E'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m))
    {x : E.Generator} {y : E'.Generator} (hxy : ∀ a ∈ points x.1, f a ∈ points y.1)
    (ht : IsTorsionAt E x) : IsTorsionAt E' y := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨c, hct, hdis, hcp⟩ := exists_regionCoordinates E m
  obtain ⟨Φ, h, q, hΦ, hq, hy⟩ :=
    exists_modelGenerator_carried hk hf hw ⟨m, hm⟩ hct hdis ⟨m, hcp⟩ hxy
  have ht₁ : IsTorsionAt (modelDiagram E c hct hdis) (modelGenerator hct hdis x) := fun k hk => by
    rw [hasDegreeDifference_modelGenerator_iff] at hk
    exact ht k hk
  exact isTorsionAt_of_isPointedDiffeomorphism (MOV.isPointedDiffeomorphism_symm hΦ) h.symm
    (q := fun i => Φ (q (Fin.cast h i))) hy (by simpa using hq) ht₁

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
