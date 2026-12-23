/-
The classes of disjoint unions of lasagna fillings.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FurtherTheory.Lasagna.LinkClass

/-!
# Unions of fillings

The chains of two disjoint fillings add up to chains of their union.  So the classes add up, and a
closed filling acts on the classes of the fillings with a given boundary link, any two of which
differ by a class of the manifold.

## Main results

* `Lasagna.Filling.ExistsChain.union`: chains of a union.
* `Lasagna.Filling.HasRelativeClass.add`: a closed filling is added.
* `Lasagna.Filling.HasRelativeClass.exists_sub_eq`: the difference of two classes.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function Metric Set

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {bd bd' bd'' : OrientedFramedLink I W}

/-- The sum of chains of two disjoint fillings is a chain of the filling made of their balls and
surfaces. -/
theorem Filling.ExistsChain.union {F : Filling o bd L} {F' : Filling o bd' L'}
    {G : Filling o bd'' (Sum.elim L L')} {P P' Q : singularChain W 2 → Prop}
    (hl : ∀ i, (G.ball (.inl i)).image = (F.ball i).image)
    (hr : ∀ i, (G.ball (.inr i)).image = (F'.ball i).image)
    (hcar : G.surface.carrier = F.surface.carrier ∪ F'.surface.carrier)
    (hdis : Disjoint F.surface.carrier F'.surface.carrier)
    (hfr : F.surface.frames ∪ F'.surface.frames ⊆ G.surface.frames)
    (h : F.ExistsChain P) (h' : F'.ExistsChain P') (hQ : ∀ y y', P y → P' y' → Q (y + y')) :
    G.ExistsChain Q := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hjr, hjf, hz, hc, hP⟩ := h
  obtain ⟨S', _, _, _, _, _, oS', j', z', c', hj', hinj', hjr', hjf', hz', hc', hP'⟩ := h'
  let k : C(S ⊕ S', W) := ⟨Sum.elim j j', j.continuous.sumElim j'.continuous⟩
  have hk : ContMDiff (𝓡∂ 2) I ∞ k := ContMDiff.sumElim hj hj'
  have hkl : k.comp ContinuousMap.sumInl = j := ContinuousMap.ext fun _ => rfl
  have hkr : k.comp ContinuousMap.sumInr = j' := ContinuousMap.ext fun _ => rfl
  let w : singularChain (S ⊕ S') 2 :=
    singularChainPush 2 (ContinuousMap.sumInl : C(S, S ⊕ S')) z +
      singularChainPush 2 (ContinuousMap.sumInr : C(S', S ⊕ S')) z'
  have hw : singularChainPush 2 k w + (c + c') =
      (singularChainPush 2 j z + c) + (singularChainPush 2 j' z' + c') := by
    rw [map_add, ← singularChainPush_comp, ← singularChainPush_comp, hkl, hkr]
    abel
  refine ⟨S ⊕ S', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oS.sum oS', k, w, c + c', hk, ?_, ?_, ?_, hz.sum hz', ?_, ?_⟩
  · exact hinj.sumElim hinj' fun a b h => disjoint_left.1 hdis (hjr ▸ mem_range_self a)
      (h ▸ hjr' ▸ mem_range_self b)
  · show range (Sum.elim j j') = _
    rw [Set.Sum.elim_range, hjr, hjr', hcar]
  · rintro (s | s) b hb
    · have h : mfderiv (𝓡∂ 2) I k (Sum.inl s) = mfderiv (𝓡∂ 2) I j s := by
        have e := mfderiv_comp s ((hk (Sum.inl s)).mdifferentiableAt (by simp))
          (hasMFDerivAt_inl (I := 𝓡∂ 2) (M' := S')).mdifferentiableAt
        rw [hasMFDerivAt_inl.mfderiv] at e
        exact ((e.trans (ContinuousLinearMap.comp_id _))).symm
      exact h ▸ hfr (Or.inl (hjf s b hb))
    · have h : mfderiv (𝓡∂ 2) I k (Sum.inr s) = mfderiv (𝓡∂ 2) I j' s := by
        have e := mfderiv_comp s ((hk (Sum.inr s)).mdifferentiableAt (by simp))
          (hasMFDerivAt_inr (I := 𝓡∂ 2) (M := S)).mdifferentiableAt
        rw [hasMFDerivAt_inr.mfderiv] at e
        exact ((e.trans (ContinuousLinearMap.comp_id _))).symm
      exact h ▸ hfr (Or.inr (hjf' s b hb))
  · refine Submodule.add_mem _ (singularChainsIn_mono ?_ _ hc) (singularChainsIn_mono ?_ _ hc')
    · exact iUnion_subset fun i => (hl i).symm.subset.trans
        (subset_iUnion (fun k => (G.ball k).image) (Sum.inl i))
    · exact iUnion_subset fun i => (hr i).symm.subset.trans
        (subset_iUnion (fun k => (G.ball k).image) (Sum.inr i))
  · exact hw ▸ hQ _ _ hP hP'

/-- **A closed filling is added.**  The union of a filling and of a disjoint filling with empty
boundary link has the sum of their classes. -/
theorem Filling.HasRelativeClass.add {F : Filling o bd L}
    {F' : Filling o (OrientedFramedLink.empty I W) L'} {G : Filling o bd (Sum.elim L L')}
    (hl : ∀ i, (G.ball (.inl i)).image = (F.ball i).image)
    (hr : ∀ i, (G.ball (.inr i)).image = (F'.ball i).image)
    (hcar : G.surface.carrier = F.surface.carrier ∪ F'.surface.carrier)
    (hdis : Disjoint F.surface.carrier F'.surface.carrier)
    (hfr : F.surface.frames ∪ F'.surface.frames ⊆ G.surface.frames)
    {x : relativeHomology ℤ (univ : Set W) bd.carrier (subset_univ _) 2} (hx : F.HasRelativeClass x)
    {y : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hy : F'.HasClass y) :
    G.HasRelativeClass (x + (ZeroSetChart.toRelative ℤ bd.carrier 2).hom y) := by
  refine ExistsChain.union hl hr hcar hdis hfr hx hy ?_
  rintro u v ⟨hu, rfl⟩ ⟨hv, rfl⟩
  have hv' : singularChainBoundary W 2 v ∈ singularChainsIn W bd.carrier 1 := hv ▸ zero_mem _
  refine ⟨by rw [map_add]; exact Submodule.add_mem _ hu hv', ?_⟩
  rw [complexChain_eq, relativeClass_eq, relativeClass_eq]
  refine Eq.trans ?_ (relChainClass_add (n := 2) hu hv').symm
  exact congrArg _ (ZeroSetChart.toRelative_cycleClass _ 1 _ hv)

/-- **The difference of two classes.**  The classes of two fillings with the same boundary link
differ by a class of the manifold. -/
theorem Filling.HasRelativeClass.exists_sub_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
    {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
    {F : Filling o bd L} {F' : Filling o bd L'}
    {x x' : relativeHomology ℤ (univ : Set W) bd.carrier (subset_univ _) 2}
    (hx : F.HasRelativeClass x) (hx' : F'.HasRelativeClass x') :
    ∃ y, (ZeroSetChart.toRelative ℤ bd.carrier 2).hom y = x - x' := by
  obtain ⟨n, K, c, hK, hc, -⟩ := bd.exists_circles
  have h0 : (relativeHomology.boundary ℤ univ bd.carrier (subset_univ _) 1).hom (x - x') = 0 := by
    rw [map_sub, hx.boundary_eq hK hc, hx'.boundary_eq hK hc, sub_self]
  obtain ⟨u, hu⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ 1 _).1 h0
  obtain ⟨y, rfl⟩ := (ZeroSetChart.bijective_homologyMap_toUniv 2).2 u
  exact ⟨y, hu⟩

end Lasagna

end
