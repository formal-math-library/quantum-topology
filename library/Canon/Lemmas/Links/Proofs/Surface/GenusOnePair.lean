/-
Bounding pairs of genus one without a condition on homology.
-/
import Canon.Lemmas.Links.Proofs.Surface.BoundingPair
import Canon.Lemmas.Links2.Proofs.Tube.HomologyClasses
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Surface.Torelli

/-!
# Bounding pairs of genus one

Two disjoint simple closed curves that together bound a compact subsurface are homologous, for
suitable directions.  So the condition on homology in `Surface.IsGenusOneBoundingPair` follows from
the other conditions.

## Main results

* `Published.Links.BoundingPair.isGenusOneBoundingPair_of_frontier`
* `Published.Links.BoundingPair.isGenusOneBoundingPair_iff_frontier`
-/

open Set Function Topology Surface FundamentalGroup AlgebraicTopology
open Published2.Homology (curveClass map_curveClass)

namespace Published.Links.BoundingPair

variable {X : Type} [TopologicalSpace X]

/-- In a compact surface with two boundary circles one circle has the class of the other, for one of
its two directions. -/
private theorem exists_curveClass_eq {R : Type} [TopologicalSpace R] {k : ℕ} (hR : IsOfType R k 2 0)
    {γ δ : C(Circle, R)} (hγ : Injective γ) (hδ : Injective δ) (hγb : ∀ z, ¬ IsPlanarAt (γ z))
    (hδb : ∀ z, ¬ IsPlanarAt (δ z)) (hd : Disjoint (range γ) (range δ)) :
    ∃ η : C(Circle, R), Injective η ∧ range η = range δ ∧ curveClass γ = curveClass η := by
  have hc : ∀ c : C(Circle, R), Published2.Links.EulerStructure.homologyEquiv R 1
      (Canon.loopCycleClass (circleLoop c)) = curveClass c := fun c =>
    Published2.Links.Tube.homologyEquiv_loopCycleClass_eq_curveClass _ c fun _ => rfl
  rcases loopCycleClass_eq_or_eq_neg hR hγ hδ hγb hδb hd with h | h
  · exact ⟨δ, hδ, rfl, by rw [← hc, h, hc]⟩
  · refine ⟨δ.comp ⟨Inv.inv, continuous_inv⟩, hδ.comp inv_injective,
      inv_surjective.range_comp δ, ?_⟩
    have hs : -Canon.loopCycleClass (circleLoop δ) = Canon.loopCycleClass (circleLoop δ).symm :=
      Canon.EulerChain.homologyClassHom_injective (by
        rw [map_neg, Canon.homologyClassHom_loopCycleClass, Canon.homologyClassHom_loopCycleClass,
          Canon.Hurewicz.pathClass_symm])
    rw [← hc, h, hs]
    refine Published2.Links.Tube.homologyEquiv_loopCycleClass_eq_curveClass _ _ fun t => ?_
    change δ (Circle.exp (2 * Real.pi * (1 - t))) = δ (Circle.exp (2 * Real.pi * t))⁻¹
    rw [← Circle.exp_neg, mul_sub, mul_one, sub_eq_neg_add, Circle.exp_add, Circle.exp_two_pi,
      mul_one]

/-- **Bounding pairs of genus one with marked points.**  In a surface without boundary two disjoint
simple closed curves, neither of which separates, form a bounding pair of genus one if together they
bound a torus with two holes and also a compact subsurface, of any genus, without marked points.
The two subsurfaces may be the same or lie on different sides of the curves. -/
theorem isGenusOneBoundingPair_of_frontier [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {P a b : Set X} {k : ℕ} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (hab : Disjoint a b) (haP : Disjoint a P) (hbP : Disjoint b P)
    (hac : IsConnected (a ∪ P)ᶜ) (hbc : IsConnected (b ∪ P)ᶜ)
    (hT₁ : ∃ R : Set X, IsCompact R ∧ frontier R = a ∪ b ∧ IsOfType ↥R 1 2 0)
    (hR : ∃ R : Set X, IsCompact R ∧ Disjoint R P ∧ frontier R = a ∪ b ∧ IsOfType ↥R k 2 0) :
    IsGenusOneBoundingPair P a b := by
  refine ⟨ha, hb, hab, haP, hbP, hac, hbc, ?_, hT₁⟩
  obtain ⟨γ, hγ, rfl⟩ := ha
  obtain ⟨δ, hδ, rfl⟩ := hb
  obtain ⟨R, hR, hRP, hfr, hT⟩ := hR
  have hsub : range γ ∪ range δ ⊆ R := hfr ▸ hR.isClosed.frontier_subset
  let γ' : C(Circle, R) := ⟨fun z => ⟨γ z, hsub (.inl ⟨z, rfl⟩)⟩, hγ.continuous.subtype_mk _⟩
  let δ' : C(Circle, R) := ⟨fun z => ⟨δ z, hsub (.inr ⟨z, rfl⟩)⟩, hδ.continuous.subtype_mk _⟩
  have hnp : ∀ x : R, (x : X) ∈ frontier R → ¬ IsPlanarAt x := fun x hx h =>
    hx.2 (mem_interior_iff_mem_nhds.2 (IsPlanarAt.mem_nhds_of_subtype x.2
      ⟨chartAt _ (x : X), mem_chart_source _ _⟩ h))
  obtain ⟨η, hη, hr, h⟩ := exists_curveClass_eq hT (γ := γ') (δ := δ')
    (fun _ _ h => hγ.injective (congrArg Subtype.val h))
    (fun _ _ h => hδ.injective (congrArg Subtype.val h))
    (fun z => hnp _ (hfr ▸ .inl ⟨z, rfl⟩)) (fun z => hnp _ (hfr ▸ .inr ⟨z, rfl⟩))
    (disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => disjoint_left.1 hab ⟨z, rfl⟩
      ⟨w, congrArg Subtype.val (hw.trans hz.symm)⟩)
  let f : C(R, ↥Pᶜ) := ⟨fun x => ⟨x, disjoint_left.1 hRP x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hf : Injective f := fun x y h => Subtype.ext (congrArg (fun z : ↥Pᶜ => (z : X)) h)
  have hspec : ∀ (c : C(Circle, R)) (C : Set X), Injective c → Subtype.val '' range c = C →
      IsSimpleLoopAround ((f.comp c).comp Circle.loopSimplex) (Subtype.val ⁻¹' C) := by
    rintro c _ hc rfl
    have h := Circle.loopSimplex_comp_spec (f.comp c) (hf.comp hc)
    refine ⟨h.1, h.2.1, h.2.2.trans (Set.ext fun x => ⟨?_, ?_⟩)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  refine ⟨_, _, hspec γ' _ (fun _ _ h => hγ.injective (congrArg Subtype.val h)) ?_,
    hspec η _ hη ?_, ?_⟩
  · rw [← range_comp]
    rfl
  · rw [hr, ← range_comp]
    rfl
  · have h' := congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom h
    rw [map_curveClass, map_curveClass] at h'
    exact h'

/-- **Bounding pairs of genus one.**  In a surface without boundary and without marked points two
subsets form a bounding pair of genus one exactly if they are disjoint simple closed curves, neither
of which separates, and together bound a torus with two holes: two such curves are homologous. -/
theorem isGenusOneBoundingPair_iff_frontier [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (a b : Set X) :
    IsGenusOneBoundingPair ∅ a b ↔ IsSimpleClosedCurve a ∧ IsSimpleClosedCurve b ∧ Disjoint a b ∧
      IsConnected aᶜ ∧ IsConnected bᶜ ∧
      ∃ R : Set X, IsCompact R ∧ frontier R = a ∪ b ∧ IsOfType ↥R 1 2 0 := by
  constructor
  · rintro ⟨ha, hb, hab, -, -, hac, hbc, -, hR⟩
    rw [union_empty] at hac hbc
    exact ⟨ha, hb, hab, hac, hbc, hR⟩
  · rintro ⟨ha, hb, hab, hac, hbc, hR⟩
    exact isGenusOneBoundingPair_of_frontier ha hb hab (disjoint_empty _) (disjoint_empty _)
      (by rwa [union_empty]) (by rwa [union_empty]) hR
      (hR.imp fun R h => ⟨h.1, disjoint_empty _, h.2⟩)

end Published.Links.BoundingPair
