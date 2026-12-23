/-
The distinguished generators of one contact structure vanish together.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.ClassPartition
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ContactDiagrams
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Proofs.Boundary
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.NonzeroClass

/-!
# Contact diagrams of one structure vanish together

Moves carry the classes on the distinguished generator of one contact diagram to those on the
distinguished generator of every other one.  So all these generators are null-homologous, or none of
them is.

## Main results

* `FurtherProofs.ContactClass.hasOneClass`.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Algebra

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}

/-- The part of a chain on some generators. -/
private def part (R : Type*) [CommRing R] {G : Type*} (S : Set G) (L : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (S × L →₀ R) :=
  Finsupp.lcomapDomain (Prod.map Subtype.val id) (Subtype.val_injective.prodMap injective_id)

private theorem part_single {S : Set G} {L : Set ℤ} (x : S) (i : L) (r : R) :
    part R S L (Finsupp.single (x.1, i) r) = Finsupp.single (x, i) r :=
  Finsupp.comapDomain_single (Prod.map (Subtype.val : S → G) (id : L → L)) (x, i) r _

/-- The part of a chain on some generators has as its differential the part of the differential, if
nothing is counted from the other generators to these. -/
private theorem levelDifferential_part [Finite G] {S : Set G} {L : Set ℤ} (hL : L.Finite)
    (hc : ∀ x ∉ S, ∀ y ∈ S, ∀ n, c x y n = 0) (v : G × L →₀ R) :
    levelDifferential (fun x y : S => c x y) L (part R S L v) =
      part R S L (levelDifferential c L v) := by
  have hfin : IsSummable c L := fun x y i _ => hL.subset fun k hk => hk.1
  have hfinS : IsSummable (fun x y : S => c x y) L := fun x y => hfin x y
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    ext ⟨y, k⟩
    refine Eq.trans ?_ (levelMap_single_apply hfin x i r y.1 k).symm
    by_cases hx : x ∈ S
    · rw [part_single ⟨x, hx⟩]
      exact levelMap_single_apply hfinS ⟨x, hx⟩ i r y k
    · rw [hc x hx y y.2, mul_zero, show part R S L (Finsupp.single (x, i) r) = 0 from ?_, map_zero]
      · rfl
      · ext ⟨z, l⟩
        refine Finsupp.single_eq_of_ne fun e => hx ?_
        have h : z.1 = x := congrArg Prod.fst e
        exact h ▸ z.2

/-- The class of a generator that is a boundary is zero. -/
theorem eq_zero_of_single_mem_range [Finite G] {S : Set G}
    (hc : ∀ x ∉ S, ∀ y ∈ S, ∀ n, c x y n = 0) {x : S}
    {h : levelHomology (fun x y : S => c x y) Flavour.hat.levels} (hh : IsGeneratorClass x h)
    (hx : Finsupp.single (x.1, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : R) ∈
      LinearMap.range (levelDifferential c Flavour.hat.levels)) : h = 0 := by
  obtain ⟨hcyc, rfl⟩ := hh
  obtain ⟨v, hv⟩ := hx
  have hL : Flavour.hat.levels.Finite := finite_singleton 0
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, ⟨part R S _ v, ?_⟩, rfl⟩)
  refine (levelDifferential_part hL hc v).trans ?_
  rw [hv]
  exact part_single x _ 1

end Algebra

/-- The classes on a null-homologous generator are zero. -/
theorem eq_zero_of_isBoundaryGenerator {X : BasedThreeManifold}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X Flavour.hat s)
    {x : n.diagram.Generator} (hx : IsBoundaryGenerator (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path x) {e : n.floerGroup}
    (he : IsVertexClassOn n {x} e) : e = 0 := by
  by_cases hxs : x ∈ n.diagram.spinGenerators s
  · have h1 : {y : n.diagram.spinGenerators s | y.1 ∈ ({x} : Set n.diagram.Generator)} ⊆
        {⟨x, hxs⟩} := fun y hy => Subtype.ext (mem_singleton_iff.1 hy)
    refine (IsClassOn.eq_zero_or he h1).elim id fun h2 => ?_
    have := AnalyticBridge.finite_generator n.diagram
    refine eq_zero_of_single_mem_range (c := fun u v : n.diagram.Generator =>
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path u.1 v.1) (S := n.diagram.spinGenerators s)
      (fun y hy z hz k => ?_) h2 hx.2
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram y
    refine SpinClass.levelCount_eq_zero_of_notMem_spinGenerators n.diagram ht (fun hz' => hy ?_) _ k
    have e := (SpinClass.existsUnique_mem_spinGenerators n.diagram z).unique hz' hz
    exact (congrArg (fun r => y ∈ n.diagram.spinGenerators r) e).mp ht
  · exact he.eq_zero (disjoint_singleton_left.2 hxs)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A distinguished generator whose class is zero is null-homologous. -/
theorem isBoundaryGenerator_of_isVertexClassOf {w : M}
    {s : Manifold.VectorFieldClass (𝓡 3) (reversedBased o w).carrier}
    (n : FloerVertex (reversedBased o w) Flavour.hat s) {x : n.diagram.Generator}
    (hx : IsContactDiagram o α n.diagram x) {hs : x ∈ n.diagram.spinGenerators s}
    (h : IsVertexClassOf n ⟨x, hs⟩ 0) : IsBoundaryGenerator (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint n.path x := by
  have := AnalyticBridge.finite_generator n.diagram
  have hL : Flavour.hat.levels.Finite := finite_singleton 0
  obtain ⟨v, hv⟩ := single_mem_range_of_isGeneratorClass h
  refine ⟨hx.levelDifferential_single_eq_zero (isAdmissible_of_isContactDiagram hx)
    n.mem_generic.1, Finsupp.mapDomain (Prod.map Subtype.val id) v, ?_⟩
  refine (levelDifferential_mapDomain hL (fun x hx y hy k =>
    SpinClass.levelCount_eq_zero_of_notMem_spinGenerators n.diagram hx hy n.path k) v).trans ?_
  rw [hv, Finsupp.mapDomain_single]
  rfl

/-- **The contact diagrams of one structure have one class.** -/
theorem hasOneClass (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : HasOneClass o α := by
  intro D D' x x' hx hx' J hJ J' hJ' hb
  -- the first diagram is moved to the basepoint of the second one
  obtain ⟨φ, hφ, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ (D.inclusion D.basepoint))
    (mem_univ (D'.inclusion D'.basepoint))
  obtain ⟨ψ, hψ, h0, h1⟩ := hφi.exists_family
  have hi : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ :=
    ⟨hψ, Diffeomorph.ext h0, univ, isCompact_univ, fun _ _ h => (h (mem_univ _)).elim⟩
  obtain rfl : ψ 1 = φ := Diffeomorph.ext h1
  have hx₁ := isContactDiagram_pushforwardDiagram hi (hφo (-o)) hx
  have hadm := isAdmissible_of_isContactDiagram hx₁
  have hadm' := isAdmissible_of_isContactDiagram hx'
  -- the vertices
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D' x'
  let n' : FloerVertex (reversedBased o (D'.inclusion D'.basepoint)) Flavour.hat s :=
    ⟨D', J', rfl, ⟨fun h => absurd h (by simp [Flavour.hat]),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm' s⟩, hJ'⟩
  let n : FloerVertex (reversedBased o (D'.inclusion D'.basepoint)) Flavour.hat s :=
    ⟨pushforwardDiagram D (ψ 1) (hφo (-o)), J, hφ, ⟨fun h => absurd h (by simp [Flavour.hat]),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm s⟩, hJ⟩
  obtain ⟨e, he, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass n' x' hx' hadm' hs
  obtain ⟨m, -, hm⟩ := hasCarriedDiagrams o _ α s n' n x' x hx' hx₁
  have h1 : IsVertexClassOn n {x} (m e) := hm e (isClassOn_of_isGeneratorClass he rfl)
  have h2 : m e = 0 := eq_zero_of_isBoundaryGenerator n hb h1
  -- so is that of the second one
  obtain rfl : e = 0 := m.map_eq_zero_iff.1 h2
  exact isBoundaryGenerator_of_isVertexClassOf n' hx' he

end FurtherProofs.ContactClass

end
