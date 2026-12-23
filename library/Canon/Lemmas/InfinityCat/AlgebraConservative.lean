import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Morphisms of algebras are invertible when their underlying morphisms are

By the Segal condition an algebra in a monoidal or symmetric monoidal infinity-category is
determined at every object by its value at the generating object, through inert edges; so a
morphism of algebras whose value there is invertible is invertible (Lurie, *Higher algebra*,
Lemma 3.2.2.6).

## Main results

* `InfinityCat.isInvertibleEdge_deltaAlg`: algebras in a monoidal infinity-category.
* `InfinityCat.isInvertibleEdge_operadAlgebras`: commutative algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- The inclusions of the cells of an object are inert. -/
theorem NDelta.isInertEdge_cellEdge (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) :
    NDelta.IsInertEdge (NDelta.cellEdge.{u} I c).edge := by
  intro k i
  fin_cases i <;> simp [NDelta.cellEdge, nerve.edgeMk, DeltaN.corolla] <;> rfl

/-- Membership in the maps over `u` is an equation. -/
theorem eq_σ_of_mem_fibre {X S : SSet.{u}} {p : X ⟶ S} {s : S _⦋0⦌} {a : X _⦋1⦌}
    (h : a ∈ (fibre p s).obj _) : p.app _ a = S.σ 0 s := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).1 h
  rw [← hf]
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op s) (Subsingleton.elim _ _)

/-- **A morphism of algebras that is invertible at the corolla is invertible.** -/
theorem isInvertibleEdge_deltaAlg {p : C ⟶ NDelta.{u} n} [IsDeltaMonoidal n p]
    {s t : (DeltaAlg (𝟙 (NDelta.{u} n)) p : SSet.{u}) _⦋0⦌} (ε : Edge s t)
    (h : C.IsInvertibleEdge ((evalAt C (NDelta.corolla n)).app _ ε.edge.1)) :
    IsInvertibleEdge ε := by
  let p' : C ⟶ nerve (DeltaN.{u} n)ᵒᵖ := p
  have : InnerFibration p' :=
    (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1
  have hε := eq_σ_of_mem_fibre ε.edge.2.1
  refine isInvertibleEdge_sections (p := p') (u := 𝟙 _) _ ε hε (fun a ha hv => ⟨?_, fun v => ?_⟩) fun b => ?_
  · exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩
  · rcases hv v with e | e
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 s.2.2)
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 t.2.2)
  · obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨F, hF, hE⟩ := IsDeltaMonoidal.segal (p := p) I
    have hcc : ∀ (w : (DeltaAlg (𝟙 (NDelta.{u} n)) p : SSet.{u}) _⦋0⦌) (c : DeltaN.Cell I),
        IsCoCartesianEdge p (((homVertexEquiv _ C).symm w.1).app _ (NDelta.cellEdge I c).edge) :=
      fun w c => ((vertex_mem_fullSubcomplex_iff _).1 w.2.2).2 _ (isCoCartesianEdge_id _)
        (NDelta.isInertEdge_cellEdge I c)
    exact isInvertibleEdge_evalAt_of_segal (u := 𝟙 _)
      (ε.map (DeltaAlg (𝟙 (NDelta.{u} n)) p).ι) hε (NDelta.cellEdge I) F hF hE (hcc s) (hcc t)
      fun _ => h

/-- **A morphism of commutative algebras that is invertible at `{*, 1}` is invertible.** -/
theorem isInvertibleEdge_operadAlgebras {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    {s t : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (ε : Edge s t)
    (h : C.IsInvertibleEdge ((evalAt C (NFin.pt 1)).app _ ε.edge.1)) :
    IsInvertibleEdge ε := by
  let q' : C ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' :=
    (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have hε := eq_σ_of_mem_fibre ε.edge.2.1
  refine isInvertibleEdge_sections (p := q') (u := 𝟙 _) _ ε hε (fun a ha hv => ⟨?_, fun v => ?_⟩) fun b => ?_
  · exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩
  · rcases hv v with e | e
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 s.2.2)
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 t.2.2)
  · obtain ⟨⟨m⟩, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨F, hF, hE⟩ := IsSymmetricMonoidal.segal (p := q) m
    have inert : ∀ i : Fin m, NFin.IsInertEdge (NFin.rho.{u} m i).edge := fun i => by
      intro j
      fin_cases j
      refine ⟨i, if_pos rfl, fun k hk => ?_⟩
      by_contra hki
      exact Option.some_ne_none _ (hk.symm.trans (if_neg hki))
    have hcc : ∀ (w : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) (i : Fin m),
        IsCoCartesianEdge q (((homVertexEquiv _ C).symm w.1).app _ (NFin.rho m i).edge) :=
      fun w i => (((vertex_mem_fullSubcomplex_iff _).1 w.2.2).2 _
        ⟨inert i, isCoCartesianEdge_id _⟩).2
    exact isInvertibleEdge_evalAt_of_segal (u := 𝟙 _)
      (ε.map (operadAlgebras (𝟙 NFin.{u}) q).ι) hε (NFin.rho m) F hF hE (hcc s) (hcc t)
      fun _ => h

end InfinityCat
