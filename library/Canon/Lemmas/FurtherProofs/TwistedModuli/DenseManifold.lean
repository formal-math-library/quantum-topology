/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DenseHolomorphic
import Canon.Lemmas.FurtherProofs.TwistedModuli.IrreducibleParts
import Canon.Lemmas.StatementNotions.ChernForm.ComplexStructure
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# Schemes with a dense connected manifold of smooth points

A scheme over `ℂ` in whose complex points a connected complex manifold is dense is irreducible: the
interior of the trace of a closed subset on the manifold is closed, by the identity theorem.

## Main results

* `TwistedModuli.irreducibleSpace_of_isComplexStructure`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Set StatementNotions Filter
open StatementNotions.SchemePoints FurtherTheory.Faithful
open scoped Manifold ContDiff Topology

noncomputable section

namespace TwistedModuli

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- A closed set is given by finitely many equations on an affine open. -/
theorem exists_equations [LocallyOfFiniteType X.hom] {A : Set X.left} (hA : IsClosed A)
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    ∃ S : Finset Γ(X.left, U), ∀ (p : analyticPoints X) (hp : p ∈ pointsIn U),
      basePoint p ∈ A ↔ ∀ s ∈ S, evalHom p hp s = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let I : Ideal Γ(X.left, U) :=
    ⨅ p : {p : pointsIn U // basePoint p.1 ∈ A}, RingHom.ker (evalHom p.1.1 p.1.2)
  obtain ⟨S, hS⟩ := I.fg_of_isNoetherianRing
  refine ⟨S, fun p hp => ⟨fun h s hs => ?_, fun h => by_contra fun hpA => ?_⟩⟩
  · have h1 : s ∈ I := hS ▸ Ideal.subset_span hs
    exact (Submodule.mem_iInf _).1 h1 ⟨⟨p, hp⟩, h⟩
  · obtain ⟨f, hf, hpf⟩ := hU.exists_basicOpen_le (V := ⟨Aᶜ, hA.isOpen_compl⟩) ⟨basePoint p, hpA⟩
      (mem_pointsIn_iff.1 hp)
    have h1 : f ∈ I := (Submodule.mem_iInf _).2 fun q => by_contra fun hq =>
      hf (mem_pointsIn_iff.1 ((mem_pointsIn_basicOpen hU f q.1.1 q.1.2).2 hq)) q.2
    have h2 : I ≤ RingHom.ker (evalHom p hp) := hS ▸ Ideal.span_le.2 h
    exact (mem_pointsIn_basicOpen hU f p hp).1 (mem_pointsIn_iff.2 hpf) (h2 h1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {j : M → analyticPoints X} {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- The regular functions are holomorphic. -/
theorem isHolomorphicFunctionAt_regularFunction (hJ : IsComplexStructure I j J) {W : X.left.Opens}
    (f : Γ(X.left, W)) {x : M} (hx : x ∈ pointsOver j W) :
    IsHolomorphicFunctionAt I (fun m => J m) (regularFunction j f) x :=
  ⟨hJ.contMDiffAt f hx, fun v => (hJ.2.1 f).2 x hx v⟩

/-- The regular functions separate the tangent vectors. -/
theorem hasHolomorphicFunctionsAt (hJ : IsComplexStructure I j J) (m : M) :
    HasHolomorphicFunctionsAt I (fun m => J m) m := fun v hv => by
  by_contra! h
  exact hv (hJ.2.2 m v fun {W} f hf => h _ (((hJ.isOpen_pointsOver W).eventually_mem hf).mono
    fun x hx => isHolomorphicFunctionAt_regularFunction hJ f hx))

variable [LocallyOfFiniteType X.hom] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- The interior of the trace of a closed subset is closed. -/
theorem isClosed_interior_preimage (hJ : IsComplexStructure I j J) {A : Set X.left}
    (hA : IsClosed A) : IsClosed (interior {m : M | basePoint (j m) ∈ A}) := by
  refine isClosed_of_closure_subset fun m hm => mem_interior_iff_mem_nhds.2 ?_
  obtain ⟨U, hU, hmU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.left) (x := basePoint (j m)) (U := ⊤) trivial
  obtain ⟨S, hS⟩ := exists_equations hA hU
  have hUm := (hJ.isOpen_pointsOver U).eventually_mem (mem_pointsIn_iff.2 hmU)
  have h1 : ∀ᶠ x in 𝓝 m, ∀ s ∈ S, regularFunction j s x = 0 := by
    refine (Finset.eventually_all S).2 fun s hs => eventually_eq_zero_of_mem_closure
      (hasHolomorphicFunctionsAt hJ m)
      (hUm.mono fun x hx => isHolomorphicFunctionAt_regularFunction hJ s hx) isOpen_interior hm
      (hUm.mono fun x hx hxA => ?_)
    exact (evalOrZero_of_mem s hx).trans
      ((hS (j x) hx).1 (interior_subset (s := {m | basePoint (j m) ∈ A}) hxA) s hs)
  filter_upwards [h1, hUm] with x hx hxU
  exact (hS (j x) hxU).2 fun s hs =>
    (evalOrZero_of_mem s hxU).symm.trans (hx s hs)

/-- **A scheme with a dense connected complex manifold of smooth points is irreducible.** -/
theorem irreducibleSpace_of_isComplexStructure [ConnectedSpace M] (hJ : IsComplexStructure I j J)
    (hj : DenseRange j) : IrreducibleSpace X.left := by
  have key {A : Set X.left} (hA : IsClosed A) (h : ∀ m, basePoint (j m) ∈ A) : univ ⊆ A := by
    by_contra hne
    obtain ⟨p, hp⟩ := exists_basePoint_mem (X := X) hA.isOpen_compl.isLocallyClosed
      (nonempty_compl.2 fun h => hne h.ge)
    obtain ⟨m, hm⟩ := hj.exists_mem_open (isOpen_pointsIn ⟨Aᶜ, hA.isOpen_compl⟩)
      ⟨p, mem_pointsIn_iff.2 hp⟩
    exact mem_pointsIn_iff.1 hm (h m)
  have hcl {A : Set X.left} (hA : IsClosed A) : IsClosed {m : M | basePoint (j m) ∈ A} :=
    hA.preimage (continuous_basePoint.comp hJ.1.continuous)
  refine { isPreirreducible_univ := isPreirreducible_iff_isClosed_union_isClosed.2
             fun A B hA hB h => ?_
           toNonempty := (Classical.arbitrary M |> fun m => ⟨basePoint (j m)⟩) }
  rcases isClopen_iff.1 ⟨isClosed_interior_preimage hJ hA, isOpen_interior⟩ with h1 | h1
  · refine .inr (key hB fun m => ?_)
    have h2 : {m : M | basePoint (j m) ∈ A}ᶜ ⊆ {m : M | basePoint (j m) ∈ B} := fun m hm =>
      (h (mem_univ _)).resolve_left hm
    exact (hcl hB).closure_subset_iff.2 h2 (interior_eq_empty_iff_dense_compl.1 h1 m)
  · exact .inl (key hA fun m => interior_subset (s := {m | basePoint (j m) ∈ A}) (h1 ▸ mem_univ m))

end TwistedModuli
