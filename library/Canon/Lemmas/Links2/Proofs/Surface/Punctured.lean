/-
Closed surfaces with finitely many punctures in the two parts of the library.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.Surface.ClosedTypes.Classification
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.PuncturedType

/-!
# Closed surfaces with finitely many punctures

`Canon.IsSurfaceOfType g 0 S` asks of a closed orientable surface that its first homology be free
of rank `2 g`; the official `Surface.IsOfType S g 0 0` asks for a homeomorphism to the standard
surface of genus `g`.  By the classification of closed surfaces they agree, and with them the
two notions of a closed surface with `p` points removed.

## Main results

* `Published2.Links.Surface.isSurfaceOfType_iff`: the closed surfaces of genus `g`.
* `Published2.Links.Surface.isPuncturedClosedSurface_iff_isOfType`: the surfaces of genus `g` with
  `p` punctures, as spaces.
* `Published2.Links.Surface.isPuncturedClosedSurface_iff`: the same with the inclusion into the
  completed surface.
-/

open Topology

namespace Published2.Links.Surface

variable {S F : Type*} [TopologicalSpace S] [TopologicalSpace F] {g p : ℕ}

/-- A closed orientable surface whose first homology is free of rank `2 g` is homeomorphic to the
standard surface of genus `g`. -/
theorem isOfType_of_isSurfaceOfType (h : Canon.IsSurfaceOfType g 0 S) :
    Surface.IsOfType S g 0 0 := by
  have := h.orientable.1.t2Space
  have := h.compactSpace
  have := h.connectedSpace
  have hchart : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source := fun x => by
    by_contra hb
    refine h.boundaryComponents.some.isEmpty.false (ConnectedComponents.mk ⟨x, ?_⟩)
    rintro ⟨e, he⟩
    exact hb ⟨e.transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm, he⟩
  let _ : ChartedSpace ℂ S :=
    { atlas := Set.range fun x => (hchart x).choose
      chartAt := fun x => (hchart x).choose
      mem_chart_source := fun x => (hchart x).choose_spec
      chart_mem_atlas := fun x => Set.mem_range_self x }
  obtain ⟨b, k, hk⟩ := Surface.exists_closedType S
  cases b with
  | true =>
    have hk : Surface.IsOfType S k 0 0 := by simpa using hk
    rwa [(h.unique hk.isSurfaceOfType).1]
  | false =>
    have hk : Surface.IsNonorientableOfGenus S k := by simpa using hk
    obtain ⟨x, a, ha, ha2⟩ := hk.exists_abelianization_sq_eq_one
    obtain ⟨e⟩ := h.firstHomology x
    refine absurd (e.injective (a₁ := Additive.ofMul a) (a₂ := 0) ?_) ha
    have h2 : (2 : ℕ) • e (Additive.ofMul a) = 0 := by
      rw [← map_nsmul, ← ofMul_pow, ha2, ofMul_one, map_zero]
    rw [map_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The closed surfaces of genus `g` agree.**  For every space, to be a surface of type `(g, 0)`
by its first homology is to be a closed surface of genus `g` in the official sense. -/
theorem isSurfaceOfType_iff : Canon.IsSurfaceOfType g 0 S ↔ Surface.IsOfType S g 0 0 :=
  ⟨isOfType_of_isSurfaceOfType, Surface.IsOfType.isSurfaceOfType⟩

/-- **The surfaces of genus `g` with `p` punctures agree**, as spaces without a chosen completion:
for every space `F` and all `g` and `p`. -/
theorem isPuncturedClosedSurface_iff_isOfType :
    Canon.IsPuncturedClosedSurface g p F ↔ Surface.IsOfType F g 0 p := by
  refine ⟨?_, Surface.IsOfType.isPuncturedClosedSurface⟩
  rintro ⟨S, _, hS, V, rfl, ⟨e⟩⟩
  exact ((isOfType_of_isSurfaceOfType hS).compl_finset_of_closed V).of_homeomorph e.symm

/-- **Punctured closed surfaces agree.**  For every space `F` and all `g` and `p`, the space `F` is
a closed surface of genus `g` with `p` points removed exactly if some map of `F` into a space
presents it as one in the official sense. -/
theorem isPuncturedClosedSurface_iff :
    Canon.IsPuncturedClosedSurface g p F ↔
      ∃ (S : Type) (_ : TopologicalSpace S) (ι : F → S), Surface.IsPuncturedSurface ι g p := by
  refine ⟨?_, fun ⟨S, _, ι, hι⟩ => isPuncturedClosedSurface_iff_isOfType.2 hι.isOfType⟩
  rintro ⟨S, _, hS, V, rfl, ⟨e⟩⟩
  have := hS.orientable.1.t2Space
  have hr : (Set.range (Subtype.val ∘ e))ᶜ = (V : Set S) := by
    rw [e.surjective.range_comp, Subtype.range_coe, compl_compl]
  refine ⟨S, inferInstance, Subtype.val ∘ e, isOfType_of_isSurfaceOfType hS,
    (V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding, ?_, ?_⟩
  · rw [hr]
    exact V.finite_toSet
  · rw [hr, Set.ncard_coe_finset]

end Published2.Links.Surface
