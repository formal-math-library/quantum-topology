/-
Finite-dimensional graded filtered complexes over two elements have adapted bases.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.GridConcordance.Algebra.Reduction
import Mathlib.Algebra.Field.ZMod

/-!
# Adapted bases

## Main results

* `GridConcordance.GradedFiltered.exists_linearEquiv`: a finite-dimensional graded filtered
  complex over the field with two elements is isomorphic, by a map matching gradings, levels and
  differentials, to a finitely generated filtered complex.
-/

namespace GridConcordance

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
  {P F : ℤ → Submodule (ZMod 2) M} {d : M →ₗ[ZMod 2] M}

/-- A finite-dimensional graded filtered complex over the field with two elements has a basis
adapted to grading and filtration, so it is isomorphic to a finitely generated filtered complex. -/
theorem GradedFiltered.exists_linearEquiv (h : GradedFiltered P F d) :
    ∃ (C : FilteredComplex) (e : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] M),
      (∀ v, e (C.d v) = d (e v)) ∧ (∀ j v, e v ∈ P j ↔ v ∈ C.grading j) ∧
        ∀ m v, e v ∈ F m ↔ v ∈ C.filtration m := by
  classical
  choose W hW using fun p : ℤ × ℤ => exists_complement_le
    (inf_le_inf_right (P p.1) (h.mono (show p.2 - 1 ≤ p.2 by omega)) :
      F (p.2 - 1) ⊓ P p.1 ≤ F p.2 ⊓ P p.1)
  let b p := Module.Basis.ofVectorSpace (ZMod 2) (W p)
  let J := Σ p : ℤ × ℤ, Module.Basis.ofVectorSpaceIndex (ZMod 2) (W p)
  let v : J → M := fun j => (b j.1 j.2 : M)
  let deg : J → ℤ := fun j => j.1.1
  let lev : J → ℤ := fun j => j.1.2
  have hmem : ∀ j, v j ∈ F (lev j) ⊓ P (deg j) := fun j => (hW j.1).1 (b j.1 j.2).2
  have hspan : ∀ e m, F m ⊓ P e ≤
      Submodule.span (ZMod 2) (v '' {j | deg j = e ∧ lev j = m}) ⊔ (F (m - 1) ⊓ P e) := by
    intro e m
    calc F m ⊓ P e = (F (m - 1) ⊓ P e) ⊔ W (e, m) := (hW (e, m)).2.2.symm
      _ ≤ _ := sup_le le_sup_right (le_sup_of_le_left ?_)
    intro x hx
    have h1 : (⟨x, hx⟩ : W (e, m)) ∈ Submodule.span (ZMod 2) (Set.range (b (e, m))) := by
      rw [(b (e, m)).span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (W (e, m)).subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨(e, m), u⟩, ⟨rfl, rfl⟩, rfl⟩
  have hind : ∀ e m, ∀ (s : Finset J) (c : J → ZMod 2),
      (∀ j ∈ s, deg j = e ∧ lev j = m) → ∑ j ∈ s, c j • v j ∈ F (m - 1) →
      ∀ j ∈ s, c j = 0 := by
    intro e m s c hs hsum
    set t := s.preimage (Sigma.mk (e, m)) sigma_mk_injective.injOn with ht
    have hst : ∑ j ∈ s, c j • v j = ∑ u ∈ t, c ⟨(e, m), u⟩ • v ⟨(e, m), u⟩ := by
      rw [ht, Finset.sum_preimage (Sigma.mk (e, m)) s sigma_mk_injective.injOn
        (fun j => c j • v j)]
      rintro ⟨⟨e', m'⟩, u⟩ hj hr
      obtain ⟨rfl, rfl⟩ := hs _ hj
      exact absurd ⟨u, rfl⟩ hr
    set x := ∑ u ∈ t, c ⟨(e, m), u⟩ • b (e, m) u with hx
    have hxM : (x : M) = ∑ j ∈ s, c j • v j := by
      rw [hst, hx, AddSubmonoidClass.coe_finsetSum]
      rfl
    have hx0 : x = 0 := Subtype.ext (Submodule.disjoint_def.1 (hW (e, m)).2.1 _
      ⟨hxM ▸ hsum, ((hW (e, m)).1 x.2).2⟩ x.2)
    rintro ⟨⟨e', m'⟩, u⟩ hj
    obtain ⟨rfl, rfl⟩ := hs _ hj
    exact linearIndependent_iff'.1 (b (e', m')).linearIndependent t _ (hx.symm.trans hx0) u
      (Finset.mem_preimage.2 hj)
  have hlin := linearIndependent_of_adapted v deg lev h hmem hind
  have hgrade := grade_eq_span v deg lev h hmem hspan
  have hlevel := level_eq_span v deg lev h hmem hspan
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rw [← h.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun e => ?_
    rw [hgrade e]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  let B := Module.Basis.mk hlin htop
  have : Finite J := Module.Finite.finite_basis B
  let E : (J →₀ ZMod 2) ≃ₗ[ZMod 2] M := B.repr.symm
  have hE : ∀ j, E (Finsupp.single j 1) = v j := fun j => by simp [E, B]
  have key : ∀ (s : Set J) (x : J →₀ ZMod 2),
      E x ∈ Submodule.span (ZMod 2) (v '' s) ↔ x ∈ Finsupp.supported (ZMod 2) (ZMod 2) s := by
    intro s x
    have hs : (Finsupp.supported (ZMod 2) (ZMod 2) s).map E.toLinearMap =
        Submodule.span (ZMod 2) (v '' s) := by
      rw [Finsupp.supported_eq_span_single, Submodule.map_span, Set.image_image]
      simp [hE]
    rw [← hs]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact E.injective hyx ▸ hy
    · exact Submodule.mem_map_of_mem
  let D : (J →₀ ZMod 2) →ₗ[ZMod 2] (J →₀ ZMod 2) := E.symm.toLinearMap ∘ₗ d ∘ₗ E.toLinearMap
  have hD : ∀ j, ∀ i ∈ (D (Finsupp.single j 1)).support, deg i = deg j - 1 ∧ lev i ≤ lev j := by
    intro j i hi
    have h1 : d (v j) ∈ P (deg j - 1) := h.d_grade _ _ (hmem j).2
    have h2 : d (v j) ∈ F (lev j) := h.d_level _ _ (hmem j).1
    have h3 : E (D (Finsupp.single j 1)) = d (v j) := by simp [D, hE]
    rw [hgrade, ← h3, key, Finsupp.mem_supported] at h1
    rw [hlevel, ← h3, key, Finsupp.mem_supported] at h2
    exact ⟨h1 hi, h2 hi⟩
  refine ⟨⟨J, inferInstance, deg, lev, D, LinearMap.ext fun x => by simp [D, h.d_d],
    fun j i hi => (hD j i hi).1, fun j i hi => (hD j i hi).2⟩, E, fun x => by simp [D],
    fun e x => ?_, fun m x => ?_⟩
  · rw [hgrade]; exact key _ x
  · rw [hlevel]; exact key _ x

end GridConcordance
