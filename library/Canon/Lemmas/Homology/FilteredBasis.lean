/-
A filtered map of complexes with graded bases that is bijective on the homology of the
associated graded complexes is bijective on the homology of every level.
-/
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Filtered quasi-isomorphisms from the associated graded complexes

Let `B` be a set of generators with a degree `M b : ℤ` and a multi-degree `A b : ι → ℚ`, such
that each degree `M` contains finitely many generators, and let `D` be an endomorphism of the
free module on `B`, with `D ∘ D = 0`, that lowers `M` by one and does not raise `A`: it is the
sum of its part `D₀` preserving `A` and a part strictly lowering `A`.  The generators with
`A b ≤ s` span the level `s`, a subcomplex, and `D₀` is the differential of the associated
graded complex.

## Main result

* `FilteredBasis.quasiIso_level_of_graded`: a map `φ` between two such complexes that commutes
  with the differentials up to a sign, preserves `M` and does not raise `A`, and whose part
  `φ₀` preserving `A` is bijective on the homology of the associated graded complexes, is
  bijective on the homology of every level.

The proof forms the mapping cone of `φ`, a complex of the same kind whose associated graded
complex is the mapping cone of `φ₀`, and shows by induction on the largest total degree
`∑ i, A b i` of the generators of a cycle of a level that a complex of this kind with acyclic
associated graded complex is acyclic on every level.
-/

namespace FilteredBasis

variable {k : Type*} [CommRing k] {B B' ι : Type*} [Fintype ι]

/-- A linear map that carries the generators of a set `T` into the span of a set `T'` carries
the span of `T` into the span of `T'`. -/
theorem map_mem_supported (f : (B →₀ k) →ₗ[k] (B' →₀ k)) {T : Set B} {T' : Set B'}
    (h : ∀ b ∈ T, f (Finsupp.single b 1) ∈ Finsupp.supported k k T') {c : B →₀ k}
    (hc : c ∈ Finsupp.supported k k T) : f c ∈ Finsupp.supported k k T' := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hbT : b ∈ T := (Finsupp.mem_supported k c).1 hc hb
  have h1 : Finsupp.single b (c b) = c b • Finsupp.single b (1 : k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  exact Submodule.smul_mem _ _ (h b hbT)

/-- An element of the spans of two disjoint sets of generators is zero. -/
theorem eq_zero_of_mem_supported_of_mem_supported {T T' : Set B} (h : ∀ b ∈ T, b ∉ T')
    {c : B →₀ k} (hc : c ∈ Finsupp.supported k k T) (hc' : c ∈ Finsupp.supported k k T') :
    c = 0 := by
  ext b
  by_cases hb : b ∈ T
  · exact (Finsupp.mem_supported' k c).1 hc' b (h b hb)
  · exact (Finsupp.mem_supported' k c).1 hc b hb

/-- The cycles of one degree `M = e` whose multi-degrees lie in a finite set `U`, bounded by `s`
and closed under passing to smaller multi-degrees of generators of that degree, are boundaries
of elements of the level `s`: induction on the number of elements of `U`, removing a maximal
one. -/
theorem exists_level_of_graded_acyclic_of_finset (M : B → ℤ) (A : B → ι → ℚ)
    (D D₀ : (B →₀ k) →ₗ[k] (B →₀ k))
    (hD₀ : ∀ b, D₀ (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ = A b})
    (hD : ∀ b, (D - D₀) (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ < A b})
    (hDD : D ∘ₗ D = 0)
    (hacyc : ∀ c, D₀ c = 0 → c ∈ LinearMap.range D₀) (s : ι → ℚ) (e : ℤ) :
    ∀ (n : ℕ) (U : Finset (ι → ℚ)), U.card = n → (∀ a ∈ U, a ≤ s) →
      (∀ a ∈ U, ∀ b, M b = e → A b ≤ a → A b ∈ U) →
      ∀ c ∈ Finsupp.supported k k {b | M b = e ∧ A b ∈ U}, D c = 0 →
        ∃ a ∈ Finsupp.supported k k {b | A b ≤ s}, D a = c := by
  classical
  -- the full differential does not raise the multi-degree
  have hDle : ∀ b, D (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ ≤ A b} := fun b => by
    have h1 : D (Finsupp.single b 1) =
        D₀ (Finsupp.single b 1) + (D - D₀) (Finsupp.single b 1) := by
      rw [LinearMap.sub_apply, add_sub_cancel]
    rw [h1]
    have s1 : {b₁ | M b₁ = M b - 1 ∧ A b₁ = A b} ⊆ {b₁ | M b₁ = M b - 1 ∧ A b₁ ≤ A b} :=
      fun b₁ hb₁ => ⟨hb₁.1, hb₁.2.le⟩
    have s2 : {b₁ | M b₁ = M b - 1 ∧ A b₁ < A b} ⊆ {b₁ | M b₁ = M b - 1 ∧ A b₁ ≤ A b} :=
      fun b₁ hb₁ => ⟨hb₁.1, hb₁.2.le⟩
    exact Submodule.add_mem _ (Finsupp.supported_mono s1 (hD₀ b))
      (Finsupp.supported_mono s2 (hD b))
  intro n
  induction n with
  | zero =>
    intro U hU _ _ c hc _
    rw [Finset.card_eq_zero] at hU
    subst hU
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (eq_zero_of_mem_supported_of_mem_supported (T' := ∅) (fun b hb => by simp at hb) hc
      (by simpa using hc)).symm
  | succ n ih =>
    intro U hU hUs hUdown c hc hDc
    have hne : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a₀, ha₀U, ha₀max⟩ := U.exists_maximal hne
    -- the part of `c` of multi-degree `a₀` and the rest
    set c₀ : B →₀ k := c.filter (fun b => A b = a₀) with hc₀def
    set c' : B →₀ k := c.filter (fun b => ¬ A b = a₀) with hc'def
    have hcc : c₀ + c' = c := Finsupp.filter_add_filter_not _ _
    have hc₀ : c₀ ∈ Finsupp.supported k k {b | M b = e ∧ A b = a₀} := by
      rw [Finsupp.mem_supported']
      intro b hb
      rw [hc₀def, Finsupp.filter_apply]
      by_cases h : A b = a₀
      · rw [if_pos h]
        exact (Finsupp.mem_supported' k c).1 hc b (fun hb' => hb ⟨hb'.1, h⟩)
      · rw [if_neg h]
    have hc' : c' ∈ Finsupp.supported k k {b | M b = e ∧ A b ∈ U.erase a₀} := by
      rw [Finsupp.mem_supported']
      intro b hb
      rw [hc'def, Finsupp.filter_apply]
      by_cases h : A b = a₀
      · rw [if_neg (not_not.2 h)]
      · rw [if_pos h]
        exact (Finsupp.mem_supported' k c).1 hc b
          (fun hb' => hb ⟨hb'.1, Finset.mem_erase.2 ⟨h, hb'.2⟩⟩)
    -- the part of multi-degree `a₀` is a cycle of `D₀`
    have hD₀c₀ : D₀ c₀ = 0 := by
      have h1 : D₀ c₀ ∈ Finsupp.supported k k {b | M b = e - 1 ∧ A b = a₀} := by
        refine map_mem_supported D₀ (fun b hb => Finsupp.supported_mono ?_ (hD₀ b)) hc₀
        intro b₁ hb₁
        exact ⟨by rw [hb₁.1, hb.1], by rw [hb₁.2, hb.2]⟩
      have h2 : (D - D₀) c₀ ∈ Finsupp.supported k k {b | A b < a₀} := by
        refine map_mem_supported (D - D₀) (fun b hb => Finsupp.supported_mono ?_ (hD b)) hc₀
        intro b₁ hb₁
        have := hb₁.2
        rw [hb.2] at this
        exact this
      have h3 : D c' ∈ Finsupp.supported k k {b | ∃ a ∈ U.erase a₀, A b ≤ a} := by
        refine map_mem_supported D (fun b hb => Finsupp.supported_mono ?_ (hDle b)) hc'
        intro b₁ hb₁
        exact ⟨A b, hb.2, hb₁.2⟩
      have h4 : D₀ c₀ = -(D - D₀) c₀ - D c' := by
        have h5 : D c₀ + D c' = 0 := by rw [← map_add, hcc, hDc]
        rw [LinearMap.sub_apply]
        have h6 : D c' = -D c₀ := eq_neg_of_add_eq_zero_right h5
        rw [h6]
        abel
      ext b
      rw [Finsupp.zero_apply]
      by_cases hb : M b = e - 1 ∧ A b = a₀
      · rw [h4, Finsupp.sub_apply, Finsupp.neg_apply,
          (Finsupp.mem_supported' k _).1 h2 b (fun h => by
            have h' : A b < a₀ := h
            rw [hb.2] at h'
            exact lt_irrefl _ h'),
          (Finsupp.mem_supported' k _).1 h3 b (fun h => by
            obtain ⟨a, haU, hle⟩ := h
            rw [hb.2] at hle
            obtain ⟨hne', haU'⟩ := Finset.mem_erase.1 haU
            exact hne' (le_antisymm (ha₀max haU' hle) hle))]
        simp
      · exact (Finsupp.mem_supported' k _).1 h1 b hb
    obtain ⟨b, hb⟩ := hacyc c₀ hD₀c₀
    -- the part of `b` of degrees `(e + 1, a₀)` still bounds `c₀`
    set b₀ : B →₀ k := b.filter (fun g => M g = e + 1 ∧ A g = a₀) with hb₀def
    set b₁ : B →₀ k := b.filter (fun g => ¬ (M g = e + 1 ∧ A g = a₀)) with hb₁def
    have hbb : b₀ + b₁ = b := Finsupp.filter_add_filter_not _ _
    have hb₀ : b₀ ∈ Finsupp.supported k k {g | M g = e + 1 ∧ A g = a₀} := by
      rw [Finsupp.mem_supported']
      intro g hg
      rw [hb₀def, Finsupp.filter_apply]
      exact if_neg hg
    have hb₁ : b₁ ∈ Finsupp.supported k k {g | ¬ (M g = e + 1 ∧ A g = a₀)} := by
      rw [Finsupp.mem_supported']
      intro g hg
      rw [hb₁def, Finsupp.filter_apply]
      exact if_neg hg
    have hD₀b₀ : D₀ b₀ ∈ Finsupp.supported k k {b | M b = e ∧ A b = a₀} := by
      refine map_mem_supported D₀ (fun g hg => Finsupp.supported_mono ?_ (hD₀ g)) hb₀
      intro g₁ hg₁
      exact ⟨by rw [hg₁.1, hg.1]; ring, by rw [hg₁.2, hg.2]⟩
    have hD₀b₁ : D₀ b₁ ∈ Finsupp.supported k k {b | ¬ (M b = e ∧ A b = a₀)} := by
      refine map_mem_supported D₀ (fun g hg => Finsupp.supported_mono ?_ (hD₀ g)) hb₁
      intro g₁ hg₁ h
      exact hg ⟨by have := hg₁.1; have := h.1; omega, by rw [← hg₁.2, h.2]⟩
    have hD₀b₀eq : D₀ b₀ = c₀ := by
      have h1 : D₀ b₁ = c₀ - D₀ b₀ := by
        rw [← hb, ← hbb, map_add, add_sub_cancel_left]
      have h2 : D₀ b₁ = 0 :=
        eq_zero_of_mem_supported_of_mem_supported (T := {b | M b = e ∧ A b = a₀})
          (T' := {b | ¬ (M b = e ∧ A b = a₀)}) (fun b hb hb' => hb' hb)
          (by rw [h1]; exact Submodule.sub_mem _ hc₀ hD₀b₀) hD₀b₁
      rw [h2] at h1
      exact (sub_eq_zero.1 h1.symm).symm
    -- subtract the boundary of `b₀` and use the induction hypothesis
    have hc'' : c - D b₀ ∈ Finsupp.supported k k {b | M b = e ∧ A b ∈ U.erase a₀} := by
      have h1 : c - D b₀ = c' - (D - D₀) b₀ := by
        rw [LinearMap.sub_apply, hD₀b₀eq, ← hcc]
        abel
      rw [h1]
      refine Submodule.sub_mem _ hc' (map_mem_supported (D - D₀) (fun g hg =>
        Finsupp.supported_mono (fun g₁ hg₁ => ?_) (hD g)) hb₀)
      have hM : M g₁ = e := by rw [hg₁.1, hg.1]; ring
      have hlt : A g₁ < a₀ := by
        have := hg₁.2
        rwa [hg.2] at this
      exact ⟨hM, Finset.mem_erase.2 ⟨hlt.ne, hUdown a₀ ha₀U g₁ hM hlt.le⟩⟩
    have hDc'' : D (c - D b₀) = 0 := by
      rw [map_sub, hDc, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun hDD b₀
    obtain ⟨a, ha, hDa⟩ := ih (U.erase a₀) (by rw [Finset.card_erase_of_mem ha₀U, hU]; rfl)
      (fun a ha => hUs a (Finset.mem_of_mem_erase ha))
      (fun a ha g hg hle => by
        obtain ⟨hne', haU⟩ := Finset.mem_erase.1 ha
        refine Finset.mem_erase.2 ⟨fun h => ?_, hUdown a haU g hg hle⟩
        rw [h] at hle
        exact hne' (le_antisymm (ha₀max haU hle) hle))
      (c - D b₀) hc'' hDc''
    refine ⟨a + b₀, Submodule.add_mem _ ha (Finsupp.supported_mono (fun g hg => ?_) hb₀), ?_⟩
    · have : A g = a₀ := hg.2
      change A g ≤ s
      rw [this]
      exact hUs a₀ ha₀U
    · rw [map_add, hDa, sub_add_cancel]

/-- **Acyclic associated graded complex, acyclic levels.**  Let `D = D₀ + (D - D₀)` on the free
module on `B`, where `D₀` lowers the degree `M` by one and preserves the multi-degree `A`, and
`D - D₀` lowers `M` by one and strictly lowers `A`; let each degree `M` contain finitely many
generators.  If `D ∘ D = 0` and every cycle of `D₀` is a boundary of `D₀`, then every cycle of
`D` in the level `s` is the boundary of an element of the level `s`. -/
theorem exists_level_of_graded_acyclic (M : B → ℤ) (A : B → ι → ℚ)
    (hfin : ∀ d : ℤ, {b | M b = d}.Finite)
    (D D₀ : (B →₀ k) →ₗ[k] (B →₀ k))
    (hD₀ : ∀ b, D₀ (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ = A b})
    (hD : ∀ b, (D - D₀) (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ < A b})
    (hDD : D ∘ₗ D = 0)
    (hacyc : ∀ c, D₀ c = 0 → c ∈ LinearMap.range D₀) (s : ι → ℚ)
    (c : B →₀ k) (hc : c ∈ Finsupp.supported k k {b | A b ≤ s}) (hDc : D c = 0) :
    ∃ a ∈ Finsupp.supported k k {b | A b ≤ s}, D a = c := by
  classical
  -- the differential lowers the degree `M` by one
  have hDM : ∀ b, D (Finsupp.single b 1) ∈ Finsupp.supported k k {b₁ | M b₁ = M b - 1} := by
    intro b
    have h1 : D (Finsupp.single b 1) =
        D₀ (Finsupp.single b 1) + (D - D₀) (Finsupp.single b 1) := by
      rw [LinearMap.sub_apply, add_sub_cancel]
    have s1 : {b₁ | M b₁ = M b - 1 ∧ A b₁ = A b} ⊆ {b₁ | M b₁ = M b - 1} := fun b₁ hb₁ => hb₁.1
    have s2 : {b₁ | M b₁ = M b - 1 ∧ A b₁ < A b} ⊆ {b₁ | M b₁ = M b - 1} := fun b₁ hb₁ => hb₁.1
    rw [h1]
    exact Submodule.add_mem _ (Finsupp.supported_mono s1 (hD₀ b))
      (Finsupp.supported_mono s2 (hD b))
  -- the parts of `c` of each degree `M` are cycles
  have hpart : ∀ e : ℤ, ∃ a ∈ Finsupp.supported k k {b | A b ≤ s},
      D a = c.filter (fun b => M b = e) := by
    intro e
    have hce : c.filter (fun b => M b = e) ∈ Finsupp.supported k k {b | M b = e} := by
      rw [Finsupp.mem_supported']
      intro b hb
      rw [Finsupp.filter_apply]
      exact if_neg hb
    have hce' : c.filter (fun b => ¬ M b = e) ∈ Finsupp.supported k k {b | ¬ M b = e} := by
      rw [Finsupp.mem_supported']
      intro b hb
      rw [Finsupp.filter_apply]
      exact if_neg hb
    have hsum : c.filter (fun b => M b = e) + c.filter (fun b => ¬ M b = e) = c :=
      Finsupp.filter_add_filter_not _ _
    have h1 : D (c.filter (fun b => M b = e)) ∈ Finsupp.supported k k {b | M b = e - 1} := by
      refine map_mem_supported D (fun b hb => Finsupp.supported_mono ?_ (hDM b)) hce
      intro b₁ hb₁
      have h : M b₁ = M b - 1 := hb₁
      have h' : M b = e := hb
      change M b₁ = e - 1
      rw [h, h']
    have h2 : D (c.filter (fun b => ¬ M b = e)) ∈
        Finsupp.supported k k {b | ¬ M b = e - 1} := by
      refine map_mem_supported D (fun b hb => Finsupp.supported_mono ?_ (hDM b)) hce'
      intro b₁ hb₁ h
      have h' : M b₁ = M b - 1 := hb₁
      have h'' : M b₁ = e - 1 := h
      exact hb (by omega)
    have hcyc : D (c.filter (fun b => M b = e)) = 0 := by
      have h3 : D (c.filter (fun b => M b = e)) = -D (c.filter (fun b => ¬ M b = e)) := by
        have h4 : D (c.filter (fun b => M b = e)) + D (c.filter (fun b => ¬ M b = e)) = 0 := by
          rw [← map_add, hsum, hDc]
        exact eq_neg_of_add_eq_zero_left h4
      exact eq_zero_of_mem_supported_of_mem_supported (T := {b | M b = e - 1})
        (T' := {b | ¬ M b = e - 1}) (fun b hb hb' => hb' hb) h1
        (by rw [h3]; exact Submodule.neg_mem _ h2)
    refine exists_level_of_graded_acyclic_of_finset M A D D₀ hD₀ hD hDD hacyc s e _
      (((hfin e).toFinset.image A).filter (· ≤ s)) rfl
      (fun a ha => (Finset.mem_filter.1 ha).2)
      (fun a ha b hb hle => Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨b, (hfin e).mem_toFinset.2 hb, rfl⟩,
          hle.trans (Finset.mem_filter.1 ha).2⟩)
      _ ?_ hcyc
    rw [Finsupp.mem_supported']
    intro b hb
    rw [Finsupp.filter_apply]
    by_cases hbe : M b = e
    · rw [if_pos hbe]
      refine (Finsupp.mem_supported' k c).1 hc b fun hbs => hb ⟨hbe, Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨b, (hfin e).mem_toFinset.2 hbe, rfl⟩, hbs⟩⟩
    · rw [if_neg hbe]
  choose a ha hDa using hpart
  refine ⟨∑ e ∈ c.support.image M, a e, Submodule.sum_mem _ fun e _ => ha e, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun e _ => hDa e]
  ext b
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.filter_apply]
  rw [Finset.sum_ite_eq]
  by_cases hb : M b ∈ c.support.image M
  · rw [if_pos hb]
  · rw [if_neg hb]
    by_contra hcb
    exact hb (Finset.mem_image.2 ⟨b, Finsupp.mem_support_iff.2 (Ne.symm hcb), rfl⟩)

/-- An element of the free module on a disjoint union of two sets of generators, given by its
two components, lies in the span of a set of generators exactly when the components lie in the
spans of the two parts of that set. -/
theorem sum_symm_mem_supported {S : Set (B ⊕ B')} (p : (B →₀ k) × (B' →₀ k)) :
    (Finsupp.sumFinsuppLEquivProdFinsupp k).symm p ∈ Finsupp.supported k k S ↔
      p.1 ∈ Finsupp.supported k k (Sum.inl ⁻¹' S) ∧
        p.2 ∈ Finsupp.supported k k (Sum.inr ⁻¹' S) := by
  simp only [Finsupp.mem_supported']
  constructor
  · intro h
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rw [← Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl (R := k)]
      exact h _ hb
    · rw [← Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr (R := k)]
      exact h _ hb
  · rintro ⟨h1, h2⟩ (b | b) hb
    · rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl]
      exact h1 b hb
    · rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr]
      exact h2 b hb

/-- A generator of the first set, as a generator of the disjoint union. -/
theorem sum_symm_single_inl (b : B) :
    (Finsupp.sumFinsuppLEquivProdFinsupp k).symm
      ((Finsupp.single b 1, 0) : (B →₀ k) × (B' →₀ k)) = Finsupp.single (Sum.inl b) 1 := by
  classical
  ext (g | g)
  · rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Sum.inl.injEq]
  · rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, Finsupp.single_apply]
    simp

/-- A generator of the second set, as a generator of the disjoint union. -/
theorem sum_symm_single_inr (b : B') :
    (Finsupp.sumFinsuppLEquivProdFinsupp k).symm
      ((0, Finsupp.single b 1) : (B →₀ k) × (B' →₀ k)) = Finsupp.single (Sum.inr b) 1 := by
  classical
  ext (g | g)
  · rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, Finsupp.single_apply]
    simp
  · rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Sum.inr.injEq]

/-- The endomorphism `(c, c') ↦ (d c, f c - ε • d' c')` of the free module on the disjoint union
of two sets of generators, for endomorphisms `d`, `d'` of the two free modules and a map `f`
from the first to the second: the differential of the mapping cone of `f` when
`f ∘ d = ε • d' ∘ f` and `ε * ε = 1`. -/
noncomputable def coneMap (ε : k) (d : (B →₀ k) →ₗ[k] (B →₀ k))
    (f : (B →₀ k) →ₗ[k] (B' →₀ k)) (d' : (B' →₀ k) →ₗ[k] (B' →₀ k)) :
    ((B ⊕ B') →₀ k) →ₗ[k] ((B ⊕ B') →₀ k) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.toLinearMap ∘ₗ
    ((d ∘ₗ LinearMap.fst k _ _).prod
      (f ∘ₗ LinearMap.fst k _ _ - ε • (d' ∘ₗ LinearMap.snd k _ _))) ∘ₗ
      (Finsupp.sumFinsuppLEquivProdFinsupp k).toLinearMap

/-- The value of `coneMap` on the element with components `c` and `c'`. -/
theorem coneMap_symm_apply (ε : k) (d : (B →₀ k) →ₗ[k] (B →₀ k))
    (f : (B →₀ k) →ₗ[k] (B' →₀ k)) (d' : (B' →₀ k) →ₗ[k] (B' →₀ k)) (c : B →₀ k)
    (c' : B' →₀ k) :
    coneMap ε d f d' ((Finsupp.sumFinsuppLEquivProdFinsupp k).symm (c, c')) =
      (Finsupp.sumFinsuppLEquivProdFinsupp k).symm (d c, f c - ε • d' c') := by
  simp [coneMap]

/-- The difference of two maps `coneMap` is the map `coneMap` of the differences. -/
theorem coneMap_sub_coneMap (ε : k) (d d₀ : (B →₀ k) →ₗ[k] (B →₀ k))
    (f f₀ : (B →₀ k) →ₗ[k] (B' →₀ k)) (d' d₀' : (B' →₀ k) →ₗ[k] (B' →₀ k)) :
    coneMap ε d f d' - coneMap ε d₀ f₀ d₀' = coneMap ε (d - d₀) (f - f₀) (d' - d₀') := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨c, c'⟩, rfl⟩ := (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.surjective x
  rw [LinearMap.sub_apply, coneMap_symm_apply, coneMap_symm_apply, coneMap_symm_apply, ← map_sub]
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  · change f c - ε • d' c' - (f₀ c - ε • d₀' c') = (f - f₀) c - ε • (d' - d₀') c'
    rw [LinearMap.sub_apply, LinearMap.sub_apply, smul_sub]
    abel

omit [Fintype ι] in
/-- The degrees of the values of `coneMap` on the generators of the disjoint union, the
generators of the first set having their degree `M` raised by one: if `d` and `d'` lower the
degrees by one, `f` preserves them, and all three carry a generator of multi-degree `a` into
generators whose multi-degrees are in the relation `R` to `a`, then `coneMap ε d f d'` lowers
the degree by one and carries a generator of multi-degree `a` into generators whose
multi-degrees are in the relation `R` to `a`. -/
theorem coneMap_single_mem_supported (ε : k) (M : B → ℤ) (A : B → ι → ℚ) (M' : B' → ℤ)
    (A' : B' → ι → ℚ) (R : (ι → ℚ) → (ι → ℚ) → Prop) (d : (B →₀ k) →ₗ[k] (B →₀ k))
    (f : (B →₀ k) →ₗ[k] (B' →₀ k)) (d' : (B' →₀ k) →ₗ[k] (B' →₀ k))
    (hd : ∀ b, d (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ R (A b₁) (A b)})
    (hf : ∀ b, f (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M' b₁ = M b ∧ R (A' b₁) (A b)})
    (hd' : ∀ b, d' (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M' b₁ = M' b - 1 ∧ R (A' b₁) (A' b)})
    (g : B ⊕ B') :
    coneMap ε d f d' (Finsupp.single g 1) ∈ Finsupp.supported k k
      {g₁ | Sum.elim (fun b => M b + 1) M' g₁ = Sum.elim (fun b => M b + 1) M' g - 1 ∧
        R (Sum.elim A A' g₁) (Sum.elim A A' g)} := by
  rcases g with b | b
  · rw [← sum_symm_single_inl, coneMap_symm_apply, sum_symm_mem_supported]
    refine ⟨Finsupp.supported_mono ?_ (hd b), ?_⟩
    · intro b₁ hb₁
      refine ⟨?_, hb₁.2⟩
      have h := hb₁.1
      change M b₁ + 1 = M b + 1 - 1
      omega
    · rw [map_zero, smul_zero, sub_zero]
      refine Finsupp.supported_mono ?_ (hf b)
      intro b₁ hb₁
      refine ⟨?_, hb₁.2⟩
      have h := hb₁.1
      change M' b₁ = M b + 1 - 1
      omega
  · rw [← sum_symm_single_inr, coneMap_symm_apply, sum_symm_mem_supported]
    refine ⟨?_, ?_⟩
    · rw [map_zero]
      exact zero_mem _
    · change f 0 - ε • d' (Finsupp.single b 1) ∈ _
      rw [map_zero, zero_sub]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hd' b))

/-- **Filtered quasi-isomorphisms from the associated graded complexes.**  Let `D`, `D'` be
differentials on the free modules on `B`, `B'` as in
`FilteredBasis.exists_level_of_graded_acyclic`, with parts `D₀`, `D₀'` preserving the
multi-degrees, and let `φ` be a linear map with `φ ∘ D = ε • D' ∘ φ`, `ε * ε = 1`, that is the
sum of a part `φ₀` preserving both degrees and a part preserving `M` and strictly lowering the
multi-degree.  If `φ₀`, which commutes with `D₀`, `D₀'` up to `ε`, is bijective on the homology
of `D₀`, `D₀'`, then `φ` is bijective on the homology of every level: a cycle of the level `s`
whose image bounds in the level `s` bounds in the level `s`, and every cycle of the level `s` of
the target differs from the image of a cycle of the level `s` by a boundary of the level `s`. -/
theorem quasiIso_level_of_graded (M : B → ℤ) (A : B → ι → ℚ) (M' : B' → ℤ) (A' : B' → ι → ℚ)
    (hfin : ∀ d : ℤ, {b | M b = d}.Finite) (hfin' : ∀ d : ℤ, {b | M' b = d}.Finite)
    (D D₀ : (B →₀ k) →ₗ[k] (B →₀ k)) (D' D₀' : (B' →₀ k) →ₗ[k] (B' →₀ k))
    (φ φ₀ : (B →₀ k) →ₗ[k] (B' →₀ k))
    (hD₀ : ∀ b, D₀ (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ = A b})
    (hD : ∀ b, (D - D₀) (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M b₁ = M b - 1 ∧ A b₁ < A b})
    (hD₀' : ∀ b, D₀' (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M' b₁ = M' b - 1 ∧ A' b₁ = A' b})
    (hD' : ∀ b, (D' - D₀') (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M' b₁ = M' b - 1 ∧ A' b₁ < A' b})
    (hφ₀ : ∀ b, φ₀ (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M' b₁ = M b ∧ A' b₁ = A b})
    (hφ : ∀ b, (φ - φ₀) (Finsupp.single b 1) ∈
      Finsupp.supported k k {b₁ | M' b₁ = M b ∧ A' b₁ < A b})
    (hDD : D ∘ₗ D = 0) (hDD' : D' ∘ₗ D' = 0) {ε : k} (hε : ε * ε = 1)
    (hφD : φ ∘ₗ D = ε • (D' ∘ₗ φ)) (hφD₀ : φ₀ ∘ₗ D₀ = ε • (D₀' ∘ₗ φ₀))
    (hinj : ∀ c, D₀ c = 0 → φ₀ c ∈ LinearMap.range D₀' → c ∈ LinearMap.range D₀)
    (hsurj : ∀ c', D₀' c' = 0 → ∃ c, D₀ c = 0 ∧ c' - φ₀ c ∈ LinearMap.range D₀')
    (s : ι → ℚ) :
    (∀ c ∈ Finsupp.supported k k {b | A b ≤ s}, D c = 0 →
      (∃ c' ∈ Finsupp.supported k k {b | A' b ≤ s}, D' c' = φ c) →
        ∃ a ∈ Finsupp.supported k k {b | A b ≤ s}, D a = c) ∧
    ∀ c' ∈ Finsupp.supported k k {b | A' b ≤ s}, D' c' = 0 →
      ∃ c ∈ Finsupp.supported k k {b | A b ≤ s}, D c = 0 ∧
        ∃ b' ∈ Finsupp.supported k k {b | A' b ≤ s}, D' b' = φ c - c' := by
  classical
  -- the mapping cone of `φ`: generators, degrees, differential
  have hfinc : ∀ d : ℤ, {g : B ⊕ B' | Sum.elim (fun b => M b + 1) M' g = d}.Finite := by
    intro d
    refine Set.Finite.subset (((hfin (d - 1)).image Sum.inl).union ((hfin' d).image Sum.inr)) ?_
    rintro (b | b) hb
    · refine Or.inl ⟨b, ?_, rfl⟩
      have h : M b + 1 = d := hb
      change M b = d - 1
      omega
    · exact Or.inr ⟨b, hb, rfl⟩
  have hΔ₀ := coneMap_single_mem_supported ε M A M' A' (fun a₁ a => a₁ = a) D₀ φ₀ D₀' hD₀ hφ₀ hD₀'
  have hΔ : ∀ g, (coneMap ε D φ D' - coneMap ε D₀ φ₀ D₀') (Finsupp.single g 1) ∈
      Finsupp.supported k k
        {g₁ | Sum.elim (fun b => M b + 1) M' g₁ = Sum.elim (fun b => M b + 1) M' g - 1 ∧
          Sum.elim A A' g₁ < Sum.elim A A' g} := by
    rw [coneMap_sub_coneMap]
    exact coneMap_single_mem_supported ε M A M' A' (fun a₁ a => a₁ < a) (D - D₀) (φ - φ₀)
      (D' - D₀') hD hφ hD'
  have hΔΔ : coneMap ε D φ D' ∘ₗ coneMap ε D φ D' = 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨c, c'⟩, rfl⟩ := (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.surjective x
    have h1 : D (D c) = 0 := LinearMap.congr_fun hDD c
    have h2 : D' (D' c') = 0 := LinearMap.congr_fun hDD' c'
    have h3 : φ (D c) = ε • D' (φ c) := LinearMap.congr_fun hφD c
    rw [LinearMap.comp_apply, coneMap_symm_apply, coneMap_symm_apply, LinearMap.zero_apply, h1, h3,
      map_sub, map_smul, h2, smul_zero, sub_zero, sub_self, Prod.mk_zero_zero, map_zero]
  -- the associated graded complex of the cone is acyclic
  have hacyc : ∀ x, coneMap ε D₀ φ₀ D₀' x = 0 → x ∈ LinearMap.range (coneMap ε D₀ φ₀ D₀') := by
    intro x hx
    obtain ⟨⟨c, c'⟩, rfl⟩ := (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.surjective x
    rw [coneMap_symm_apply, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hx
    obtain ⟨h1, h2⟩ := hx
    have h3 : φ₀ c = D₀' (ε • c') := by
      rw [map_smul]
      exact sub_eq_zero.1 h2
    obtain ⟨a, ha⟩ := hinj c h1 ⟨ε • c', h3.symm⟩
    have h4 : D₀' (φ₀ a - c') = 0 := by
      have h5 : φ₀ (D₀ a) = ε • D₀' (φ₀ a) := LinearMap.congr_fun hφD₀ a
      have h6 : D₀' (φ₀ a) = ε • φ₀ c := by rw [← ha, h5, smul_smul, hε, one_smul]
      rw [map_sub, h6, h3, map_smul, smul_smul, hε, one_smul, sub_self]
    obtain ⟨z, hz, w, hw⟩ := hsurj _ h4
    refine ⟨(Finsupp.sumFinsuppLEquivProdFinsupp k).symm (a - z, ε • w), ?_⟩
    rw [coneMap_symm_apply]
    congr 1
    refine Prod.ext ?_ ?_
    · change D₀ (a - z) = c
      rw [map_sub, ha, hz, sub_zero]
    · change φ₀ (a - z) - ε • D₀' (ε • w) = c'
      rw [map_smul, smul_smul, hε, one_smul, hw, map_sub]
      abel
  have key := fun x hx hΔx => exists_level_of_graded_acyclic (Sum.elim (fun b => M b + 1) M')
    (Sum.elim A A') hfinc (coneMap ε D φ D') (coneMap ε D₀ φ₀ D₀') hΔ₀ hΔ hΔΔ hacyc s x hx hΔx
  refine ⟨fun c hc hDc ⟨c', hc', hDc'⟩ => ?_, fun c' hc' hDc' => ?_⟩
  · -- the cycle `(c, ε • c')` of the cone
    obtain ⟨x, hx, hΔx⟩ := key ((Finsupp.sumFinsuppLEquivProdFinsupp k).symm (c, ε • c'))
      ((sum_symm_mem_supported _).2 ⟨hc, Submodule.smul_mem _ _ hc'⟩)
      (by rw [coneMap_symm_apply, hDc, map_smul, smul_smul, hε, one_smul, hDc', sub_self,
        Prod.mk_zero_zero, map_zero])
    obtain ⟨⟨a, a'⟩, rfl⟩ := (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.surjective x
    rw [coneMap_symm_apply] at hΔx
    have h := congrArg Prod.fst ((Finsupp.sumFinsuppLEquivProdFinsupp k).symm.injective hΔx)
    exact ⟨a, ((sum_symm_mem_supported _).1 hx).1, h⟩
  · -- the cycle `(0, c')` of the cone
    obtain ⟨x, hx, hΔx⟩ := key ((Finsupp.sumFinsuppLEquivProdFinsupp k).symm (0, c'))
      ((sum_symm_mem_supported _).2 ⟨zero_mem _, hc'⟩)
      (by rw [coneMap_symm_apply, map_zero, map_zero, hDc', smul_zero, sub_zero,
        Prod.mk_zero_zero, map_zero])
    obtain ⟨⟨a, a'⟩, rfl⟩ := (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.surjective x
    rw [coneMap_symm_apply] at hΔx
    have h := (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.injective hΔx
    have h1 : D a = 0 := congrArg Prod.fst h
    have h2 : φ a - ε • D' a' = c' := congrArg Prod.snd h
    refine ⟨a, ((sum_symm_mem_supported _).1 hx).1, h1, ε • a',
      Submodule.smul_mem _ _ ((sum_symm_mem_supported _).1 hx).2, ?_⟩
    rw [map_smul, ← h2]
    abel

end FilteredBasis
