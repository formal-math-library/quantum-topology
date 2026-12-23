import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Gluing local vector fields on a compact set

Let `K` be a compact subset of a manifold, and let a convex set of tangent vectors be given at each
point.  Smooth local vector fields with values in these sets over `K` glue to a smooth vector field
of the whole manifold with compact support.  The manifold need not be `σ`-compact.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Gluing local fields on a compact set.**  Let convex sets `t x` of tangent vectors be given.
If near each point of the compact set `K` there is a smooth vector field whose values over `K` lie
in these sets, then there is such a field on the whole manifold, and it has compact support. -/
theorem exists_field_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {K : Set M} (hK : IsCompact K) {t : (x : M) → Set (TangentSpace I x)}
    (ht : ∀ x ∈ K, Convex ℝ (t x))
    (hloc : ∀ x₀ ∈ K, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U ∩ K, s y ∈ t y) :
    ∃ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
        (∃ K', IsCompact K' ∧ ∀ x ∉ K', X x = 0) ∧ ∀ x ∈ K, X x ∈ t x := by
  let P (A : Set M) (X : (x : M) → TangentSpace I x) : Prop :=
    ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
      (∃ K', IsCompact K' ∧ ∀ x ∉ K', X x = 0) ∧ ∀ x ∈ A ∩ K, X x ∈ t x
  have hP {A B : Set M} {X : (x : M) → TangentSpace I x} (h : A ⊆ B) (hX : P B X) : P A X :=
    ⟨hX.1, hX.2.1, fun x hx => hX.2.2 x ⟨h hx.1, hx.2⟩⟩
  have key : ∀ B X, P B X → ∃ Y, P (K ∪ B) Y := by
    refine hK.induction_on (p := fun A => ∀ B X, P B X → ∃ Y, P (A ∪ B) Y)
      (fun B X hX => ⟨X, by rwa [empty_union]⟩)
      (fun A A' hA h B X hX => (h B X hX).imp fun Y => hP (union_subset_union_left B hA))
      (fun A A' h h' B X hX => ?_) fun x₀ hx₀ => ?_
    · obtain ⟨Y, hY⟩ := h' B X hX
      obtain ⟨Z, hZ⟩ := h _ Y hY
      exact ⟨Z, by rwa [union_assoc]⟩
    · obtain ⟨U, hU, s, hs, hst⟩ := hloc x₀ hx₀
      obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
        (interior_mem_nhds.2 hU)
      have hbU {x : M} (hx : b x ≠ 0) : x ∈ U := interior_subset (hb (subset_closure hx))
      refine ⟨{x | b x = 1}, mem_nhdsWithin_of_mem_nhds b.eventuallyEq_one, fun B X hX => ?_⟩
      obtain ⟨hX, ⟨K', hK', hX'⟩, hXt⟩ := hX
      refine ⟨fun x => (1 - b x) • X x + b x • s x,
        ((contMDiff_const.sub b.contMDiff).smul_section hX).add_section
          (b.contMDiff.contMDiffOn.smul_section_of_tsupport isOpen_interior hb
            (hs.mono interior_subset)),
        ⟨K' ∪ tsupport b, hK'.union b.hasCompactSupport, fun x hx => ?_⟩, fun x hx => ?_⟩
      · rw [mem_union, not_or] at hx
        simp [hX' x hx.1, image_eq_zero_of_notMem_tsupport hx.2]
      · obtain ⟨hx | hx, hxK⟩ := hx
        · have hx : b x = 1 := hx
          simpa [hx] using hst x ⟨hbU (by simp [hx]), hxK⟩
        · by_cases h0 : b x = 0
          · simpa [h0] using hXt x ⟨hx, hxK⟩
          · exact ht x hxK (hXt x ⟨hx, hxK⟩) (hst x ⟨hbU h0, hxK⟩) (sub_nonneg.2 b.le_one) b.nonneg
              (sub_add_cancel _ _)
  obtain ⟨X, hX, hc, hXt⟩ := key ∅ (fun _ => 0) ⟨Bundle.contMDiff_zeroSection ℝ (TangentSpace I),
    ⟨∅, isCompact_empty, fun _ _ => rfl⟩, by simp⟩
  exact ⟨X, hX, hc, fun x hx => hXt x ⟨Or.inl hx, hx⟩⟩

end FurtherProofs.ContactClass
