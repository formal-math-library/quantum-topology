/-
The components of a compact one-manifold cut into halves.
-/
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Topology.OneManifold.Boundary

/-!
# The components of a compact one-manifold cut into halves

A component of a compact one-manifold with boundary is a Jordan curve, or an arc whose ends are its
boundary points. Such an arc is cut in its middle, and each boundary point gets the half at which it
is.

## Main results

* `Topology.IsOneManifold.exists_halves`: the halves.
* `Topology.IsOneManifold.isJordanCurve`: the components without boundary.
-/

open Set Jordan

namespace Topology.IsOneManifold

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {B : Set Z}

/-- A component with a boundary point is an arc between its two boundary points. -/
theorem exists_param (hZ : IsOneManifold B) {x : Z}
    (hx : ∃ y ∈ connectedComponent x, y ∈ B) :
    ∃ e : ℝ → Z, ContinuousOn e (Icc 0 1) ∧ InjOn e (Icc 0 1) ∧
      e '' Icc 0 1 = connectedComponent x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ B ↔ t = 0 ∨ t = 1 := by
  rcases hZ.arc_or_circle x with ⟨e, he⟩ | ⟨-, h⟩
  · refine ⟨fun t => e (projIcc 0 1 zero_le_one t), ?_, ?_, ?_, fun t ht => ?_⟩
    · exact (continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)).continuousOn
    · intro s hs t ht h
      have := e.injective (Subtype.ext h)
      rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
      exact congrArg Subtype.val this
    · ext z
      constructor
      · rintro ⟨t, -, rfl⟩
        exact (e _).2
      · intro hz
        obtain ⟨t, ht⟩ := e.surjective ⟨z, hz⟩
        refine ⟨t, t.2, ?_⟩
        beta_reduce
        rw [projIcc_val, ht]
    · rw [he, projIcc_of_mem _ ht]
      exact or_congr Subtype.ext_iff Subtype.ext_iff
  · obtain ⟨y, hy, hy0⟩ := hx
    exact absurd hy0 (h y hy)

/-- A component without boundary points is a Jordan curve. -/
theorem isJordanCurve (hZ : IsOneManifold B) {x : Z}
    (hx : ∀ y ∈ connectedComponent x, y ∉ B) : IsJordanCurve (connectedComponent x) := by
  rcases hZ.arc_or_circle x with ⟨e, he⟩ | ⟨⟨e⟩, -⟩
  · exact absurd ((he 0).2 (.inl rfl)) (hx _ (e 0).2)
  · refine ⟨fun c => (e.symm c : Z), continuous_subtype_val.comp e.symm.continuous,
      Subtype.val_injective.comp e.symm.injective, ?_⟩
    have := range_comp (Subtype.val : connectedComponent x → Z) e.symm
    rwa [e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at this

/-- Each boundary point `x` has a half `H x` of its component, from the middle `M x` to `x`. The
other half is that of the other boundary point `τ x`. -/
theorem exists_halves (hZ : IsOneManifold B) :
    ∃ (M : Z → Z) (H : Z → Set Z) (τ : Z → Z), ∀ x ∈ B,
      τ x ∈ B ∧ τ x ≠ x ∧ τ (τ x) = x ∧ M (τ x) = M x ∧ M x ∉ B ∧ IsArc (H x) (M x) x ∧
        H x ∩ H (τ x) = {M x} ∧ H x ∪ H (τ x) = connectedComponent x ∧
          ∀ w ∈ connectedComponent x, w ∈ B → w = x ∨ w = τ x := by
  classical
  have hr (x : Z) : connectedComponent (ConnectedComponents.mk x).out = connectedComponent x :=
    ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have h (x : Z) : ∃ e : ℝ → Z, (∃ y ∈ connectedComponent x, y ∈ B) →
      ContinuousOn e (Icc 0 1) ∧ InjOn e (Icc 0 1) ∧ e '' Icc 0 1 = connectedComponent x ∧
        ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ B ↔ t = 0 ∨ t = 1 := by
    by_cases hx : ∃ y ∈ connectedComponent x, y ∈ B
    · exact (hZ.exists_param hx).imp fun e he _ => he
    · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose e he using h
  let r (x : Z) : Z := (ConnectedComponents.mk x).out
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun x => e (r x) (1 / 2), fun x => if x = e (r x) 0 then e (r x) '' Icc 0 (1 / 2) else
    e (r x) '' Icc (1 / 2) 1, fun x => if x = e (r x) 0 then e (r x) 1 else e (r x) 0,
    fun x hx => ?_⟩
  obtain ⟨hc, hi, him, hz⟩ := he (r x) ⟨x, hr x ▸ mem_connectedComponent, hx⟩
  rw [hr x] at him
  have hrr : ∀ y ∈ connectedComponent x, r y = r x := fun y hy =>
    congrArg Quotient.out (ConnectedComponents.coe_eq_coe'.2 hy)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, e (r x) t ∈ connectedComponent x := fun t ht =>
    him ▸ mem_image_of_mem _ ht
  have hne : e (r x) 1 ≠ e (r x) 0 := fun h => one_ne_zero (hi h1 h0 h)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hl : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hu : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hM : e (r x) (1 / 2) ∉ B := fun h => by
    rcases (hz _ hhalf).1 h with h | h <;> norm_num at h
  have hL : IsArc (e (r x) '' Icc 0 (1 / 2)) (e (r x) (1 / 2)) (e (r x) 0) :=
    (IsArc.of_Icc (by norm_num) (hc.mono hl) (hi.mono hl)).symm
  have hU : IsArc (e (r x) '' Icc (1 / 2) 1) (e (r x) (1 / 2)) (e (r x) 1) :=
    IsArc.of_Icc (by norm_num) (hc.mono hu) (hi.mono hu)
  have hun : e (r x) '' Icc 0 (1 / 2) ∪ e (r x) '' Icc (1 / 2) 1 = connectedComponent x := by
    rw [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), him]
  have hint : e (r x) '' Icc 0 (1 / 2) ∩ e (r x) '' Icc (1 / 2) 1 = {e (r x) (1 / 2)} := by
    rw [← hi.image_inter hl hu, Icc_inter_Icc_eq_singleton (by norm_num) (by norm_num),
      image_singleton]
  have hends : ∀ w ∈ connectedComponent x, w ∈ B → w = e (r x) 0 ∨ w = e (r x) 1 := by
    intro w hw hw0
    obtain ⟨t, ht, rfl⟩ := him.symm ▸ hw
    rcases (hz t ht).1 hw0 with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  have hz0 : e (r x) 0 ∈ B := (hz 0 h0).2 (.inl rfl)
  have hz1 : e (r x) 1 ∈ B := (hz 1 h1).2 (.inr rfl)
  rcases hends x mem_connectedComponent hx with h | h
  · have e₁ : r (e (r x) 1) = r x := hrr _ (hmem 1 h1)
    simp only [if_pos h, e₁, if_neg hne]
    exact ⟨hz1, fun h' => hne (h'.trans h), h.symm, trivial, hM, by rwa [← h] at hL, hint, hun,
      fun w hw hw0 => by rw [← h] at hends; exact hends w hw hw0⟩
  · have e₀ : r (e (r x) 0) = r x := hrr _ (hmem 0 h0)
    have h' : x ≠ e (r x) 0 := fun h' => hne (h.symm.trans h')
    simp only [if_neg h', e₀, if_true]
    exact ⟨hz0, h'.symm, h.symm, trivial, hM, by rwa [← h] at hU, by rw [inter_comm]; exact hint,
      by rw [union_comm]; exact hun,
      fun w hw hw0 => by rw [← h] at hends; exact (hends w hw hw0).symm⟩

end Topology.IsOneManifold
