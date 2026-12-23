/-
The group of two circles in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Spanning

/-!
# The group of two circles

The group of a curve with two circles has the rank four.  If there is a marked point on each circle,
one element and its images under the two points and their product are a basis.

## Main result

* `FurtherProofs.SingularCube.PlaneGroups.exists_basis`: **the group of two circles**.
-/

open Set Jordan

namespace FurtherProofs.SingularCube

/-- A curve with circles has one with nothing inside. -/
private theorem IsPicture.exists_eq_union {o f : ℂ → ℝ} (hf : IsPicture o f) {Z D : Set ℂ}
    (hfZ : f ⁻¹' {0} = Z) (hD : IsCircleOf Z D) :
    ∃ Z₁ C, (∃ g, IsPicture o g ∧ g ⁻¹' {0} = Z₁) ∧ IsCircleOf Z C ∧ Disjoint (cell C) Z₁ ∧
      AreInOrder o Z₁ Z₁ Z ∧ Z \ C = Z₁ ∧ Z = Z₁ ∪ C := by
  subst hfZ
  obtain ⟨C, hC, -, hi⟩ := hf.exists_innermost hD
  obtain ⟨φ, hφ, hφ0, -, hφs⟩ := hf.exists_remove hC hi isClosed_empty (disjoint_empty _)
  have h1 := areInOrder_of_le hφ hf (hφs.imp (fun h => add_le_of_nonpos_right h.1)
    fun h => le_add_of_nonneg_right h.1)
  rw [hφ0] at h1
  exact ⟨_, C, ⟨_, hφ, hφ0⟩, hC, disjoint_union_left.2 ⟨hi.mono_right sdiff_subset,
    disjoint_sdiff_right⟩, h1, rfl, (sdiff_union_of_subset hC.subset).symm⟩

namespace PlaneGroups

variable {o : ℂ → ℝ} {V S : Bool → Set ℂ} (T : PlaneGroups o V S)

/-- The element comes from the births of both circles, first of that with the point `!x`. -/
private theorem exists_generator {f : ℂ → ℝ} {Z : Set ℂ} (hf : IsPicture o f) (hfZ : f ⁻¹' {0} = Z)
    (hP : AreMarked V S Z) (hS : ∀ C, IsCircleOf Z C → S false ⊆ C → ¬S true ⊆ C) :
    ∃ x, ∃ a : T.Group Z,
      (∀ z, ∃ s₀ s₁ s₂ s₃ : ℤ, z = s₀ • a + s₁ • T.point x _ a + s₂ • T.point (!x) _ a +
        s₃ • T.point x _ (T.point (!x) _ a)) ∧
      ∀ s : ℤ, s • T.point x _ (T.point (!x) _ a) = 0 → s = 0 := by
  obtain ⟨D, hD, -⟩ := hP.exists_circle false
  obtain ⟨Z₁, C, ⟨g, hg, hgZ⟩, hC, hCZ, h1, h2, rfl⟩ := hf.exists_eq_union hfZ hD
  obtain ⟨x, hx⟩ := hP.exists_point hC
  have hy : ¬S (!x) ⊆ C := by
    cases x
    exacts [hS C hC hx, fun h => hS C hC h hx]
  have hP₁ := h2 ▸ hP.univ.sdiff hC
  have h3 (z : {x ∈ (univ : Set Bool) | ¬S x ⊆ C}) : (z : Bool) = !x :=
    Bool.eq_not.2 fun h => z.2.2 (h ▸ hx)
  obtain ⟨D', hD', -⟩ := hP₁.exists_circle ⟨!x, trivial, hy⟩
  obtain ⟨Z₀, C', ⟨g', hg', hgZ'⟩, hC', hCZ', h1', h2', rfl⟩ := hg.exists_eq_union hgZ hD'
  have hy' : S (!x) ⊆ C' := by
    obtain ⟨z, hz⟩ := hP₁.exists_point hC'
    exact h3 z ▸ hz
  have h0 (D) : ¬IsCircleOf Z₀ D := fun hD => by
    obtain ⟨hD, hne⟩ := hC'.sdiff_iff.1 (h2'.symm ▸ hD)
    obtain ⟨z, hz⟩ := hP₁.exists_point hD
    obtain ⟨w, hw⟩ := hP.nonempty (!x)
    exact ((hD.eq_or_disjoint hC').resolve_left hne).le_bot ⟨(h3 z ▸ hz) hw, hy' hw⟩
  obtain ⟨b, hb⟩ := T.exists_isMap h1
  obtain ⟨d, hd⟩ := T.exists_isMap h1.reverse
  obtain ⟨b', hb'⟩ := T.exists_isMap h1'
  obtain ⟨d', hd'⟩ := T.exists_isMap h1'.reverse
  subst hgZ'
  obtain ⟨e⟩ := T.nonempty_equiv hg' h0
  have hyV := hP₁.inter_eq ⟨!x, trivial, hy⟩
  refine ⟨x, b (b' (e.symm 1)), fun z => ?_, fun s hs => ?_⟩
  · have h4 (α) : ∃ s t : ℤ, α = s • b' (e.symm 1) + t • T.point (!x) _ (b' (e.symm 1)) := by
      obtain ⟨α, β, rfl⟩ :=
        exists_eq_birth_add hC'.isJordanCurve hCZ' hb' hP₁ ⟨trivial, hy⟩ hy' α
      refine ⟨e α, e β, ?_⟩
      simp only [← map_zsmul, smul_eq_mul, mul_one, e.symm_apply_apply]
    obtain ⟨α, β, rfl⟩ :=
      exists_eq_birth_add hC.isJordanCurve hCZ hb hP.univ (mem_univ x) hx z
    obtain ⟨s₀, s₂, rfl⟩ := h4 α
    obtain ⟨s₁, s₃, rfl⟩ := h4 β
    refine ⟨s₀, s₁, s₂, s₃, ?_⟩
    simp only [map_add, map_zsmul, T.map_point hb hyV (hP.inter_eq _)]
    abel
  · obtain ⟨t, ht⟩ := T.exists_death_point_birth hC.isJordanCurve hCZ hb hd hx (hP.inter_eq x)
    obtain ⟨t', ht'⟩ := T.exists_death_point_birth hC'.isJordanCurve hCZ' hb' hd' hy' hyV
    have h4 := congrArg (fun z => e (d' (d z))) hs
    simpa [← T.map_point hb hyV (hP.inter_eq _), ht, ht', map_units_smul, smul_eq_zero_iff_eq]
      using h4

/-- **The group of two circles** with one marked point on each of them.  The two points take one
element to a basis. -/
theorem exists_basis {f : ℂ → ℝ} (hf : IsPicture o f) (hP : AreMarked V S (f ⁻¹' {0}))
    (hS : ∀ C, IsCircleOf (f ⁻¹' {0}) C → S false ⊆ C → ¬S true ⊆ C) :
    ∃ a : T.Group (f ⁻¹' {0}),
      (∀ z, ∃ s₀ s₁ s₂ s₃ : ℤ, z = s₀ • a + s₁ • T.point false _ a + s₂ • T.point true _ a +
        s₃ • T.point false _ (T.point true _ a)) ∧
      (∀ s₀ s₁ s₂ s₃ : ℤ, s₀ • a + s₁ • T.point false _ a + s₂ • T.point true _ a +
        s₃ • T.point false _ (T.point true _ a) = 0 → s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∧
      (∀ i, T.point i _ (T.point i _ a) = 0) ∧
      ∃ s : ℤˣ, T.point true _ (T.point false _ a) = s • T.point false _ (T.point true _ a) := by
  obtain ⟨s, hs⟩ := T.exists_point_comm true false (f ⁻¹' {0})
  have h0 (i a) : T.point i (f ⁻¹' {0}) (T.point i _ a) = 0 :=
    T.point_point hf hP.univ (mem_univ i) a
  obtain ⟨a, h1, h2⟩ : ∃ a : T.Group (f ⁻¹' {0}), (∀ z, ∃ s₀ s₁ s₂ s₃ : ℤ,
      z = s₀ • a + s₁ • T.point false _ a + s₂ • T.point true _ a +
        s₃ • T.point false _ (T.point true _ a)) ∧
      ∀ s : ℤ, s • T.point false _ (T.point true _ a) = 0 → s = 0 := by
    obtain ⟨x, a, h1, h2⟩ := T.exists_generator hf rfl hP hS
    cases x with
    | false => exact ⟨a, h1, h2⟩
    | true =>
      refine ⟨a, fun z => ?_, fun t ht => h2 t ?_⟩
      · obtain ⟨s₀, s₁, s₂, s₃, rfl⟩ := h1 z
        refine ⟨s₀, s₂, s₁, s₃ * s, ?_⟩
        rw [Bool.not_true, hs, Units.smul_def, smul_smul]
        abel
      · rw [Bool.not_true, hs, smul_comm, ht, smul_zero]
  refine ⟨a, h1, fun s₀ s₁ s₂ s₃ h => ?_, fun i => h0 i a, s, hs a⟩
  obtain rfl : s₀ = 0 := h2 _ <| by
    simpa [hs, h0, map_units_smul] using congrArg (fun z => T.point false _ (T.point true _ z)) h
  obtain rfl : s₂ = 0 := h2 _ <| by simpa [h0] using congrArg (T.point false _) h
  obtain rfl : s₁ = 0 := h2 _ <| by
    simpa [hs, h0, smul_comm s₁ s, smul_eq_zero_iff_eq] using congrArg (T.point true _) h
  exact ⟨rfl, rfl, rfl, h2 _ (by simpa using h)⟩

end PlaneGroups

end FurtherProofs.SingularCube
