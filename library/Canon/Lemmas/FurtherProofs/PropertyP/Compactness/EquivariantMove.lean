/-
Moving points by diffeomorphisms which commute with a free action of a finite group.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension

/-!
# Equivariant diffeomorphisms which move a point

A diffeomorphism with support in a small set extends to one that commutes with a free action of a
finite group: it acts in the same way on the translates of the set.  So points can be moved to all
points near them by equivariant diffeomorphisms.

## Main results

* `FurtherProofs.PropertyP.exists_equivariant_diffeomorph`: the extension.
* `FurtherProofs.PropertyP.eventually_exists_equivariant_apply_eq_of_mem`,
  `FurtherProofs.PropertyP.eventually_exists_equivariant_apply_eq`: moving a point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [Finite G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Diffeomorphisms with small support extend to equivariant ones.** -/
theorem exists_equivariant_diffeomorph (h : IsTwist e q) {V C : Set M} (hVo : IsOpen V)
    (hV : ∀ g : G, ∀ y ∈ V, g • y ∈ V → g = 1) (hC : IsClosed C) (hCV : C ⊆ V)
    (φ : M ≃ₘ⟮I, I⟯ M) (hφ : ∀ x ∉ C, φ x = x) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, (∀ (g : G) (x : M), Ψ (g • x) = g • Ψ x) ∧ (∀ y ∈ V, Ψ y = φ y) ∧
      ∀ x, (∀ g : G, g • x ∉ C) → Ψ x = x := by
  classical
  set P : (M → M) → M → M := fun f x =>
    if hx : ∃ g : G, g⁻¹ • x ∈ V then hx.choose • f (hx.choose⁻¹ • x) else x with hP
  have hP1 : ∀ (f : M → M) (g : G), ∀ y ∈ V, P f (g • y) = g • f y := by
    intro f g y hy
    have h1 : ∃ g' : G, g'⁻¹ • g • y ∈ V := ⟨g, by rwa [inv_smul_smul]⟩
    have h2 : h1.choose = g := by
      refine eq_of_smul_mem hV h1.choose_spec hy ?_
      rw [smul_inv_smul]
    simp only [hP, dif_pos h1, h2, inv_smul_smul]
  have hP2 : ∀ (f : M → M) (x : M), (∀ g : G, g⁻¹ • x ∉ V) → P f x = x := fun f x hx =>
    dif_neg fun ⟨g, hg⟩ => hx g hg
  have hcases : ∀ x, (∃ (g : G) (y : M), y ∈ V ∧ g • y = x) ∨ ∀ g : G, g⁻¹ • x ∉ V := fun x => by
    by_cases hx : ∃ g : G, g⁻¹ • x ∈ V
    · obtain ⟨g, hg⟩ := hx
      exact Or.inl ⟨g, _, hg, smul_inv_smul g x⟩
    · exact Or.inr fun g hg => hx ⟨g, hg⟩
  have hsymm : ∀ x ∉ C, φ.symm x = x := fun x hx => by
    conv_lhs => rw [← hφ x hx]
    exact φ.symm_apply_apply x
  have key : ∀ f : M → M, ContMDiff I I ∞ f → (∀ x ∉ C, f x = x) → ContMDiff I I ∞ (P f) := by
    intro f hf hfC x
    rcases hcases x with ⟨g, y, hy, rfl⟩ | hx
    · have h1 : P f =ᶠ[𝓝 (g • y)] fun z => g • f (g⁻¹ • z) := by
        filter_upwards [(hVo.preimage (h.contMDiff_smul g⁻¹).continuous).mem_nhds
          (by simpa using hy : g⁻¹ • g • y ∈ V)] with z hz
        have h2 := hP1 f g (g⁻¹ • z) hz
        rwa [smul_inv_smul] at h2
      exact ((h.contMDiff_smul g).comp (hf.comp (h.contMDiff_smul g⁻¹)) _).congr_of_eventuallyEq h1
    · have hcl : IsClosed (⋃ g : G, (fun y => g⁻¹ • y) ⁻¹' C) := isClosed_iUnion_of_finite fun g =>
        hC.preimage (h.contMDiff_smul g⁻¹).continuous
      have h1 : P f =ᶠ[𝓝 x] id := by
        filter_upwards [hcl.isOpen_compl.mem_nhds fun h1 => by
          obtain ⟨g, hg⟩ := mem_iUnion.1 h1
          exact hx g (hCV hg)] with z hz
        rcases hcases z with ⟨g, y, hy, rfl⟩ | hz'
        · rw [hP1 f g y hy, hfC y fun h2 => hz (mem_iUnion.2 ⟨g, by simpa using h2⟩)]
          rfl
        · exact hP2 f z hz'
      exact contMDiff_id.contMDiffAt.congr_of_eventuallyEq h1
  have hinv : ∀ f f' : M → M, (∀ x, f' (f x) = x) → (∀ x ∉ C, f x = x) → (∀ x ∉ C, f' x = x) →
      ∀ x, P f' (P f x) = x := by
    intro f f' hff hf hf' x
    rcases hcases x with ⟨g, y, hy, rfl⟩ | hx
    · rw [hP1 f g y hy, hP1 f' g _ ?_, hff]
      by_contra h1
      have h2 := hf' (f y) fun h3 => h1 (hCV h3)
      rw [hff] at h2
      exact h1 (h2 ▸ hy)
    · rw [hP2 f x hx, hP2 f' x hx]
  refine ⟨⟨⟨P φ, P φ.symm, hinv _ _ φ.symm_apply_apply hφ hsymm,
    hinv _ _ φ.apply_symm_apply hsymm hφ⟩, key _ φ.contMDiff hφ, key _ φ.symm.contMDiff hsymm⟩,
    fun g x => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · show P φ (g • x) = g • P φ x
    rcases hcases x with ⟨g', y, hy, rfl⟩ | hx
    · rw [← mul_smul, hP1 _ _ y hy, hP1 _ _ y hy, mul_smul]
    · rw [hP2 _ x hx, hP2 _ _ fun g' => ?_]
      have h1 := hx (g⁻¹ * g')
      rwa [mul_inv_rev, inv_inv, mul_smul] at h1
  · show P φ y = φ y
    have h1 := hP1 φ 1 y hy
    rwa [one_smul, one_smul] at h1
  · show P φ x = x
    rcases hcases x with ⟨g, y, hy, rfl⟩ | hx'
    · rw [hP1 φ g y hy, hφ y fun h1 => hx g⁻¹ (by rwa [inv_smul_smul])]
    · exact hP2 φ x hx'

/-- **Equivariant diffeomorphisms move a point to all points near it** and fix everything away from
its orbit. -/
theorem eventually_exists_equivariant_apply_eq_of_mem [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] (h : IsTwist e q) {a : M} {W : Set M} (hW : W ∈ 𝓝 a) :
    ∀ᶠ b in 𝓝 a, ∃ Ψ : M ≃ₘ⟮I, I⟯ M, (∀ (g : G) (x : M), Ψ (g • x) = g • Ψ x) ∧ Ψ a = b ∧
      ∀ x, (∀ g : G, g • x ∉ W) → Ψ x = x := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨V, hVW, hVo, haV, hV⟩ := exists_disjoint_translates h hW
  obtain ⟨C, hCa, hC, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds haV)
  have ha : I.IsInteriorPoint a := BoundarylessManifold.isInteriorPoint
  filter_upwards [eventually_exists_diffeomorph_apply_eq ha hCa] with b ⟨φ, hφ, hφC, _⟩
  obtain ⟨Ψ, hΨ, hΨφ, hΨC⟩ := exists_equivariant_diffeomorph h hVo hV hC hCV φ hφC
  exact ⟨Ψ, hΨ, (hΨφ a haV).trans hφ, fun x hx => hΨC x fun g hg => hx g (hVW (hCV hg))⟩

/-- **Equivariant diffeomorphisms move a point to all points near it.** -/
theorem eventually_exists_equivariant_apply_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] (h : IsTwist e q) (a : M) :
    ∀ᶠ b in 𝓝 a, ∃ Ψ : M ≃ₘ⟮I, I⟯ M, (∀ (g : G) (x : M), Ψ (g • x) = g • Ψ x) ∧ Ψ a = b :=
  (eventually_exists_equivariant_apply_eq_of_mem h univ_mem).mono fun _ ⟨Ψ, hΨ, hb, _⟩ =>
    ⟨Ψ, hΨ, hb⟩

end FurtherProofs.PropertyP
