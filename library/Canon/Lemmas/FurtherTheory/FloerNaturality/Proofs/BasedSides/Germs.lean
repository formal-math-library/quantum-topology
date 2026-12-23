/-
Sides with the germs of several cores.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Cores

/-!
# Common germs

A function and a field given near one closed set and another such pair given near a second one have
a common extension when they agree near the common points of the two sets. A smooth function whose
critical points in a closed set are non-degenerate is near this set a Morse function on the whole
manifold; so every frame has a side.

## Main results

* `FurtherTheory.FloerNaturality.exists_common_germ`: common extensions of a function and a field;
* `FurtherTheory.FloerNaturality.IsFrame.exists_isSideOfGerm`: every frame has a side.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Common germs.** Two pairs of a function and a field which agree near the common points of two
closed sets are near these sets one pair. -/
theorem exists_common_germ {C C' : Set M} (hC : IsClosed C) (hC' : IsClosed C') {g g' : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g') {Z Z' : M → E3}
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M))
    (hZ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 3) M))
    (h : ∀ x ∈ C, x ∈ C' → g =ᶠ[𝓝 x] g' ∧ Z =ᶠ[𝓝 x] Z') :
    ∃ (u : M → ℝ) (W : M → E3), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x ∈ C, u =ᶠ[𝓝 x] g ∧ W =ᶠ[𝓝 x] Z) ∧ ∀ x ∈ C', u =ᶠ[𝓝 x] g' ∧ W =ᶠ[𝓝 x] Z' := by
  set O : Set M := {x | ∀ᶠ y in 𝓝 x, g y = g' y ∧ Z y = Z' y}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (hC'.sdiff hO) (hC.sdiff hO) (disjoint_left.2 fun x hx hx' =>
      hx.2 ((h x hx'.1 hx.1).1.and (h x hx'.1 hx.1).2))
  refine ⟨fun x => χ x * g x + (1 - χ x) * g' x, fun x => χ x • Z x + (1 - χ x) • Z' x,
    (χ.contMDiff.mul hg).add ((contMDiff_const.sub χ.contMDiff).mul hg'),
    (χ.contMDiff.smul_section hZ).add_section ((contMDiff_const.sub χ.contMDiff).smul_section hZ'),
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxO : x ∈ O
    · exact ⟨hxO.mono fun y hy => by simp only [hy.1]; ring,
        hxO.mono fun y hy => by simp only [hy.2, ← add_smul]; simp⟩
    · have h1 := eventually_nhdsSet_iff_forall.1 hχ1 x ⟨hx, hxO⟩
      exact ⟨h1.mono fun y hy => by simp [hy], h1.mono fun y hy => by simp [hy]⟩
  · by_cases hxO : x ∈ O
    · exact ⟨hxO.mono fun y hy => by simp only [hy.1]; ring,
        hxO.mono fun y hy => by simp only [hy.2, ← add_smul]; simp⟩
    · have h1 := eventually_nhdsSet_iff_forall.1 hχ0 x ⟨hx, hxO⟩
      exact ⟨h1.mono fun y hy => by simp [hy], h1.mono fun y hy => by simp [hy]⟩

/-- A smooth function whose critical points in a closed set are non-degenerate is near this set a
Morse function. -/
theorem exists_isMorseFunction_germ {g : M → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {N : Set M}
    (hN : IsClosed N)
    (hnd : ∀ x ∈ N, IsCriticalPoint (𝓡 3) g x → IsNondegenerateCriticalPoint (𝓡 3) g x) :
    ∃ f : M → ℝ, IsMorseFunction (𝓡 3) f ∧ ∀ x ∈ N, f =ᶠ[𝓝 x] g := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  set B := |R| + 1
  set g₁ : M → ℝ := fun x => 1 / 2 + (4 * B)⁻¹ * g x
  have hB : 0 < B := by positivity
  have hg₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₁ := contMDiff_const.add (contMDiff_const.mul hg)
  have hI : ∀ x, g₁ x ∈ Ioo (0 : ℝ) 1 := fun x => by
    have h1 : |g x| < B := by
      have := hR x trivial
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self R]
    have h2 := abs_lt.1 h1
    have h3 : (4 * B)⁻¹ * B = 1 / 4 := by field_simp
    have h4 : (0 : ℝ) < (4 * B)⁻¹ := by positivity
    constructor <;> simp only [g₁] <;> nlinarith
  have hnear : ∀ x ∈ N, ∀ᶠ y in 𝓝 x,
      IsCriticalPoint (𝓡 3) g₁ y → IsNondegenerateCriticalPoint (𝓡 3) g₁ y := by
    intro x hx
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => g q.2 :=
      hg.comp contMDiff_snd
    have hev := ((isOpen_setOf_critical_imp_nondegenerate (K := fun _ : ℝ => g) hF).mem_nhds
      (x := ((0 : ℝ), x)) (hnd x hx))
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hev]
      with y hy hc
    refine isNondegenerateCriticalPoint_affine (hy ?_) _ (inv_ne_zero (by positivity))
    exact (isCriticalPoint_affine_iff (hg.mdifferentiableAt (by simp)) _
      (inv_ne_zero (by positivity))).1 hc
  obtain ⟨f₁, hf₁, -, hf₁g⟩ := exists_isMorseFunction_eq_near hg₁ hN
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hnear fun x _ => hI x
  refine ⟨fun x => -(2 * B) + 4 * B * f₁ x, ⟨contMDiff_const.add (contMDiff_const.mul hf₁.1),
    fun x hx => isNondegenerateCriticalPoint_affine (hf₁.2 x
      ((isCriticalPoint_affine_iff (hf₁.1.mdifferentiableAt (by simp)) _ (by positivity)).1 hx))
      _ (by positivity)⟩, fun x hx => ?_⟩
  filter_upwards [hf₁g x hx] with y hy
  simp only [hy, g₁]
  field_simp
  ring

/-- **Every frame has a side.** -/
theorem IsFrame.exists_isSideOfGerm {g : M → ℝ} {Z : M → E3} {S A B : Set M} {w : M}
    (h : IsFrame g Z S A B w) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) : ∃ U, IsSideOfGerm g A B w U := by
  obtain ⟨f, hf, hfg⟩ := exists_isMorseFunction_germ hg (h.isClosed_low.union h.isClosed_high)
    h.nondegenerate
  obtain ⟨U, hU⟩ := h.exists_isFrameSide hf hfg
  exact ⟨U, f, hf, hfg, hU⟩

end FurtherTheory.FloerNaturality

end
