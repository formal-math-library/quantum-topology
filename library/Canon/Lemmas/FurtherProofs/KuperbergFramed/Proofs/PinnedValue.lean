/-
Framings joined by a pinned path have one value.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NamedReading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RotationPath

/-!
# Values of framings joined by a pinned path

A Heegaard diagram presents framings which behave in the same way near the base points and in a
disc off the circles. When two of them are joined by a path of such framings, the labels of the
crossings and the total rotations are the same, and the twists along every circle differ by an
integer. So Kuperberg's rule gives one endomorphism.

## Main results

* `IsLooseElement.eq_of_isPinnedHomotopic`: the endomorphisms of the two framings.
-/

open CategoryTheory MonoidalCategory Set Kuperberg Manifold Manifold3.KKT AdditionalLemmas.Hennings
open scoped ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C}
  [HopfObj H] {P : TypedIntegrals H L} {w w' : End (𝟙_ C)}

/-- **Framings joined by a pinned path** have one value. -/
theorem IsLooseElement.eq_of_isPinnedHomotopic (hF : IsLooseElement P o F h α β χ w)
    (hG : IsLooseElement P o G h α β χ w') (hFG : IsPinnedHomotopic o h α β χ F G) : w = w' := by
  obtain ⟨δ, hδ, K₀, hK₀, rfl, rfl, hp⟩ := hFG
  obtain ⟨hL, θl, ϑl, ψl, θu, ϑu, ψu, hc, hw⟩ := hF
  obtain ⟨-, θl', ϑl', ψl', θu', ϑu', ψu', hc', hw'⟩ := hG
  obtain ⟨K, hK, hK0, hK1, hKp⟩ : ∃ K : ℝ → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (Continuous fun q : (ℝ × M) × VecThree =>
        (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧ K 0 = K₀ 0 ∧ K 1 = K₀ 1 ∧
      ∀ t, IsFraming o (K t) ∧ IsSidePinned h (-1) α χ δ (K t) ∧ IsSidePinned h 1 β χ δ (K t) :=
    ⟨fun t => K₀ (projIcc 0 1 zero_le_one t), hK₀.comp ((((continuous_projIcc
      (h := zero_le_one (α := ℝ))).comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd), congrArg K₀ (projIcc_left _),
      congrArg K₀ (projIcc_right _), fun t => hp _⟩
  rw [← hK0] at hc
  rw [← hK1] at hc'
  have hsub : ∀ {q}, q ∈ {p | h p ≤ 0} ∩ {p | 0 ≤ h p} → h q = 0 := fun hq => le_antisymm hq.1 hq.2
  have hα0 : ∀ i z, h (α i z) = 0 := fun i z => hsub (hc.isHeegaardDiagram.lower_subset i ⟨z, rfl⟩)
  have hβ0 : ∀ i z, h (β i z) = 0 := fun i z => hsub (hc.isHeegaardDiagram.upper_subset i ⟨z, rfl⟩)
  -- the combing has no zeros on the way
  have hzero : ∀ q, h q = 0 → (∀ v, ‖v‖ ≤ 1 → χ v ≠ q) → ¬IsCombingZero (K 0) h q →
      ∀ t, ¬IsCombingZero (K t) h q := fun q hq hχ h0 t hz => by
    obtain ⟨i, hi⟩ := hc.regular q hq
    have hN : frameGradient (K t) h q 0 ≠ 0 := fun h1 => hi (by
      rw [frameGradient, mfderiv_eq_sum_frameGradient (K t), Fin.sum_univ_three, h1, hz.1, hz.2]
      simp)
    rcases hN.lt_or_gt with h1 | h1
    · rcases (hKp t).2.1.mem q hq hz (by linarith) with ⟨j, rfl⟩ | ⟨v, hv, hvq⟩
      exacts [h0 ((hKp 0).2.1.zero j).1, hχ v (norm_le_one_of_mem_startBall (.inr rfl) hv) hvq]
    · rcases (hKp t).2.2.mem q hq hz (by linarith) with ⟨j, rfl⟩ | ⟨v, hv, hvq⟩
      exacts [h0 ((hKp 0).2.2.zero j).1, hχ v (norm_le_one_of_mem_startBall (.inl rfl) hv) hvq]
  have hrot : ∀ {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}, IsCircleRotation (K 0) h c σ ϑ ψ θ ψ₀ →
      (∀ z, h (c z) = 0) → (∀ v, ‖v‖ ≤ 1 → ∀ z, χ v ≠ c z) → ∀ t, ∀ τ ∈ Ioo 0 (2 * π),
        ¬IsCombingZero (K t) h (c (Circle.exp τ)) := fun hr h0 hχ t τ hτ =>
    hzero _ (h0 _) (fun v hv => hχ v hv _) (fun h1 => by
      have h2 := (hr.2.2.2.1 τ hτ).2.2
      rw [h1.1, h1.2] at h2
      simp at h2) t
  have hlz : ∀ i t, ∀ τ ∈ Ioo 0 (2 * π), ¬IsCombingZero (K t) h (α i (Circle.exp τ)) := fun i =>
    let ⟨_, _, hr, _⟩ := hc.lower i
    hrot hr (hα0 i) fun v hv z => (hL.off v hv i z).1
  have huz : ∀ i t, ∀ τ ∈ Ioo 0 (2 * π), ¬IsCombingZero (K t) h (β i (Circle.exp τ)) := fun i =>
    let ⟨_, _, hr, _⟩ := hc.upper i
    hrot hr (hβ0 i) fun v hv z => (hL.off v hv i z).2
  have hlow := fun i =>
    let ⟨_, _, hr, hθ, _⟩ := hc.lower i
    let ⟨_, _, hr', hθ', _⟩ := hc'.lower i
    exists_rotation_path hK (fun t => (hKp t).1) hc.contMDiff (hα0 i) (hlz i) hδ
      (fun t τ hτ => (hKp t).2.1.leaves i τ hτ) hr hr' hθ hθ'
  have hupp := fun i =>
    let ⟨_, _, hr, hθ, _⟩ := hc.upper i
    let ⟨_, _, hr', hθ', _⟩ := hc'.upper i
    exists_rotation_path hK (fun t => (hKp t).1) hc.contMDiff (hβ0 i) (huz i) hδ
      (fun t τ hτ => (hKp t).2.2.leaves i τ hτ) hr hr' hθ hθ'
  obtain rfl : θl = θl' := funext fun i => (hlow i).1
  obtain rfl : θu = θu' := funext fun i => (hupp i).1
  choose k Ω Ψ hΩ using fun i => (hlow i).2
  choose m Ω' Ψ' hΩ' using fun i => (hupp i).2
  have hcl := hc.isHeegaardDiagram
  refine signScalar_left_cancel P (hw.eq_of_same hw' (a := k) (b := fun j => -m j)
    (fun i z i' z' hzz => ?_) (fun j z j' z' hzz => ?_) (fun i j s hs u hu hsu n h1 h2 => ?_)
    fun i j s hs u hu hsu => ?_)
  · obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (hcl.lower_disjoint hne) ⟨z, rfl⟩ ⟨z', hzz.symm⟩
    exact ⟨rfl, (hcl.lower_isEmbedding i).injective hzz⟩
  · obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hcl.upper_disjoint hne) ⟨z, rfl⟩ ⟨z', hzz.symm⟩
    exact ⟨rfl, (hcl.upper_isEmbedding j).injective hzz⟩
  · obtain ⟨⟨h3, -⟩, h4, h5, h6, -⟩ := hΩ i s hs
    obtain ⟨⟨h3', -⟩, h4', h5', h6', -⟩ := hΩ' j u hu
    obtain ⟨_, _, ⟨hr, _⟩, _⟩ := hc.lower i
    obtain ⟨_, _, ⟨hr', _⟩, _⟩ := hc.upper j
    rw [← h5, ← h5'] at h1 h2
    rw [← h6, ← h6']
    exact label_eq_of_path hc.contMDiff hr hr' (hα0 i) (hβ0 j) hsu (fun t => hlz i t s hs) h3 h3'
      (fun t => (h4 t).1) (fun t => (h4' t).1) h1 h2 1
  · obtain ⟨⟨-, h3⟩, h4, -, -, h5, h6⟩ := hΩ i s hs
    obtain ⟨⟨-, h3'⟩, h4', -, -, h5', h6'⟩ := hΩ' j u hu
    obtain ⟨z, hz⟩ := exists_int_forall_eq_add isPreconnected_univ h3.continuousOn h3'.continuousOn
      (fun t _ => (h4 t).2) (fun t _ => hsu ▸ (h4' t).2)
    have h7 := hz 0 (mem_univ _)
    have h8 := hz 1 (mem_univ _)
    push_cast
    linarith

end FurtherProofs.KuperbergFramed
