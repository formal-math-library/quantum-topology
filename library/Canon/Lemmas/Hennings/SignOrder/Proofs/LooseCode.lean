/-
The circles of a loosely presented framing have the classes of a smooth diagram.
-/
import Canon.Lemmas.Hennings.SignOrder.CrossingParity
import Canon.Lemmas.Hennings.SignOrder.Positive
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.AngleCrossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BaseArc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CrossingParameters
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LevelSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SameCircles

/-!
# The code of a loosely presented framing

The circles of a Heegaard diagram which presents a framing loosely cross transversally, but at its
base point a circle may have a corner. Smooth circles with the same images turn alike, and they have
the code which is read from the rotations and twists along the circles. The parity of the exponent
of the antipode is the sign of the crossing.

## Main definitions

* `AdditionalLemmas.SignOrder.paritySign n`: the sign `1` for an odd and `-1` for an even integer.

## Main results

* `AdditionalLemmas.SignOrder.hasSmoothCode_of_isReading`: the code of a loosely presented framing.
-/

open Set Kuperberg Manifold3 FurtherProofs.KuperbergFramed
open scoped Manifold ContDiff Real

namespace AdditionalLemmas.SignOrder

/-- The sign of a crossing whose rotations have the integral part `n`. -/
def paritySign (n : ℤ) : ℤˣ := if Even n then -1 else 1

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g c : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {lower upper : Fin g → List (Fin c)} {n t : Fin c → ℤ}

/-- **The code of a loosely presented framing.** Its circles turn like the circles of a smooth
diagram with the lists of a reading. -/
theorem hasSmoothCode_of_isReading (hp : IsLooselyPresented o F h α β χ)
    (hC : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu)
    (hr : IsReading α β ϑl ψl ϑu ψu lower upper n t) :
    HasSmoothCode o {p | h p ≤ 0} {p | 0 ≤ h p} α β lower upper fun x => paritySign (n x) := by
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hr
  have hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    rw [frameGradient, h0] at hi
    exact hi rfl
  have hD := hC.isHeegaardDiagram
  have := hD.isHeegaardSplitting.compactSpace
  obtain ⟨S, _, _, _, -, ι, hι⟩ :=
    exists_isSurfaceComplexStructure o hC.contMDiff hreg hD.isHeegaardSplitting
  obtain ⟨δ, hδ, hδ4, hδx⟩ : ∃ δ > 0, δ ≤ π / 4 ∧
      ∀ x, s x ∈ Ioo δ (2 * π - δ) ∧ u x ∈ Ioo δ (2 * π - δ) := by
    obtain ⟨δ, hδ, hδx⟩ := exists_pos_forall_mem_Ioo (fun x => (hx x).1) fun x => (hx x).2.1
    refine ⟨min δ (π / 4), lt_min hδ (by positivity), min_le_right _ _, fun x => ?_⟩
    have h1 := min_le_left δ (π / 4)
    exact ⟨Ioo_subset_Ioo h1 (by linarith) (hδx x).1, Ioo_subset_Ioo h1 (by linarith) (hδx x).2⟩
  obtain ⟨G₁, Θ₁, -, hΘ₁⟩ := hp.lower
  obtain ⟨G₂, Θ₂, -, hΘ₂⟩ := hp.upper
  have hα : ∀ i, ∃ ψ₀, IsCircleRotation F h (α i) (-1) (ϑl i) (ψl i) (θl i) ψ₀ := fun i => by
    obtain ⟨ψ₀, -, h1, -⟩ := hC.lower i
    exact ⟨ψ₀, h1⟩
  have hβ : ∀ j, ∃ ψ₀, IsCircleRotation F h (β j) 1 (ϑu j) (ψu j) (θu j) ψ₀ := fun j => by
    obtain ⟨ψ₀, -, h1, -⟩ := hC.upper j
    exact ⟨ψ₀, h1⟩
  choose a ha har haα using fun i => exists_isSmoothEmbedding_of_isFan hΘ₁ (by norm_num)
    hC.contMDiff hreg i (hD.lower_isEmbedding i).injective (hα i).choose_spec.1
    (fun s hs => mfderiv_ne_zero_of_isCircleRotation (hα i).choose_spec hs) hδ
  choose b hb hbr hbβ using fun j => exists_isSmoothEmbedding_of_isFan hΘ₂ (by norm_num)
    hC.contMDiff hreg j (hD.upper_isEmbedding j).injective (hβ j).choose_spec.1
    (fun s hs => mfderiv_ne_zero_of_isCircleRotation (hβ j).choose_spec hs) hδ
  have hax : ∀ x, a (i x) (Circle.exp (s x)) = α (i x) (Circle.exp (s x)) := fun x =>
    haα (i x) _ (le_abs_arg_exp (hδx x).1 hδ)
  have hbx : ∀ x, b (j x) (Circle.exp (u x)) = β (j x) (Circle.exp (u x)) := fun x =>
    hbβ (j x) _ (le_abs_arg_exp (hδx x).2 hδ)
  refine ⟨⟨S, inferInstance, inferInstance, inferInstance, ι, hι⟩, a, b, ha, hb, fun i => ?_,
    fun j => ?_, ?_, i, j, s, u, fun x => ⟨(hx x).1, (hx x).2.1⟩, fun x => ?_,
    fun x y hxy => hinj x y ?_, fun i₀ j₀ z w hzw => ?_, hlow, hupp⟩
  · exact .of_range_eq hδ4 (hD.lower_isEmbedding i)
      (fun z => hD.lower_subset i (mem_range_self z)) (ha i).isEmbedding (har i) (haα i)
  · exact .of_range_eq hδ4 (hD.upper_isEmbedding j)
      (fun z => hD.upper_subset j (mem_range_self z)) (hb j).isEmbedding (hbr j) (hbβ j)
  · exact (isHeegaardDiagram_of_range_eq (isHeegaardDiagram_of_range_eq hD (.refl _)
      (fun j => (hb j).isEmbedding) hbr).symm (.refl _) (fun i => (ha i).isEmbedding) har).symm
  · -- the crossing and its sign
    obtain ⟨hs, hu, hαβ, hn₁, hn₂, -⟩ := hx x
    have hva : frameVelocity F (a (i x)) (s x) = frameVelocity F (α (i x)) (s x) :=
      frameVelocity_congr ((isOpen_Ioo.eventually_mem (hδx x).1).mono fun s' hs' =>
        haα _ _ (le_abs_arg_exp hs' hδ)) rfl
    have hvb : frameVelocity F (b (j x)) (u x) = frameVelocity F (β (j x)) (u x) :=
      frameVelocity_congr ((isOpen_Ioo.eventually_mem (hδx x).2).mono fun s' hs' =>
        hbβ _ _ (le_abs_arg_exp hs' hδ)) rfl
    have h1 := (hα (i x)).choose_spec.2.2.2.1 _ hs
    have h2 := (hβ (j x)).choose_spec.2.2.2.1 _ hu
    rw [← hva, ← hax] at h1
    rw [← hvb, ← hbx] at h2
    obtain ⟨ε, hε⟩ := exists_isHeegaardCrossing_of_isAngle (F := F) (h := h) hι (ha _) (hb _)
      (har _ ▸ hD.lower_subset _) (hbr _ ▸ hD.upper_subset _) (by rw [hax, hbx, hαβ]) h1.1 h2.1
      fun m hm => by
        rw [← hm] at hn₁ hn₂
        have h3 : n x < m := by exact_mod_cast hn₁
        have h4 : m < n x + 1 := by exact_mod_cast hn₂
        omega
    have hsm : ∀ {c : Circle → M}, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c →
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s) := fun {c} hc =>
      hc.contMDiff.comp (contMDiff_circleExp.of_le le_top)
    rwa [crossing_sign_of_lt hC.isFraming hC.contMDiff (hsm (ha _)) (hsm (hb _)) hε h1.1 h2.1 h1.2
      hn₁ hn₂] at hε
  · rw [← hax, ← hax, hxy]
  · obtain ⟨z₁, hz₁⟩ := (har i₀).le (mem_range_self z)
    obtain ⟨z₂, hz₂⟩ := (hbr j₀).le (mem_range_self w)
    obtain ⟨x, hx₁⟩ := hall i₀ j₀ z₁ z₂ (hz₁.trans (hzw.trans hz₂.symm))
    exact ⟨x, (hax x).trans (hx₁.trans hz₁)⟩

end AdditionalLemmas.SignOrder
