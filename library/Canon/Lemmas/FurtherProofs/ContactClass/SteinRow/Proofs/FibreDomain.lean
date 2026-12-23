/-
The pairings of the fibre domain with the generators of a wound diagram.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageTuples
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CanonicalPairing
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameReflection
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.FibreEuler
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreMeans

/-!
# The fibre domain of a wound diagram

On the surface of a book the closed page is a periodic domain of the wound diagram.  Its Euler
measure is three halves of the Euler characteristic of the surface, since the page of the parallel
and the middle page cut the surface into two parts that are reflected onto each other.  With the
point measures this gives the values of the first Chern classes of the generators on it.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_hasChernPairing`: the value of the class of
  a generator.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasChernPairing_fibre`: the generators over the
  least one.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_le_hasChernPairing`: a lower bound for all
  generators of one bump.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasChernPairing_fibre_of_hasChernValue`,
  `hasChernPairing_fibre_canonicalClass`: the other structures and the canonical class.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)} {n : ℕ} {b : B.Surface → ℝ} {f : B.Surface → ℤ}

/-- **The Euler measure of the fibre function** of a frame. -/
theorem IsFrame.eulerMeasure_fibre (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift n) b f) :
    eulerMeasure (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) f = -3 * B.number := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  obtain ⟨r, h1, h2, hr⟩ := B.exists_reflection hρ B.isUpperBands.angle_mem hAρ
  rw [← hF.s₀_eq] at h2 hr
  have e := hσ.two_mul_eulerMeasure hA r h1 h2 hr
  rw [B.isOfType.eulerCharacteristic_eq_of_punctured] at e
  rw [h.eulerMeasure_eq (hσ.isFibreFunction_zero hA) hA (F.isWoundProfile_bumpShift n)
    (by norm_num) fun t ht => bumpShift_eq_zero n ht]
  push_cast at e
  linarith

/-- **The pairing of the fibre function** with the class of a generator. -/
theorem IsFrame.exists_hasChernPairing (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift n) b f) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)))
    {τ : Fin (B.number + 1) → Circle}
    (hτ : IsCrossingTuple (range ∘ F.lower) (F.wound (bumpShift n)) τ)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z)
      (fun j => B.placed (F.wound (bumpShift n) j (τ j))) s) :
    ∃ k : ℤ, HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
        (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i)
        (extend B.placed (fun p => f p - f z) 0) s k ∧
      (k : ℚ) = -3 * B.number + 2 * ∑ j, pointMeasureAt (range ∘ F.lower)
        (range ∘ F.wound (bumpShift n)) f (F.wound (bumpShift n) j (τ j)) - 2 * f z := by
  obtain ⟨e₀, hxl⟩ := hτ
  set x := fun j => F.wound (bumpShift n) j (τ j) with hxd
  have hx : ∀ j, x j ∈ range (F.wound (bumpShift n) j) := fun j => mem_range_self (τ j)
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hg := F.isWoundProfile_bumpShift n
  have hD := hF.isComplexHeegaardDiagram hz
  have hC := hD.complexStructure
  have ha := F.isCurveFamily_lower
  have hb := F.isCurveFamily_wound hg.isShift
  have hab := hg.crosses_lower
  have hsm : ∀ {c : Circle → B.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    hc.contMDiff.comp contMDiff_circleExp
  have hsa := fun i => hsm (F.lower_isSmoothEmbedding i)
  have hsb := fun i => hsm (F.isSmoothEmbedding_wound hg.isShift i)
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame (-S.result.orientation)
  have hcs := SpinClass.isGeneratorSpinClass_comp_perm e₀.symm hs
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hcs
  obtain ⟨k, hk, hke⟩ := SpinPairing.exists_hasChernPairing_tuple (n := B.number + 1)
    hD.isPointed he ho hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq ha hb hab
    hsa hsb hw e₀.symm (x := x ∘ e₀.symm) (fun j => by simpa using hxl (e₀.symm j))
    (fun j => hx (e₀.symm j)) hv hball
    (h.isPeriodicDomain hA z)
  have hconst := fun R (hR : R ∈ regions (range ∘ F.lower) (range ∘ F.wound (bumpShift n))) t
    (ht : t ∈ R) => eq_regionValue_of_isSplit (a := F.lower) (b := F.wound (bumpShift n))
      (by simpa using h.isSplit hA 0) hR ht
  have e1 := eulerMeasure_add_const ha hb hab hsa hsb hconst (-f z)
  have e2 : ∀ j, pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
      (fun p => f p + -f z) (x j) = pointMeasureAt (range ∘ F.lower)
        (range ∘ F.wound (bumpShift n)) f (x j) + (-f z : ℤ) := fun j =>
    pointMeasureAt_add_const f (-f z) (MOV.exists_isCrossingChart_of_crosses ha hb hab
      ⟨mem_iUnion.2 ⟨_, hxl j⟩, mem_iUnion.2 ⟨_, hx j⟩⟩)
  have e3 : ∑ j, pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
      (fun p => f p - f z) ((x ∘ e₀.symm) j) = ∑ j, pointMeasureAt (range ∘ F.lower)
        (range ∘ F.wound (bumpShift n)) f (x j) - (B.number + 1) * f z := by
    rw [← Equiv.sum_comp e₀]
    simp [sub_eq_add_neg, e2, Finset.sum_add_distrib]
  rw [B.isOfType.eulerCharacteristic_eq_of_punctured, hF.eulerMeasure_fibre hρ hA hAρ h] at e1
  simp only [← sub_eq_add_neg] at e1
  refine ⟨k, hk, (hke.trans (congrArg₂ (fun u v => u + 2 * v) e1 e3)).trans ?_⟩
  push_cast
  ring

/-- **The pairing with the generators over the least one** with `k` full turns. -/
theorem IsFrame.hasChernPairing_fibre (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift n) b f) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)))
    {c : Fin (B.number + 1) → Circle} (hc : IsLeastTuple F A c) {k : ℕ} (hk : k < n)
    {τ : Fin (B.number + 1) → Circle} (hτ : τ = F.fallTuple n c k ∨ τ = F.returnTuple n c k)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z)
      (fun j => B.placed (F.wound (bumpShift n) j (τ j))) s) :
    HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i)
      (extend B.placed (fun p => f p - f z) 0) s (2 - B.number - 2 * k - 2 * f z) := by
  obtain ⟨m, hm, he⟩ := hF.exists_hasChernPairing hρ hA hAρ h hz
    (F.isCrossingTuple_wound_iff.2 (Or.inl ⟨c, k, hc.isCrossingTuple, hk, hτ⟩)) hs
  rw [h.sum_pointMeasureAt hA (hF.s₀_eq ▸ B.isUpperBands.angle_mem.2.le) hc hk hτ] at he
  have hm' : m = 2 - B.number - 2 * k - 2 * f z := by
    have : (m : ℚ) = (2 - B.number - 2 * k - 2 * f z : ℤ) := by
      rw [he]
      push_cast
      ring
    exact_mod_cast this
  exact hm' ▸ hm

/-- **With one bump every generator pairs at least so much.** -/
theorem IsFrame.exists_le_hasChernPairing
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift 1) b f) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift 1)))
    {τ : Fin (B.number + 1) → Circle}
    (hτ : IsCrossingTuple (range ∘ F.lower) (F.wound (bumpShift 1)) τ)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift 1) i) (B.placed z)
      (fun j => B.placed (F.wound (bumpShift 1) j (τ j))) s) :
    ∃ k ≥ 2 - B.number - 2 * f z, HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift 1) i)
      (extend B.placed (fun p => f p - f z) 0) s k := by
  obtain ⟨k, hk, he⟩ := hF.exists_hasChernPairing hρ hA hAρ h hz hτ hs
  obtain ⟨e, hτ⟩ := hτ
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h.one_le_pointMeasureAt hA (hτ j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  have h2 : ((2 - B.number - 2 * f z : ℤ) : ℚ) ≤ k := by
    push_cast
    linarith
  exact ⟨k, by exact_mod_cast h2, hk⟩

/-- **The pairing of the fibre function** with a structure is the value of its first Chern class on
the fibre. -/
theorem IsFrame.hasChernPairing_fibre_of_hasChernValue (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift n) b f) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)))
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier} {k : ℤ}
    (hs : MonopoleFloer.HasChernValue (-S.result.orientation) s S.fibration k) :
    HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i)
      (extend B.placed (fun p => f p - f z) 0) s k := by
  have hD := hF.isComplexHeegaardDiagram hz
  have hι := hD.complexStructure
  set P : B.Surface → ℤ := fun p => f p - f z with hP
  have himg := Diag.isPeriodicDomain_image hι.isEmbedding (φ := extend B.placed P 0)
    (by rw [show extend B.placed P 0 ∘ B.placed = P from
      funext fun x => hι.isEmbedding.injective.extend_apply P 0 x]; exact h.isPeriodicDomain hA z)
  rw [image_univ, hι.range_eq, ← circleSet_comp, ← circleSet_comp] at himg
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame (-S.result.orientation)
  obtain ⟨θ, hθ⟩ := Orientation.exists_isDual_of_isPeriodicDomain (-S.result.orientation)
    hD.isPointed himg
  obtain ⟨k', hk⟩ := SpinAdmissible.exists_hasChernPairing (-S.result.orientation) he ho
    (θ := fun y => (θ y : ℂ)) (continuous_subtype_val.comp θ.continuous)
    (fun y => Circle.norm_coe _) hθ s
  refine B.eq_of_hasChernPairing hF hAρ hz (a := fun p => coreLevel (2 * π) (A p))
    (continuousOn_coreLevel.comp A.continuous.continuousOn fun p hp h1 => ?_) h.continuousOn
    (fun p => exp_coreLevel _ _) h.exp_eq (m := 2 - f z) (fun p => ?_) (sub_self _) hk hs ▸ hk
  · exact hp ((hA.eq_one_iff p).1 h1)
  · rw [hP, Int.cast_sub, sub_mul, h.mul_eq]
    push_cast
    ring

/-- **The canonical class** takes the Euler characteristic of the fibre. -/
theorem IsFrame.hasChernPairing_fibre_canonicalClass (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift n) b f) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) :
    HasChernPairing (-S.result.orientation) B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i)
      (extend B.placed (fun p => f p - f z) 0) S.canonicalClass (2 - B.number) := by
  obtain ⟨g, hg, hgS⟩ := B.exists_isOfType_fibration
  exact (by omega : (2 - 2 * g : ℤ) = 2 - B.number) ▸ hF.hasChernPairing_fibre_of_hasChernValue hA
    hAρ h hz (hasChernValue_canonicalClass S hgS)

end FurtherProofs.ContactClass.BookFrame

end
