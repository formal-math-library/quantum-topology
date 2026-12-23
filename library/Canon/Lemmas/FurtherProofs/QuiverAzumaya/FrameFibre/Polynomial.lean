/-
The Hilbert function of the invariants of the fibre over all frames is polynomial on diagonals.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Words
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameRegular
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.HilbertFunction
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.WordWeight

/-!
# The invariants over all frames in the direction of two new arrows

In the fibre over all frames of a stable point the words from the start of the arrow into `v₀` to
the end of another new arrow generate the invariants of high degrees.  They commute up to factors
and smaller words, so the dimension of the invariants is a polynomial for large degrees when the
degrees in these two arrows grow together.

## Main results

* `FurtherProofs.QuiverAzumaya.killedPart_add_eq`: elements that generate a degree of a graded
  algebra generate the part of a left ideal that is killed by elements commuting with them.
* `FurtherProofs.QuiverAzumaya.IsFrameFibre.exists_polynomial`: the dimensions of the invariants.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya
open MvPolynomial (C)

namespace FurtherProofs.QuiverAzumaya

section Killed

variable {κ ι B : Type} [Ring B] [Algebra ℂ B] [DecidableEq (κ → ℤ)] {𝒜 : (κ → ℤ) → Submodule ℂ B}
  [GradedAlgebra 𝒜]

/-- Let `t` be regular and of some degree, let `S` consist of elements of degree zero that commute
with elements `c p` of one degree, and let the `c p` generate a degree.  If maps onto the algebra
that commute with `S` have sections that do, then the `c p` also generate this degree of the part of
the left ideal of `t` that `S` kills. -/
theorem killedPart_add_eq {t : B} {τ : κ → ℤ} (ht : t ∈ 𝒜 τ) (hreg : ∃ z, t * z * t = t) {S : Set B}
    (hS : ∀ σ ∈ S, σ ∈ 𝒜 0) {c : ι → B} {ε g : κ → ℤ} (hc : ∀ p, c p ∈ 𝒜 ε)
    (hcS : ∀ σ ∈ S, ∀ p, Commute σ (c p))
    (hgen : 𝒜 (ε + g) ≤ ⨆ p, LinearMap.range (LinearMap.mulLeft ℂ (c p)))
    (hsec : ∀ π : (ι →₀ B) × B →ₗ[ℂ] B, Function.Surjective π →
      (∀ σ ∈ S, ∀ m, π (σ • m) = σ * π m) → ∃ s : B →+ (ι →₀ B) × B, (∀ b, π (s b) = b) ∧
        ∀ σ ∈ S, ∀ b, s (σ * b) = σ • s b) :
    killedPart 𝒜 t S (ε + g) = ⨆ p, (killedPart 𝒜 t S g).map (LinearMap.mulLeft ℂ (c p)) := by
  let e := GradedAlgebra.proj 𝒜
  have he : ∀ {a i}, a ∈ 𝒜 i → e i a = a := fun h => DirectSum.decompose_of_mem_same 𝒜 h
  have hee : ∀ i a, e i a ∈ 𝒜 i := fun i a => SetLike.coe_mem _
  have he₀ : ∀ {σ} (_ : σ ∈ 𝒜 0) i b, e i (σ * b) = σ * e i b := fun h i b =>
    DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 h
  have hec : ∀ p b, e (ε + g) (c p * b) = c p * e g b := fun p b =>
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (hc p)
  -- an idempotent of degree zero that generates the left ideal
  obtain ⟨z, hz⟩ : ∃ z ∈ 𝒜 (-τ), t * z * t = t := by
    obtain ⟨z, hz⟩ := hreg
    refine ⟨e (-τ) z, hee _ _, ?_⟩
    have h₁ : e (τ + -τ) (t * z) = t * e (-τ) z := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 ht
    have h₂ : e (τ + -τ + τ) (t * z * t) = e (τ + -τ) (t * z) * t :=
      DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 ht
    rwa [neg_add_cancel_right, hz, he ht, h₁, eq_comm] at h₂
  refine le_antisymm (fun w hw => ?_) (iSup_le fun p =>
    Submodule.map_le_iff_le_comap.2 fun w hw => ?_)
  · -- the map that writes an element of this degree by the generators
    let π : (ι →₀ B) × B →ₗ[ℂ] B := LinearMap.coprod
      (Finsupp.lsum ℂ fun p => (LinearMap.mulLeft ℂ (c p)).comp (e g)) (LinearMap.id - e (ε + g))
    have hπ : ∀ b b', π (b, b') = (b.sum fun p b => c p * e g b) + (b' - e (ε + g) b') :=
      fun _ _ => rfl
    have hgen' : 𝒜 (ε + g) ≤ LinearMap.range (Finsupp.lsum ℂ fun p => LinearMap.mulLeft ℂ (c p)) :=
      hgen.trans (iSup_le fun p => by
        rintro _ ⟨b, rfl⟩
        exact ⟨Finsupp.single p b, Finsupp.lsum_single ..⟩)
    obtain ⟨s, hs, hsS⟩ := hsec π (fun w => by
      obtain ⟨b, hb⟩ := hgen' (hee (ε + g) w)
      refine ⟨(b, w), ?_⟩
      rw [hπ, ← add_sub_assoc, add_sub_right_comm, add_eq_right, sub_eq_zero,
        ← he (hee (ε + g) w), ← hb, Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => (hec p _).symm) fun σ hσ m => by
        rw [← Prod.mk.eta (p := m), Prod.smul_mk, hπ, hπ, smul_eq_mul, he₀ (hS σ hσ), mul_add,
          mul_sub, Finsupp.sum_smul_index' fun p => by rw [map_zero, mul_zero], Finsupp.sum,
          Finsupp.sum, Finset.mul_sum]
        refine congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
        rw [smul_eq_mul, he₀ (hS σ hσ), ← mul_assoc, ← (hcS σ hσ p).eq, mul_assoc]
    obtain ⟨hw₁, hw₂, hw₃⟩ := hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw₂
    rw [smul_eq_mul] at hw₁ hw₃ ⊢
    obtain ⟨b, b', hb⟩ : ∃ b b', s (r * t) = (b, b') := ⟨_, _, rfl⟩
    have hσ : ∀ σ ∈ S, ∀ p, σ * b p = 0 := fun σ hσ p => by
      have := hsS σ hσ (r * t)
      rw [hw₃ σ hσ, map_zero, hb] at this
      exact (congrFun (congrArg (fun m : (ι →₀ B) × B => ⇑m.1) this) p).symm
    have h := hs (r * t)
    rw [hb, hπ] at h
    have h' : r * t = b.sum fun p b => c p * e g b := by
      have := congrArg (e (ε + g)) h
      rw [map_add, map_sub, he (hee _ b'), sub_self, add_zero, he hw₁] at this
      rw [← this, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => he (SetLike.mul_mem_graded (hc p) (hee g _))
    have h'' : r * t = b.sum fun p b => c p * (e g b * z * t) := by
      have : r * t = r * t * (z * t) := by rw [mul_assoc, ← mul_assoc t, hz.2]
      rw [this, h', Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      simp only [mul_assoc]
    rw [h'']
    refine sum_mem fun p _ => Submodule.mem_iSup_of_mem p ⟨e g (b p) * z * t, ⟨?_, ?_, ?_⟩, rfl⟩
    · have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hee g (b p)) hz.1) ht
      rwa [neg_add_cancel_right] at this
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)
    · intro σ h
      rw [← mul_assoc, ← mul_assoc, ← he₀ (hS σ h), hσ σ h, map_zero, zero_mul, zero_mul]
  · obtain ⟨hw₁, hw₂, hw₃⟩ := hw
    refine ⟨SetLike.mul_mem_graded (hc p) hw₁, Submodule.smul_mem _ (c p) hw₂, fun σ hσ => ?_⟩
    rw [LinearMap.mulLeft_apply, ← mul_assoc, (hcS σ hσ p).eq, mul_assoc, hw₃ σ hσ, mul_zero]

end Killed

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {ξ : Q.I₀ → ℂˣ}

/-- **The dimensions of the invariants** are a polynomial when the degrees in the arrow into `v₀`
and in another new arrow grow together. -/
theorem IsFrameFibre.exists_polynomial (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)
    (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) (hs : FramedCoordinateRing.IsStablePoint 0 x)
    (i : Σ v, Fin (d v)) (a : Frame d → ℕ) :
    ∃ (P : Polynomial ℂ) (N : ℕ), ∀ m ≥ N, ∀ a' : Frame d → ℕ,
      a' none = a none + m → a' (some i) = a (some i) + m → (∀ k ≠ i, a' (some k) = a (some k)) →
        (Module.finrank ℂ (frameInvariants ℓ 𝒜 j ξ a') : ℂ) = P.eval (m : ℂ) := by
  let W := List ((frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁)
  let ε : Frame d → ℤ := Pi.single (some i) 1 + Pi.single none 1
  have hε₀ : ε none = 1 := by simp [ε]
  have hε₁ : ε (some i) = 1 := by simp [ε]
  let g₀ : Frame d → ℤ := fun c => a c - (frameSize d v₀ c * (ℓ - 1 : ℕ) : ℤ)
  let S : Set B := {σ | ∃ v i k, σ = j
      (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀) (Sum.inl v)
        i k) - algebraMap ℂ B (if i = k then (frameScalar v₀ q ξ v : ℂ) else 0)}
  have hS : ∀ σ ∈ S, σ ∈ 𝒜 0 := by
    rintro _ ⟨v, i, k, rfl⟩
    exact sub_mem (h.momentMap_mem _ i k) (SetLike.algebraMap_mem_graded 𝒜 _)
  let t := j (lowestMonomial _ (frame d v₀) q ℓ)
  let H : ℕ → Submodule ℂ B := fun m => killedPart 𝒜 t S (m • ε + g₀)
  have hH : ∀ m, FiniteDimensional ℂ (H m) := fun m => by
    have := h.isFibre.finiteDimensional h.gen_mem h.X_mem (m • ε + g₀)
    exact Submodule.finiteDimensional_of_le (S₂ := 𝒜 (m • ε + g₀)) fun w hw => hw.1
  -- the words generate the invariants
  have hgen : ∀ m ≥ 2 * (frameSize d v₀ none + frameSize d v₀ (some i)) * (ℓ - 1), H (m + 1) =
      ⨆ p, (H m).map (LinearMap.mulLeft ℂ (framePath q j i p)) := fun m hm => by
    change killedPart 𝒜 t S ((m + 1) • ε + g₀) = _
    rw [succ_nsmul', add_assoc]
    refine killedPart_add_eq h.lowestMonomial_mem (h.exists_mul_lowestMonomial_mul hx) hS
      (h.framePath_mem i) ?_ (h.le_iSup_range hs i ?_ ?_) fun π hπ hπS => ?_
    · rintro _ ⟨v, l, k, rfl⟩ p
      exact (commute_framePath i p v l k).sub_left (Algebra.commutes _ _)
    · have : (2 * frameSize d v₀ none * (ℓ - 1 : ℕ) : ℤ) ≤ m := by
        exact_mod_cast le_trans (by gcongr; omega) hm
      simp only [Pi.add_apply, Pi.smul_apply, hε₀, g₀, nsmul_one]
      linarith [Int.natCast_nonneg (a none)]
    · have : (2 * frameSize d v₀ (some i) * (ℓ - 1 : ℕ) : ℤ) ≤ m := by
        exact_mod_cast le_trans (by gcongr; omega) hm
      simp only [Pi.add_apply, Pi.smul_apply, hε₁, g₀, nsmul_one]
      linarith [Int.natCast_nonneg (a (some i))]
    · have hsc := h.isFibre.algebraMap_algebraMap
      have hsub : ∀ (b : B) (c : ℂ) (w : (W →₀ B) × B),
          (b - algebraMap ℂ B c) • w = b • w - c • w := fun b c w =>
        (sub_smul b _ w).trans (congrArg _ (algebraMap_smul B c w))
      let D := DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)
      let := Module.compHom ((W →₀ B) × B) j.toRingHom
      have hD : ∀ (a : D) (w : (W →₀ B) × B), a • w = j a • w := fun _ _ => rfl
      have hDc : ∀ (c : ℂ) (w : (W →₀ B) × B), algebraMap ℂ D c • w = c • w := fun c w => by
        rw [hD, AlgHom.commutes, algebraMap_smul]
      obtain ⟨s, hs, hsc', hsμ⟩ := exists_section_of_frames (M := (W →₀ B) × B) hx hs h.isFibre
        h.old h.isFramePoint.down (fun v i k w => by
          rw [hDc, hD, h.isFibre.frobenius, h.moment]
          refine (congrArg (fun c => algebraMap _ B (C c) • w) (apply_momentMap hx v i k)).trans ?_
          exact (congrArg (· • w) (hsc _)).trans (algebraMap_smul B _ w))
        π.toAddMonoidHom hπ (fun c w => by
          rw [hDc]
          exact map_smul π c w) fun v i k w => by
          have := hπS _ ⟨v, i, k, rfl⟩ w
          rw [hsub, map_sub, π.map_smul, sub_mul, ← Algebra.smul_def, sub_left_inj] at this
          exact this
      refine ⟨s, hs, ?_⟩
      rintro _ ⟨v, l, k, rfl⟩ b
      rw [sub_mul, map_sub, hsμ, hD, hsub, ← Algebra.smul_def, hsc', hDc]
  obtain ⟨w, hw, hfin, hcomm⟩ := exists_wordWeight q (Q := frameQuiver d v₀) (d := frameDim d v₀)
    (x := ⟨.inr none, (0 : Fin 1)⟩) rfl ⟨.inr (some i), (0 : Fin 1)⟩
  obtain ⟨P, N, hP⟩ := exists_polynomial_finrank H
    (fun p => LinearMap.mulLeft ℂ (framePath q j i p)) w hw hfin (fun p p' => by
      obtain ⟨s, hs0, hs⟩ := hcomm p p'
      have := Submodule.mem_map_of_mem (f := ((Algebra.lmul ℂ B).comp j).toLinearMap) hs
      rw [Submodule.map_span, AlgHom.toLinearMap_apply, map_sub, map_smul, map_mul, map_mul] at this
      refine ⟨s, hs0, Submodule.span_mono ?_ this⟩
      rintro _ ⟨_, ⟨r, r', h, rfl⟩, rfl⟩
      exact ⟨r, r', h, map_mul ((Algebra.lmul ℂ B).comp j) _ _⟩) hgen
  refine ⟨P, N, fun m hm a' h₀ h₁ h₂ => ?_⟩
  have e : (fun c => a' c - (frameSize d v₀ c * (ℓ - 1 : ℕ) : ℤ)) = m • ε + g₀ := by
    funext c
    rcases c with _ | k
    · simp [hε₀, g₀, h₀]
      ring
    · by_cases hk : k = i
      · subst hk
        simp [hε₁, g₀, h₁]
        ring
      · simp [ε, hk, g₀, h₂ k hk]
  rw [← hP m hm, frameInvariants, e]

end FurtherProofs.QuiverAzumaya

end
