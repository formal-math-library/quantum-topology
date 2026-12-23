/-
The signs of solutions with insertions on manifolds with a common long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ExchangedInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Gluing

/-!
# Signs and the exchange of halves

Let manifolds be made up of a left half and a right half with a common long neck, and let
approximate solutions with insertions on them be gauge equivalent to given connections on the
halves.  If the gauge transformations fit together on the necks up to sign, the sign of each
approximate solution is the product of a sign which only depends on the left half and one which only
depends on the right half.

## Main result

* `FurtherProofs.PropertyP.IsNeckFamily.exists_complexSign_eq_mul_of_gauge`: the signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] {q : G → ℍ[ℝ]}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype G] {κ κ' : Type*}
  {X : κ → κ' → Type*} [∀ a b, TopologicalSpace (X a b)] [∀ a b, ChartedSpace H (X a b)]
  [∀ a b, IsManifold I ∞ (X a b)] [∀ a b, MeasurableSpace (X a b)] [∀ a b, BorelSpace (X a b)]
  [∀ a b, BoundarylessManifold I (X a b)] [∀ a b, SigmaCompactSpace (X a b)]
  [∀ a b, T2Space (X a b)] [∀ a b, MulAction G (X a b)]
  {L : κ → Type*} [∀ a, TopologicalSpace (L a)] [∀ a, ChartedSpace H (L a)]
  [∀ a, IsManifold I ∞ (L a)] [∀ a, MeasurableSpace (L a)] [∀ a, BorelSpace (L a)]
  [∀ a, BoundarylessManifold I (L a)] [∀ a, SigmaCompactSpace (L a)]
  [∀ a, T2Space (L a)] [∀ a, MulAction G (L a)]
  {R : κ' → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace H (R b)]
  [∀ b, IsManifold I ∞ (R b)] [∀ b, MeasurableSpace (R b)] [∀ b, BorelSpace (R b)]
  [∀ b, BoundarylessManifold I (R b)] [∀ b, SigmaCompactSpace (R b)]
  [∀ b, T2Space (R b)] [∀ b, MulAction G (R b)]
  {e : ∀ a b, Fin 4 → (x : X a b) → TangentSpace I x}
  {he : ∀ a b, IsLocalFrameOn I E ∞ (e a b) univ}
  {e' : ∀ a, Fin 4 → (x : L a) → TangentSpace I x} {he' : ∀ a, IsLocalFrameOn I E ∞ (e' a) univ}
  {e'' : ∀ b, Fin 4 → (x : R b) → TangentSpace I x}
  {he'' : ∀ b, IsLocalFrameOn I E ∞ (e'' b) univ}
  {i : ∀ a b, OpenPartialHomeomorph (L a) (X a b)} {k : ∀ a b, OpenPartialHomeomorph (R b) (X a b)}
  {s : ∀ a, L a → ℝ} {s' : ∀ b, R b → ℝ} {σ : ∀ a b, X a b → ℝ} {N : Type*} {Θ : ∀ a, ℝ × N → L a}
  {Ξ : ∀ b, ℝ × N → R b} {T : ℝ} {P : ∀ a b, Perturbation (I := I) (e a b) q}
  {P₁ : ∀ a, Perturbation (I := I) (e' a) q} {P₂ : ∀ b, Perturbation (I := I) (e'' b) q}
  {A : ∀ a b, Fin 4 → X a b → ℍ[ℝ]} {B₁ : ∀ a, Fin 4 → L a → ℍ[ℝ]} {B₂ : ∀ b, Fin 4 → R b → ℍ[ℝ]}
  {U : ∀ a, κ' → L a → ℍ[ℝ]} {V : κ → ∀ b, R b → ℍ[ℝ]}
  {τ : ∀ a b, X a b → ℝ} {z : ∀ a b, X a b → ℍ[ℝ]} {z₁ : ∀ a, L a → ℍ[ℝ]} {z₂ : ∀ b, R b → ℍ[ℝ]}
  {ι₁ : κ → Type*} [∀ a, Fintype (ι₁ a)] {ι₂ : κ' → Type*} [∀ b, Fintype (ι₂ b)] {Φ : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ]
  {ϑ : Type*} [Fintype ϑ] {C : ∀ a b, Insertions (e a b) G (ι₁ a ⊕ ι₂ b) ϑ Φ}
  {C₁ : ∀ a, Insertions (e' a) G (ι₁ a) ϑ Φ} {C₂ : ∀ b, Insertions (e'' b) G (ι₂ b) ϑ Φ}
  {ψ : ∀ a b, (ι₁ a ⊕ ι₂ b → ℍ[ℝ]) → ι₁ a ⊕ ι₂ b → X a b} {p₁ : ∀ a, ι₁ a → L a}
  {p₂ : ∀ b, ι₂ b → R b} {τ₁ : ∀ a, L a → ℝ} {τ₂ : ∀ b, R b → ℝ} {K₀ : κ → κ' → ℝ≥0} {K₁ : κ → ℝ≥0}
  {K₂ : κ' → ℝ≥0} {K c ε δ : ℝ≥0} {D m : ℝ}
  {l : ∀ a b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ] ι₁ a ⊕ ι₂ b → ℍ[ℝ] × Φ}

/-- **The signs of solutions with insertions on manifolds with a common long neck**, which on the
halves are gauge equivalent to given forms. -/
theorem IsNeckFamily.exists_complexSign_eq_mul_of_gauge
    (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T)
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (hP : ∀ a b, (P a b).IsLocalOver fun y => max (-T) (min T (σ a b y)))
    (hP₁ : ∀ a, (P₁ a).IsLocalOver fun x => max 0 (s a x))
    (hP₂ : ∀ b, (P₂ b).IsLocalOver fun x => max 0 (s' b x))
    (h₁ : ∀ a b, (P₁ a).IsCarriedBy (P a b) (fun x => max 0 (s a x)) (i a b))
    (h₂ : ∀ a b, (P₂ b).IsCarriedBy (P a b) (fun x => max 0 (s' b x)) (k a b))
    (hPc : ∀ a b, (P a b).HasCompactDomain)
    (hτ : ∀ a b, IsExhaustion (e a b) (τ a b)) (hτ₁ : ∀ a, IsExhaustion (e' a) (τ₁ a))
    (hτ₂ : ∀ b, IsExhaustion (e'' b) (τ₂ b)) (ht : ∀ a b, IsTwist (e a b) q)
    (ht₁ : ∀ a, IsTwist (e' a) q) (ht₂ : ∀ b, IsTwist (e'' b) q)
    (hz : ∀ a b, IsComplexField (he a b) G (z a b))
    (hz₁ : ∀ a b x, s a x < 2 * T → z a b (i a b x) = z₁ a x)
    (hz₂ : ∀ a b x, s' b x < 2 * T → z a b (k a b x) = z₂ b x)
    (hK₀ : ∀ a b, IsEmbedded (he a b) q (K₀ a b)) (hK₁ : ∀ a, IsEmbedded (he' a) q (K₁ a))
    (hK₂ : ∀ b, IsEmbedded (he'' b) q (K₂ b))
    (hC : ∀ a b, (C a b).IsAdmissible (P a b)) (hC₁ : ∀ a, (C₁ a).IsAdmissible (P₁ a))
    (hC₂ : ∀ b, (C₂ b).IsAdmissible (P₂ b))
    (hrun₁ : ∀ a n k, ∀ y ∈ ((C₁ a).path n k).source, ∀ s,
      ((C₁ a).path n k).point (s, y) ∈ (C₁ a).region n)
    (hrun₂ : ∀ b n k, ∀ y ∈ ((C₂ b).path n k).source, ∀ s,
      ((C₂ b).path n k).point (s, y) ∈ (C₂ b).region n)
    (hi : ∀ a b, (C₁ a).IsImage (i a b) .inl (C a b))
    (hk : ∀ a b, (C₂ b).IsImage (k a b) .inr (C a b))
    (hs₁ : ∀ a, ∀ x ∈ ⋃ n, (C₁ a).region n, s a x < T / 2)
    (hs₂ : ∀ b, ∀ x ∈ ⋃ n, (C₂ b).region n, s' b x < T / 2)
    (hp₁ : ∀ a n, p₁ a n ∈ (C₁ a).domain n) (hp₂ : ∀ b n, p₂ b n ∈ (C₂ b).domain n)
    (hψ₁ : ∀ a b n, ψ a b 0 (.inl n) = i a b (p₁ a n))
    (hψ₂ : ∀ a b n, ψ a b 0 (.inr n) = k a b (p₂ b n))
    (hA : ∀ a b, IsApproximateInsertion (he a b) (P a b) (C a b) (A a b) (ψ a b) (l a b) K c ε δ)
    (hB₁ : ∀ a, IsConnection I q (B₁ a)) (hB₂ : ∀ b, IsConnection I q (B₂ b))
    (hU : ∀ a b, U a b ∈ gaugeGroup I q) (hV : ∀ a b, V a b ∈ gaugeGroup I q) (hm0 : 0 ≤ m)
    (hUm : ∀ a b j x, ‖frameDeriv (e' a) j (U a b) x‖ ≤ m)
    (hVm : ∀ a b j x, ‖frameDeriv (e'' b) j (V a b) x‖ ≤ m)
    (hm₁ : ∀ a b, MemLp (deformationPotential (he' a) (gaugeTransform (e' a) (U a b) (B₁ a))) ∞
      (frameVolume (e' a)))
    (hm₂ : ∀ a b, MemLp (deformationPotential (he'' b) (gaugeTransform (e'' b) (V a b) (B₂ b))) ∞
      (frameVolume (e'' b)))
    (hAB₁ : ∀ a b x, s a x < 3 / 2 * T → ∀ l,
      A a b l (i a b x) = gaugeTransform (e' a) (U a b) (B₁ a) l x)
    (hAB₂ : ∀ a b x, s' b x < 3 / 2 * T → ∀ l,
      A a b l (k a b x) = gaugeTransform (e'' b) (V a b) (B₂ b) l x)
    (hUV : ∀ a a' b b' t y, T / 2 < t → t < 3 / 2 * T →
      let g a b := U a b (Θ a (t, y)) * (V a b (Ξ b (2 * T - t, y)))⁻¹
      g a b * (g a' b)⁻¹ = g a b' * (g a' b')⁻¹ ∨ g a b * (g a' b)⁻¹ = -(g a b' * (g a' b')⁻¹))
    (hT : 1 + 3 * D + 200 * ((c + 1) * (‖symbolSum‖ * D * (1 + m))) < T)
    (hTδ : 200 * (c ^ 2 * (‖symbolSum‖ * D * (1 + m))) ≤ δ * T) :
    ∃ (f : κ → ℤ) (g : κ' → ℤ), (∀ a, f a = 1 ∨ f a = -1) ∧ (∀ b, g b = 1 ∨ g b = -1) ∧
      ∀ a b S, IsLinearization (he a b) (P a b) (A a b) S →
        complexSign ((leftJets (ht a b) (hz a b)).prodMap (pointLeft (ι₁ a ⊕ ι₂ b)))
          ((leftLp q (hz a b)).prodMap (valueLeft (ι₁ a ⊕ ι₂ b) Φ))
          (border S (l a b) ((C a b).derivPoints q (A a b) (ψ a b 0))) = f a * g b := by
  have := FiniteDimensional.complexToReal Φ
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have h0 : 0 ≤ ‖symbolSum‖ * D * (1 + m) := by positivity
  have h1 : 0 ≤ (c + 1 : ℝ) * (‖symbolSum‖ * D * (1 + m)) := by positivity
  have hT0 : 0 < T := by linarith
  have hθ : ‖symbolSum‖ * (3 * D / T) * (3 + 8 * m) ≤ 24 * (‖symbolSum‖ * D * (1 + m)) / T := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hT0.le
    linarith [mul_nonneg (norm_nonneg symbolSum) hD0]
  have hd := fun a b => denseRange_smoothJet (he := he a b) (ht a b)
    (ht a b).isIsometricAction_twistForm.isTwistedProjection (hτ a b)
  have hd₁ := fun a => denseRange_smoothJet (he := he' a) (ht₁ a)
    (ht₁ a).isIsometricAction_twistForm.isTwistedProjection (hτ₁ a)
  have hd₂ := fun b => denseRange_smoothJet (he := he'' b) (ht₂ b)
    (ht₂ b).isIsometricAction_twistForm.isTwistedProjection (hτ₂ b)
  have hAc := fun a b => (hA a b).isConnection
  have hm := fun a b => (hA a b).isSliceBound.memLp_deformationPotential (hAc a b)
  have hS := fun a b =>
    isLinearization_sliceDeriv (P := P a b) (ht a b) (hAc a b) (hm a b) (hK₀ a b) (hd a b)
  have hSc := fun a b => isAlmostComplex_sliceDeriv (hAc a b) (ht a b) (hK₀ a b) (hd a b) (hPc a b)
    (hτ a b) (hz a b) (hm a b) 0
  obtain ⟨t, tF, r, rF, ⟨ht', htS⟩, hr', hrS⟩ := h.exists_isHalfTransfer hT0 hD (by linarith) hP hP₁
    hP₂ h₁ h₂ ht hAc hm hK₀ hd ht₁ hK₁ hd₁ ht₂ hK₂ hd₂ hB₁ hB₂ hU hV hm0 hUm hVm hm₁ hm₂ hAB₁ hAB₂
  choose l' hl' hinv hsign using fun a b => (hA a b).exists_isInsertionLinearization (hC a b)
    (ht a b) (hz a b) (hK₀ a b) (hd a b) (hS a b) (hSc a b)
  have hturn := h.exists_isExchangeTurn hT0 ht' hr' he' he'' ht ht₁ ht₂ hK₀ hd hC hC₁ hC₂ hrun₁
    hrun₂ hi hk hs₁ hs₂ hp₁ hp₂ hψ₁ hψ₂ hA hB₁ hB₂ hU hV hAB₁ hAB₂ hl'
  choose S W hSl hW hWc _ using fun a b => (hA a b).exists_equiv
  have hSS := fun a b => (hSl a b).eq (hd a b) (hS a b)
  have hI := h.isComplexIso_exchange ht' hr' hT0 (fun a b => ne_zero_of_mem_gaugeGroup (hU a b))
    (fun a b => ne_zero_of_mem_gaugeGroup (hV a b)) hUV ht hz hz₁ hz₂
  have hJ := fun a b => leftJets_comp_self (he := he a b) (ht a b) (hz a b)
  have hJ' := fun a b => leftLp_comp_self q (hz a b)
  have hW' : ∀ a b, border (sliceDeriv (P a b) (ht a b) (hAc a b) (hm a b) (hK₀ a b) (hd a b) 0)
      (l a b) ((C a b).derivPoints q (A a b) (ψ a b 0)) = W a b := fun a b => by
    rw [← hSS, hW]
  have key := complexSign_mul_eq_of_isExchangeTurn hJ hJ' (fun a b => pointLeft_comp_self _)
    (fun a b => valueLeft_comp_self _ Φ) (j := .mul ℝ ℍ[ℝ] ⟨0, 1, 0, 0⟩) (fun a b y n => rfl)
    (j' := (ContinuousLinearMap.mul ℝ ℍ[ℝ] ⟨0, 1, 0, 0⟩).prodMap
      ((Complex.I • .id ℂ Φ : Φ →L[ℂ] Φ).restrictScalars ℝ)) (fun a b y n => rfl) hSc
    (fun a b => ⟨W a b, (hW' a b).symm⟩) c.coe_nonneg (fun a b z => ?_) hinv
    (fun a a' b b' => (hI a a' b b').1) (fun a a' b b' => (hI a a' b b').2.2.1)
    (fun a a' b b' => (hI a a' b b').2.1) (fun a a' b b' => (hI a a' b b').2.2.2) ?_ htS hrS ?_ ?_
    hturn
  · obtain ⟨f, g, hf, hg, hfg⟩ := exists_sign_eq_mul (s := fun a b => complexSign
      ((leftJets (ht a b) (hz a b)).prodMap (pointLeft (ι₁ a ⊕ ι₂ b)))
        ((leftLp q (hz a b)).prodMap (valueLeft (ι₁ a ⊕ ι₂ b) Φ))
        (border (sliceDeriv (P a b) (ht a b) (hAc a b) (hm a b) (hK₀ a b) (hd a b) 0) (l a b)
          ((C a b).derivPoints q (A a b) (ψ a b 0))))
      (fun a b => complexSign_eq_one_or (prodMap_comp_self (hJ a b) (pointLeft_comp_self _))
        (prodMap_comp_self (hJ' a b) (valueLeft_comp_self _ Φ)) ⟨W a b, (hW' a b).symm⟩
        ((hSc a b).border _ _ _ _)) fun a a' b b' => by
          rw [← hsign a b', ← hsign a' b]
          exact (key a a' b b').symm
    exact ⟨f, g, hf, hg, fun a b S hS' => (hS a b).eq (hd a b) hS' ▸ hfg a b⟩
  · have h2 := hWc a b (W a b z)
    rwa [(W a b).symm_apply_apply, ← ContinuousLinearEquiv.coe_coe, ← hW'] at h2
  · positivity
  · calc 8 * ((c + 1) * (‖symbolSum‖ * (3 * D / T) * (3 + 8 * m))) ≤
          8 * ((c + 1) * (24 * (‖symbolSum‖ * D * (1 + m)) / T)) := by gcongr
      _ = 192 * ((c + 1) * (‖symbolSum‖ * D * (1 + m))) / T := by ring
      _ < 1 := (div_lt_one hT0).2 (by linarith)
  · calc 8 * (c ^ 2 * (‖symbolSum‖ * (3 * D / T) * (3 + 8 * m))) ≤
          8 * (c ^ 2 * (24 * (‖symbolSum‖ * D * (1 + m)) / T)) := by gcongr
      _ = 192 * (c ^ 2 * (‖symbolSum‖ * D * (1 + m))) / T := by ring
      _ ≤ δ := (div_le_iff₀ hT0).2 (le_trans (by gcongr; norm_num) hTδ)

end FurtherProofs.PropertyP
