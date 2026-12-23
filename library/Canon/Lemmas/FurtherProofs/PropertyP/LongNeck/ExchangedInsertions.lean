/-
Insertions on manifolds with a common long neck, when the halves are exchanged.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GaugeExchange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.InsertionTransfer
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateSign
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.PointExchange

/-!
# Insertions and the exchange of halves

Let approximate solutions with insertions on manifolds with a common long neck be gauge equivalent
to given connections on the halves.  Elements of the kernels of the linearised equations on the
manifolds with exchanged halves, carried along and added, solve the linearised equation on the
regions of the insertions.  So the linearised conditions on them are close to the linear conditions
of the approximate solution, up to a turn by the gauge transformations.

## Main results

* `FurtherProofs.PropertyP.IsNeckFamily.exists_isKernelValue`: elements of the kernels.
* `FurtherProofs.PropertyP.IsNeckFamily.exists_isExchangeTurn`: the linearised conditions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] {q : G → ℍ[ℝ]}
  {κ κ' : Type*} {X : κ → κ' → Type*} [∀ a b, TopologicalSpace (X a b)]
  [∀ a b, ChartedSpace H (X a b)] [∀ a b, MulAction G (X a b)] [∀ a b, IsManifold I ∞ (X a b)]
  [∀ a b, MeasurableSpace (X a b)] [∀ a b, BorelSpace (X a b)]
  [∀ a b, BoundarylessManifold I (X a b)] [∀ a b, SigmaCompactSpace (X a b)]
  {L : κ → Type*} [∀ a, TopologicalSpace (L a)] [∀ a, ChartedSpace H (L a)]
  [∀ a, MulAction G (L a)] [∀ a, IsManifold I ∞ (L a)]
  {R : κ' → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace H (R b)]
  [∀ b, MulAction G (R b)] [∀ b, IsManifold I ∞ (R b)]
  {e : ∀ a b, Fin 4 → (x : X a b) → TangentSpace I x}
  {he : ∀ a b, IsLocalFrameOn I E ∞ (e a b) univ}
  {e' : ∀ a, Fin 4 → (x : L a) → TangentSpace I x} {e'' : ∀ b, Fin 4 → (x : R b) → TangentSpace I x}
  {i : ∀ a b, OpenPartialHomeomorph (L a) (X a b)} {k : ∀ a b, OpenPartialHomeomorph (R b) (X a b)}
  {s : ∀ a, L a → ℝ} {s' : ∀ b, R b → ℝ} {σ : ∀ a b, X a b → ℝ} {N : Type*} {Θ : ∀ a, ℝ × N → L a}
  {Ξ : ∀ b, ℝ × N → R b} {T : ℝ} {U : ∀ a, κ' → L a → ℍ[ℝ]} {V : κ → ∀ b, R b → ℍ[ℝ]}
  {A : ∀ a b, Fin 4 → X a b → ℍ[ℝ]} {B₁ : ∀ a, Fin 4 → L a → ℍ[ℝ]} {B₂ : ∀ b, Fin 4 → R b → ℍ[ℝ]}
  {p p' : ℝ → ℝ}
  {l : ∀ a b b', TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms (he a b')}
  {lF : ∀ a b b', TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b)) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b'))}
  {r : ∀ a a' b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms (he a' b)}
  {rF : ∀ a a' b, TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b)) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a' b))}

/-- **Elements of the kernels on the manifolds with exchanged halves**, carried along and added,
solve the linearised equation on the parts of the halves off the neck. -/
theorem IsNeckFamily.exists_isKernelValue (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T)
    (hT : 0 < T)
    (hl : ∀ a b b', IsHalfTransfer (e' a) (i a b) (i a b') (σ a b') T p
      (fun x => (U a b' x)⁻¹ * U a b x) (l a b b') (lF a b b'))
    (hr : ∀ a a' b, IsHalfTransfer (e'' b) (k a b) (k a' b) (fun y => -σ a' b y) T p'
      (fun x => (V a' b x)⁻¹ * V a b x) (r a a' b) (rF a a' b))
    (he' : ∀ a, IsLocalFrameOn I E ∞ (e' a) univ) (he'' : ∀ b, IsLocalFrameOn I E ∞ (e'' b) univ)
    (hU : ∀ a b, U a b ∈ gaugeGroup I q) (hV : ∀ a b, V a b ∈ gaugeGroup I q)
    (hAB₁ : ∀ a b x, s a x < 3 / 2 * T → ∀ l,
      A a b l (i a b x) = gaugeTransform (e' a) (U a b) (B₁ a) l x)
    (hAB₂ : ∀ a b x, s' b x < 3 / 2 * T → ∀ l,
      A a b l (k a b x) = gaugeTransform (e'' b) (V a b) (B₂ b) l x) {a a' : κ} {b b' : κ'}
    {V₁ : Set (L a)} {V₂ : Set (R b)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hs₁ : ∀ x ∈ V₁, s a x < T / 2) (hs₂ : ∀ x ∈ V₂, s' b x < T / 2) {O₁ : Set (X a b')}
    {O₂ : Set (X a' b)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hVO₁ : MapsTo (i a b') V₁ O₁)
    (hVO₂ : MapsTo (k a' b) V₂ O₂) {K₁ : TwistedJets (twistForm q) imaginaryForms (he a b')}
    {K₂ : TwistedJets (twistForm q) imaginaryForms (he a' b)} {φ₁ : X a b' → FormSpace}
    {φ₂ : X a' b → FormSpace} (hK₁ : IsKernelValue (he a b') (A a b') O₁ K₁ φ₁)
    (hK₂ : IsKernelValue (he a' b) (A a' b) O₂ K₂ φ₂) :
    ∃ φ, IsKernelValue (he a b) (A a b) (i a b '' V₁ ∪ k a b '' V₂) (l a b' b K₁ + r a' a b K₂) φ ∧
      (∀ x ∈ V₁, φ (i a b x) = twistForm (fun x => (U a b x)⁻¹ * U a b' x) x (φ₁ (i a b' x))) ∧
      ∀ x ∈ V₂, φ (k a b x) = twistForm (fun x => (V a b x)⁻¹ * V a' b x) x (φ₂ (k a' b x)) := by
  have hL := fun a b => (h.isLongNeck a b).left
  have hR := fun a b => (h.isLongNeck a b).right
  have hi : ∀ b x, x ∈ V₁ → x ∈ (i a b).source := fun b x hx => by
    rw [(hL a b).source_eq]
    show s a x < 2 * T
    linarith [hs₁ x hx]
  have hk : ∀ a x, x ∈ V₂ → x ∈ (k a b).source := fun a x hx => by
    rw [(hR a b).source_eq]
    show s' b x < 2 * T
    linarith [hs₂ x hx]
  have hσ₁ : ∀ x ∈ V₁, σ a b (i a b x) / T < -1 / 2 := fun x hx => by
    rw [(hL a b).apply_eq x (by linarith [hs₁ x hx]), div_lt_iff₀ hT]
    linarith [hs₁ x hx]
  have hσ₂ : ∀ x ∈ V₂, -σ a b (k a b x) / T < -1 / 2 := fun x hx => by
    rw [(hR a b).apply_eq x (by linarith [hs₂ x hx]), div_lt_iff₀ hT]
    linarith [hs₂ x hx]
  have hadd := Lp.coeFn_add (l a b' b K₁).1.1 (r a' a b K₂).1.1
  have h1 := hK₁.transfer hO₁ (he' a) (hL a b').identification (hL a b).identification hV₁
    (hi b') (hi b) hVO₁ (hU a b') (hU a b) (fun x hx => hAB₁ a b' x (by linarith [hs₁ x hx]))
    (fun x hx => hAB₁ a b x (by linarith [hs₁ x hx])) (hf := he a b)
    (K' := l a b' b K₁ + r a' a b K₂) (by
      filter_upwards [hadd, (hl a b' b).jet_eq K₁, (hr a' a b).jet_eq_zero K₂] with y h1 h2 h3 hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine h1.trans ?_
      rw [Pi.add_apply, h2 (hσ₁ x hx), h3 (by
        have := hσ₁ x hx
        rw [neg_div]
        linarith), add_zero])
  have h2 := hK₂.transfer hO₂ (he'' b) (hR a' b).identification (hR a b).identification hV₂
    (hk a') (hk a) hVO₂ (hV a' b) (hV a b) (fun x hx => hAB₂ a' b x (by linarith [hs₂ x hx]))
    (fun x hx => hAB₂ a b x (by linarith [hs₂ x hx])) (hf := he a b)
    (K' := l a b' b K₁ + r a' a b K₂) (by
      filter_upwards [hadd, (hl a b' b).jet_eq_zero K₁, (hr a' a b).jet_eq K₂] with y h1 h2 h3 hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine h1.trans ?_
      rw [Pi.add_apply, h3 (hσ₂ x hx), h2 (by
        have := hσ₂ x hx
        rw [neg_div] at this
        linarith), zero_add])
  have g1 : ∀ x ∈ V₁, σ a b (i a b x) < 0 := fun x hx => by
    have := (div_lt_iff₀ hT).1 (hσ₁ x hx)
    linarith
  have g2 : ∀ x ∈ V₂, ¬σ a b (k a b x) < 0 := fun x hx => by
    have := (div_lt_iff₀ hT).1 (hσ₂ x hx)
    linarith
  refine ⟨fun y => if σ a b y < 0 then twistForm (fun x => (U a b x)⁻¹ * U a b' x) ((i a b).symm y)
    (φ₁ (i a b' ((i a b).symm y))) else twistForm (fun x => (V a b x)⁻¹ * V a' b x) ((k a b).symm y)
      (φ₂ (k a' b ((k a b).symm y))), h1.union ?_ ?_ h2 ?_ ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (i a b).isOpen_image_of_subset_source hV₁ (hi b)
  · exact (k a b).isOpen_image_of_subset_source hV₂ (hk a)
  · rintro _ ⟨x, hx, rfl⟩
    exact if_pos (g1 x hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact if_neg (g2 x hx)
  · refine (if_pos (g1 x hx)).trans ?_
    rw [(i a b).left_inv (hi b x hx)]
  · refine (if_neg (g2 x hx)).trans ?_
    rw [(k a b).left_inv (hk a x hx)]

section Conditions

variable [∀ a, MeasurableSpace (L a)] [∀ a, BorelSpace (L a)] [∀ a, BoundarylessManifold I (L a)]
  [∀ b, MeasurableSpace (R b)] [∀ b, BorelSpace (R b)] [∀ b, BoundarylessManifold I (R b)]
  [∀ a b, T2Space (X a b)] [Fintype G] {P : ∀ a b, Perturbation (I := I) (e a b) q}
  {P₁ : ∀ a, Perturbation (I := I) (e' a) q} {P₂ : ∀ b, Perturbation (I := I) (e'' b) q}
  {ι₁ : κ → Type*} [∀ a, Fintype (ι₁ a)] {ι₂ : κ' → Type*} [∀ b, Fintype (ι₂ b)] {Φ : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ]
  {ϑ : Type*} [Fintype ϑ] {C : ∀ a b, Insertions (e a b) G (ι₁ a ⊕ ι₂ b) ϑ Φ}
  {C₁ : ∀ a, Insertions (e' a) G (ι₁ a) ϑ Φ} {C₂ : ∀ b, Insertions (e'' b) G (ι₂ b) ϑ Φ}
  {ψ : ∀ a b, (ι₁ a ⊕ ι₂ b → ℍ[ℝ]) → ι₁ a ⊕ ι₂ b → X a b} {p₁ : ∀ a, ι₁ a → L a}
  {p₂ : ∀ b, ι₂ b → R b} {K₀ : κ → κ' → ℝ≥0} {K c ε δ : ℝ≥0}
  {l₀ l₁ : ∀ a b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ] ι₁ a ⊕ ι₂ b → ℍ[ℝ] × Φ}
  {S : ∀ a b, TwistedJets (twistForm q) imaginaryForms (he a b) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (e a b))}

/-- **The linearised conditions on the manifolds with exchanged halves** are close to the linear
conditions of approximate solutions, up to a turn which preserves the orientation. -/
theorem IsNeckFamily.exists_isExchangeTurn (h : IsNeckFamily G e' e'' e i k s s' σ Θ Ξ T)
    (hT : 0 < T)
    (hl : ∀ a b b', IsHalfTransfer (e' a) (i a b) (i a b') (σ a b') T p
      (fun x => (U a b' x)⁻¹ * U a b x) (l a b b') (lF a b b'))
    (hr : ∀ a a' b, IsHalfTransfer (e'' b) (k a b) (k a' b) (fun y => -σ a' b y) T p'
      (fun x => (V a' b x)⁻¹ * V a b x) (r a a' b) (rF a a' b))
    (he' : ∀ a, IsLocalFrameOn I E ∞ (e' a) univ) (he'' : ∀ b, IsLocalFrameOn I E ∞ (e'' b) univ)
    (ht : ∀ a b, IsTwist (e a b) q) (ht₁ : ∀ a, IsTwist (e' a) q) (ht₂ : ∀ b, IsTwist (e'' b) q)
    (hK₀ : ∀ a b, IsEmbedded (he a b) q (K₀ a b))
    (hd : ∀ a b, DenseRange (smoothJet (twistForm q) imaginaryForms (he a b)))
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
    (hA : ∀ a b, IsApproximateInsertion (he a b) (P a b) (C a b) (A a b) (ψ a b) (l₀ a b) K c ε δ)
    (hB₁ : ∀ a, IsConnection I q (B₁ a)) (hB₂ : ∀ b, IsConnection I q (B₂ b))
    (hU : ∀ a b, U a b ∈ gaugeGroup I q) (hV : ∀ a b, V a b ∈ gaugeGroup I q)
    (hAB₁ : ∀ a b x, s a x < 3 / 2 * T → ∀ l,
      A a b l (i a b x) = gaugeTransform (e' a) (U a b) (B₁ a) l x)
    (hAB₂ : ∀ a b x, s' b x < 3 / 2 * T → ∀ l,
      A a b l (k a b x) = gaugeTransform (e'' b) (V a b) (B₂ b) l x)
    (hS : ∀ a b, IsInsertionLinearization (P a b) (C a b) (A a b) (ψ a b 0) (S a b) (l₁ a b))
    (a a' : κ) (b b' : κ') : ∃ B, IsExchangeTurn l r S l₀ l₁
      (fun a b => (C a b).derivPoints q (A a b) (ψ a b 0)) c δ a a' b b' B := by
  have := FiniteDimensional.complexToReal Φ
  have hL := fun a b => (h.isLongNeck a b).left
  have hR := fun a b => (h.isLongNeck a b).right
  have hsi : ∀ a b n, (C₁ a).region n ⊆ (i a b).source := fun a b n x hx => by
    rw [(hL a b).source_eq]
    show s a x < 2 * T
    linarith [hs₁ a x (mem_iUnion_of_mem n hx)]
  have hsk : ∀ a b n, (C₂ b).region n ⊆ (k a b).source := fun a b n x hx => by
    rw [(hR a b).source_eq]
    show s' b x < 2 * T
    linarith [hs₂ b x (mem_iUnion_of_mem n hx)]
  have hreg : ∀ a b, ⋃ n, (C a b).region n =
      i a b '' (⋃ n, (C₁ a).region n) ∪ k a b '' ⋃ n, (C₂ b).region n := fun a b => by
    rw [iUnion_sum, image_iUnion, image_iUnion]
    simp only [(hi a b).region_eq, (hk a b).region_eq]
  have hu : ∀ x, ‖(U a b x)⁻¹ * U a b' x‖ = 1 := (inv_mul_mem_gaugeGroup (hU a b') (hU a b)).2.1
  have hv : ∀ x, ‖(V a b x)⁻¹ * V a' b x‖ = 1 := (inv_mul_mem_gaugeGroup (hV a' b) (hV a b)).2.1
  have hα : ∀ n, ‖Sum.elim (fun n => (U a b (p₁ a n))⁻¹ * U a b' (p₁ a n))
      (fun n => (V a b (p₂ b n))⁻¹ * V a' b (p₂ b n)) n‖ = 1 := fun n =>
    n.casesOn (fun n => hu _) fun n => hv _
  have hβ : ∀ n, ‖Sum.elim (fun n => ((U a b ((C₁ a).base n))⁻¹ * U a b' ((C₁ a).base n))⁻¹)
      (fun n => ((V a b ((C₂ b).base n))⁻¹ * V a' b ((C₂ b).base n))⁻¹) n‖ = 1 := fun n =>
    n.casesOn (fun n => (norm_inv _).trans (by rw [hu, inv_one]))
      fun n => (norm_inv _).trans (by rw [hv, inv_one])
  refine ⟨conditionTurn Φ (Sum.elim (fun n => (U a b (p₁ a n))⁻¹ * U a b' (p₁ a n))
    fun n => (V a b (p₂ b n))⁻¹ * V a' b (p₂ b n))
    (Sum.elim (fun n => ((U a b ((C₁ a).base n))⁻¹ * U a b' ((C₁ a).base n))⁻¹)
      fun n => ((V a b ((C₂ b).base n))⁻¹ * V a' b ((C₂ b).base n))⁻¹), ?_, ?_,
    fun h1 h2 h3 h4 ht0 h5 h6 => ?_⟩
  · exact isInvertible_conditionTurn (fun n => norm_ne_zero_iff.1 ((hα n).trans_ne one_ne_zero))
      fun n => norm_ne_zero_iff.1 ((hβ n).trans_ne one_ne_zero)
  · exact det_conditionTurn_pos hα hβ
  have hAc := fun a b => (hA a b).isConnection
  have hm := fun a b => (hA a b).isSliceBound.memLp_deformationPotential (hAc a b)
  have hO := fun a b => isOpen_iUnion (hC a b).isOpen_region
  obtain ⟨φ₁, hφ₁⟩ := exists_isKernelValue_of_isLinearization (ht a b') (hAc a b') (hm a b')
    (hK₀ a b') (hd a b') (hS a b').isLinearization (hO a b')
    (disjoint_iUnion_left.2 (hC a b').disjoint_support) h1
  obtain ⟨φ₂, hφ₂⟩ := exists_isKernelValue_of_isLinearization (ht a' b) (hAc a' b) (hm a' b)
    (hK₀ a' b) (hd a' b) (hS a' b).isLinearization (hO a' b)
    (disjoint_iUnion_left.2 (hC a' b).disjoint_support) h2
  obtain ⟨φ, hφ, g1, g2⟩ := h.exists_isKernelValue hT hl hr he' he'' hU hV hAB₁ hAB₂
    (isOpen_iUnion (hC₁ a).isOpen_region) (isOpen_iUnion (hC₂ b).isOpen_region) (hs₁ a) (hs₂ b)
    (hO a b') (hO a' b) (fun x hx => by
      rw [hreg]
      exact .inl (mem_image_of_mem _ hx)) (fun x hx => by
      rw [hreg]
      exact .inr (mem_image_of_mem _ hx)) hφ₁ hφ₂
  rw [← hreg] at hφ
  have h7 := (hA a b).norm_deriv_sub_le (hd a b) (hS a b).isLinearization hφ ht0 h5 h6
  refine (le_of_eq ?_).trans h7
  congr 2
  rw [(hS a b').eq_derivForm h1 fun n => hφ₁.hasValueOn ((hC a b').isOpen_region n)
      (subset_iUnion (C a b').region n),
    (hS a' b).eq_derivForm h2 fun n => hφ₂.hasValueOn ((hC a' b).isOpen_region n)
      (subset_iUnion (C a' b).region n)]
  funext n
  rcases n with n | n
  · exact ((hi a b').deriv_eq_turn (hi a b) (hC a b') (hC a b) (hC₁ a) (hrun₁ a) (he' a) (ht₁ a)
      (hB₁ a) (hL a b').identification (hL a b).identification (hsi a b') (hsi a b) (hAc a b')
      (hAc a b) (hU a b') (hU a b)
      (fun n x hx => hAB₁ a b' x (by linarith [hs₁ a x (mem_iUnion_of_mem n hx)]))
      (fun n x hx => hAB₁ a b x (by linarith [hs₁ a x (mem_iUnion_of_mem n hx)]))
      (fun n => (hC₁ a).domain_subset n (hp₁ a n)) (hψ₁ a b') (hψ₁ a b) (hA a b').value_eq_zero
      (fun n x hx => g1 x (mem_iUnion_of_mem n hx)) h3 n).symm
  · exact ((hk a' b).deriv_eq_turn (hk a b) (hC a' b) (hC a b) (hC₂ b) (hrun₂ b) (he'' b) (ht₂ b)
      (hB₂ b) (hR a' b).identification (hR a b).identification (hsk a' b) (hsk a b) (hAc a' b)
      (hAc a b) (hV a' b) (hV a b)
      (fun n x hx => hAB₂ a' b x (by linarith [hs₂ b x (mem_iUnion_of_mem n hx)]))
      (fun n x hx => hAB₂ a b x (by linarith [hs₂ b x (mem_iUnion_of_mem n hx)]))
      (fun n => (hC₂ b).domain_subset n (hp₂ b n)) (hψ₂ a' b) (hψ₂ a b) (hA a' b).value_eq_zero
      (fun n x hx => g2 x (mem_iUnion_of_mem n hx)) h4 n).symm

end Conditions

end FurtherProofs.PropertyP
