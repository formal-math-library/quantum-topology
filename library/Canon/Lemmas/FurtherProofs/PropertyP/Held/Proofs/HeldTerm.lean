/-
Slice terms which hold both ends of a product with the line.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Support
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Operators
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldEnds
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LocalSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# Slice terms which hold both ends

On the product of the line and a closed three-manifold the gradient of a function of the slices is
multiplied by a function of the time which rises from `-1` to `1` and vanishes in the middle.  With
the time reversed this is the gradient of the same function, for the opposite frame.

## Main definition

* `FurtherProofs.PropertyP.Perturbation.IsHeldTerm`: the perturbation.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_isHeldTerm`: sums of terms of layers of loops.
* `FurtherProofs.PropertyP.Perturbation.IsHeldTerm.neg`: the time reversed.
* `FurtherProofs.PropertyP.Perturbation.IsHeldTerm.isHeldEnd`: it holds the end.
* `FurtherProofs.PropertyP.Perturbation.IsHeldTerm.isEndTerm`: it depends on the slices.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The time** of a product with the line. -/
theorem IsProductPart.isNeckTimeFunction (h : IsProductPart G f e univ τ R j) :
    IsNeckTimeFunction G e τ where
  contMDiff := h.contMDiff_time
  smul := h.time_smul_line
  abs_frameDeriv_le i x := by
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    have h1 := h.frameDeriv_time (p := (τ x, y)) (mem_univ _) i
    rw [hy] at h1
    rw [h1]
    exact entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i

/-- The product with a later start of the time. -/
theorem IsProductPart.exists_sub [Nonempty N] (h : IsProductPart G f e univ τ R j) (c : ℝ) :
    ∃ j' : OpenPartialHomeomorph (ℝ × N) M, IsProductPart G f e univ (fun x => τ x - c) R j' ∧
      ∀ t y, j' (t, y) = j (t + c, y) := by
  have h1 := h.isCylinder.shift (-c)
  rw [preimage_univ] at h1
  obtain ⟨j', h2, h3⟩ := h1.exists_isProductPart isOpen_univ h.contMDiff_turn h.turn_mem
  exact ⟨j', h2, fun t y => (congrFun h3 _).trans (congrArg (fun s => j (s, y))
    (sub_neg_eq_add t c))⟩

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [Nonempty N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {hf : IsLocalFrameOn J E' ∞ f univ} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {S : SliceTerm hf q}

/-- The perturbation `P` is the slice term `S` times an odd function of the time, which vanishes
up to the time `c` and then rises to one. -/
structure Perturbation.IsHeldTerm (P : Perturbation (I := I) e q) (S : SliceTerm hf q) (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (ρ : ℝ → ℝ) (c : ℝ) : Prop where
  isProductTerm : P.IsProductTerm S R j fun t => ρ t - ρ (-t)
  isLocalOver : P.IsLocalOver τ
  support_subset : P.support ⊆ {x | c < |τ x|}
  isRise : IsRise ρ
  eq_zero {t : ℝ} : t ≤ c → ρ t = 0

/-- A term at one end which starts after the time `c`. -/
private theorem exists_isProductTerm_after (h : IsProductPart G f e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) {ρ : ℝ → ℝ} {c : ℝ} (hρ : ∀ t < 1 / 2, ρ t = 0)
    (hP : ∀ j' : OpenPartialHomeomorph (ℝ × N) M,
      IsProductEnd G f e (fun x => τ x - c) R j' → ∃ P : Perturbation (I := I) e q,
        P.IsEndTerm S (fun x => τ x - c) R j' ρ ∧ P.support ⊆ {x | 0 < τ x - c} ∧
          ∀ f x, τ x - c ≤ 0 → P.majorant.toFun f x = 0) :
    ∃ P : Perturbation (I := I) e q, P.IsProductTerm S R j (fun t => ρ (t - c)) ∧
      P.IsLocalOver τ ∧ P.support ⊆ {x | c < τ x} := by
  obtain ⟨j₁, h1, hj₁⟩ := h.exists_sub c
  obtain ⟨j₂, h2, hj₂⟩ := h1.exists_mono isOpen_Ioi (subset_univ (Ioi 0))
  obtain ⟨P, hP, hP0, hP1⟩ := hP j₂ h2.isProductEnd
  have h3 : ∀ {t y}, j₂ (t, y) = j (t + c, y) := fun {t y} => (hj₂ _).trans (hj₁ t y)
  have h4 : ∀ A t, sliceForm R j₂ A (t - c) = sliceForm R j A t := fun A t => by
    funext i y
    simp only [sliceForm, productForm, h3, sub_add_cancel]
  have hτ := h.contMDiff_time.continuous
  have h0 : ∀ {t}, t ≤ c → ρ (t - c) = 0 := fun {t} ht => hρ _ (by linarith)
  have hjt : ∀ t y, τ (j (t, y)) = t := fun t y => h.height (t, y) (mem_univ _)
  refine ⟨P, ⟨fun {A} t i y hA => ?_, fun {A a} t i y hA ha => ?_⟩, fun f g x hfg => ?_,
    fun x hx => mem_ofPred.2 (sub_pos.1 (hP0 hx))⟩
  · rcases lt_or_ge c t with ht | ht
    · have h5 := hP.toFun_eq (t := t - c) i y hA (sub_pos.2 ht)
      rwa [h4, h3, sub_add_cancel] at h5
    · have h5 : ∀ k, P.toFun A k (j (t, y)) = 0 := fun k => P.eq_zero k fun h5 =>
        (sub_pos.1 (hP0 h5)).not_ge ((hjt t y).trans_le ht)
      simp only [h5, smul_zero, Finset.sum_const_zero, h0 ht, zero_smul]
  · rcases lt_or_ge c t with ht | ht
    · have h5 := hP.deriv_eq (t := t - c) i y hA ha (sub_pos.2 ht)
      rwa [h4, h4, h3, sub_add_cancel] at h5
    · have h5 : ∀ k, P.deriv A a k (j (t, y)) = 0 := fun k =>
        hP.deriv_eq_zero h2.isProductEnd he (hτ.sub continuous_const) hP0 hρ hA ha
          (by linarith [hjt t y]) k
      simp only [h5, smul_zero, Finset.sum_const_zero, h0 ht, zero_smul]
  · rcases le_or_gt (τ x) c with hx | hx
    · rw [hP1 f x (sub_nonpos.2 hx), hP1 g x (sub_nonpos.2 hx)]
    · refine hP.isLocalOver f g x fun y hy => hfg y ?_
      have h5 : max 0 (τ y - c) = τ x - c := hy.trans (max_eq_right (sub_pos.2 hx).le)
      rcases le_or_gt (τ y - c) 0 with h6 | h6
      · rw [max_eq_left h6] at h5
        linarith
      · rw [max_eq_right h6.le] at h5
        linarith

omit [Nonempty N] [BoundarylessManifold I M] [T2Space M] in
/-- Multiples of a term. -/
theorem Perturbation.IsProductTerm.smul {P : Perturbation (I := I) e q} {j : ℝ × N → M} {ρ : ℝ → ℝ}
    (hP : P.IsProductTerm S R j ρ) (a : ℝ) : (a • P).IsProductTerm S R j fun t => a * ρ t where
  toFun_eq t i y hA := by
    simp only [smul_toFun, Pi.smul_apply, smul_comm _ a, ← Finset.smul_sum, mul_smul,
      hP.toFun_eq t i y hA]
  deriv_eq t i y hA ha := by
    simp only [smul_deriv, Pi.smul_apply, smul_comm _ a, ← Finset.smul_sum, mul_smul,
      hP.deriv_eq t i y hA ha]

namespace Perturbation.IsHeldTerm

variable {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {c : ℝ} {j : ℝ × N → M}

omit [BoundarylessManifold I M] [T2Space M] [Nonempty N] in
/-- **The time reversed**: the function `S'` is the gradient of the same function in the opposite
frame. -/
theorem neg (h : P.IsHeldTerm S τ R j ρ c) {f' : Fin 3 → (y : N) → TangentSpace J y}
    {hf' : IsLocalFrameOn J E' ∞ f' univ} {S' : SliceTerm hf' q}
    (hS : ∀ A, S'.toFun (-A) = -S.toFun A) (hS' : ∀ A a, S'.deriv (-A) (-a) = -S.deriv A a)
    {j' : ℝ × N → M} (hj : ∀ t y, j' (t, y) = j (-t, y)) :
    P.IsHeldTerm S' (fun x => -τ x) (fun y => -R y) j' ρ c := by
  have h1 : ∀ A t, sliceForm (fun y => -R y) j' A t = -sliceForm R j A (-t) := fun A t => by
    funext i y
    simp only [sliceForm, productForm, hj, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
      Pi.neg_apply]
  have h2 : ∀ y, selfDualTurn (-R y) = selfDualTurn (R y) := fun y => by
    ext i k
    simp only [selfDualTurn, minor, Matrix.of_apply, Matrix.neg_apply, neg_mul_neg]
  refine ⟨⟨fun {A} t i y hA => ?_, fun {A a} t i y hA ha => ?_⟩,
    fun f g x hfg => h.isLocalOver f g x fun y hy => hfg y (congrArg Neg.neg hy),
      fun x hx => ?_, h.isRise, h.eq_zero⟩
  · rw [h1, h2, hj, hS, h.isProductTerm.toFun_eq _ i y hA, neg_neg, Pi.neg_apply, Pi.neg_apply,
      smul_neg, ← neg_smul, neg_sub]
  · rw [h1, h1, h2, hj, hS', h.isProductTerm.deriv_eq _ i y hA ha, neg_neg, Pi.neg_apply,
      Pi.neg_apply, smul_neg, ← neg_smul, neg_sub]
  · rw [mem_ofPred, abs_neg]
    exact h.support_subset hx

omit [BoundarylessManifold I M] [T2Space M] [Nonempty N] in
/-- **The term at the end** of the product after the time `b`. -/
theorem isEndTerm (h : P.IsHeldTerm S τ R j ρ c) (hc : 0 ≤ c) {b : ℝ} (hb : 0 ≤ b)
    {j' : ℝ × N → M} (hj : ∀ t y, j' (t, y) = j (t + b, y)) :
    P.IsEndTerm S (fun x => τ x - b) R j' fun t => ρ (t + b) := by
  have h1 : ∀ A t, sliceForm R j' A t = sliceForm R j A (t + b) := fun A t => by
    funext i y
    simp only [sliceForm, productForm, hj]
  have h2 : ∀ {t}, 0 < t → ρ (t + b) - ρ (-(t + b)) = ρ (t + b) := fun {t} ht => by
    rw [h.eq_zero (t := -(t + b)) (by linarith), sub_zero]
  refine ⟨fun f g x hfg => h.isLocalOver f g x fun y hy => hfg y
    (congrArg (fun t => max 0 (t - b)) hy), fun {A t} i y hA ht => ?_,
      fun {A a t} i y hA ha ht => ?_⟩
  · rw [hj, h1, h.isProductTerm.toFun_eq _ i y hA, h2 ht]
  · rw [hj, h1, h1, h.isProductTerm.deriv_eq _ i y hA ha, h2 ht]

omit [BoundarylessManifold I M] [T2Space M] [Nonempty N] in
/-- The support lies in the two ends. -/
theorem support_subset_union (h : P.IsHeldTerm S τ R j ρ c) (hc : 1 ≤ c) :
    P.support ⊆ {x | 0 < τ x - 1} ∪ {x | 0 < -τ x - 1} := fun _ hx =>
  (lt_abs.1 (hc.trans_lt (h.support_subset hx))).imp sub_pos.2 sub_pos.2

end Perturbation.IsHeldTerm

variable [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [Finite G] [SigmaCompactSpace M]

/-- **A slice term which holds both ends.** -/
theorem IsProductPart.exists_isHeldTerm (h : IsProductPart G f e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {ht' : IsTwist f q} {V : Set N}
    (hS : S.IsLoopSum ht' V) (c : ℝ) : ∃ P : Perturbation (I := I) e q,
      P.IsHeldTerm S τ R j (fun t => startCut (t - c)) c := by
  have h0 : ∀ t < 1 / 2, startCut t = 0 := fun t ht => startCut_eq_zero ht.le
  obtain ⟨P, hP, hPτ, hPc⟩ := exists_isProductTerm_after (S := S) h he h0 fun j' h' =>
    have ⟨_, h2, _⟩ := h.exists_sub c
    hS.exists_isEndTerm h' h2.isNeckTimeFunction he ht contDiff_startCut tsupport_startCut_subset
      fun _ => startCut_eq_one
  obtain ⟨j', h', hj'⟩ := h.exists_neg
  obtain ⟨Q, hQ, hQτ, hQc⟩ := exists_isProductTerm_after
    (S := S.reverse (isLocalFrameOn_neg_fun hf)) h' he h0 fun j' h'' =>
      have ⟨_, h2, _⟩ := h'.exists_sub c
      (hS.reverse _).exists_isEndTerm h'' h2.isNeckTimeFunction he ht contDiff_startCut
        tsupport_startCut_subset fun _ => startCut_eq_one
  have hQ' := hQ.of_neg hj' S.reverse_toFun_neg S.reverse_deriv_neg
  have hQτ' : Q.IsLocalOver τ := fun f g x hfg => hQτ f g x fun y hy => hfg y (neg_inj.1 hy)
  refine ⟨P + (-1 : ℝ) • Q, ?_, hPτ.add (hQτ'.smul _), ?_, ⟨contDiff_startCut.comp
    (contDiff_id.sub contDiff_const), fun s t hst => monotone_startCut (by linarith), ?_, ?_⟩,
      fun ht => startCut_eq_zero (by linarith)⟩
  · convert hP.add_fun (hQ'.smul (-1)) using 1
    funext t
    simp only [Pi.add_apply]
    ring
  · exact fun x hx => mem_ofPred.2 (lt_abs.2 (hx.imp (hPc ·) (hQc ·)))
  · filter_upwards [eventually_le_atBot c] with t ht using startCut_eq_zero (by linarith)
  · filter_upwards [eventually_ge_atTop (c + 1)] with t ht using startCut_eq_one (by linarith)

section End

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {f : InstantonFloer.Closed.OrientedFrame o} [MulAction G N] {S : SliceTerm f.isFrame q}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite G] in
/-- **The end is held** if the connections on the slices tend to a peak. -/
theorem Perturbation.IsHeldTerm.isHeldEnd {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {c δ : ℝ}
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : ℝ × N → M} (h : P.IsHeldTerm S τ R j ρ c)
    (hc : 0 ≤ c) (hS : S.IsHolonomyGradient) {γ : Fin 3 → N → ℍ[ℝ]} (hγ : IsConnection (𝓡 3) q γ)
    (hγS : S.IsPeak γ δ) {A₀ : Fin 4 → M → ℍ[ℝ]}
    (hA₀ : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) : IsHeldEnd P R j S ρ A₀ γ c where
  nonneg := hc
  toFun_eq {A t} i y hA ht := by
    rw [h.isProductTerm.toFun_eq _ i y hA, h.eq_zero (t := -t) (neg_le.1 ht), sub_zero]
  isRise := h.isRise
  eq_zero := h.eq_zero
  isHolonomyGradient := hS
  exists_isPeak := ⟨δ, hγS⟩
  isConnection := hγ
  eventually_isConstantAt := hA₀

end End

end FurtherProofs.PropertyP
