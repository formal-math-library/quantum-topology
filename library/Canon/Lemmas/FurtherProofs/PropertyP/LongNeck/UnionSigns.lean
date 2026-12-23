/-
The signs of solutions on unions with long necks which are glued from solutions on both halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusIndex
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GaugeSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedCount
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateSign

/-!
# The signs of glued solutions

On unions of twisted spaces with long necks there are approximate solutions with insertions, which
are glued from solutions on both halves.  If the latter are gauge equivalent to given solutions on
the halves, the sign of the approximate solution is the product of a sign which only depends on the
solution on the left half and one which only depends on the solution on the right half.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_insertionSign_eq_mul`: the signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Signs which are products for all choices of the last argument do not depend on it. -/
private theorem exists_sign_eq_mul_of_forall {κ κ' : Type*} {α : κ → κ' → Type*}
    [∀ a b, Nonempty (α a b)] {z : ∀ a b, α a b → ℤ}
    (h : ∀ j : ∀ (a : κ × ∀ a b, α a b) (b : κ' × Bool), α a.1 b.1,
      ∃ (s : κ × (∀ a b, α a b) → ℤ) (s' : κ' × Bool → ℤ), (∀ a, s a = 1 ∨ s a = -1) ∧
        (∀ b, s' b = 1 ∨ s' b = -1) ∧ ∀ a b, z a.1 b.1 (j a b) = s a * s' b) :
    ∃ (s : κ → ℤ) (s' : κ' → ℤ), (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ b, s' b = 1 ∨ s' b = -1) ∧
      ∀ a b j, z a b j = s a * s' b := by
  classical
  obtain ⟨φ⟩ : Nonempty (∀ a b, α a b) := inferInstance
  obtain ⟨s, s', hs, hs', hz⟩ := h fun a b => cond b.2 (φ a.1 b.1) (a.2 a.1 b.1)
  refine ⟨fun a => s (a, φ), fun b => s' (b, false), fun a => hs _, fun b => hs' _, fun a b j => ?_⟩
  have h1 := hz (a, φ) (b, true)
  have h2 := hz (a, Function.update φ a (Function.update (φ a) b j)) (b, true)
  have h3 := hz (a, Function.update φ a (Function.update (φ a) b j)) (b, false)
  simp only [cond_true, cond_false, Function.update_self] at h1 h2 h3
  have h4 : s' (b, true) ≠ 0 := by rcases hs' (b, true) with h4 | h4 <;> simp [h4]
  rw [h3, mul_right_cancel₀ h4 (h2.symm.trans h1)]

/-- Gauge transformations commute with the change to the limit on the end. -/
theorem truncate_gaugeTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (u : M → ℍ[ℝ]) (s : M → ℝ)
    (r : ℝ) (x a : ι → M → ℍ[ℝ]) : truncate s r (gaugeTransform e u x) (gaugeTransform e u a) =
      gaugeTransform e u (truncate s r x a) := by
  ext1 i
  ext1 y
  simp only [truncate, interpolate, gaugeTransform, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

/-- Quotients of products which are given up to signs. -/
private theorem smul_mul_smul_inv (s t : ℤˣ) (w w' : ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v ≠ 0) :
    ((s : ℤ) : ℝ) • (w * v) * (((t : ℤ) : ℝ) • (w' * v))⁻¹ =
      (((s * t : ℤˣ) : ℤ) : ℝ) • (w * w'⁻¹) := by
  have h1 : (((t : ℤ) : ℝ) • (w' * v))⁻¹ = ((t : ℤ) : ℝ) • (v⁻¹ * w'⁻¹) := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [mul_inv_rev, inv_neg]
  rw [h1, smul_mul_smul_comm, mul_assoc, mul_inv_cancel_left₀ hv, Units.val_mul, Int.cast_mul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {ϑ : Type} [Fintype ϑ]

/-- A solution, replaced by its limit far out, gives an operator between Lebesgue spaces. -/
private theorem memLp_deformationPotential_truncate {L : TwistedHalf f A c}
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {ι : Type*} [Fintype ι]
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {x a : Fin 4 → L.toPiece → ℍ[ℝ]}
    {p : ι → L.toPiece} (h : IsRegularToward L.toPiece.isLocalFrameOn P C L.neckTime x a p) {r : ℝ}
    (hr : 0 < r) : MemLp (deformationPotential L.toPiece.isLocalFrameOn
      (truncate L.neckTime r x a)) ∞ (frameVolume L.toPiece.frame) := by
  obtain ⟨N, hN⟩ := L.exists_structureFunction_le
  obtain ⟨K, hK⟩ := h.exists_norm_truncate_le hr
  exact memLp_top_deformationPotential (fun n => (isConnection_truncate L.isNeckTimeFunction
    h.hasEndLimit.isConnection h.isSolution.isConnection r n).1.continuous) hN hK

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ}
  {κ κ' : Type*} {L : κ → TwistedHalf f A c} {R : κ' → TwistedHalf f' A' c}
  [∀ a, MeasurableSpace (L a).toPiece] [∀ a, BorelSpace (L a).toPiece]
  [∀ b, MeasurableSpace (R b).toPiece] [∀ b, BorelSpace (R b).toPiece]
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist} {V V' : Set N}
  {l : ∀ a, List (Place (L a).toPiece)} {m : ∀ b, List (Place (R b).toPiece)}
  {P₁ : ∀ a, Perturbation (I := 𝓡 4) (L a).toPiece.frame pairTwist}
  {P₂ : ∀ b, Perturbation (I := 𝓡 4) (R b).toPiece.frame pairTwist}
  {C₁ : ∀ a, Insertions (L a).toPiece.frame (Fin 2 → ℤˣ) (Fin (l a).length) ϑ ℂ}
  {C₂ : ∀ b, Insertions (R b).toPiece.frame (Fin 2 → ℤˣ) (Fin (m b).length) ϑ ℂ}
  {ξ B₁ : ∀ a, Fin 4 → (L a).toPiece → ℍ[ℝ]} {η B₂ : ∀ b, Fin 4 → (R b).toPiece → ℍ[ℝ]}
  {p : ∀ a, Fin (l a).length → (L a).toPiece} {p' : ∀ b, Fin (m b).length → (R b).toPiece}
  {w₁ : κ → N → ℍ[ℝ]} {w₂ : κ' → N → ℍ[ℝ]}

/-- The signs on unions with necks of the same length, if the gauge transformations are given. -/
private theorem exists_insertionSign_eq_mul
    (hL : ∀ a, (L a).IsCountData S V (l a) (P₁ a) (C₁ a))
    (hR : ∀ b, (R b).IsCountData S' V' (m b) (P₂ b) (C₂ b))
    (hB₁ : ∀ a, IsRegularToward (L a).toPiece.isLocalFrameOn (P₁ a) (C₁ a) (L a).neckTime (ξ a)
      (B₁ a) (p a))
    (hB₂ : ∀ b, IsRegularToward (R b).toPiece.isLocalFrameOn (P₂ b) (C₂ b) (R b).neckTime (η b)
      (B₂ b) (p' b))
    (hw₁ : ∀ a y, w₁ a y ≠ 0) (hw₂ : ∀ b y, w₂ b y ≠ 0) {γ : κ → κ' → N → ℤˣ}
    {u : ∀ a, κ' → (L a).toPiece → ℍ[ℝ]} {v : κ → ∀ b, (R b).toPiece → ℍ[ℝ]}
    (hu : ∀ a b, u a b ∈ gaugeGroup (𝓡 4) pairTwist)
    (hv : ∀ a b, v a b ∈ gaugeGroup (𝓡 4) pairTwist)
    (hub : ∀ a b, IsRegularToward (L a).toPiece.isLocalFrameOn (P₁ a) (C₁ a) (L a).neckTime
      (gaugeTransform (L a).toPiece.frame (u a b) (ξ a))
      (gaugeTransform (L a).toPiece.frame (u a b) (B₁ a)) (p a))
    (hvb : ∀ a b, IsRegularToward (R b).toPiece.isLocalFrameOn (P₂ b) (C₂ b) (R b).neckTime
      (gaugeTransform (R b).toPiece.frame (v a b) (η b))
      (gaugeTransform (R b).toPiece.frame (v a b) (B₂ b)) (p' b))
    (hξη : ∀ a b n t t' y, 1 ≤ t → 1 ≤ t' →
      gaugeTransform (L a).toPiece.frame (u a b) (ξ a) n ((L a).neck (t, y)) =
        gaugeTransform (R b).toPiece.frame (v a b) (η b) n ((R b).neck (t', y)))
    (huv : ∀ a b t t' y, 1 ≤ t → 1 ≤ t' → w₁ a y * u a b ((L a).neck (t, y)) =
      ((γ a b y : ℤ) : ℝ) • (w₂ b y * v a b ((R b).neck (t', y)))) {d : ℝ} (hd0 : 0 ≤ d)
    (hud : ∀ a b n x, ‖frameDeriv (L a).toPiece.frame n (u a b) x‖ ≤ d)
    (hvd : ∀ a b n x, ‖frameDeriv (R b).toPiece.frame n (v a b) x‖ ≤ d) {D T : ℝ}
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D) {X : κ → κ' → TwistedSpace}
    {i : ∀ a b, OpenPartialHomeomorph (L a).toPiece (X a b)}
    {k : ∀ a b, OpenPartialHomeomorph (R b).toPiece (X a b)} {σ : ∀ a b, X a b → ℝ}
    {P : ∀ a b, Perturbation (I := 𝓡 4) (X a b).frame pairTwist}
    {C : ∀ a b, Insertions (X a b).frame (Fin 2 → ℤˣ) (Fin (l a).length ⊕ Fin (m b).length) ϑ ℂ}
    (h : ∀ a b, (L a).IsDataUnion (R b) (X a b) (i a b) (k a b) (σ a b) T (P₁ a) (P₂ b) (P a b)
      (C₁ a) (C₂ b) (C a b))
    (hi : ∀ a b, ∀ z ∈ (i a b).source, (X a b).complexField (i a b z) = (L a).complexField z)
    (hk : ∀ a b, ∀ z ∈ (k a b).source, (X a b).complexField (k a b z) = (R b).complexField z)
    (hr₁ : ∀ a n, (C₁ a).region n ⊆ {x | (L a).neckTime x < T / 2})
    (hr₂ : ∀ b n, (C₂ b).region n ⊆ {x | (R b).neckTime x < T / 2})
    {K₀ : κ → κ' → ℝ≥0} {K c ε δ : ℝ≥0}
    (hK₀ : ∀ a b, IsEmbedded (X a b).isLocalFrameOn pairTwist (K₀ a b))
    {q : ∀ a b, TwistedJets (twistForm pairTwist) imaginaryForms (X a b).isLocalFrameOn →L[ℝ]
      Fin (l a).length ⊕ Fin (m b).length → ℍ[ℝ] × ℂ}
    (hA : ∀ a b, IsApproximateInsertion (X a b).isLocalFrameOn (P a b) (C a b)
      (gluedForm (i a b) (k a b) (L a).neckTime (R b).neckTime (σ a b) (T / 4)
        (gaugeTransform (L a).toPiece.frame (u a b) (ξ a))
        (gaugeTransform (L a).toPiece.frame (u a b) (B₁ a))
        (gaugeTransform (R b).toPiece.frame (v a b) (η b))
        (gaugeTransform (R b).toPiece.frame (v a b) (B₂ b)))
      (gluedPoints (i a b) (k a b) (L a).toPiece.frame (R b).toPiece.frame (p a) (p' b)) (q a b)
      K c ε δ) (hT4 : 4 ≤ T)
    (hT : 1 + 3 * D + 200 * ((c + 1) * (‖symbolSum‖ * D * (1 + d))) < T)
    (hTδ : 200 * (c ^ 2 * (‖symbolSum‖ * D * (1 + d))) ≤ δ * T) :
    ∃ (s : κ → ℤ) (s' : κ' → ℤ), (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ b, s' b = 1 ∨ s' b = -1) ∧
      ∀ a b, insertionSign (P a b) (C a b)
        (gluedForm (i a b) (k a b) (L a).neckTime (R b).neckTime (σ a b) (T / 4)
          (gaugeTransform (L a).toPiece.frame (u a b) (ξ a))
          (gaugeTransform (L a).toPiece.frame (u a b) (B₁ a))
          (gaugeTransform (R b).toPiece.frame (v a b) (η b))
          (gaugeTransform (R b).toPiece.frame (v a b) (B₂ b)))
        (gluedPoints (i a b) (k a b) (L a).toPiece.frame (R b).toPiece.frame (p a) (p' b) 0)
        (X a b).isTwist (X a b).isComplexField = s a * s' b := by
  have hN : IsNeckFamily (Fin 2 → ℤˣ) (fun a => (L a).toPiece.frame) (fun b => (R b).toPiece.frame)
      (fun a b => (X a b).frame) i k (fun a => (L a).neckTime) (fun b => (R b).neckTime) σ
      (fun a => (L a).neck) (fun b => (R b).neck) T :=
    ⟨fun a b => (h a b).isLongNeck, fun a => (L a).isProductEnd.isNeckEnd,
      fun b => (R b).isProductEnd.isNeckEnd, fun a b => (h a b).apply_neck⟩
  choose K₁ hK₁ using fun a => (L a).exists_isSobolevPiece_univ
  choose K₂ hK₂ using fun b => (R b).exists_isSobolevPiece_univ
  have hT0 : 0 < T := by linarith
  have hfit := fun a b n z => (h a b).symm_eq_symm (hξη a b n) (z := z)
  have hU := fun a b => truncate_gaugeTransform (L a).toPiece.frame (u a b) (L a).neckTime (T / 4)
    (ξ a) (B₁ a)
  have hV := fun a b => truncate_gaugeTransform (R b).toPiece.frame (v a b) (R b).neckTime (T / 4)
    (η b) (B₂ b)
  have h1 : ∀ a, ∀ x ∈ ⋃ n, (C₁ a).region n, (L a).neckTime x < T / 2 := fun a x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact hr₁ a n hn
  have h2 : ∀ b, ∀ x ∈ ⋃ n, (C₂ b).region n, (R b).neckTime x < T / 2 := fun b x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact hr₂ b n hn
  have h3 : ∀ a b t y, T / 2 < t → t < 3 / 2 * T →
      u a b ((L a).neck (t, y)) * (v a b ((R b).neck (2 * T - t, y)))⁻¹ =
        ((γ a b y : ℤ) : ℝ) • ((w₁ a y)⁻¹ * w₂ b y) := fun a b t y ht ht' => by
    rw [mul_inv_eq_iff_eq_mul₀ (ne_zero_of_mem_gaugeGroup (hv a b) _), smul_mul_assoc, mul_assoc,
      ← mul_smul_comm, ← huv a b t _ y (by linarith) (by linarith), inv_mul_cancel_left₀ (hw₁ a y)]
  obtain ⟨s, s', hs, hs', hss⟩ := hN.exists_complexSign_eq_mul_of_gauge hD
    (fun a b => (h a b).isLocalOver) (fun a => (hL a).isEndTerm.isLocalOver)
    (fun b => (hR b).isEndTerm.isLocalOver) (fun a b => (h a b).isCarriedBy_left)
    (fun a b => (h a b).isCarriedBy_right) (fun a b => (h a b).hasCompactDomain)
    (fun a b => (X a b).isExhaustion) (fun a => (L a).isExhaustion) (fun b => (R b).isExhaustion)
    (fun a b => (X a b).isTwist) (fun a => (L a).toPiece.isTwist) (fun b => (R b).toPiece.isTwist)
    (fun a b => (X a b).isComplexField) (z₁ := fun a => (L a).complexField)
    (z₂ := fun b => (R b).complexField)
    (fun a b x hx => hi a b x ((h a b).isLongNeck.left.mem_source_iff.2 hx))
    (fun a b x hx => hk a b x ((h a b).isLongNeck.right.mem_source_iff.2 hx)) hK₀
    (fun a => (L a).isExhaustion.isEmbedded (L a).toPiece.isLocalFrameOn (hK₁ a) pairTwist)
    (fun b => (R b).isExhaustion.isEmbedded (R b).toPiece.isLocalFrameOn (hK₂ b) pairTwist)
    (fun a b => (h a b).isAdmissible) (fun a => (hL a).isAdmissible) (fun b => (hR b).isAdmissible)
    (fun a n k => (hL a).runsIn n k) (fun b n k => (hR b).runsIn n k)
    (fun a b => (h a b).isImage_left) (fun a b => (h a b).isImage_right) h1 h2
    (fun a => (hB₁ a).mem_domain) (fun b => (hB₂ b).mem_domain)
    (fun a b n => congrArg (i a b) frameShift_zero) (fun a b n => congrArg (k a b) frameShift_zero)
    hA (B₁ := fun a => truncate (L a).neckTime (T / 4) (ξ a) (B₁ a))
    (B₂ := fun b => truncate (R b).neckTime (T / 4) (η b) (B₂ b))
    (fun a => isConnection_truncate (L a).isNeckTimeFunction (hB₁ a).hasEndLimit.isConnection
      (hB₁ a).isSolution.isConnection _)
    (fun b => isConnection_truncate (R b).isNeckTimeFunction (hB₂ b).hasEndLimit.isConnection
      (hB₂ b).isSolution.isConnection _) hu hv hd0 (fun a b n x => hud a b n x)
    (fun a b n x => hvd a b n x)
    (fun a b => hU a b ▸ memLp_deformationPotential_truncate (hub a b) (by linarith))
    (fun a b => hV a b ▸ memLp_deformationPotential_truncate (hvb a b) (by linarith))
    (fun a b x hx n => hU a b ▸ (h a b).isLongNeck.gluedForm_left (by linarith) (by linarith)
      (hfit a b) hx n)
    (fun a b x hx n => hV a b ▸ (h a b).isLongNeck.gluedForm_right (by linarith) (by linarith)
      (hfit a b) hx n) (fun a a' b b' t y ht ht' => by
        simp only [h3 _ _ _ _ ht ht', smul_mul_smul_inv _ _ _ _ (hw₂ _ y)]
        rcases Int.units_eq_one_or (γ a b y * γ a' b y) with h4 | h4 <;>
          rcases Int.units_eq_one_or (γ a b' y * γ a' b' y) with h5 | h5 <;> simp [h4, h5]) hT hTδ
  refine ⟨s, s', hs, hs', fun a b => ?_⟩
  have hAc := (hA a b).isConnection
  have hm := (hA a b).isSliceBound.memLp_deformationPotential hAc
  have hS := isLinearization_sliceDeriv (P := P a b) (X a b).isTwist hAc hm (hK₀ a b)
    (X a b).denseRange_smoothJet
  rw [← hss a b _ hS]
  exact (hA a b).insertionSign_eq (h a b).isAdmissible (X a b).isTwist (X a b).isComplexField
    (hK₀ a b) (X a b).denseRange_smoothJet hS (isAlmostComplex_sliceDeriv hAc (X a b).isTwist
      (hK₀ a b) (X a b).denseRange_smoothJet (h a b).hasCompactDomain (X a b).isExhaustion
      (X a b).isComplexField hm 0)

/-- **The signs of approximate solutions on unions with long necks**, which are glued from solutions
on both halves, are products of signs of the solutions on the halves. -/
theorem TwistedHalf.exists_forall_insertionSign_eq_mul [Finite κ] [Finite κ']
    (hL : ∀ a, (L a).IsCountData S V (l a) (P₁ a) (C₁ a))
    (hR : ∀ b, (R b).IsCountData S' V' (m b) (P₂ b) (C₂ b))
    (hB₁ : ∀ a, IsRegularToward (L a).toPiece.isLocalFrameOn (P₁ a) (C₁ a) (L a).neckTime (ξ a)
      (B₁ a) (p a))
    (hB₂ : ∀ b, IsRegularToward (R b).toPiece.isLocalFrameOn (P₂ b) (C₂ b) (R b).neckTime (η b)
      (B₂ b) (p' b))
    (hw₁ : ∀ a y, w₁ a y ≠ 0) (hw₂ : ∀ b y, w₂ b y ≠ 0) {α : κ → κ' → Type*}
    [∀ a b, Finite (α a b)] [∀ a b, Nonempty (α a b)] {γ : ∀ a b, α a b → N → ℤˣ}
    {u : ∀ a b, α a b → (L a).toPiece → ℍ[ℝ]} {v : ∀ a b, α a b → (R b).toPiece → ℍ[ℝ]}
    (hu : ∀ a b j, u a b j ∈ gaugeGroup (𝓡 4) pairTwist)
    (hv : ∀ a b j, v a b j ∈ gaugeGroup (𝓡 4) pairTwist)
    (hub : ∀ a b j, IsRegularToward (L a).toPiece.isLocalFrameOn (P₁ a) (C₁ a) (L a).neckTime
      (gaugeTransform (L a).toPiece.frame (u a b j) (ξ a))
      (gaugeTransform (L a).toPiece.frame (u a b j) (B₁ a)) (p a))
    (hvb : ∀ a b j, IsRegularToward (R b).toPiece.isLocalFrameOn (P₂ b) (C₂ b) (R b).neckTime
      (gaugeTransform (R b).toPiece.frame (v a b j) (η b))
      (gaugeTransform (R b).toPiece.frame (v a b j) (B₂ b)) (p' b))
    (hξη : ∀ a b j n t t' y, 1 ≤ t → 1 ≤ t' →
      gaugeTransform (L a).toPiece.frame (u a b j) (ξ a) n ((L a).neck (t, y)) =
        gaugeTransform (R b).toPiece.frame (v a b j) (η b) n ((R b).neck (t', y)))
    (huv : ∀ a b j t t' y, 1 ≤ t → 1 ≤ t' → w₁ a y * u a b j ((L a).neck (t, y)) =
      ((γ a b j y : ℤ) : ℝ) • (w₂ b y * v a b j ((R b).neck (t', y)))) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : κ → κ' → TwistedSpace)
      (i : ∀ a b, OpenPartialHomeomorph (L a).toPiece (X a b))
      (k : ∀ a b, OpenPartialHomeomorph (R b).toPiece (X a b)) (σ : ∀ a b, X a b → ℝ)
      (P : ∀ a b, Perturbation (I := 𝓡 4) (X a b).frame pairTwist)
      (C : ∀ a b, Insertions (X a b).frame (Fin 2 → ℤˣ) (Fin (l a).length ⊕ Fin (m b).length) ϑ ℂ),
      (∀ a b, (L a).IsDataUnion (R b) (X a b) (i a b) (k a b) (σ a b) T (P₁ a) (P₂ b) (P a b)
        (C₁ a) (C₂ b) (C a b)) →
      (∀ a b, ∀ z ∈ (i a b).source, (X a b).complexField (i a b z) = (L a).complexField z) →
      (∀ a b, ∀ z ∈ (k a b).source, (X a b).complexField (k a b z) = (R b).complexField z) →
        ∃ (s : κ → ℤ) (s' : κ' → ℤ), (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ b, s' b = 1 ∨ s' b = -1) ∧
          ∀ a b j, insertionSign (P a b) (C a b)
            (gluedForm (i a b) (k a b) (L a).neckTime (R b).neckTime (σ a b) (T / 4)
              (gaugeTransform (L a).toPiece.frame (u a b j) (ξ a))
              (gaugeTransform (L a).toPiece.frame (u a b j) (B₁ a))
              (gaugeTransform (R b).toPiece.frame (v a b j) (η b))
              (gaugeTransform (R b).toPiece.frame (v a b j) (B₂ b)))
            (gluedPoints (i a b) (k a b) (L a).toPiece.frame (R b).toPiece.frame (p a) (p' b) 0)
            (X a b).isTwist (X a b).isComplexField = s a * s' b := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_neck_le
  choose K₀ K c δ hδ hA using fun a b =>
    (hL a).exists_forall_isApproximateInsertion (hR b) (hub a b) (hvb a b) (hξη a b)
  choose T₀ hT₀ using fun a b => hA a b 1 one_pos
  obtain ⟨K', hK'⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
    eventually_ge_atTop (K a b)).exists
  obtain ⟨c', hc'⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
    eventually_ge_atTop (c a b)).exists
  obtain ⟨δ', hδ', hδ0⟩ := ((eventually_all.2 fun a => eventually_all.2 fun b =>
    eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0)
      (eventually_le_nhds (hδ a b))).and self_mem_nhdsWithin).exists
  -- bounds for the gauge transformations
  choose d₁ hd₁ using fun a b j => exists_norm_frameDeriv_inv_le (inv_mem_gaugeGroup (hu a b j))
    (exists_norm_frameDeriv_inv_le_of_bounded (hu a b j) (hB₁ a).exists_norm_le
      (hub a b j).exists_norm_le)
  choose d₂ hd₂ using fun a b j => exists_norm_frameDeriv_inv_le (inv_mem_gaugeGroup (hv a b j))
    (exists_norm_frameDeriv_inv_le_of_bounded (hv a b j) (hB₂ b).exists_norm_le
      (hvb a b j).exists_norm_le)
  simp only [inv_inv] at hd₁ hd₂
  obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 fun a => eventually_all.2 fun b =>
    eventually_all.2 fun j => (eventually_ge_atTop (d₁ a b j)).and
      (eventually_ge_atTop (d₂ a b j))).and (eventually_ge_atTop 0)).exists
  choose r₁ hr₁ using fun a => (hL a).exists_region_subset
  choose r₂ hr₂ using fun b => (hR b).exists_region_subset
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => eventually_ge_atTop (T₀ a b),
    eventually_all.2 fun a => eventually_gt_atTop (2 * r₁ a),
    eventually_all.2 fun b => eventually_gt_atTop (2 * r₂ b), eventually_ge_atTop 4,
    eventually_gt_atTop (1 + 3 * D + 200 * ((c' + 1) * (‖symbolSum‖ * D * (1 + d)))),
    eventually_ge_atTop (200 * (c' ^ 2 * (‖symbolSum‖ * D * (1 + d))) / δ')]
    with T hT hTr₁ hTr₂ hT4 hTD hTδ X i k σ P C h hi hk
  choose hK₀ hPK q hq using fun a b => hT₀ a b _ _ _ _ _ _ _ (hT a b) (h a b)
  have h1 : ∀ a n, (C₁ a).region n ⊆ {x | (L a).neckTime x < T / 2} := fun a n x hx => by
    have h1 : (L a).neckTime x ≤ r₁ a := hr₁ a n hx
    show (L a).neckTime x < T / 2
    linarith [hTr₁ a]
  have h2 : ∀ b n, (C₂ b).region n ⊆ {x | (R b).neckTime x < T / 2} := fun b n x hx => by
    have h1 : (R b).neckTime x ≤ r₂ b := hr₂ b n hx
    show (R b).neckTime x < T / 2
    linarith [hTr₂ b]
  refine exists_sign_eq_mul_of_forall fun j => ?_
  have key := @exists_insertionSign_eq_mul (L := fun a : κ × ∀ a b, α a b => L a.1)
    (R := fun b : κ' × Bool => R b.1) (hL := fun a => hL a.1) (hR := fun b => hR b.1)
    (hB₁ := fun a => hB₁ a.1) (hB₂ := fun b => hB₂ b.1) (hw₁ := fun a => hw₁ a.1)
    (hw₂ := fun b => hw₂ b.1) (γ := fun a b => γ a.1 b.1 (j a b))
    (hu := fun a b => hu a.1 b.1 (j a b)) (hv := fun a b => hv a.1 b.1 (j a b))
    (hub := fun a b => hub a.1 b.1 (j a b)) (hvb := fun a b => hvb a.1 b.1 (j a b))
  exact key (fun a b => hξη a.1 b.1 (j a b)) (fun a b => huv a.1 b.1 (j a b)) hd0
    (fun a b n x => (hd₁ a.1 b.1 (j a b) n x).trans (hd a.1 b.1 (j a b)).1)
    (fun a b n x => (hd₂ a.1 b.1 (j a b) n x).trans (hd a.1 b.1 (j a b)).2) hD
    (X := fun a b => X a.1 b.1) (fun a b => h a.1 b.1) (fun a b => hi a.1 b.1)
    (fun a b => hk a.1 b.1) (fun a => h1 a.1) (fun b => h2 b.1) (fun a b => hK₀ a.1 b.1)
    (fun a b => (hq a.1 b.1 (j a b)).mono (hK' a.1 b.1) (hc' a.1 b.1) le_rfl (hδ' a.1 b.1)) hT4 hTD
    (by rwa [div_le_iff₀' (NNReal.coe_pos.2 hδ0)] at hTδ)

end FurtherProofs.PropertyP
