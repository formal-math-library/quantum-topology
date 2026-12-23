/-
Double-valued gauge transformations on unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.LinearGauge

/-!
# Two data on one union

Let each half of a union have two data with connections, and let double-valued gauge transformations
carry the first connections with their linearised equations to the second ones.  If they agree on
the neck up to sign, then they are glued to such a transformation on the union.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion.exists_isLinearGauge`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  [MeasurableSpace L] [BorelSpace L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ} {w : L → ℍ[ℝ]} {W : M → ℍ[ℝ]}
  {P P' : Perturbation (I := I) e q} {Q Q' : Perturbation (I := I) e' q}
  {A A' : Fin 4 → L → ℍ[ℝ]} {Z Z' : Fin 4 → M → ℍ[ℝ]}

/-- **The linearised equation on a union** is transformed as those on the halves. -/
theorem IsLinearGauge.deriv_eq_of_isCarriedBy (hw : IsLinearGauge Q Q' w A A')
    (hP : Q.IsCarriedBy P (fun x => max 0 (s x)) j)
    (hP' : Q'.IsCarriedBy P' (fun x => max 0 (s x)) j) (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hq : ∀ g, q g ≠ 0)
    (hW : IsSignedField I q univ W) (hT : 1 < T)
    (hWw : ∀ x, s x < 2 * T - 1 → W (j x) = w x ∨ W (j x) = -w x)
    (hA : IsConnection I q A) (hA' : IsConnection I q A') (hZ : IsConnection I q Z)
    (hZ' : IsConnection I q Z') (hZA : ∀ x, s x ≤ T → ∀ n, Z n (j x) = A n x)
    (hZA' : ∀ x, s x ≤ T → ∀ n, Z' n (j x) = A' n x) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : IsConnection I q a) {x : L} (hx : s x ≤ T) (n : Fin 3) :
    P'.deriv Z' (fun k y => (W y)⁻¹ * a k y * W y) n (j x) =
      (W (j x))⁻¹ * P.deriv Z a n (j x) * W (j x) := by
  have hxj : x ∈ j.source := by
    rw [h.source_eq]
    exact hx.trans_lt (by linarith)
  have h1 : ∀ y, max 0 (s y) = max 0 (s x) → s y ≤ T := fun y hy =>
    (le_max_right _ _).trans (hy.trans_le (max_le (by linarith) hx))
  have h2 : ∀ y, max 0 (s y) = max 0 (s x) → ∀ k, a k (j y) = carry j s T (a k) y := fun y hy k =>
    (carry_eq (by linarith [h1 y hy])).symm
  have ha' := h.isConnection_carry hs ha
  have hb : IsConnection I q fun k y => (w y)⁻¹ * carry j s T (a k) y * w y := by
    simpa using hw.isDoubleGauge.inv.isConnection_conj hq ha'
  have hb' : IsConnection I q fun k y => (W y)⁻¹ * a k y * W y := by
    simpa using (hW.isDoubleGauge (e := e) Z).inv.isConnection_conj hq ha
  rw [hP'.deriv_eq n hZ' hb' hA' hb hxj (fun y hy => hZA' y (h1 y hy)) fun y hy k => ?_,
    hw.deriv_eq ha', hP.deriv_eq n hZ ha hA ha' hxj (fun y hy => hZA y (h1 y hy)) h2]
  · rcases hWw x (by linarith) with h3 | h3 <;> simp [h3, inv_neg]
  · rw [h2 y hy k]
    rcases hWw y (by linarith [h1 y hy]) with h3 | h3 <;> simp [h3, inv_neg]

end Forms

namespace TwistedHalf.IsDataUnion

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {κ κ' : Type} {ι₁ ι₂ ι₁' ι₂' : Type*} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ} {P₁ P₁' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ P₂' : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {P P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ κ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ κ ℂ}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (ι₁ ⊕ ι₂) κ ℂ}
  {C₁' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁' κ' ℂ}
  {C₂' : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂' κ' ℂ}
  {C' : Insertions X.frame (Fin 2 → ℤˣ) (ι₁' ⊕ ι₂') κ' ℂ}
  {w : L.toPiece → ℍ[ℝ]} {w' : R.toPiece → ℍ[ℝ]} {ξ ξ' : Fin 4 → L.toPiece → ℍ[ℝ]}
  {η η' : Fin 4 → R.toPiece → ℍ[ℝ]} {Z Z' : Fin 4 → X → ℍ[ℝ]}

/-- **Double-valued gauge transformations on the halves** which agree on the neck up to sign are
glued to one on the union. -/
theorem exists_isLinearGauge (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C)
    (h' : L.IsDataUnion R X i k σ T P₁' P₂' P' C₁' C₂' C') (hU : L.IsUnion R X i k T) (hT : 2 < T)
    (hw : IsLinearGauge P₁ P₁' w ξ ξ') (hw' : IsLinearGauge P₂ P₂' w' η η')
    (hww' : ∀ t t' y, 1 ≤ t → 1 ≤ t' → w (L.neck (t, y)) = w' (R.neck (t', y)) ∨
      w (L.neck (t, y)) = -w' (R.neck (t', y)))
    (hξ : IsConnection (𝓡 4) pairTwist ξ) (hξ' : IsConnection (𝓡 4) pairTwist ξ')
    (hη : IsConnection (𝓡 4) pairTwist η) (hη' : IsConnection (𝓡 4) pairTwist η')
    (hZ : IsConnection (𝓡 4) pairTwist Z) (hZ' : IsConnection (𝓡 4) pairTwist Z')
    (hZi : ∀ x, L.neckTime x ≤ T → ∀ n, Z n (i x) = ξ n x)
    (hZi' : ∀ x, L.neckTime x ≤ T → ∀ n, Z' n (i x) = ξ' n x)
    (hZk : ∀ x, R.neckTime x ≤ T → ∀ n, Z n (k x) = η n x)
    (hZk' : ∀ x, R.neckTime x ≤ T → ∀ n, Z' n (k x) = η' n x) :
    ∃ W, IsLinearGauge P P' W Z Z' := by
  have hl := h.isLongNeck
  obtain ⟨W, hW, hWi, hWk⟩ := hU.exists_isSignedField zero_le_one (by linarith)
    hw.isDoubleGauge.isSignedField hw'.isDoubleGauge.isSignedField fun t y ht ht' =>
      hww' t _ y (by linarith) (by linarith)
  have hne : ∀ x, L.neckTime x ≤ T → ∀ᶠ y in 𝓝 x, W (i y) = w y ∨ W (i y) = -w y := fun x hx =>
    mem_of_superset ((isOpen_lt L.continuous_neckTime continuous_const).mem_nhds
      (show L.neckTime x < 2 * T - 1 by linarith)) hWi
  have hne' : ∀ x, R.neckTime x ≤ T → ∀ᶠ y in 𝓝 x, W (k y) = w' y ∨ W (k y) = -w' y :=
    fun x hx => mem_of_superset ((isOpen_lt R.continuous_neckTime continuous_const).mem_nhds
      (show R.neckTime x < 2 * T - 1 by linarith)) hWk
  have h1 : signedTransform X.frame W Z = Z' := by
    funext n z
    rcases hl.exists_apply_eq (by linarith) z with ⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩
    · rw [hW.signedTransform_apply hl.left.identification hx (hne _ hx') (hZi _ hx' n),
        hw.isDoubleGauge.signedTransform_eq, hZi' _ hx']
    · rw [hW.signedTransform_apply hl.right.identification hx (hne' _ hx') (hZk _ hx' n),
        hw'.isDoubleGauge.signedTransform_eq, hZk' _ hx']
  refine ⟨W, h1 ▸ hW.isDoubleGauge Z, fun {a} ha n z => ?_⟩
  rcases hl.exists_apply_eq (by linarith) z with ⟨x, -, hx, rfl⟩ | ⟨x, -, hx, rfl⟩
  · exact hw.deriv_eq_of_isCarriedBy h.isCarriedBy_left h'.isCarriedBy_left hl.left
      L.isNeckTimeFunction X.isTwist.ne_zero hW (by linarith) hWi hξ hξ' hZ hZ' hZi hZi' ha hx n
  · exact hw'.deriv_eq_of_isCarriedBy h.isCarriedBy_right h'.isCarriedBy_right hl.right
      R.isNeckTimeFunction X.isTwist.ne_zero hW (by linarith) hWk hη hη' hZ hZ' hZk hZk' ha hx n

end TwistedHalf.IsDataUnion

end FurtherProofs.PropertyP
