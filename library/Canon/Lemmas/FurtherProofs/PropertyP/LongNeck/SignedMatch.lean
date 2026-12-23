/-
Symmetries of the equation and the signs of solutions which fit together.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionNumber

/-!
# Solutions which fit together, and symmetries

Symmetries of the equations on two halves carry two solutions which fit together to solutions which
fit together after gauge transformations.  If the symmetries are given on the neck by the same
signed field, up to gauge transformations, then the glued solutions have the same sign.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSymmetry.conj`: symmetries and gauge transformations.
* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion.insertionSign_eq_of_isMatch`: the signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {O : Set M} {u v w : M → ℍ[ℝ]}

/-- Products of local gauge transformations. -/
theorem IsLocalGauge.mul (hq : ∀ g, q g ≠ 0) (hu : IsLocalGauge I q O u)
    (hv : IsLocalGauge I q O v) : IsLocalGauge I q O (u * v) where
  isOpen := hu.isOpen
  norm_eq_one x := by rw [Pi.mul_apply, norm_mul, hu.norm_eq_one, hv.norm_eq_one, one_mul]
  contMDiffOn x hx := contDiff_mul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
    ((hu.contMDiffOn x hx).prodMk_space (hv.contMDiffOn x hx))
  smul g x hx hgx := by
    simp only [Pi.mul_apply, hu.smul g hx hgx, hv.smul g hx hgx, mul_assoc,
      inv_mul_cancel_left₀ (hq g)]

/-- Gauge transformations on open sets. -/
theorem isLocalGauge_of_mem_gaugeGroup (hq : ∀ g, q g ≠ 0) (hu : u ∈ gaugeGroup I q)
    (hO : IsOpen O) : IsLocalGauge I q O u where
  isOpen := hO
  norm_eq_one := hu.2.1
  contMDiffOn := hu.1.contMDiffOn
  smul g x _ _ := (eq_mul_inv_iff_mul_eq₀ (hq g)).2 (hu.2.2 g x)

/-- The transform of the trivial connection is bounded if this is so for another connection. -/
theorem IsSignedField.exists_norm_signedTransform_zero_le (hw : IsSignedField I q univ w)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : ∃ K, ∀ i y, ‖A i y‖ ≤ K)
    (hwA : ∃ K, ∀ i y, ‖signedTransform e w A i y‖ ≤ K) :
    ∃ K, ∀ i y, ‖signedTransform e w 0 i y‖ ≤ K := by
  obtain ⟨K, hK⟩ := hA
  obtain ⟨K', hK'⟩ := hwA
  refine ⟨K' + K, fun i y => (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hK' i y) ?_)⟩
  rw [norm_sub_rev, signedTransform_sub, norm_mul, norm_mul, norm_inv, hw.norm_eq_one, inv_one,
    one_mul, mul_one, Pi.zero_apply, Pi.zero_apply, sub_zero]
  exact hK i y

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- **Transforms of transforms** by a gauge transformation. -/
theorem IsSignedField.signedTransform_conj (hq : ∀ g, q g ≠ 0) (hw : IsSignedField I q univ w)
    (hu : u ∈ gaugeGroup I q) (hv : v ∈ gaugeGroup I q) (A : Fin 4 → M → ℍ[ℝ]) :
    signedTransform e ((fun x => (u x)⁻¹) * w * v) (gaugeTransform e u A) =
      gaugeTransform e v (signedTransform e w A) := by
  have hu' := isSignedField_of_mem_gaugeGroup hq hu univ
  have hv' := isSignedField_of_mem_gaugeGroup hq hv univ
  rw [(hu'.inv.mul hq hw).signedTransform_mul hv', hu'.inv.signedTransform_mul hw,
    ← signedTransform_of_mem_gaugeGroup hu, hu'.signedTransform_inv,
    signedTransform_of_mem_gaugeGroup hv]

end Local

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {ϑ : Type}

section Symmetry

variable {ι : Type*} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {u v w : L.toPiece → ℍ[ℝ]}

/-- **Symmetries and gauge transformations.** -/
theorem IsSymmetry.conj (hw : L.IsSymmetry P C w) (hO : ∀ i, IsOpen (C.region i))
    (hu : u ∈ gaugeGroup (𝓡 4) pairTwist) (hv : v ∈ gaugeGroup (𝓡 4) pairTwist)
    {B : Fin 4 → L.toPiece → ℍ[ℝ]}
    (hB : ∃ K, ∀ i y, ‖gaugeTransform L.toPiece.frame u B i y‖ ≤ K)
    (hB' : ∃ K, ∀ i y,
      ‖gaugeTransform L.toPiece.frame v (signedTransform L.toPiece.frame w B) i y‖ ≤ K) :
    L.IsSymmetry P C ((fun x => (u x)⁻¹) * w * v) := by
  have ht := L.toPiece.isTwist
  have he := L.toPiece.isLocalFrameOn
  have hui := inv_mem_gaugeGroup hu
  have hu' := isSignedField_of_mem_gaugeGroup ht.ne_zero hui univ
  have hv' := isSignedField_of_mem_gaugeGroup ht.ne_zero hv univ
  have h1 := hu'.mul ht.ne_zero hw.isSignedField
  refine ⟨h1.mul ht.ne_zero hv', (h1.mul ht.ne_zero hv').exists_norm_signedTransform_zero_le hB ?_,
    ?_, fun i => ?_⟩
  · rwa [hw.isSignedField.signedTransform_conj ht.ne_zero hu hv]
  · exact ((Perturbation.commutesWith_of_mem_gaugeGroup hui).mul hu' ht he hw.commutesWith
      hw.isSignedField).mul h1 ht he (Perturbation.commutesWith_of_mem_gaugeGroup hv) hv'
  · obtain ⟨g, hg, hwg⟩ := hw.exists_isLocalGauge i
    refine ⟨_, ((isLocalGauge_of_mem_gaugeGroup ht.ne_zero hui (hO i)).mul ht.ne_zero hg).mul
      ht.ne_zero (isLocalGauge_of_mem_gaugeGroup ht.ne_zero hv (hO i)), fun y hy => ?_⟩
    rcases hwg y hy with h | h <;> simp [h]

end Symmetry

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N]
  {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ} {S : SliceTerm hf pairTwist}
  {S' : SliceTerm hf' pairTwist} {V V' : Set N} {l : List (Place L.toPiece)}
  {m : List (Place R.toPiece)} [Fintype ϑ]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ} {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin m.length) ϑ ℂ}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin m.length) ϑ ℂ}
  {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : Fin l.length → L.toPiece}
  {η B' : Fin 4 → R.toPiece → ℍ[ℝ]} {p' : Fin m.length → R.toPiece} {χ u₀ u : L.toPiece → ℍ[ℝ]}
  {χ' v₀ v : R.toPiece → ℍ[ℝ]} {w₀ w₀' w₁ w₁' θ₀ θ θ' : N → ℍ[ℝ]}

/-- Products up to sign. -/
private theorem mul_eq_or_eq_neg {a b c d : ℍ[ℝ]} (h : a = b ∨ a = -b) (h' : c = d ∨ c = -d) :
    a * c = b * d ∨ a * c = -(b * d) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

/-- **Symmetries do not change the signs** of solutions which fit together. -/
theorem IsDataUnion.insertionSign_eq_of_isMatch (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C)
    (hU : L.IsUnion R X i k T) (hL : L.IsCountData S V l P₁ C₁) (hR : R.IsCountData S' V' m P₂ C₂)
    (hT : 4 ≤ T) (hr₁ : ∀ n, C₁.region n ⊆ {y | L.neckTime y ≤ T / 4})
    (hr₂ : ∀ n, C₂.region n ⊆ {y | R.neckTime y ≤ T / 4})
    (h₀ : L.IsMatch R P₁ P₂ C₁ C₂ w₀ w₀' ξ B p η B' p' u₀ v₀) (hχ : L.IsSymmetry P₁ C₁ χ)
    (hχ' : R.IsSymmetry P₂ C₂ χ')
    (h₁ : L.IsMatch R P₁ P₂ C₁ C₂ w₁ w₁' (signedTransform L.toPiece.frame χ ξ)
      (signedTransform L.toPiece.frame χ B) p (signedTransform R.toPiece.frame χ' η)
      (signedTransform R.toPiece.frame χ' B') p' u v)
    (hχθ : ∀ t y, 1 ≤ t → χ (L.neck (t, y)) = θ y ∨ χ (L.neck (t, y)) = -θ y)
    (hχθ' : ∀ t y, 1 ≤ t → χ' (R.neck (t, y)) = θ' y ∨ χ' (R.neck (t, y)) = -θ' y)
    (hθ : ∀ y, θ₀ y * w₁ y = w₀ y * θ y) (hθ' : ∀ y, θ₀ y * w₁' y = w₀' y * θ' y)
    (hw₀ : ∀ y, w₀ y ≠ 0) (hw₀' : ∀ y, w₀' y ≠ 0) :
    insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4)
        (gaugeTransform L.toPiece.frame u (signedTransform L.toPiece.frame χ ξ))
        (gaugeTransform L.toPiece.frame u (signedTransform L.toPiece.frame χ B))
        (gaugeTransform R.toPiece.frame v (signedTransform R.toPiece.frame χ' η))
        (gaugeTransform R.toPiece.frame v (signedTransform R.toPiece.frame χ' B')))
      (gluedPoints i k L.toPiece.frame R.toPiece.frame p p' 0) X.isTwist X.isComplexField =
    insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4)
        (gaugeTransform L.toPiece.frame u₀ ξ) (gaugeTransform L.toPiece.frame u₀ B)
        (gaugeTransform R.toPiece.frame v₀ η) (gaugeTransform R.toPiece.frame v₀ B'))
      (gluedPoints i k L.toPiece.frame R.toPiece.frame p p' 0) X.isTwist X.isComplexField := by
  have hc := hχ.conj (fun n => hL.isAdmissible.isOpen_region n) h₀.mem_gaugeGroup_left
    h₁.mem_gaugeGroup_left h₀.isRegularToward_left.exists_norm_le
    h₁.isRegularToward_left.exists_norm_le
  have hc' := hχ'.conj (fun n => hR.isAdmissible.isOpen_region n) h₀.mem_gaugeGroup_right
    h₁.mem_gaugeGroup_right h₀.isRegularToward_right.exists_norm_le
    h₁.isRegularToward_right.exists_norm_le
  have key := h.insertionSign_eq hU hL hR hT hr₁ hr₂ h₀.isRegularToward_left
    h₀.isRegularToward_right h₀.apply_neck hc hc' fun t t' y ht ht' => ?_
  · simpa only [hχ.isSignedField.signedTransform_conj L.toPiece.isTwist.ne_zero
      h₀.mem_gaugeGroup_left h₁.mem_gaugeGroup_left, hχ'.isSignedField.signedTransform_conj
      R.toPiece.isTwist.ne_zero h₀.mem_gaugeGroup_right h₁.mem_gaugeGroup_right] using key
  · obtain ⟨γ₀, hγ₀⟩ := h₀.exists_sign
    obtain ⟨γ₁, hγ₁⟩ := h₁.exists_sign
    have hs {a b : ℍ[ℝ]} {γ : ℤˣ} (h : a = ((γ : ℤ) : ℝ) • b) : a = b ∨ a = -b := by
      rcases Int.units_eq_one_or γ with h1 | h1 <;> simp [h, h1]
    have h2 := hs (hγ₀ t t' y ht ht')
    have h3 := hs (hγ₁ t t' y ht ht')
    set a := L.neck (t, y)
    set b := R.neck (t', y)
    have h4 : w₀ y * χ a * u a = w₀' y * χ' b * v b ∨ w₀ y * χ a * u a = -(w₀' y * χ' b * v b) := by
      have h5 := mul_eq_or_eq_neg (.inl (rfl : θ₀ y = θ₀ y)) h3
      rw [← mul_assoc, ← mul_assoc, hθ, hθ'] at h5
      rcases hχθ t y ht with h6 | h6 <;> rcases hχθ' t' y ht' with h7 | h7 <;>
        rcases h5 with h5 | h5 <;> simp [a, b, h6, h7, h5]
    have h5 : ((fun x => (u₀ x)⁻¹) * χ * u) a = (w₀ y * u₀ a)⁻¹ * (w₀ y * χ a * u a) := by
      simp [mul_assoc, hw₀ y]
    have h6 : ((fun x => (v₀ x)⁻¹) * χ' * v) b = (w₀' y * v₀ b)⁻¹ * (w₀' y * χ' b * v b) := by
      simp [mul_assoc, hw₀' y]
    rw [h5, h6]
    refine mul_eq_or_eq_neg (h2.imp (congrArg _) fun h => ?_) h4
    rw [h, inv_neg]

end TwistedHalf

end FurtherProofs.PropertyP
