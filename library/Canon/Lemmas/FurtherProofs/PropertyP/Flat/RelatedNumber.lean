/-
Spaces whose flat connections are all related to the connection zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckTurn

/-!
# Spaces whose flat connections are related

If on a space with circles double-valued gauge transformations carry the connection zero to all flat
connections with trivial ends, the number of solutions without insertions is not zero.  There are
finitely many classes then, since a flat connection whose values are multiples of one quaternion is
equivalent to zero if its half is related to zero.

## Main results

* `FurtherProofs.PropertyP.IsDoubleGauge.exists_gaugeTransform_eq`: the double of a connection.
* `FurtherProofs.PropertyP.IsCircleMotion.number_ne_zero`: the number is not zero.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Double

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {g g' : G}
  {e : Fin 4 → (x : M) → TangentSpace I x} {w : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {c : ℍ[ℝ]}

/-- Near each point a double-valued gauge transformation which carries zero to `A` is up to sign a
solution of the equation `du = u A`. -/
theorem IsDoubleGauge.exists_frameDeriv_eq (h : IsDoubleGauge e q w 0 A) (x : M) :
    ∃ u : M → ℍ[ℝ], ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ u x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) ∧ ∀ i, frameDeriv e i u x = u x * A i x := by
  obtain ⟨u, hu, hwu, hA⟩ := h.exists_contMDiffAt x
  have h0 : u x ≠ 0 := fun h0 => h.ne_zero x (by simpa [h0] using hwu.self_of_nhds)
  exact ⟨u, hu, h0, hwu, fun i => by
    rw [frameDeriv_eq_of_gaugeTransform (A := 0) h0, hA]
    simp⟩

/-- The conjugate of a quaternion which commutes with the connection is constant. -/
theorem IsDoubleGauge.conj_eq [IsManifold I ∞ M] [PreconnectedSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (h : IsDoubleGauge e q w 0 A)
    (hA : ∀ i x, A i x * c = c * A i x) (x y : M) :
    w x * c * (w x)⁻¹ = w y * c * (w y)⁻¹ := by
  have h1 : ∀ {u : M → ℍ[ℝ]} {x : M}, (∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) →
      (fun y => w y * c * (w y)⁻¹) =ᶠ[𝓝 x] fun y => u y * c * (u y)⁻¹ := fun {u x} h1 => by
    filter_upwards [h1] with y hy
    rcases hy with hy | hy <;> simp [hy, inv_neg]
  have h2 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w y * c * (w y)⁻¹ := fun x => by
    obtain ⟨u, hu, h0, hwu, -⟩ := h.exists_frameDeriv_eq x
    exact (contMDiffAt_mul (contMDiffAt_mul hu contMDiffAt_const)
      (contMDiffAt_inv hu h0)).congr_of_eventuallyEq (h1 hwu)
  refine (isClopen_of_frameDeriv_eq_zero he h2 (fun i x => ?_) _).eq_univ ⟨y, rfl⟩ |>.ge
    (mem_univ x)
  obtain ⟨u, hu, h0, hwu, hA'⟩ := h.exists_frameDeriv_eq x
  have hu' := hu.mdifferentiableAt (by simp)
  rw [frameDeriv_eq_of_eventuallyEq (h1 hwu) i,
    frameDeriv_fun_mul e i (p := fun y => u y * c) (q := fun y => (u y)⁻¹)
      ((contMDiffAt_mul hu contMDiffAt_const).mdifferentiableAt (by simp))
      ((contMDiffAt_inv hu h0).mdifferentiableAt (by simp)),
    frameDeriv_inv hu' h0, frameDeriv_fun_mul e i hu' mdifferentiableAt_const, hA',
    frameDeriv_fun_const, inv_mul_cancel_left₀ h0, mul_zero, zero_add, mul_assoc (u x) (A i x), hA]
  noncomm_ring

/-- **The double of a connection** whose values are multiples of one quaternion is equivalent to
zero if the connection is related to zero. -/
theorem IsDoubleGauge.exists_gaugeTransform_eq [IsManifold I ∞ M] [PreconnectedSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k)
    (h : IsDoubleGauge e q w 0 A) (hg : q g' * q g = -(q g * q g'))
    (hA : ∀ i x, A i x = ⟪q g, A i x⟫ • q g) :
    ∃ u ∈ gaugeGroup I q, gaugeTransform e u 0 = A + A := by
  have hc : ∀ i x, A i x * q g = q g * A i x := fun i x => by
    rw [hA, smul_mul_assoc, mul_smul_comm]
  have hs := ht.ne_zero g'
  have hs' : (q g')⁻¹ * q g = -(q g * (q g')⁻¹) := by
    rw [← neg_mul, eq_mul_inv_iff_mul_eq₀ hs, mul_assoc, neg_eq_iff_eq_neg.1 hg.symm, mul_neg,
      inv_mul_cancel_left₀ hs]
  have hc' : ∀ i x, (q g')⁻¹ * A i x = -(A i x * (q g')⁻¹) := fun i x => by
    rw [hA, mul_smul_comm, hs', smul_neg, smul_mul_assoc]
  -- the constant quaternion anticommutes
  have h1 : ∀ x, q g' * (w x * q g * (w x)⁻¹) = -(w x * q g * (w x)⁻¹ * q g') := fun x => by
    have h1 := h.conj_eq he hc (g' • x) x
    have h3 : w (g' • x) * q g * (w (g' • x))⁻¹ =
        q g' * (w x * ((q g')⁻¹ * q g * q g') * (w x)⁻¹) * (q g')⁻¹ := by
      rcases h.smul g' x with h3 | h3 <;> simp [h3, mul_assoc, inv_neg]
    rw [h3, hs', neg_mul, inv_mul_cancel_right₀ hs] at h1
    have h4 := congrArg (· * q g') h1
    simp only [mul_assoc, inv_mul_cancel₀ hs, mul_one] at h4 ⊢
    rw [← h4]
    noncomm_ring
  let E : (M → ℍ[ℝ]) → M → ℍ[ℝ] := fun u x => (q g')⁻¹ * (u x)⁻¹ * q g' * u x
  have h2 : ∀ {u : M → ℍ[ℝ]} {x : M}, (∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) →
      E w =ᶠ[𝓝 x] E u := fun {u x} h1 => by
    filter_upwards [h1] with y hy
    rcases hy with hy | hy <;> simp [E, hy, inv_neg]
  refine ⟨E w, ⟨fun x => ?_, fun x => ?_, fun k x => ?_⟩, funext₂ fun i x => ?_⟩
  · obtain ⟨u, hu, h0, hwu, -⟩ := h.exists_frameDeriv_eq x
    exact (contMDiffAt_mul (contMDiffAt_mul (contMDiffAt_mul contMDiffAt_const
      (contMDiffAt_inv hu h0)) contMDiffAt_const) hu).congr_of_eventuallyEq (h2 hwu)
  · simp [E, h.norm_eq_one, ht.norm_eq_one]
  · have h3 : E w (k • x) = (q g')⁻¹ * (q k * (w x)⁻¹ * (q k)⁻¹) * q g' *
        (q k * w x * (q k)⁻¹) := by
      rcases h.smul k x with h3 | h3 <;> simp [E, h3, mul_assoc, inv_neg]
    rw [h3, ht.conj_comm hG]
    simp [E, mul_assoc, ht.ne_zero k]
  · obtain ⟨u, hu, h0, hwu, hA'⟩ := h.exists_frameDeriv_eq x
    have hu' := hu.mdifferentiableAt (by simp)
    rw [gaugeTransform_congr (h2 hwu)]
    have h3 : frameDeriv e i (E u) x = E u x * A i x + A i x * E u x := by
      have h3 : frameDeriv e i (fun y => (q g')⁻¹ * (u y)⁻¹ * q g') x =
          -((q g')⁻¹ * A i x) * ((u x)⁻¹ * q g') := by
        rw [frameDeriv_fun_mul e i (p := fun y => (q g')⁻¹ * (u y)⁻¹) (contMDiffAt_mul
          contMDiffAt_const (contMDiffAt_inv hu h0) |>.mdifferentiableAt (by simp))
          mdifferentiableAt_const, frameDeriv_fun_mul e i mdifferentiableAt_const
          ((contMDiffAt_inv hu h0).mdifferentiableAt (by simp)), frameDeriv_fun_const,
          frameDeriv_fun_const, frameDeriv_inv hu' h0, hA', inv_mul_cancel_left₀ h0]
        noncomm_ring
      rw [frameDeriv_fun_mul e i (p := fun y => (q g')⁻¹ * (u y)⁻¹ * q g') (contMDiffAt_mul
        (contMDiffAt_mul contMDiffAt_const (contMDiffAt_inv hu h0)) contMDiffAt_const
          |>.mdifferentiableAt (by simp)) hu', h3, hA', hc', neg_neg]
      simp only [E, mul_assoc]
    have h4 : A i x * E u x = E u x * A i x := by
      have h4 : q g' * (u x * q g * (u x)⁻¹) = -(u x * q g * (u x)⁻¹ * q g') := by
        have h4 := h1 x
        rcases hwu.self_of_nhds with h5 | h5 <;> simpa [h5, inv_neg] using h4
      have h5 : E u x * q g = (q g')⁻¹ * (u x)⁻¹ * (q g' * (u x * q g * (u x)⁻¹)) * u x := by
        simp [E, mul_assoc, h0]
      have h6 : q g * E u x = -((q g')⁻¹ * q g * (u x)⁻¹ * q g' * u x) := by
        rw [hs']
        simp [E, mul_assoc]
      rw [hA, smul_mul_assoc, mul_smul_comm, h5, h4, h6]
      simp [mul_assoc, h0]
    have h5 : E u x ≠ 0 := by simp [E, h0, hs]
    rw [gaugeTransform, h3, h4, ← mul_add, inv_mul_cancel_left₀ h5]
    simp

end Double

variable {X : TwistedSpace} {p : Fin 4} {ℓ : ℝ} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}

attribute [local instance] isEmpty_fin_length_nil

/-- **The number is not zero** if double-valued gauge transformations carry the connection zero to
all flat connections with trivial ends. -/
theorem IsCircleMotion.number_ne_zero
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (H : ∀ A, IsFlatConnection X A → ∃ w, IsDoubleGauge X.frame pairTwist w 0 A) :
    number X [] ≠ 0 := by
  have := hX.preconnectedSpace_carrier
  have hinj := h.injective_deformationOperator (κ := Unit) (B := fun _ => 0)
    (h0 := isConnection_zero _) (hm0 := memLp_deformationPotential_zero X) hX hp hγ
    fun A hA hAq => ⟨(), by
      obtain ⟨w, hw⟩ := H _ (.of_isNear_zero (hA (1 / 2)).1 (hA _).2.1 (hA _).2.2)
      obtain ⟨u, hu, hu'⟩ := hw.exists_gaugeTransform_eq X.isLocalFrameOn X.isTwist
        (fun k l => mul_comm k l) hγ fun i x => by
          simp only [Pi.smul_apply, inner_smul_right, mul_smul, ← hAq]
      exact .symm ⟨u, hu, by rw [hu', ← add_smul, add_halves, one_smul]⟩⟩
  let C : Insertions X.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place X.toPiece)).length) (Fin 0) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  let κ := Quotient (insertionSetoid X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) C 0)
  have : Finite κ := (h.isCountData_nil hX hp hγ hinj C).finite_quotient hX (c := 0)
    fun A D hA hAb hD => (hp.index_eq_charge hX hA hAb hD).trans (zero_add _).symm
  have := Fintype.ofFinite κ
  have hB : ∀ k : κ, IsFlatConnection X k.out.1.1 := fun k => by
    obtain ⟨⟨h1, h2⟩, -⟩ := k.out.2
    exact .of_isNear_zero h1.isConnection h2
      (h1.curvature_eq_zero X.isExhaustion (isConnection_zero _) (curvature_zero _) h2)
  have hB' : ∀ A, IsFlatConnection X A →
      ∃! k : κ, IsGaugeEquivalent X.frame pairTwist A k.out.1.1 := fun A hA => by
    obtain ⟨A', hA', h0, hAA'⟩ := hA.exists_isNear hX
    let z : insertionsNear X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) C 0 :=
      ⟨(A', isEmptyElim), ⟨hA'.isSolution, h0⟩, isEmptyElim, Subsingleton.elim _ _⟩
    have h1 := Quotient.mk_out (s := insertionSetoid X.isLocalFrameOn 0 C 0) z
    refine ⟨⟦z⟧, hAA'.trans h1.1.symm, fun l hl => ?_⟩
    rw [← Quotient.out_eq l]
    exact Quotient.sound ⟨hl.symm.trans hAA', Subsingleton.elim _ _⟩
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_number_eq_sum hX hp hγ hB hB'
  obtain ⟨k, ⟨g, hg, hk⟩, -⟩ := hB' 0 (.of_isNear_zero (isConnection_zero _) (.refl _)
    (curvature_zero _))
  have h1 : ∀ l, σ l = σ k := fun l => by
    obtain ⟨w, hw⟩ := H _ (hB l)
    exact hσ' l k _ (hk ▸ hw.inv.mul X.isTwist.ne_zero hg)
  have : Nonempty κ := ⟨k⟩
  simp [hσ, h1]

end FurtherProofs.PropertyP
