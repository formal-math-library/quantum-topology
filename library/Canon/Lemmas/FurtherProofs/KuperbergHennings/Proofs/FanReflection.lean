/-
Fans of the two handlebodies carried into each other.
-/
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph

/-!
# Fans under half turns

The half turn `halfTurn` of `ℝ³` about the first axis exchanges the two half spaces `v₂ > 0` and
`v₂ < 0`.  So it carries a fan with the sign `ε` to a fan with the sign `-ε`, for the frame field
whose second and third vector have the opposite directions.

## Main results

* `Kuperberg.IsPresentedFraming.IsFan.comp_halfTurn`: the fan after the half turn.
* `Kuperberg.IsPresentedFraming.IsFan.map_halfTurn`: a diffeomorphism which carries a frame
  field to its half turn carries the fans of one handlebody to fans of the other.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Kuperberg.IsPresentedFraming

/-- The half turn `(v₀, v₁, v₂) ↦ (v₀, -v₁, -v₂)`. -/
def halfTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℝ ℝ, .neg ℝ, .neg ℝ]

@[simp] theorem halfTurn_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v 0 = v 0 := rfl

@[simp] theorem halfTurn_apply_one (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v 1 = -v 1 := rfl

@[simp] theorem halfTurn_apply_two (v : EuclideanSpace ℝ (Fin 3)) : halfTurn v 2 = -v 2 := rfl

@[simp] theorem halfTurn_halfTurn (v : EuclideanSpace ℝ (Fin 3)) : halfTurn (halfTurn v) = v := by
  ext i
  fin_cases i <;> simp

/-- The half turn commutes with the inversion. -/
theorem fanInversion_halfTurn (v : EuclideanSpace ℝ (Fin 3)) :
    fanInversion (halfTurn v) = halfTurn (fanInversion v) := by
  ext i
  fin_cases i <;> simp [fanInversion]

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace M'] [ChartedSpace B' M']

/-- The frame field with the second and the third vector reversed. -/
def turnedFrame (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (p : M) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p :=
  halfTurn.toLinearEquiv.trans (F p)

theorem turnedFrame_apply (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (p : M)
    (v : EuclideanSpace ℝ (Fin 3)) : turnedFrame F p v = F p (halfTurn v) :=
  rfl

theorem turnedFrame_symm_apply
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (p : M)
    (w : TangentSpace I p) : (turnedFrame F p).symm w = halfTurn ((F p).symm w) := by
  rw [LinearEquiv.symm_apply_eq, turnedFrame_apply, halfTurn_halfTurn, LinearEquiv.apply_symm_apply]

/-- The differential of the half turn. -/
theorem mfderiv_halfTurn (v w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) halfTurn v w = halfTurn w :=
  congrArg (fun L => L w) (halfTurn.toContinuousLinearEquiv.hasMFDerivAt (x := v)).mfderiv

/-- The differential of a map after the half turn. -/
theorem mfderiv_comp_halfTurn {Θ : EuclideanSpace ℝ (Fin 3) → M} {v : EuclideanSpace ℝ (Fin 3)}
    (hΘ : MDifferentiableAt (𝓡 3) I Θ (halfTurn v)) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) I (Θ ∘ halfTurn) v w = mfderiv (𝓡 3) I Θ (halfTurn v) (halfTurn w) := by
  rw [mfderiv_comp v hΘ halfTurn.toContinuousLinearEquiv.hasMFDerivAt.mdifferentiableAt]
  exact congrArg (mfderiv (𝓡 3) I Θ (halfTurn v)) (mfderiv_halfTurn v w)

/-- The velocity of the vertical lines after the half turn. -/
theorem fanVelocity_halfTurn {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {Θ : EuclideanSpace ℝ (Fin 3) → M} {v : EuclideanSpace ℝ (Fin 3)}
    (hΘ : MDifferentiableAt (𝓡 3) I Θ (halfTurn v)) :
    fanVelocity (turnedFrame F) (Θ ∘ halfTurn) v = -halfTurn (fanVelocity F Θ (halfTurn v)) := by
  have hsingle : halfTurn (EuclideanSpace.single 2 1) = -EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h := (mfderiv_comp_halfTurn hΘ (EuclideanSpace.single 2 1)).trans
    ((congrArg _ hsingle).trans (map_neg _ _))
  change (turnedFrame F (Θ (halfTurn v))).symm _ = _
  rw [turnedFrame_symm_apply, ← map_neg, fanVelocity, ← map_neg]
  exact congrArg (fun w => halfTurn ((F (Θ (halfTurn v))).symm w)) h

/-- The gradient of a function in the frame field with two vectors reversed. -/
theorem frameGradient_turnedFrame
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (f : M → ℝ) (q : M) :
    WithLp.toLp 2 (frameGradient (turnedFrame F) f q) =
      halfTurn (WithLp.toLp 2 (frameGradient F f q)) := by
  have h : ∀ i, halfTurn (EuclideanSpace.single i 1) =
      (![1, -1, -1] i : ℝ) • EuclideanSpace.single i (1 : ℝ) := fun i => by
    ext j
    fin_cases i <;> fin_cases j <;> simp
  ext i
  change mfderiv I 𝓘(ℝ, ℝ) f q (F q (halfTurn (EuclideanSpace.single i 1))) = _
  rw [h, map_smul, map_smul]
  fin_cases i <;> simp [frameGradient] <;> rfl

/-- **The half turn of a fan near a base point.** -/
theorem IsFanNear.comp_halfTurn
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {H S : Set M} {ε : ℝ}
    {Θ : EuclideanSpace ℝ (Fin 3) → M}
    (hΘ : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 → MDifferentiableAt (𝓡 3) I Θ v) {p : M}
    (h : IsFanNear F H S ε Θ p) : IsFanNear (turnedFrame F) H S (-ε) (Θ ∘ halfTurn) p := by
  obtain ⟨f, hf, hf', hdisc, hfan⟩ := h
  have hmem : ∀ {v : EuclideanSpace ℝ (Fin 3)}, 0 < -ε * v 2 ↔ 0 < ε * halfTurn v 2 :=
    fun {v} => by rw [halfTurn_apply_two, mul_neg, neg_mul]
  refine ⟨f, hf, hf', hdisc.mono fun q hq hB hv => hq hB ?_, fun x hx hxp => ?_⟩
  · rintro ⟨v, hv', hvq⟩
    exact hv ⟨halfTurn v, hmem.2 (by rwa [halfTurn_halfTurn]),
      (congrArg Θ (halfTurn_halfTurn v)).trans hvq⟩
  · have ht : Tendsto halfTurn (𝓝[{v | 0 < -ε * v 2}] x) (𝓝[{v | 0 < ε * v 2}] (halfTurn x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (halfTurn.continuous.continuousAt.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun v hv => hmem.1 hv)
    filter_upwards [ht.eventually (hfan (halfTurn x) (by simp [hx]) hxp), self_mem_nhdsWithin]
      with v hv hv0
    obtain ⟨h₁, h₂⟩ := hv
    rw [fanVelocity_halfTurn (hΘ _ (hmem.1 hv0)), frameGradient_turnedFrame]
    refine ⟨?_, fun a b ha hb hab => h₂ a b ha hb (halfTurn.injective ?_)⟩
    · rwa [inner_neg_right, halfTurn.inner_map_map, neg_mul_neg]
    · rw [map_add, map_smul, map_smul, ← neg_smul_neg, ← mul_neg]
      refine hab.trans ?_
      ext i
      fin_cases i <;> simp

/-- The complex conjugation of the closed disc. -/
def discConj : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  Complex.conjLIE.toHomeomorph.subtype fun z => by simp

theorem coe_discConj (z : Metric.closedBall (0 : ℂ) 1) :
    (discConj z : ℂ) = starRingEnd ℂ z :=
  rfl

/-- **The half turn of a fan.** -/
theorem IsFan.comp_halfTurn {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {H S : Set M} {g : ℕ} {γ : Fin g → Circle → M} {ε : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFan F H S γ ε e Θ) :
    IsFan (turnedFrame F) H S (fun j z => γ j z⁻¹) (-ε) (e ∘ halfTurn) (Θ ∘ halfTurn) := by
  obtain ⟨h1, h2, h3, h4, ⟨d, hd, hdisj, himg, hbd⟩, h6, h7, h8, h9⟩ := h
  have hmem : ∀ {v : EuclideanSpace ℝ (Fin 3)}, 0 < -ε * v 2 → 0 < ε * halfTurn v 2 :=
    fun {v} hv => by rwa [halfTurn_apply_two, mul_neg, ← neg_mul]
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < ε * v 2} :=
    isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous))
  have hdiff : ∀ {v : EuclideanSpace ℝ (Fin 3)}, 0 < ε * v 2 → MDifferentiableAt (𝓡 3) I Θ v :=
    fun {v} hv => (h2.contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt (by simp)
  have hvel : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < -ε * v 2 →
      fanVelocity (turnedFrame F) (Θ ∘ halfTurn) v = -halfTurn (fanVelocity F Θ (halfTurn v)) :=
      fun v hv => fanVelocity_halfTurn (hdiff (hmem hv))
  have hhalf : halfTurn '' {v | 0 < -ε * v 2} = {v | 0 < ε * v 2} := by
    ext v
    refine ⟨?_, fun hv => ⟨halfTurn v, ?_, halfTurn_halfTurn v⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact hmem hw
    · rwa [mem_ofPred_eq, halfTurn_apply_two, neg_mul_neg]
  have hplane : halfTurn '' {v | v 2 = 0} = {v | v 2 = 0} := by
    ext v
    refine ⟨?_, fun hv => ⟨halfTurn v, ?_, halfTurn_halfTurn v⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, halfTurn_apply_two, show w 2 = 0 from hw, neg_zero]
    · rw [mem_ofPred_eq, halfTurn_apply_two, show v 2 = 0 from hv, neg_zero]
  have hrange : ∀ j, range (d j ∘ discConj) = range (d j) := fun j =>
    discConj.surjective.range_comp (d j)
  refine ⟨?_, ?_, ?_, fun v hv => ?_, ⟨fun j => d j ∘ discConj, fun j => ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩, fun v hv hv' => ?_, fun v hv => ?_, fun x hx hγ => ?_, fun j => ?_⟩
  · refine h1.comp halfTurn.continuous.continuousOn fun v hv => ?_
    rwa [mem_ofPred_eq, halfTurn_apply_two, mul_neg, ← neg_mul]
  · exact h2.comp halfTurn.contDiff.contMDiff.contMDiffOn fun v hv => hmem hv
  · exact fun v hv w hw hvw => halfTurn.injective (h3 (hmem hv) (hmem hw) hvw)
  · rw [show ⇑(mfderiv (𝓡 3) I (Θ ∘ halfTurn) v) = _ ∘ halfTurn from
      funext (mfderiv_comp_halfTurn (hdiff (hmem hv)))]
    exact (h4 _ (hmem hv)).comp halfTurn.bijective
  · exact (hd j).1.comp discConj.isEmbedding
  · rw [hrange]
    exact (hd j).2.1
  · intro z
    change d j (discConj z) ∈ S ↔ _
    rw [(hd j).2.2.1, coe_discConj, RCLike.norm_conj]
  · intro z u hzu
    exact (hd j).2.2.2.1 _ _ (by rw [coe_discConj, hzu, Circle.coe_inv_eq_conj])
  · rw [hrange]
    exact fun z => (hd j).2.2.2.2 _
  · intro i j hij
    simpa only [hrange] using hdisj hij
  · simp only [hrange]
    rw [image_comp, hhalf, himg]
  · simp only [hrange]
    rw [image_comp, hplane]
    exact hbd
  · rw [Function.comp_apply, h6 _ ?_ (by rwa [halfTurn.norm_map]), fanInversion_halfTurn]
    · rfl
    · rwa [halfTurn_apply_two, mul_neg, ← neg_mul]
  · rw [hvel v hv, norm_neg, halfTurn.norm_map]
    simpa using h7 _ (hmem hv)
  · obtain ⟨ν, hν, hν0, hnormal, hdisc⟩ := h8 (halfTurn x) (by simp [hx]) fun j hz =>
      hγ j (hz.trans (congrArg (γ j) inv_one.symm))
    refine ⟨-halfTurn ν, ?_, by simpa using hν0, fun c hc hmem' hc0 => ?_, fun hS => ?_⟩
    · have ht : Tendsto halfTurn (𝓝[{v | 0 < -ε * v 2}] x) (𝓝[{v | 0 < ε * v 2}] (halfTurn x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (halfTurn.continuous.continuousAt.mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun v hv => hmem hv)
      refine (((halfTurn.continuous.neg.tendsto ν).comp (hν.comp ht))).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with v hv
      rw [hvel v hv, norm_neg, halfTurn.norm_map, smul_neg, ← map_smul]
      rfl
    · have h := hnormal c hc hmem' hc0
      refine (congrArg (inner ℝ _) (turnedFrame_symm_apply F (Θ (halfTurn x)) _)).trans ?_
      rw [inner_neg_left, halfTurn.inner_map_map, neg_eq_zero]
      exact h
    · obtain ⟨hC, hT⟩ := hdisc hS
      let r : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℝ ℝ, .neg ℝ]
      let P : EuclideanSpace ℝ (Fin 2) → M := fun p => Θ !₂[p 0, p 1, 0]
      have hP : (fun p : EuclideanSpace ℝ (Fin 2) => (Θ ∘ halfTurn) !₂[p 0, p 1, 0]) = P ∘ r :=
        funext fun p => congrArg Θ (by ext i; fin_cases i <;> simp [r])
      have hr : r !₂[x 0, x 1] = !₂[halfTurn x 0, halfTurn x 1] := by
        ext i
        fin_cases i <;> simp [r]
      have hC' : ContMDiffAt (𝓡 2) I 1 P (r !₂[x 0, x 1]) := by rwa [hr]
      have hrd := r.toContinuousLinearEquiv.hasMFDerivAt (x := !₂[x 0, x 1])
      refine ⟨?_, fun w s hw => ?_⟩
      · rw [hP]
        exact hC'.comp _ r.contDiff.contMDiff.contMDiffAt
      · have h1 : mfderiv (𝓡 2) I (P ∘ r) !₂[x 0, x 1] w =
            mfderiv (𝓡 2) I P (r !₂[x 0, x 1]) (r w) := by
          rw [mfderiv_comp _ (hC'.mdifferentiableAt one_ne_zero) hrd.mdifferentiableAt]
          exact congrArg (fun L => mfderiv (𝓡 2) I P (r !₂[x 0, x 1]) (L w)) hrd.mfderiv
        have h2 : planeVelocity (turnedFrame F) (Θ ∘ halfTurn) x w =
            halfTurn (planeVelocity F Θ (halfTurn x) (r w)) := by
          refine (turnedFrame_symm_apply F (Θ (halfTurn x)) _).trans (congrArg halfTurn ?_)
          rw [hP, planeVelocity, ← hr]
          exact congrArg (F (Θ (halfTurn x))).symm h1
        refine r.map_eq_zero_iff.1 (hT (r w) (-s) ?_)
        rw [← halfTurn_halfTurn (planeVelocity F Θ (halfTurn x) (r w)), ← h2, hw, smul_neg, map_neg,
          map_smul, halfTurn_halfTurn, neg_smul]
  · change IsFanNear _ _ _ _ _ (γ j 1⁻¹)
    rw [inv_one]
    exact (h9 j).comp_halfTurn fun v hv => hdiff hv

/-- **The fans of the two handlebodies.** A diffeomorphism which exchanges the two handlebodies and
carries the frame field `F` to its half turn carries the fans of one of them to fans of the
other. -/
theorem IsFan.map_halfTurn (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p (halfTurn v))) {H S : Set M} {H' S' : Set M'}
    (hH : φ '' H = H') (hS : φ '' S = S') {g : ℕ} {γ : Fin g → Circle → M}
    {γ' : Fin g → Circle → M'} (hγ : ∀ j z, φ (γ j z⁻¹) = γ' j z) {ε : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} {e' : EuclideanSpace ℝ (Fin 3) → M'}
    (he : ∀ v, φ (e (halfTurn v)) = e' v) (h : IsFan F H S γ ε e Θ) :
    IsFan G H' S' γ' (-ε) e' (φ ∘ Θ ∘ halfTurn) := by
  have h1 := h.comp_halfTurn.map_diffeomorph φ (G := G) hG
  rwa [hH, hS, show (fun j z => φ (γ j z⁻¹)) = γ' from funext fun j => funext (hγ j),
    show φ ∘ e ∘ halfTurn = e' from funext he] at h1

end Kuperberg.IsPresentedFraming

end
