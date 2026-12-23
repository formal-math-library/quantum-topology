/-
The index on a union of two halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.IndexSum
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeLevel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlicingUnion

/-!
# The index on a union

On the union of two halves along a long neck the index of the deformation operator of the connection
zero is the sum of the degrees of the halves, with opposite weights.  So at every connection of
finite energy the index is this sum and twice the charge.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_index_zero_eq`: the connection zero.
* `FurtherProofs.PropertyP.TwistedHalf.exists_index_union_eq`: connections of finite energy.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {b : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
  {b' : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {k : M → V →L[ℝ] W} {k' : N → V →L[ℝ] W}

/-- **Multiplication with fields commutes with cutting off** if they agree where the cut-off does
not vanish. -/
theorem IsTwistedCutoff.commutesUpTo_zero (h : IsTwistedCutoff G e' e j δ χ χ')
    (hb : ∀ J, (b J).1 =ᵐ[frameVolume e] fun x => k x (J.1.1 x).1)
    (hb' : ∀ J, (b' J).1 =ᵐ[frameVolume e'] fun x => k' x (J.1.1 x).1)
    (hk : ∀ x, χ x ≠ 0 → k' x = k (j x)) : CommutesUpTo j χ b b' 0 := fun J J' F' hJ' hF' => by
  have h1 : b' J' = F' := Subtype.ext (Lp.ext (by
    filter_upwards [hb' J', hJ', hF', h.identification.ae_eq_comp (hb J)] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    by_cases hx : χ x = 0
    · rw [hx, zero_smul, zero_smul, map_zero]
    · rw [h4 (by_contra fun h5 => hx (h.cutoff.eq_zero h5)), hk x hx]
      exact (k (j x)).map_smul (χ x) _))
  rw [h1, sub_self, norm_zero, zero_mul]

omit [SigmaCompactSpace N] in
/-- Unknowns and equations on a set live on every larger set. -/
theorem LivesIn.mono [FiniteDimensional ℝ V] {U X : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X] {K K' : Set N}
    {B : U →L[ℝ] TwistedLp s W₀ 2 (frameVolume e')}
    {C : TwistedJets r V₀ he' →L[ℝ] X} (h : LivesIn K B C) (hK : K ⊆ K') : LivesIn K' B C where
  ae_eq_zero u := (h.ae_eq_zero u).mono fun _ hx hxK => hx fun h => hxK (hK h)
  eq_zero J hJ := h.eq_zero J (hJ.mono fun _ hx hxK => hx (hK hxK))

end Cut

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} (ht : IsTwist e q)
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)} {ζ : M → ℝ}
  (hζ : IsWeightFunction e G ζ)

/-- The deformation operator of the connection zero with a weight is a constant symbol in the
derivatives plus multiplication with a field. -/
theorem exists_hasSymbol_weight {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : D = deformationOperator ht h0 hm0 +
      gradientTerm ht he hζ ∘L twistedValue (twistForm q) imaginaryForms he) :
    ∃ b : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e), HasSymbol D symbolSum b ∧
      ∀ J, (b J).1 =ᵐ[frameVolume e] fun x =>
        (deformationPotential he 0 x + symbolAt e deformationSymbol ζ x) (J.1.1 x).1 := by
  subst hD
  refine ⟨(twistedField (frameVolume e) _ hm0 (ht.isTwistedField_deformationPotential h0) +
    gradientTerm ht he hζ) ∘L twistedValue (twistForm q) imaginaryForms he, fun J => ?_,
    fun J => ?_⟩
  · set D := deformationOperator ht h0 hm0 J
    set B := gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he J)
    set F := fieldMulL (frameVolume e) _ hm0 (jetValue he FormSpace J.1)
    set S := jetMap he (symbolSum.comp (.snd ℝ FormSpace (Fin 4 → FormSpace))) J.1
    have h3 : D.1 = S + F := by
      refine Lp.ext ?_
      filter_upwards [coeFn_deformationOperator ht h0 hm0 J, Lp.coeFn_add S F,
        coeFn_jetMap he (symbolSum.comp (.snd ℝ FormSpace (Fin 4 → FormSpace))) J.1,
        coeFn_fieldMulL hm0 (jetValue he FormSpace J.1), coeFn_jetValue he J.1]
        with x h3 h4 h5 h6 h7
      rw [h3, h4, Pi.add_apply, h5, h6, h7]
      exact congrArg (· + _) (symbolSum_apply _).symm
    exact (congrArg (· + B.1) h3).trans (add_assoc S F B.1)
  · set F := fieldMulL (frameVolume e) _ hm0 (jetValue he FormSpace J.1)
    set B := gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he J)
    filter_upwards [Lp.coeFn_add F B.1, coeFn_fieldMulL hm0 (jetValue he FormSpace J.1),
      coeFn_twistedField (hζ.memLp_top he) (hζ.isTwistedField ht)
        (twistedValue (twistForm q) imaginaryForms he J), coeFn_jetValue he J.1] with x h1 h2 h3 h4
    refine h1.trans ?_
    rw [Pi.add_apply, h2, h4]
    refine congrArg _ (h3.trans ?_)
    exact congrArg _ h4

end Symbol

/-- Early times on the neck lie before the middle. -/
theorem eventually_div_sub_one_le {X : Type*} [TopologicalSpace X] {s : X → ℝ} (hs : Continuous s)
    {x : X} {n T : ℝ} (hn : 0 ≤ n) (hx : s x ≤ n) (hT : 2 * n + 1 ≤ T) :
    ∀ᶠ y in 𝓝 x, s y / T - 1 ≤ -1 / 2 := by
  filter_upwards [hs.continuousAt.eventually_lt_const (show s x < n + 1 / 2 by linarith)] with y hy
  have h1 : s y / T ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {G : Type*} [Group G] [MulAction G M] [MulAction G P]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : P) → TangentSpace I x}
  {j : OpenPartialHomeomorph P M} {s : P → ℝ} {σ : M → ℝ} {T : ℝ}

/-- The derivatives of the time on a neck and on its half. -/
theorem IsNeckHalf.frameDeriv_time (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : IsNeckTimeFunction G e σ) {x : P} (hx : x ∈ j.source)
    (i : Fin 4) : frameDeriv e i σ (j x) = frameDeriv e' i s x := by
  have h1 : σ ∘ j =ᶠ[𝓝 x] fun y => s y - T := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [h.source_eq] at hy
    exact h.apply_eq y hy
  have h2 := frameDeriv_comp_real (e := e') (i := i) (p := fun t => t - T) (t := s) (x := x)
    (by fun_prop) (hs.contMDiff.mdifferentiableAt (by simp))
  rw [deriv_sub_const_fun, deriv_id'', one_mul] at h2
  rw [← h.identification.frameDeriv_comp hx i (hσ.contMDiff.mdifferentiableAt (by simp)), ← h2,
    frameDeriv, h1.mfderiv_eq]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ P]
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}

/-- The terms without derivatives of the operator with a weight on a neck and on its half. -/
theorem IsNeckHalf.symbol_time (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : IsNeckTimeFunction G e σ) {x : P} (hx : x ∈ j.source)
    (δ : ℝ) : deformationPotential he' 0 x + symbolAt e' deformationSymbol (fun x => δ * s x) x =
      deformationPotential he 0 (j x) +
        symbolAt e deformationSymbol (fun y => δ * σ y) (j x) := by
  rw [deformationPotential_comp (he := he) (A := 0) (B := 0) h.identification hx fun _ => rfl]
  simp only [symbolAt, frameDeriv_const_mul (hs.contMDiff.mdifferentiableAt (x := x) (by simp)),
    frameDeriv_const_mul (hσ.contMDiff.mdifferentiableAt (x := j x) (by simp)),
    h.frameDeriv_time hs hσ hx]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace P] [BorelSpace P]
  [BoundarylessManifold I P] [SigmaCompactSpace P] [T2Space P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q] [MeasurableSpace Q] [BorelSpace Q] [BoundarylessManifold I Q]
  [SigmaCompactSpace Q] [T2Space Q] [MulAction G Q]
  {e₂ : Fin 4 → (x : Q) → TangentSpace I x} {he₂ : IsLocalFrameOn I E ∞ e₂ univ}
  {k : OpenPartialHomeomorph Q M} {s₂ : Q → ℝ} {q : G → ℍ[ℝ]} {δ : ℝ}
  {D b : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {D₁ b₁ : TwistedJets (twistForm q) imaginaryForms he' →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e')}
  {D₂ b₂ : TwistedJets (twistForm q) imaginaryForms he₂ →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e₂)}
  {l₁ m₁ l₂ m₂ : ℕ}
  {B₁ : (Fin l₁ → ℝ) →L[ℝ] TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e')}
  {C₁ : TwistedJets (twistForm q) imaginaryForms he' →L[ℝ] Fin m₁ → ℝ}
  {B₂ : (Fin l₂ → ℝ) →L[ℝ] TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e₂)}
  {C₂ : TwistedJets (twistForm q) imaginaryForms he₂ →L[ℝ] Fin m₂ → ℝ}
  {S₁ : (TwistedJets (twistForm q) imaginaryForms he' × (Fin l₁ → ℝ)) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e') × (Fin m₁ → ℝ)}
  {S₂ : (TwistedJets (twistForm q) imaginaryForms he₂ × (Fin l₂ → ℝ)) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e₂) × (Fin m₂ → ℝ)} {n c d : ℝ}

/-- **The index with a weight on a long neck** is the sum of the indices on the halves. -/
theorem IsLongNeck.index_eq_add (h : IsLongNeck G e' e₂ e j k s s₂ σ T)
    (ht : IsTwist e q) (ht₁ : IsTwist e' q) (ht₂ : IsTwist e₂ q)
    (hd : ∀ t, |deriv neckLeft t| ≤ d ∧ |deriv neckRight t| ≤ d)
    (hD : HasSymbol D symbolSum b) (hb : ∀ J, (b J).1 =ᵐ[frameVolume e] fun x =>
      (deformationPotential he 0 x + symbolAt e deformationSymbol (fun y => δ * σ y) x) (J.1.1 x).1)
    (hD₁ : HasSymbol D₁ symbolSum b₁) (hb₁ : ∀ J, (b₁ J).1 =ᵐ[frameVolume e'] fun x =>
      (deformationPotential he' 0 x + symbolAt e' deformationSymbol (fun y => δ * s y) x)
        (J.1.1 x).1)
    (hD₂ : HasSymbol D₂ symbolSum b₂) (hb₂ : ∀ J, (b₂ J).1 =ᵐ[frameVolume e₂] fun x =>
      (deformationPotential he₂ 0 x + symbolAt e₂ deformationSymbol (fun y => -δ * s₂ y) x)
        (J.1.1 x).1)
    (hl₁ : LivesIn {x | s x ≤ n} B₁ C₁) (hl₂ : LivesIn {x | s₂ x ≤ n} B₂ C₂)
    (hS₁ : S₁.toContinuousLinearMap = stabilised D₁ B₁ C₁)
    (hS₂ : S₂.toContinuousLinearMap = stabilised D₂ B₂ C₂) (hc0 : 0 ≤ c)
    (hc₁ : ∀ w, ‖S₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖S₂.symm w‖ ≤ c * ‖w‖) (hn : 0 ≤ n)
    (hT : 2 * n + 1 ≤ T) (hdT : d ≤ T) (hcT : 8 * (c * (‖symbolSum‖ * d)) ≤ T) :
    IsFredholm D ∧ D.toLinearMap.index = D₁.toLinearMap.index + D₂.toLinearMap.index := by
  have hT0 : 0 < T := by linarith
  have h₁ := h.isTwistedCutoff_left hT0 hd
  have h₂ := h.isTwistedCutoff_right hT0 hd
  have hk₁ := fun x hx =>
    h.left.symbol_time (he := he) (he' := he') h.time_left h.time (x := x) hx δ
  have hk₂ := fun x hx =>
    h.right.symbol_time (he := he) (he' := he₂) h.time_right h.time.neg (x := x) hx (-δ)
  simp only [neg_mul_neg] at hk₂
  refine index_eq_add_of_twistedCutoffs hD hD₁ hD₂ ht ht₁ ht₂ h₁ h₂
    (fun y => neckLeft_mul_self_add _) (η := 0) (c := c)
    (h₁.commutesUpTo_zero hb hb₁ fun x hx =>
      hk₁ x (by_contra fun h => hx (h₁.cutoff.eq_zero h)))
    (h₁.symm.commutesUpTo_zero hb₁ hb fun y hy => ?_)
    (h₂.commutesUpTo_zero hb hb₂ fun x hx =>
      hk₂ x (by_contra fun h => hx (h₂.cutoff.eq_zero h)))
    (h₂.symm.commutesUpTo_zero hb₂ hb fun y hy => ?_) le_rfl ((div_le_one hT0).2 hdT)
    (fun x hx => ?_) (fun x hx => ?_) hl₁ hl₂ hS₁ hS₂ hc0 hc₁ hc₂ ?_
  · have hy1 : y ∈ j.target := by_contra fun h => hy (h₁.symm.cutoff.eq_zero h)
    rw [hk₁ _ (j.map_target hy1), j.right_inv hy1]
  · have hy1 : y ∈ k.target := by_contra fun h => hy (h₂.symm.cutoff.eq_zero h)
    rw [hk₂ _ (k.map_target hy1), k.right_inv hy1]
  · exact (eventually_div_sub_one_le h.time_left.contMDiff.continuous hn hx hT).mono fun y =>
      neckLeft_eq_one
  · exact (eventually_div_sub_one_le h.time_right.contMDiff.continuous hn hx hT).mono fun y hy =>
      neckRight_eq_one (by linarith)
  · have h1 : 8 * (c * (‖symbolSum‖ * (d / T) + 0)) = 8 * (c * (‖symbolSum‖ * d)) / T := by ring
    rwa [h1, div_le_one hT0]

end Half

namespace TwistedHalf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f A c) (R : TwistedHalf f' A' c)
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {δ : ℝ}

/-- Finitely many unknowns and equations on a bounded part of the neck make the operator
invertible. -/
theorem exists_livesIn (hL : IsFredholm (L.weightedOperator δ)) :
    ∃ (n l m : ℕ) (B : (Fin l → ℝ) →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame))
      (C : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
        Fin m → ℝ), LivesIn {x | L.neckTime x ≤ n} B C ∧
          (stabilised (L.weightedOperator δ) B C).IsInvertible :=
  FurtherProofs.PropertyP.exists_livesIn (K := fun n : ℕ => {x | L.neckTime x ≤ n})
    (fun n m hnm x (hx : L.neckTime x ≤ n) => hx.trans (Nat.cast_le.2 hnm))
    (fun n => measurableSet_le L.continuous_neckTime.measurable measurable_const)
    (fun n g x => by
      show L.neckTime (g • x) ≤ n ↔ L.neckTime x ≤ n
      rw [L.isNeckTimeFunction.smul])
    (fun x => exists_nat_ge (L.neckTime x)) hL

/-- The operator with a weight is a constant symbol in the derivatives and a field. -/
theorem exists_hasSymbol (δ : ℝ) :
    ∃ b : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame),
      HasSymbol (L.weightedOperator δ) symbolSum b ∧ ∀ J, (b J).1 =ᵐ[frameVolume L.toPiece.frame]
        fun x => (deformationPotential L.toPiece.isLocalFrameOn 0 x +
          symbolAt L.toPiece.frame deformationSymbol (fun x => δ * L.neckTime x) x) (J.1.1 x).1 :=
  exists_hasSymbol_weight L.toPiece.isTwist (L.isNeckTimeFunction.isWeightFunction δ) rfl

/-- The index of the operator with a weight on the neck of a union. -/
private theorem exists_index_eq_aux (hL : IsFredholm (L.weightedOperator δ))
    (hR : IsFredholm (R.weightedOperator (-δ))) :
    ∃ T₀, ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
      (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ) (σ : X → ℝ), T₀ ≤ T →
      IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime
        σ T →
      ∀ (hσ : IsWeightFunction X.frame (Fin 2 → ℤˣ) fun x => δ * σ x)
        (h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ]))
        (hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)),
      IsFredholm (deformationOperator X.isTwist h0 hm0 +
          gradientTerm X.isTwist X.isLocalFrameOn hσ ∘L
            twistedValue (twistForm pairTwist) imaginaryForms X.isLocalFrameOn) ∧
        (deformationOperator X.isTwist h0 hm0 +
          gradientTerm X.isTwist X.isLocalFrameOn hσ ∘L twistedValue (twistForm pairTwist)
            imaginaryForms X.isLocalFrameOn).toLinearMap.index = L.degree δ + R.degree (-δ) := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_neck_le
  obtain ⟨n₁, l₁, m₁, B₁, C₁, hl₁, S₁, hS₁⟩ := L.exists_livesIn hL
  obtain ⟨n₂, l₂, m₂, B₂, C₂, hl₂, S₂, hS₂⟩ := R.exists_livesIn hR
  set C := max ‖S₁.symm.toContinuousLinearMap‖ ‖S₂.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  have hc0 : 0 ≤ 8 * (C * (‖symbolSum‖ * D)) := by positivity
  have hn : (0 : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_nonneg _
  refine ⟨2 * (max n₁ n₂ : ℕ) + 1 + D + 8 * (C * (‖symbolSum‖ * D)),
    fun X i k T σ hT hσ hζ h0 hm0 => ?_⟩
  obtain ⟨b, hb, hbX⟩ := exists_hasSymbol_weight X.isTwist (h0 := h0) (hm0 := hm0) hζ rfl
  obtain ⟨b₁, hb₁, hbL⟩ := L.exists_hasSymbol δ
  obtain ⟨b₂, hb₂, hbR⟩ := R.exists_hasSymbol (-δ)
  exact hσ.index_eq_add X.isTwist L.toPiece.isTwist R.toPiece.isTwist hD hb hbX hb₁ hbL hb₂ hbR
    (hl₁.mono (ofPred_subset_ofPred.2 fun x hx => hx.trans (Nat.cast_le.2 (le_max_left n₁ n₂))))
    (hl₂.mono (ofPred_subset_ofPred.2 fun x hx => hx.trans (Nat.cast_le.2 (le_max_right n₁ n₂))))
    hS₁ hS₂ hC (fun w => (S₁.symm.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun w => (S₂.symm.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hn
    (by linarith) (by linarith) (by linarith)

variable {L R} {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ} {σ : X → ℝ}

omit [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] in
/-- Far out on the ends of a union the time on the neck is constant. -/
theorem exists_frameDeriv_eq_zero (hσ : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame
      X.frame i k L.neckTime R.neckTime σ T) (hT : 0 < T) :
    ∃ r, ∀ x, r < X.time x → ∀ m, frameDeriv X.frame m σ x = 0 := by
  have hX := X.isEndSystem.contMDiff.continuous
  obtain ⟨r₁, h1⟩ := hσ.left.exists_le L.continuous_neckTime hT hX L.isCompact_le 0
  obtain ⟨r₂, h2⟩ := hσ.right.exists_le R.continuous_neckTime hT hX R.isCompact_le 0
  refine ⟨max r₁ r₂, fun x hx m => ?_⟩
  rcases hσ.exists_apply_eq hT x with ⟨z, hz, hzT, rfl⟩ | ⟨z, hz, hzT, rfl⟩
  · rw [hσ.left.frameDeriv_time hσ.time_left hσ.time hz]
    exact L.frameDeriv_neckTime_eq_zero
      (not_le.1 fun h => hx.not_ge ((h1 z h hzT).trans (le_max_left _ _))) m
  · have h3 := hσ.right.frameDeriv_time hσ.time_right hσ.time.neg hz m
    rw [R.frameDeriv_neckTime_eq_zero
      (not_le.1 fun h => hx.not_ge ((h2 z h hzT).trans (le_max_right _ _))) m] at h3
    have h4 := frameDeriv_const_mul (e := X.frame) (x := k z)
      (hσ.time.contMDiff.mdifferentiableAt (by simp)) (-1) m
    simp only [neg_one_mul] at h4
    exact neg_eq_zero.1 (h4.symm.trans h3)

/-- **The index of the connection zero** on the union of two halves along a long neck. -/
theorem exists_index_zero_eq (hL : IsFredholm (L.weightedOperator δ))
    (hR : IsFredholm (R.weightedOperator (-δ))) :
    ∃ T₀, ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
      (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ), T₀ ≤ T → L.IsUnion R X i k T →
      ∀ (h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ]))
        (hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)),
      IsFredholm (deformationOperator X.isTwist h0 hm0) ∧
        (deformationOperator X.isTwist h0 hm0).toLinearMap.index = L.degree δ + R.degree (-δ) := by
  obtain ⟨T₀, h⟩ := exists_index_eq_aux L R hL hR
  refine ⟨T₀, fun X i k T hT hX h0 hm0 => ?_⟩
  obtain ⟨σ, hσ⟩ := hX.exists_isLongNeck
  have hζ := hσ.time.isWeightFunction δ
  obtain ⟨h1, h2⟩ := h X i k T σ hT hσ hζ h0 hm0
  obtain ⟨r, hr⟩ := exists_frameDeriv_eq_zero hσ (one_pos.trans_le hX.one_le)
  have h3 : IsSmallFarOut X.time (0 - gradientTerm X.isTwist X.isLocalFrameOn hζ) := fun ε hε =>
    (isSmallFarOut_gradientTerm X.isTwist X.isLocalFrameOn hζ (fun x hx m => by
      rw [frameDeriv_const_mul (hσ.time.contMDiff.mdifferentiableAt (by simp)), hr x hx m,
        mul_zero]) ε hε).imp fun r h u hu => by
      rw [zero_sub, _root_.neg_apply, norm_neg]
      exact h u hu
  obtain ⟨h4, h5⟩ := h3.isFredholm_add X.isExhaustion X.isEndSystem.smul h1
  rw [ContinuousLinearMap.zero_comp, add_zero] at h4 h5
  exact ⟨h4, h5.trans h2⟩

end TwistedHalf

section Frames

open FarTopology.InstantonClosed SpectralFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The index on a union** of two halves along a long neck: it is twice the charge and the
degrees of the halves. -/
theorem TwistedHalf.exists_index_union_eq (L : TwistedHalf f.toFun A c)
    (R : TwistedHalf f'.toFun A' c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
    (h : f'.toFun = fun i y => -f.toFun i y) (hδ : Function.Injective (perturbed (twistedValue
      (twistForm pairTwist) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
        (δ • ContinuousLinearMap.id ℝ _))) :
    ∃ T₀, ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
      (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ), T₀ ≤ T → L.IsUnion R X i k T → 0 < X.card →
      ∀ {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {B : Fin 4 → X → ℍ[ℝ]}
        {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
          TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)},
        P.HasCompactDomain → IsConnection (𝓡 4) pairTwist B → (∃ K, ∀ i x, ‖B i x‖ ≤ K) →
        Integrable (energyDensity X.isLocalFrameOn B) (frameVolume X.frame) →
        (∃ r, ∀ x, r ≤ X.time x → ∀ i, selfDualCurvature X.isLocalFrameOn B i x = 0) →
        IsLinearization X.isLocalFrameOn P B D → IsFredholm D ∧ (D.toLinearMap.index : ℝ) =
          L.degree δ + R.degree (-δ) + 2 * charge X.isLocalFrameOn B := by
  have ht' : IsTwist f'.toFun pairTwist := h ▸ ht.neg
  obtain ⟨T₀, h1⟩ := exists_index_zero_eq (L := L) (R := R) (L.isFredholm_weightedOperator hδ)
    (R.isFredholm_weightedOperator (injective_sliceOperator_add_neg (ht' := ht') h hδ))
  refine ⟨T₀, fun X i k T hT hX hX0 P B D hP hB hBb hE hB0 hD => ?_⟩
  have : Nonempty (Fin X.card) := ⟨0, hX0⟩
  obtain ⟨K, hK⟩ := X.exists_structureFunction_le
  have h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ]) := isConnection_zero _
  have hm0 := memLp_top_deformationPotential (he := X.isLocalFrameOn) (A := 0)
    (fun _ => continuous_const) hK (K := 0) (by simp)
  have h2 := X.isEndSystem.index_eq X.isTwist hasNoInvariants_pairTwist (h0 := h0) (hm0 := hm0) hP
    hB hBb hE hB0 hD
  rw [(h1 X i k T hT hX h0 hm0).2] at h2
  exact_mod_cast h2

end Frames

end FurtherProofs.PropertyP
