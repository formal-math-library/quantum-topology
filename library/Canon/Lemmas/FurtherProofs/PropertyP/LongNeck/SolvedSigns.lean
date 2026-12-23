/-
The signs of solutions on the same half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RelativeSigns

/-!
# Signs of solutions on a half

Two regular solutions on a half of a twisted space, which are near each other, are glued to the same
solution on another half along a long neck.  The product of the signs of the glued solutions is the
relative sign of the linearised problems with insertions on the half.

## Main results

* `FurtherProofs.PropertyP.IsRegularToward.gaugeTransform`: transforms of regular solutions.
* `FurtherProofs.PropertyP.exists_relSign_gaugeTransform`: their relative signs.
* `FurtherProofs.PropertyP.SolvedHalf.IsRegular.isInvertible_border`: the linearised problem.
* `FurtherProofs.PropertyP.SolvedHalf.HasSign.mul_eq_relSign`: the signs.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Gauge

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {P : Perturbation (I := I) e q} {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] {C : Insertions e G ι κ Φ} {s : M → ℝ} {X X' : Fin 4 → M → ℍ[ℝ]}
  {A : Bool → Fin 4 → M → ℍ[ℝ]} {x : Bool → ι → M} {K₀ : ℝ≥0} {N : ℝ} {u : M → ℍ[ℝ]}

/-- **Transforms of regular solutions** with a limit. -/
theorem IsRegularToward.gaugeTransform {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}
    (h : IsRegularToward he P C s X A x) (ht : IsTwist e q) (hs : Measurable s)
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : C.IsAdmissible P)
    (hu : u ∈ gaugeGroup I q) (hb : ∃ b, ∀ i x, ‖gaugeTransform e u A i x‖ ≤ b) :
    IsRegularToward he P C s (gaugeTransform e u X) (gaugeTransform e u A) x where
  isSolution := h.isSolution.gaugeTransform hu ht
  exists_norm_le := hb
  exists_hasGap := h.exists_hasGap.imp fun _ hK => hK.gaugeTransform ht hu
  hasEndLimit := h.hasEndLimit.gaugeTransform ht hs h.isSolution.isConnection hu
  mem_domain := h.mem_domain
  value_eq_zero := by
    rw [hC.value_gaugeTransform ht he h.isSolution.isConnection hu, h.value_eq_zero, map_zero]
  isRegular := h.isRegular.gaugeTransform ht hK₀ hd hN hC h.isSolution.isConnection
    h.exists_norm_le hu hb h.value_eq_zero

variable {D : Bool → TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l : Bool → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

/-- The linearised problem at a bounded regular solution is an isomorphism. -/
theorem IsRegularToward.isInvertible_border [FiniteDimensional ℝ Φ] {A : Fin 4 → M → ℍ[ℝ]}
    {x : ι → M} (h : IsRegularToward he P C s X A x) (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : C.IsAdmissible P)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    (hl : IsInsertionLinearization P C A x D l) :
    (border D l (C.derivPoints q A x)).IsInvertible := by
  obtain ⟨⟨D₀, l₀⟩, h0, hinv⟩ := h.isRegular
  obtain ⟨K, hK⟩ := h.exists_norm_le
  have hA := h.isSolution.isConnection
  obtain ⟨h1, h2⟩ := h0.eq ht hA (memLp_top_deformationPotential (fun n => (hA n).1.continuous) hN
    hK) hK₀ hd hC hl
  rw [← h1]
  exact isInvertible_border_congr hinv h2

/-- **Transforms of the linearised problems** at two solutions have the same relative sign. -/
theorem exists_relSign_gaugeTransform [FiniteDimensional ℝ Φ] (ht : IsTwist e q)
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : C.IsAdmissible P)
    (hu : u ∈ gaugeGroup I q) (h : ∀ j, IsRegularToward he P C s X (A j) (x j))
    (hU : ∀ j, IsRegularToward he P C s X' (gaugeTransform e u (A j)) (x j))
    (hl : ∀ j, IsInsertionLinearization P C (A j) (x j) (D j) (l j)) :
    ∃ (D' : Bool → TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
      (l' : Bool → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
      (∀ j, IsInsertionLinearization P C (gaugeTransform e u (A j)) (x j) (D' j) (l' j)) ∧
      (D' true - D' false ∈ approximable _ _ → D true - D false ∈ approximable _ _ ∧
        relSign (border (D' false) (l' false)
            (C.derivPoints q (gaugeTransform e u (A false)) (x false)))
          (border (D' true) (l' true)
            (C.derivPoints q (gaugeTransform e u (A true)) (x true))) =
        relSign (border (D false) (l false) (C.derivPoints q (A false) (x false)))
          (border (D true) (l true) (C.derivPoints q (A true) (x true)))) := by
  have hb := exists_norm_frameDeriv_inv_le_of_bounded hu (h true).exists_norm_le
    (hU true).exists_norm_le
  have hm : ∀ {A : Fin 4 → M → ℍ[ℝ]} {X : Fin 4 → M → ℍ[ℝ]} {x : ι → M},
      IsRegularToward he P C s X A x → MemLp (deformationPotential he A) ∞ (frameVolume e) :=
    fun h => by
      obtain ⟨K, hK⟩ := h.exists_norm_le
      exact memLp_top_deformationPotential (fun n => (h.isSolution.isConnection n).1.continuous)
        hN hK
  refine ⟨_, _, fun j => (hl j).gaugeTransform ht (h j).isSolution.isConnection (hm (h j)) hK₀ hd hC
    hu hb (hm (hU j)), fun hD => ?_⟩
  have hi := fun j => (h j).isInvertible_border ht hK₀ hd hN hC (hl j)
  have hv := inv_mem_gaugeGroup hu
  have hR := isBoundedField_twistForm (inv_mem_gaugeGroup hv) (exists_norm_frameDeriv_inv_le hv hb)
  have h1 := twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hv)
  have h2 := twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hv)
  have hT : ∀ x : ι → M, 0 < LinearMap.det
      (conditionTurn Φ (fun i => (u (x i))⁻¹) fun i => u (C.base i)).toLinearMap := fun x =>
    det_conditionTurn_pos (fun i => by rw [norm_inv, hu.2.1, inv_one]) fun i => hu.2.1 _
  have hJ : (conjugateJets he hv hb ht).inverse.IsInvertible :=
    (isInvertible_twistedJetMul he ht _ _ hR (isTwistedField_twistForm (inv_mem_gaugeGroup hv)) h1
      h2).inverse
  have hF : (conjugateLp (q := q) hv hb).IsInvertible := isInvertible_twistedField _ _
    hR.memLp_top (isTwistedField_twistForm (inv_mem_gaugeGroup hv)) h1 h2
  simp only [hC.derivPoints_gaugeTransform ht he (h _).isSolution.isConnection hu _
    (h _).value_eq_zero]
  have hD' := sub_mem_approximable_of_comp hJ hF hD
  exact ⟨hD', relSign_border_comp (hi false) (hi true) hD' hJ hF (hT _) (hT _)⟩

end Gauge

namespace SolvedHalf

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {ϑ : Type} {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} [Fintype ϑ]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ} {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
  {V V' : Set N} {L : SolvedHalf ϑ f A c} {R : SolvedHalf ϑ f' A' c} {B : Fin 4 → L.toPiece → ℍ[ℝ]}
  {y : Fin L.places.length → L.toPiece}

/-- The same gauge transformations match the limits of two solutions which are near each other. -/
private theorem IsMatching.of_isNear {u : L.toPiece → ℍ[ℝ]} {v : R.toPiece → ℍ[ℝ]}
    (h : L.IsMatching R u v)
    (hL : ({ L with form := B, point := y } : SolvedHalf ϑ f A c).IsRegular S V)
    (hn : IsNear L.toPiece.frame L.form B) :
    ({ L with form := B, point := y } : SolvedHalf ϑ f A c).IsMatching R u v := by
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨N₀, hN⟩ := L.exists_structureFunction_le
  refine ⟨h.left_mem, h.right_mem, hL.isRegularToward.gaugeTransform L.toPiece.isTwist
    L.isNeckTimeFunction.contMDiff.continuous.measurable
    (L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hS₁ pairTwist)
    (denseRange_smoothJet L.toPiece.isTwist
      L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion) hN
    hL.isCountData.isAdmissible h.left_mem ?_, h.isRegularToward_right, h.apply_neck, h.exists_sign⟩
  obtain ⟨K, hK⟩ := h.isRegularToward_left.exists_norm_le
  obtain ⟨C, hC⟩ := (hn.gaugeTransform h.left_mem).symm.exists_norm_le
  refine ⟨C + K, fun i x => ?_⟩
  exact (norm_le_norm_sub_add _ (gaugeTransform L.toPiece.frame u L.form i x)).trans
    (add_le_add ((PiLp.norm_apply_le _ i).trans (hC x)) (hK i x))

variable {D D' : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
  {l l' : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
      Fin L.places.length → ℍ[ℝ] × ℂ}

/-- **The linearised problem at a regular solution** on a half is an isomorphism. -/
theorem IsRegular.isInvertible_border (hL : L.IsRegular S V)
    (hl : IsInsertionLinearization L.perturbation L.insertions L.form L.point D l) :
    (border D l (L.insertions.derivPoints pairTwist L.form L.point)).IsInvertible := by
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨N₀, hN⟩ := L.exists_structureFunction_le
  exact hL.isRegularToward.isInvertible_border L.toPiece.isTwist
    (L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hS₁ pairTwist)
    (denseRange_smoothJet L.toPiece.isTwist
      L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion) hN
    hL.isCountData.isAdmissible hl

/-- The linearised problems at two solutions on the same half which are near each other, and the
signs of the glued solutions. -/
private theorem Glues.exists_relSign_eq (hL : L.IsRegular S V)
    (hL' : ({ L with form := B, point := y } : SolvedHalf ϑ f A c).IsRegular S V)
    (hR : R.IsRegular S' V') (h : L.Glues R) (hn : IsNear L.toPiece.frame L.form B)
    (hl : IsInsertionLinearization L.perturbation L.insertions L.form L.point D l)
    (hl' : IsInsertionLinearization L.perturbation L.insertions B y D' l') :
    D' - D ∈ approximable _ _ ∧ ∃ u v, L.IsMatching R u v ∧
      ({ L with form := B, point := y } : SolvedHalf ϑ f A c).IsMatching R u v ∧
      ∀ᶠ T in atTop, ∃ (X : L.Union R T)
        (X' : ({ L with form := B, point := y } : SolvedHalf ϑ f A c).Union R T),
        X.sign u v * X'.sign u v =
          relSign (border D l (L.insertions.derivPoints pairTwist L.form L.point))
            (border D' l' (L.insertions.derivPoints pairTwist B y)) := by
  obtain ⟨u, v, huv⟩ := h.exists_isMatching
  have huv' := huv.of_isNear hL' hn
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨N₀, hN⟩ := L.exists_structureFunction_le
  obtain ⟨Du, lu, hlu, hrel⟩ := exists_relSign_gaugeTransform (A := fun j => cond j B L.form)
    (x := fun j => cond j y L.point) (D := fun j => cond j D' D) (l := fun j => cond j l' l)
    L.toPiece.isTwist (L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hS₁ pairTwist)
    (denseRange_smoothJet L.toPiece.isTwist
      L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion) hN
    hL.isCountData.isAdmissible huv.left_mem
    (by rintro (_ | _); exacts [hL.isRegularToward, hL'.isRegularToward])
    (by rintro (_ | _); exacts [huv.isRegularToward_left, huv'.isRegularToward_left])
    (by rintro (_ | _); exacts [hl, hl'])
  obtain ⟨hDD, -, hT⟩ := hL.isCountData.eventually_insertionSign_mul_eq hR.isCountData
    (a := fun j => gaugeTransform L.toPiece.frame u (cond j B L.form))
    (p := fun j => cond j y L.point)
    (by rintro (_ | _); exacts [huv.isRegularToward_left, huv'.isRegularToward_left])
    huv.isRegularToward_right huv.apply_neck (hn.gaugeTransform huv.left_mem).symm
    (h.eventually_nonempty.mono fun T ⟨X⟩ => ⟨X.space, X.left, X.right, X.time, X.perturbation,
      X.insertions, X.isDataUnion⟩).frequently hlu
  refine ⟨(hrel hDD).1, u, v, huv, huv', ?_⟩
  filter_upwards [hT, h.eventually_nonempty] with T hT ⟨X⟩
  exact ⟨X, ⟨X.space, X.left, X.right, X.time, X.perturbation, X.insertions, X.isDataUnion,
    X.complexField_left, X.complexField_right⟩, (hT _ _ _ _ _ _ X.isDataUnion).trans (hrel hDD).2⟩

/-- The linearised equations at two solutions on the same half, which are near each other, differ by
a limit of operators of finite rank. -/
theorem Glues.sub_mem_approximable (hL : L.IsRegular S V)
    (hL' : ({ L with form := B, point := y } : SolvedHalf ϑ f A c).IsRegular S V)
    (hR : R.IsRegular S' V') (h : L.Glues R) (hn : IsNear L.toPiece.frame L.form B)
    (hl : IsInsertionLinearization L.perturbation L.insertions L.form L.point D l)
    (hl' : IsInsertionLinearization L.perturbation L.insertions B y D' l') :
    D' - D ∈ approximable _ _ :=
  (h.exists_relSign_eq hL hL' hR hn hl hl').1

/-- **The signs of two solutions on the same half** which are near each other: their product is the
relative sign of the linearised problems. -/
theorem HasSign.mul_eq_relSign {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    (hL : L.IsRegular S V)
    (hL' : ({ L with form := B, point := y } : SolvedHalf ϑ f A c).IsRegular S V)
    (hR : R.IsRegular S' V') (h : L.Glues R) (hn : IsNear L.toPiece.frame L.form B) {s s' : ℤ}
    (hs : HasSign U L R s) (hs' : HasSign U { L with form := B, point := y } R s')
    (hl : IsInsertionLinearization L.perturbation L.insertions L.form L.point D l)
    (hl' : IsInsertionLinearization L.perturbation L.insertions B y D' l') :
    s * s' = relSign (border D l (L.insertions.derivPoints pairTwist L.form L.point))
      (border D' l' (L.insertions.derivPoints pairTwist B y)) := by
  obtain ⟨-, u, v, huv, huv', hT⟩ := h.exists_relSign_eq hL hL' hR hn hl hl'
  obtain ⟨T, ⟨h1, h2⟩, X, X', h3⟩ := (((hs u v huv).and (hs' u v huv')).and (hU hT)).exists
  rw [← h1 X, ← h2 X', h3]

end SolvedHalf

end FurtherProofs.PropertyP
