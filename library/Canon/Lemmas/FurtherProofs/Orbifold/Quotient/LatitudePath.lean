/-
The path of the circles of latitude over orbifolds which are equivalent to quotients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.AllLatitudes
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestPath
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ReindexedLowest
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LaterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SwitchedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.StepHighData

/-!
# The path of the circles of latitude over equivalent orbifolds

The equations for the circles of latitude of the projective plane descend to its quotient by complex
conjugation.  Here they are carried to an orbifold whose bundle is equivalent to that of the
quotient, and the terms are changed to a given one before and after the middle of the path.

## Main results

* `FurtherProofs.Orbifold.ConjugateStep.exists_latitudePath`: this path has one solution of low
  energy from each class to its image under a permutation.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter MeasureTheory Module Kirby
open FurtherProofs.PropertyP (FormSpace valueTurn)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]
  {s : Finset (Move I X)} {m : Move I X} {s' : Finset (Move (𝓡 3) N.Slice)}
  {m' : Move (𝓡 3) N.Slice} [ConnectedSpace (Cover (𝓡 3) N.Slice)] {P : ConjugateStep N m}

omit [T2Space X] in
/-- **Equations with unique continuation** for the ends in another order. -/
theorem QuaternionBundle.Ends.IsReindexed.continuationData_subset {T : MetricFrame I X 4}
    {F : QuaternionBundle T} {κ κ' : Type} {S : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ}
    {S' : κ' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {W : F.Ends S ε} {W' : F.Ends S' ε'} {e : κ' ≃ κ}
    (h : W'.IsReindexed W e) {R : ℝ} : W.continuationData R ⊆ W'.continuationData R := by
  refine h.elim (motive := fun W' => W.continuationData R ⊆ W'.continuationData R) fun z hz => ?_
  obtain ⟨h1, Z, h2, h3⟩ := mem_continuationData_iff.1 hz
  exact mem_continuationData_iff.2
    ⟨h1, Z, fun x y hxy => (h2 hxy).trans e.exists_congr_right.symm, h3⟩

section Carried

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {T' : MetricFrame I' L 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L X} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set L}
  {κ : Type} [Fintype κ] {S : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ}

/-- **The path of the circles of latitude** over an equivalent orbifold, from a circle for which
`p 0` holds to one for which `p 1` holds.  It has one solution of low energy from each class to its
image under a permutation. -/
theorem ConjugateStep.exists_latitudePath (hs : OrbifoldSpace.IsInvolution s m)
    (hs' : OrbifoldSpace.IsInvolution s' m') [MeasurableSpace ProjectivePlane]
    [BorelSpace ProjectivePlane] [PreconnectedSpace (Cover I X)]
    {D : InstantonKnot.LatitudeSum P.coverEnds} (hD : D.IsThin) (hE : finrank ℝ E = 4)
    (hN : N.term = 0) (hN' : N.onCover.term.IsRegular)
    (hT : ∀ B, N.onCover.term.IsCritical B →
      N.onCover.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hd : ∀ i : Fin 2, D.HasDiscs i.castSucc)
    (hleaf : ∀ a > D.sum.size 2, ∀ y, ∀ z ∈ D.sum.leaf a D.width y,
      move m z ∈ D.sum.leaf a D.width (move m y))
    (h : F'.IsEquivalence P.bundle j U K)
    (hR : ∀ r > 0, ∃ (R : Family P.bundle ℝ) (C : Set X), IsClosed C ∧ (∀ x ∈ K, j x ∉ C) ∧
      R.IsWithin C ∧ R.fixedTerm = 0 ∧ R.IsCylindrical P.ends ∧
        (∀ l x, ((R.metric l).toFun x).PosDef) ∧
          (R.problem fun _ _ => ()).IsBelow ((D.family r).problem fun _ _ => ()) s)
    {W : P.bundle.Ends S ε}
    {e : κ ≃ Fin 1 ⊕ Fin 1} (hW : W.IsReindexed P.ends e) {V : F'.Ends S ε}
    {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q < 1)
    (hj : ∀ k t y, q < ε k * t → j ((V.endAt k).map (t, y)) = (W.endAt k).map (t + ε k * b, y))
    (hKV : ∀ x ∈ K, V.time x ≤ q) {Q : Perturbation F'} (hQ : V.IsLateTerm Q 1)
    (hQ0 : ∀ A, F'.IsConnection A → ∀ x, Q.toFun A x = 0) {p : Fin 2 → ℝ → Prop}
    (hp : ∀ i : Fin 2, ∀ᶠ σ in comap Real.sigmoid (𝓝 ((i : ℕ) : ℝ)), p i σ) :
    ∃ (σ : Equiv.Perm N.CriticalClass) (R : Family F' ℝ) (a : Fin 2 → ℝ)
      (G : Fin 2 → P.frame.Stretch), (∀ i, p i (a i)) ∧ R.IsIn V Q (V.continuationData 1) ∧
      V.HasLowest (R.problem fun _ _ => ()) (Real.pi ^ 2 / 4)
        {x | ∃ t, hW.limits x = SliceDatum.limits t (σ t)} ∧
      (∀ i x, ((G i).toFun x).PosDef) ∧
      (∀ i y, (G i).toFun (proj y) = (D.metric (a i)).toFun y) ∧
      (∀ t ≤ -1 / 2, R.metric t = h.comap (G 0) ∧ R.term t = Q.toFun) ∧
      ∀ t ≥ 1 / 2, R.metric t = h.comap (G 1) ∧ R.term t = Q.toFun := by
  obtain ⟨W', hW', hW₁⟩ := P.exists_isBelow
  obtain ⟨W₂, hWj, -, hWl, hWc, hWi⟩ := W.exists_later hb
  replace hj (k t y) (h : q < ε k * t) : j ((V.endAt k).map (t, y)) = (W₂.endAt k).map (t, y) :=
    (hj k t y h).trans (hWj k t y).symm
  have : ConnectedSpace N.onCover.Slice := ‹ConnectedSpace (Cover (𝓡 3) N.Slice)›
  have hi (B) (hB : N.onCover.term.IsCritical B) : N.onCover.bundle.IsIrreducible B :=
    (hN'.exists_hasGap hB).choose_spec.isIrreducible
  -- the path over the manifold
  obtain ⟨r, hr, g, hg, hg0, hg1, hlow, hpg⟩ := hD.exists_hasLowest_of_eventually hE hN'
    (fun U hU hne => P.exists_time_pos hs hU hne) hT hi hd fun i => (hp i).and 
      (ConjugateStep.eventually_mem_highData hs D hE hN hN' hT i.castSucc_lt_last.ne (hd i))
  obtain ⟨R₀, C, hC, hK, hRC, hR0, hRW, hRG, hRD⟩ := hR r hr
  have hD₀ (l : ℝ) : (R₀.metric l).cover = D.metric l :=
    (hRD.metric_eq l).symm.trans (congrFun (D.metric_family r) l)
  have hg' : ContDiff ℝ ∞ fun l : Unit × ℝ => g l.2 := hg.comp contDiff_snd
  obtain ⟨σ, hσ⟩ := hW'.exists_perm_hasLowest hW₁ hs P.isMoving hs' P.exists_isPreconnected hN hN'
    (P := R₀.comp hg') (Q := (D.family r).comp hg')
    ⟨fun l => hRD.metric_eq (g l.2), fun l => hRD.term_comp (g l.2), fun _ _ _ => rfl,
      fun l => hRD.term_move (g l.2), fun _ _ _ _ _ _ _ _ => rfl⟩ hRW.isAdapted
    (D.isOver r).isAdapted hlow
  -- the parameter runs twice as fast
  let f : ℝ ≃L[ℝ] Unit × ℝ := (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).trans
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).symm
  have hf (t : ℝ) : f t = ((), 2 * t) := rfl
  let u (t : ℝ) : ℝ := g (2 * t)
  have hu : ContDiff ℝ ∞ u := hg.comp (contDiff_const.mul contDiff_id)
  have h1 := (hσ.of_isReindexed hW).comp_equiv f
  let R₂ := R₀.comp hu
  have h2 : W₂.HasLowest (R₂.problem fun _ _ => ()) (Real.pi ^ 2 / 4)
      {x | ∃ t, hW.limits x = SliceDatum.limits t (σ t)} := by
    have h3 : Real.pi ^ 2 / 2 / 2 = Real.pi ^ 2 / 4 := by ring
    exact h3 ▸ h1.of_withLimits_eq hWl
  -- it is carried to the equivalent orbifold
  have hP : R₂.IsWithin C := ⟨hRC.fixedTerm, hRC.localTerm⟩
  let P₁ := R₂.carry hP h hC hK
  have hG (l : ℝ) (x : X) : ((R₂.metric l).toFun x).PosDef := hRG (u l) x
  have h3 := Family.isImage_carry hP h hC hK hG (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  have h4 : V.HasLowest (P₁.problem fun _ _ => ()) (Real.pi ^ 2 / 4)
      {x | ∃ t, hW.limits x = SliceDatum.limits t (σ t)} :=
    h3.hasLowest R₂.continuous_metric P₁.continuous_metric hj h2
  have h5 (l : ℝ) : (P₁.metric l, P₁.term l) ∈ V.continuationData 1 :=
    h.mem_continuationData hj hq hKV hq' (hG l) (fun A hA x => h3.term_eq l x hA)
      (hWc _ <| hW.continuationData_subset (hW'.mem_continuationData hW₁ hs D hleaf hr (u l)
        (hD₀ (u l)) (fun A hA => hRD.term_comp (u l) hA) one_pos))
  have h6 : P₁.IsCylindrical V := Family.IsCylindrical.carry hP h hC hK hj <| hWi _ <|
    hW.isCylindrical ⟨fun l => hRW.isStraight (u l), hRW.isAdapted, hRW.exists_isLocalOver⟩
  have h7 (A x) : P₁.fixedTerm.toFun A x = 0 := by
    refine P₁.fixedTerm.eq_zero fun h7 => ?_
    rw [show P₁.fixedTerm = h.carryTerm hC hK hP.fixedTerm from rfl, h.support_carryTerm] at h7
    rw [mem_preimage, show R₂.fixedTerm = 0 from hR0] at h7
    exact h7
  -- off the middle the terms are switched off
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), χ t = 1) ∧ ∀ t, 1 / 2 ≤ |t| → χ t = 0 := by
    refine ⟨fun t => Real.smoothTransition ((1 / 4 - t ^ 2) * (64 / 7)),
      Real.smoothTransition.contDiff.comp (by fun_prop),
      fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun t ht => Real.smoothTransition.one_of_one_le ?_,
      fun t ht => Real.smoothTransition.zero_of_nonpos ?_⟩
    · nlinarith [ht.1, ht.2]
    · nlinarith [sq_abs t]
  obtain ⟨R, h8, h9, h10⟩ := h6.exists_switched h7 h5 hQ hχ
  let P₂ : Family F' ℝ := { P₁ with fixedTerm := Q }
  have hP₂ (l A x) : P₂.term l A x = P₁.term l A x + Q.toFun A x :=
    (add_comm _ _).trans (congrArg (· + Q.toFun A x) ((zero_add _).symm.trans
      (congrArg (· + _) (h7 A x).symm)))
  have h11 (l : ℝ) (hl : l ∉ Ioo (-3 / 8 : ℝ) (3 / 8)) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
      {τ : (L → FormSpace) → L → FormSpace}
      (hτ : ∀ A, F'.IsConnection A → ∀ x, τ A x = c • P₁.term l A x) :
      (P₁.metric l, τ) ∈ V.highData (Real.pi ^ 2 / 4) := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, u l = g (2 * (i : ℕ) - 1) := by
      rcases le_or_gt l (-3 / 8) with h' | h'
      · exact ⟨0, (hg0 _ (by linarith)).trans (congrArg g (by simp))⟩
      · have h'' : 3 / 8 ≤ l := not_lt.1 fun h => hl ⟨h', h⟩
        exact ⟨1, (hg1 _ (by linarith)).trans (congrArg g (by norm_num))⟩
    have h12 : (R₂.metric l, fun A x => c • R₂.term l A x) ∈ P.ends.highData (Real.pi ^ 2 / 4) := by
      refine (hpg i).2 r hr c hc _ _ (fun y => ?_) fun A hA y => ?_
      · rw [← hi, ← hD₀]
        rfl
      · have h13 := D.fixedTerm_eq_zero (fun _ _ => rfl) r
          (QuaternionBundle.isConnection_comp_proj_iff.2 hA)
        rw [(D.isOver r).fixedTerm_eq] at h13
        rw [← hi, InstantonKnot.LatitudeSum.partialTerm, h13, Pi.zero_apply, sub_zero, zero_add]
        exact congrArg (c • ·) (congrFun (hRD.term_comp (u l) hA) y).symm
    refine h.mem_highData hj (h3.isIsometry l) (fun A hA x => ?_)
      (QuaternionBundle.Ends.highData_subset_of_withLimits_eq hWl (hW.highData_subset h12))
    rw [hτ _ (h.isConnection_carry.2 hA), map_smul]
    exact congrArg (c • ·) (h3.term_eq l x hA)
  have h12 : V.HasLowest (R.problem fun _ _ => ()) (Real.pi ^ 2 / 4)
      {x | ∃ t, hW.limits x = SliceDatum.limits t (σ t)} := by
    have h12 : V.HasLowest (P₂.problem fun _ _ => ()) (Real.pi ^ 2 / 4)
        {x | ∃ t, hW.limits x = SliceDatum.limits t (σ t)} :=
      h4.congr_term fun l A hA => funext fun x => by rw [hP₂, hQ0 A hA, add_zero]; rfl
    refine h12.of_agreesAt isOpen_Ioo (fun l hl => ⟨congrFun h9 l, ?_⟩)
      (fun l hl => h11 l hl 1 ⟨zero_le_one, le_rfl⟩ fun A hA x => ?_) fun l hl => ?_
    · funext A x
      rw [h10, hχ1 l hl, one_smul, hP₂]
    · rw [hP₂, hQ0 A hA, add_zero, one_smul]
    · rw [h9]
      exact h11 l hl (χ l) (hχ01 l) fun A hA x => by rw [h10, hQ0 A hA, add_zero]
  have h13 (l : ℝ) (hl : 1 / 2 ≤ |l|) : R.term l = Q.toFun := by
    funext A x
    rw [h10, hχ0 l hl, zero_smul, zero_add]
  refine ⟨σ, R, fun i => g (2 * (i : ℕ) - 1), fun i => R₀.metric (g (2 * (i : ℕ) - 1)),
    fun i => (hpg i).1, h8, h12, fun i x => hRG _ x, fun i y => ?_, fun t ht => ⟨?_, h13 t ?_⟩,
    fun t ht => ⟨?_, h13 t ?_⟩⟩
  · rw [← hD₀]
    rfl
  · rw [h9]
    exact congrArg (fun a => h.comap (R₀.metric a))
      ((hg0 (2 * t) (by linarith)).trans (congrArg g (by simp)))
  · exact (neg_le_neg_iff.2 ht).trans' (by norm_num) |>.trans (neg_le_abs t)
  · rw [h9]
    exact congrArg (fun a => h.comap (R₀.metric a))
      ((hg1 (2 * t) (by linarith)).trans (congrArg g (by norm_num)))
  · exact ht.le.trans (le_abs_self t)

end Carried

end FurtherProofs.Orbifold
