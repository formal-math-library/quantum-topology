/-
Flat marked connections over the bifold of the empty web are isomorphic.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.ArcMonodromy
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Developing
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame

/-!
# The class of the flat marked connections

A flat marked connection over the bifold of the empty web has flat gauges on the charts and frames
of its marking over the rooms of the marked ball, with two anticommuting quaternions at the walls.
Two such pairs of quaternions are conjugate, and then the gauges differ by an isomorphism of the
marked connections.

## Main results

* `GaugeAnalysis.IsFlatGauge.carries`: the rotation between two flat gauges.
* `GaugeAnalysis.EmptyWebValue.exists_isIso`: flat marked connections are isomorphic.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas
open GaugeAnalysis.Marking (continuousOn_of_finite_cover)
open FurtherProofs.InstantonKnot (fderiv_conjTurn)
open FurtherProofs.InstantonKnot.Official (contDiff_conjTurn isRotation_of_lifts skewOf_spinValue)

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}

/-- A flat gauge of a smooth connection is smooth. -/
theorem IsFlatGauge.contDiffOn {B : FrameOneForm A} {i : A.Index} {D : Set (Coord 3)}
    {g : Coord 3 → ℍ[ℝ]} (hg : IsFlatGauge B i D g) (hD : IsOpen D)
    (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B i x μ) D) : ContDiffOn ℝ ∞ g D := by
  have ha : ContDiffOn ℝ ∞ (spinForm B i) D := ContDiffOn.sum fun μ _ =>
    (ContinuousLinearMap.smulRightL ℝ (Coord 3) ℍ[ℝ]
      (EuclideanSpace.proj μ)).contDiff.comp_contDiffOn (spinCLM.contDiff.comp_contDiffOn (hB μ))
  have hd : DifferentiableOn ℝ g D := fun x hx =>
    (hg x hx).2.differentiableAt.differentiableWithinAt
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hD).2 ⟨hd, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ] (g x)).comp
      (spinForm B i x)) ?_ fun x hx => (hg x hx).2.fderiv
    exact ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contDiffOn ih).clm_comp
      (ha.of_le (by exact_mod_cast le_top))

/-- The rotation between two flat gauges carries the connections into each other. -/
theorem IsFlatGauge.carries {B B' : FrameOneForm A} {i : A.Index} {D : Set (Coord 3)}
    {g g' : Coord 3 → ℍ[ℝ]} (hg : IsFlatGauge B i D g) (hg' : IsFlatGauge B' i D g')
    (q : ℍ[ℝ]) {x : Coord 3} (hx : x ∈ D) {μ : Fin 3} (hB : star (B i x μ) = -B i x μ)
    (hB' : star (B' i x μ) = -B' i x μ) :
    B' i x μ * conjTurn (star (g' x) * q * g x) = conjTurn (star (g' x) * q * g x) * B i x μ -
      pderiv μ (fun y => conjTurn (star (g' y) * q * g y)) x := by
  have hs : ∀ B : FrameOneForm A, spinForm B i x (EuclideanSpace.single μ 1) =
      spinValue (B i x μ) := fun B => by simp [spinForm_apply]
  have hd : HasFDerivAt (fun y => star (g' y) * q * g y) _ x :=
    ((hg' x hx).2.star.mul_const' q).mul' (hg x hx).2
  have h := fderiv_conjTurn hd.differentiableAt (v := EuclideanSpace.single μ 1)
    (α := spinValue (B i x μ)) (β := spinValue (B' i x μ)) rfl rfl (by
      have h1 := Quaternion.star_eq_neg.2 (show (spinValue (B' i x μ)).re = 0 from rfl)
      rw [hd.fderiv]
      simp [hs, h1, mul_assoc, sub_eq_add_neg])
  rw [skewOf_spinValue hB, skewOf_spinValue hB'] at h
  rw [pderiv, h, sub_sub_cancel]

namespace EmptyWebValue

variable {r : ℝ} {hr : 0 < r} {P P' : BifoldBundle (flatAtlas hr)}
  {G G' : Bool × Bool → E3 → ℍ[ℝ]} {ρ ρ' : (Bool → Bool) → End3} {L : SpinLift P (offArc r)}
  {L' : SpinLift P' (offArc r)} {g g' : Bool → ℍ[ℝ]}
  {Φ Φ' : (Bool → Bool) → (Bool × Bool) × Set E3 → E3 → ℍ[ℝ]} {q : ℍ[ℝ]}

/-- A conjugation of the quaternions at the walls conjugates the rotations of all signs. -/
theorem IsRoomFrame.turn_conj (hF : IsRoomFrame L G ρ g Φ) (h : IsRootGauge P G ρ)
    (hF' : IsRoomFrame L' G' ρ' g' Φ') (h' : IsRootGauge P' G' ρ') (hq : ‖q‖ = 1)
    (hg : ∀ k, g' k * q = q * g k) (s : Bool → Bool) :
    ρ' s * conjTurn q = conjTurn q * ρ s := by
  have hq' := liftsRotation_conjTurn hq
  have h1 : ∀ k a, ρ' (onlyAt k a) * conjTurn q = conjTurn q * ρ (onlyAt k a) := fun k a => by
    cases a
    · rw [onlyAt_false, h.turn_zero, h'.turn_zero, one_mul, mul_one]
    · refine eq_of_lifts (lifts_mul (hF'.liftsRotation_jump k) hq') ?_
      rw [hg]
      exact lifts_mul hq' (hF.liftsRotation_jump k)
  rw [← xor_onlyAt s, ← h.turn_mul, ← h'.turn_mul, mul_assoc, h1, ← mul_assoc, h1, mul_assoc]

/-- The rotation between two gauges. -/
theorem conjTurn_gauge {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hq : ‖q‖ = 1) :
    conjTurn (star b * q * a) = star (conjTurn b) * conjTurn q * conjTurn a :=
  eq_of_lifts (liftsRotation_conjTurn (by simp [ha, hb, hq])) (lifts_mul (lifts_mul
    (lifts_star (liftsRotation_conjTurn hb)).1 (liftsRotation_conjTurn hq))
      (liftsRotation_conjTurn ha))

/-- **Marked lifts with conjugate quaternions at the walls are isomorphic.** -/
theorem IsRoomFrame.isCompatible (hF : IsRoomFrame L G ρ g Φ) (h : IsRootGauge P G ρ)
    (hF' : IsRoomFrame L' G' ρ' g' Φ') (h' : IsRootGauge P' G' ρ') (hq : ‖q‖ = 1)
    (hg : ∀ k, g' k * q = q * g k) (T : Set ThreeSphere) :
    L.IsCompatible L' T fun i x => conjTurn (star (G' i x) * q * G i x) := by
  have hroom : ∀ p ∈ L.pieces, ∀ x ∈ p.2, coverPoint r p.1 x ∈
      room r (roomOf r (coverPoint r p.1 x)) := fun p hp x hx =>
    mem_room_roomOf ((L.isOpen_piece p hp).2 x hx).2
  have hΨ : ∀ p ∈ L.pieces, ∀ x ∈ p.2, ∀ p' ∈ L'.pieces, ∀ y ∈ p'.2,
      coverPoint r p.1 x = coverPoint r p'.1 y → ∀ v, coverPoint r p.1 x ∈ room r v →
        Φ' (roomOf r (coverPoint r p.1 x)) p' y * q *
          star (Φ (roomOf r (coverPoint r p.1 x)) p x) = Φ' v p' y * q * star (Φ v p x) :=
    fun p hp x hx p' hp' y hy e v hv => by
      refine eq_of_mem_room hr (f := fun v => Φ' v p' y * q * star (Φ v p x))
        (fun k t s hm => ?_) (hroom p hp x hx) hv
      show Φ' _ p' y * q * star (Φ _ p x) = Φ' _ p' y * q * star (Φ _ p x)
      rw [hF.eq_mul k t s p hp x hx hm, hF'.eq_mul k t s p' hp' y hy (e ▸ hm)]
      cases s
      · simp
      · rw [if_pos rfl, if_pos rfl, star_mul, mul_assoc _ (g' k), hg, mul_assoc, mul_assoc q,
          ← mul_assoc (g k), (unit_mul_star (hF.liftsRotation_jump k).1).1, one_mul, mul_assoc]
  refine ⟨fun p p' x y => Φ' (roomOf r (coverPoint r p.1 x)) p' y * q *
    star (Φ (roomOf r (coverPoint r p.1 x)) p x), ?_, ?_, ?_⟩
  · intro p hp p' hp' x hx y hy e _
    have hx' := (L.isOpen_piece p hp).2 x hx
    have hy' := (L'.isOpen_piece p' hp').2 y hy
    have hv := hroom p hp x hx
    have hG := h.norm_eq_one p.1 x hx'.1.1
    have hG' := h'.norm_eq_one p.1 x hx'.1.1
    have h1 := (lifts_star (hF'.liftsRotation_star h' _ hp' hy (mem_of_eq_of_mem e.symm hv))).1
    have h2 := lifts_mul (lifts_mul h1 (liftsRotation_conjTurn hq))
      (hF.liftsRotation_star h _ hp hx hv)
    rw [star_star, star_mul, h'.star_turn] at h2
    have h4 := hF.turn_conj h hF' h' hq hg (roomSigns (roomOf r (coverPoint r p.1 x)) p.1 x)
    have h5 := (lifts_star (liftsRotation_conjTurn hG')).2
    show LiftsRotation _ (P'.transition p.1 p'.1 x y * conjTurn (star (G' p.1 x) * q * G p.1 x))
    rw [conjTurn_gauge hG hG' hq, h'.transition_eq hx'.1 hy'.1 e,
      rootSigns_eq_xor hr hx'.1 e hv, ← h'.turn_mul]
    rw [mul_assoc (star (conjTurn (G' p'.1 y)) * _), mul_assoc (star (conjTurn (G' p.1 x))),
      ← mul_assoc (conjTurn (G' p.1 x)), h5, one_mul, mul_assoc (star (conjTurn (G' p'.1 y))),
      mul_assoc (ρ' _), ← mul_assoc (ρ' _) (conjTurn q), h4]
    simpa only [mul_assoc] using h2
  · intro p hp o ho p' hp' o' ho' x hx x' hx' y hy y' hy' e1 e2 e3 _
    have hv := hroom p hp x hx
    have h1 := (hF.isSpinFrame _).lift_mul p hp o ho x hx x' hx' e1 hv
    have h2 := (hF'.isSpinFrame _).lift_mul p' hp' o' ho' y hy y' hy' (e2.symm.trans e3)
      (mem_of_eq_of_mem e2.symm hv)
    have h3 := (unit_mul_star (L.liftsRotation p hp o ho x hx x' hx' e1).1).2
    show Φ' (roomOf r (coverPoint r o.1 x')) o' y' * q *
      star (Φ (roomOf r (coverPoint r o.1 x')) o x') * _ = _
    rw [show coverPoint r o.1 x' = coverPoint r p.1 x from e1.symm, ← h1, ← h2]
    simp only [star_mul, mul_assoc, h3, mul_one]
  · intro p hp p' hp' U ψ hψ
    refine continuousOn_of_finite_cover (K := fun v => {y | coverPoint r p.1 y ∈ room r v})
      (fun y hy => ⟨_, hroom p hp y hy.1.2⟩) (fun v y hy hv => (eventually_notMem_room hr
        ((L.isOpen_piece p hp).2 y hy.1.2).2 hv).filter_mono nhdsWithin_le_nhds) fun v => ?_
    refine ContinuousOn.congr (f := fun y => Φ' v p' (ψ y) * q * star (Φ v p y)) (.mul (.mul
      (.comp ((hF'.isSpinFrame v).continuousOn p' hp') (hψ.2.2.2.1.continuousOn.mono
        fun y hy => hy.1.1.1) fun y hy => ⟨hy.1.2.1, ?_⟩) continuousOn_const)
          (((hF.isSpinFrame v).continuousOn p hp).mono fun y hy => ⟨hy.1.1.2, hy.2⟩).star)
            fun y hy => ?_
    · rw [hψ.2.2.2.2 y hy.1.1.1]
      exact hy.2
    · exact hΨ p hp y hy.1.1.2 p' hp' _ hy.1.2.1 (hψ.2.2.2.2 y hy.1.1.1).symm v hy.2

/-- The rotations between the gauges are an isomorphism of the bundles. -/
theorem IsRoomFrame.isBundleIso (hF : IsRoomFrame L G ρ g Φ) (h : IsRootGauge P G ρ)
    (hF' : IsRoomFrame L' G' ρ' g' Φ') (h' : IsRootGauge P' G' ρ') (hq : ‖q‖ = 1)
    (hg : ∀ k, g' k * q = q * g k) (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (band i))
    (hG' : ∀ i, ContDiffOn ℝ ∞ (G' i) (band i)) :
    P.IsBundleIso P' fun i x => conjTurn (star (G' i x) * q * G i x) := by
  refine ⟨fun i => contDiff_conjTurn.comp_contDiffOn (.mul (.mul
    ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn (hG' i)) contDiffOn_const) (hG i)),
    fun i x hx => isRotation_of_lifts (liftsRotation_conjTurn
      (by simp [h.norm_eq_one i x hx, h'.norm_eq_one i x hx, hq])), fun i j x y hx hy e => ?_⟩
  show P'.transition i j x y * conjTurn (star (G' i x) * q * G i x) =
    conjTurn (star (G' j y) * q * G j y) * P.transition i j x y
  have h1 := hF.turn_conj h hF' h' hq hg (rootSigns i j x y)
  have h2 := (lifts_star (liftsRotation_conjTurn (h'.norm_eq_one i x hx.1))).2
  have h3 := (lifts_star (liftsRotation_conjTurn (h.norm_eq_one j y hy.1))).2
  rw [conjTurn_gauge (h.norm_eq_one i x hx.1) (h'.norm_eq_one i x hx.1) hq,
    conjTurn_gauge (h.norm_eq_one j y hy.1) (h'.norm_eq_one j y hy.1) hq,
    h.transition_eq hx hy e, h'.transition_eq hx hy e, mul_assoc, ← mul_assoc (conjTurn (G' i x)),
    ← mul_assoc (conjTurn (G' i x)), h2, one_mul, mul_assoc, ← mul_assoc (ρ' _), h1,
    mul_assoc _ (conjTurn (G j y)), ← mul_assoc (conjTurn (G j y)), ← mul_assoc (conjTurn (G j y)),
    h3, one_mul]
  simp only [mul_assoc]

/-- A flat connection has gauges in which the changes of frames depend on the signs of the roots. -/
theorem exists_isRootGauge {B : FrameOneForm (flatAtlas hr)} (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ band i, ∀ μ ν, curvature B i x μ ν = 0) :
    ∃ G ρ, (∀ i, IsFlatGauge B i (band i) (G i)) ∧ IsRootGauge P G ρ :=
  have ⟨G, ρ, hG, h1, h2, h3⟩ := exists_developing hB hflat
  ⟨G, ρ, hG, fun i x hx => (hG i x hx).1,
    fun i x hx => (hG i x hx).2.continuousAt.continuousWithinAt, h3, h1, h2⟩

/-- **The flat marked connections over the bifold of the empty web are isomorphic.** -/
theorem exists_isIso (c c' : MarkedConnection (flatAtlas hr) (markedBall r) (hopfArc r))
    (hc : ∀ i, ∀ x ∈ band i, ∀ μ ν, curvature c.form i x μ ν = 0)
    (hc' : ∀ i, ∀ x ∈ band i, ∀ μ ν, curvature c'.form i x μ ν = 0) : ∃ τ, c.IsIso c' τ := by
  obtain ⟨G, ρ, hG, h⟩ := exists_isRootGauge c.isConnection hc
  obtain ⟨G', ρ', hG', h'⟩ := exists_isRootGauge c'.isConnection hc'
  obtain ⟨g, Φ, hF⟩ := h.exists_isRoomFrame c.spin
  obtain ⟨g', Φ', hF'⟩ := h'.exists_isRoomFrame c'.spin
  obtain ⟨q, hq, hq1, hq2⟩ := HopfFlat.exists_conj (hF'.liftsRotation_jump false).1
    (hF'.liftsRotation_jump true).1 (hF.liftsRotation_jump false).1 (hF.liftsRotation_jump true).1
    (hF'.mul_eq_neg h' c'.isMarking) (hF.mul_eq_neg h c.isMarking)
  have hg : ∀ k, g' k * q = q * g k := fun k => by
    cases k
    exacts [hq1, hq2]
  have hopen := (flatAtlas hr).isOpen_domain
  exact ⟨_, hF.isBundleIso h hF' h' hq hg (fun i => (hG i).contDiffOn (hopen i)
    (c.isConnection.1 i)) (fun i => (hG' i).contDiffOn (hopen i) (c'.isConnection.1 i)),
    fun i x hx μ => (hG i).carries (hG' i) q hx (c.isConnection.2.2.1 i x μ)
      (c'.isConnection.2.2.1 i x μ), hF.isCompatible h hF' h' hq hg _⟩

end EmptyWebValue

end GaugeAnalysis

end
