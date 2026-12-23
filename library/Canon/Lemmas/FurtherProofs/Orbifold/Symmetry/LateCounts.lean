/-
Numbers of solutions on bordisms whose ends begin later.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds

/-!
# Bordisms whose ends begin later

The ends of a bordism may begin later.  Then it has the same numbers of solutions modulo
automorphisms, since there is an equation whose terms begin even later.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.late`: the same bordism with later ends.
* `FurtherProofs.Orbifold.Bordism.OrientingForm.late`: the same two-form.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPart.late`: parts of four-orbifolds.
* `FurtherProofs.Orbifold.Bordism.exists_isOrbitCount_late`: **common numbers of solutions**.
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.PropertyP (FormSpace)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {R R' : ℝ} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

open QuaternionBundle.Ends in
/-- **Families which are sliced** and whose terms begin after the start of the later ends are sliced
for these. -/
theorem Family.IsSlicedAfter.late [∀ k, PreconnectedSpace (N k).Slice] (h : P.IsSlicedAfter W 0 R')
    (hP : P.IsWithin {x | R' ≤ W.time x}) (hR : 0 ≤ R) (hRR' : R < R') :
    P.IsSlicedAfter (W.late hR) 0 (R' - R) := fun l => by
  obtain ⟨η, Ω, t, O, J', h1, h2, h3⟩ := h l
  obtain ⟨t', O', J'', h4⟩ := (W.late hR).exists_isProductSystem (G := P.metric l)
    (fun x hx => h1.eq_one (hR.trans_lt (sub_pos.1 hx))) le_rfl (sub_pos.2 hRR')
  have key {q : (M → FormSpace) → M → FormSpace} (hq : F.IsSliced Ω t O q)
      (h0 : ∀ A, ∀ x ∉ {x | R' ≤ W.time x}, q A x = 0) :
      F.IsSliced {x | (W.late hR).time x < R' - R} t' O' q := by
    refine (IsLate.isSliced (W := W.late hR) (R₀ := R' - R) ⟨fun _ hx => h0 _ _ ?_,
      fun k A B x hA hB hx hAB => ?_⟩ h4 le_rfl (sub_pos.2 hRR') le_rfl).mono fun x hx => ⟨hx, hx⟩
    · exact not_le.2 ((sub_lt_sub_iff_right R).1 hx)
    obtain ⟨j, c, h5, h6⟩ := h1.exists_eq k
    have h7 := (W.mem_target_late hR k).1 hx
    have hxj : x ∈ O j := h5 ▸ ⟨h7.1, hR.trans_lt h7.2⟩
    refine hq.eq_of_slice j hA hB hxj fun y hy hyx => ?_
    rw [h6 y hy, h6 x hxj, add_left_inj] at hyx
    have h8 : W.time y = W.time x := by rw [time_eq (h5.subset hy).1, time_eq h7.1, hyx]
    have h9 := (W.mem_target_late hR k).2 ⟨(h5.subset hy).1, h7.2.trans_eq h8.symm⟩
    refine hAB y h9 (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (W.sign_mul_self k)) ?_)
    rw [← time_eq h9, ← time_eq hx, W.time_late, W.time_late, h8]
  exact ⟨κ, _, t', O', J'', h4,
    key h2 fun A x hx => P.fixedTerm.eq_zero fun h => hx (hP.fixedTerm.support_subset h),
    key h3 fun A x hx => hP.term_eq_zero hx l A⟩

end

namespace Bordism

open SliceType

section

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

/-- Closed parts of a set with a closed image have closed images. -/
private theorem isClosed_image_of_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph X Y} {A B : Set X} (hA : A ⊆ e.source) (h : IsClosed (e '' A))
    (hB : IsClosed B) (hBA : B ⊆ A) : IsClosed (e '' B) := by
  have h1 : e '' B = e '' A ∩ e.symm ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hBA hx, rfl⟩, by rwa [mem_preimage, e.left_inv (hA (hBA hx))]⟩
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      exact ⟨x, e.left_inv (hA hx) ▸ h2, rfl⟩
  rw [h1]
  refine (e.symm.continuousOn.mono ?_).preimage_isClosed_of_isClosed h hB
  rintro _ ⟨x, hx, rfl⟩
  exact e.map_source (hA hx)

/-- The images of a set under a map and its translate. -/
private theorem image_translate {Y Z : Type*} (f : ℝ × Y → Z) (R : ℝ) (A : Set (ℝ × Y)) :
    (fun p : ℝ × Y => f (p.1 + R, p.2)) '' A = f '' {p | (p.1 - R, p.2) ∈ A} := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, by rwa [mem_ofPred_eq, add_sub_cancel_right], rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, congrArg (fun t => f (t, p.2)) (sub_add_cancel _ _)⟩

/-- Lines on an end lie in strata. -/
private theorem mem_of_mem {X : Bordism N N'} {K : SliceDatum (𝓡 3)}
    {e : OpenPartialHomeomorph (ℝ × K.Slice) X.Space} (he : K.frame.cylinder.IsPositive X.frame e)
    {U : Set X.Space} (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U) {J : Set ℝ}
    (hJ : IsPreconnected J) {y : K.Slice} (hJe : ∀ t ∈ J, (t, y) ∈ e.source) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) (h : e (s, y) ∈ U) : e (t, y) ∈ U := by
  refine (mem_iff_of_isClopenOnStratumAt (I := 𝓡 3) (U := e ⁻¹' U) hJ (fun r hr => ?_) hs ht).1 h
  obtain ⟨g, hg, -⟩ := he _ (hJe r hr)
  exact (hU _).preimage hg

/-- The same bordism.  Its ends begin later by the time `R`. -/
def late (X : Bordism N N') {R : ℝ} (hR : 0 ≤ R) : Bordism N N' where
  Space := X.Space
  hasIndexStep := X.hasIndexStep
  frame := X.frame
  bundle := X.bundle
  incoming i := ((InstantonKnot.translate _ (-R)).restrOpen {p | p.1 < 0}
    (isOpen_lt continuous_fst continuous_const)).trans (X.incoming i)
  outgoing k := ((InstantonKnot.translate _ R).restrOpen {p | 0 < p.1}
    (isOpen_lt continuous_const continuous_fst)).trans (X.outgoing k)
  source_incoming i := by
    ext p
    refine ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ p, h⟩, (X.source_incoming i).ge ?_⟩⟩
    exact (add_neg_le_iff_le_add.2 (le_add_of_nonneg_right hR)).trans_lt h
  source_outgoing k := by
    ext p
    refine ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ p, h⟩, (X.source_outgoing k).ge ?_⟩⟩
    exact add_pos_of_pos_of_nonneg h hR
  agreesAlong_incoming i := by
    have h := ((datum (N i)).bundle.toMetricBundle.isIdentification_translate (-R)).restrOpen
      (s := {p | p.1 < 0}) (isOpen_lt continuous_fst continuous_const)
    exact .trans ⟨h.toIsIdentification.isPositive, h.isCovered⟩ (X.agreesAlong_incoming i)
  agreesAlong_outgoing k := by
    have h := ((datum (N' k)).bundle.toMetricBundle.isIdentification_translate R).restrOpen
      (s := {p | 0 < p.1}) (isOpen_lt continuous_const continuous_fst)
    exact .trans ⟨h.toIsIdentification.isPositive, h.isCovered⟩ (X.agreesAlong_outgoing k)
  isClosed_incoming i := by
    have h1 : IsClosed {p : ℝ × (datum (N i)).Slice | p.1 - -R ≤ -1} :=
      isClosed_le (by fun_prop) continuous_const
    refine (image_translate (X.incoming i) (-R) {p | p.1 ≤ -1}).symm ▸
      isClosed_image_of_subset (fun p hp => ?_) (X.isClosed_incoming i) h1 fun p hp => ?_
    · exact (X.source_incoming i).ge (show p.1 < 0 from lt_of_le_of_lt hp (neg_lt_zero.2 one_pos))
    · have h : p.1 - -R ≤ -1 := hp
      exact show p.1 ≤ -1 by linarith
  isClosed_outgoing k := by
    have h1 : IsClosed {p : ℝ × (datum (N' k)).Slice | 1 ≤ p.1 - R} :=
      isClosed_le continuous_const (by fun_prop)
    refine (image_translate (X.outgoing k) R {p | 1 ≤ p.1}).symm ▸
      isClosed_image_of_subset (fun p hp => ?_) (X.isClosed_outgoing k) h1 fun p hp => ?_
    · exact (X.source_outgoing k).ge (show 0 < p.1 from lt_of_lt_of_le one_pos hp)
    · have h : 1 ≤ p.1 - R := hp
      exact show 1 ≤ p.1 by linarith
  disjoint := by
    have h := X.disjoint
    rintro (i | k) (i' | k') hne
    all_goals exact (h hne).mono inter_subset_left inter_subset_left
  isCompact r hr := by
    refine (congrArg IsCompact ?_).mp (X.isCompact (r + R) (add_nonneg hr hR))
    refine congrArg compl (congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun k => ?_))
    · refine .trans ?_ (image_translate (X.incoming i) (-R) {p | p.1 < -r}).symm
      refine congrArg _ (Set.ext fun p => ?_)
      show p.1 < -(r + R) ↔ p.1 - -R < -r
      constructor <;> intro h <;> linarith
    · refine .trans ?_ (image_translate (X.outgoing k) R {p | r < p.1}).symm
      exact congrArg _ (Set.ext fun p => show r + R < p.1 ↔ r < p.1 - R from lt_sub_iff_add_lt.symm)
  exists_mem_target U hU hne := by
    obtain ⟨y, hyU, ⟨i, hi⟩ | ⟨k, hk⟩⟩ := X.exists_mem_target U hU hne
    · obtain ⟨p, hp, rfl⟩ := (X.incoming i).image_source_eq_target.superset hi
      rw [X.source_incoming] at hp
      have hs : ∀ t ∈ Iio (0 : ℝ), (t, p.2) ∈ (X.incoming i).source := fun t ht =>
        (X.source_incoming i).ge ht
      have ht : p.1 + -R < 0 := by linarith [show p.1 < 0 from hp]
      exact ⟨_, mem_of_mem (X.agreesAlong_incoming i).isPositive hU isPreconnected_Iio hs hp ht hyU,
        .inl ⟨i, OpenPartialHomeomorph.map_source _ (x := p) ⟨⟨mem_univ p, hp⟩, hs _ ht⟩⟩⟩
    · obtain ⟨p, hp, rfl⟩ := (X.outgoing k).image_source_eq_target.superset hk
      rw [X.source_outgoing] at hp
      have hs : ∀ t ∈ Ioi (0 : ℝ), (t, p.2) ∈ (X.outgoing k).source := fun t ht =>
        (X.source_outgoing k).ge ht
      have ht : 0 < p.1 + R := add_pos_of_pos_of_nonneg hp hR
      exact ⟨_, mem_of_mem (X.agreesAlong_outgoing k).isPositive hU isPreconnected_Ioi hs hp ht hyU,
        .inr ⟨k, OpenPartialHomeomorph.map_source _ (x := p) ⟨⟨mem_univ p, hp⟩, hs _ ht⟩⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {X : Bordism N N'}
  {U : Set M} {e : ∀ i, ℝ × (datum (N i)).Slice → M} {e' : ∀ k, ℝ × (datum (N' k)).Slice → M}
  {m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a : OpenPartialHomeomorph X.Space M}
  {V : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Parts of four-orbifolds whose ends begin later. -/
theorem IsPart.late (h : X.IsPart F U e e' m m' a V) {R : ℝ} (hR : 0 ≤ R) :
    (X.late hR).IsPart F U (fun i p => e i (p.1 - R, p.2)) (fun k p => e' k (p.1 + R, p.2))
      (fun i p => m i (p.1 - R, p.2)) (fun k p => m' k (p.1 + R, p.2)) a V where
  source_eq := h.source_eq
  target_eq := h.target_eq
  isPositive := h.isPositive
  map_mul := h.map_mul
  isCovered := h.isCovered
  incoming i p hp := h.incoming i (p.1 - R, p.2) ((sub_le_self _ hR).trans_lt hp)
  outgoing k p hp := h.outgoing k (p.1 + R, p.2) (hp.trans_le (le_add_of_nonneg_right hR))
  eqOn_incoming i := ((h.eqOn_incoming i).comp
    ((datum (N i)).frame.isIdentification_translate (-R)).isPositive).mono
      fun p hp => ⟨mem_univ p, (sub_le_self p.1 hR).trans_lt hp⟩
  eqOn_outgoing k := ((h.eqOn_outgoing k).comp
    ((datum (N' k)).frame.isIdentification_translate R).isPositive).mono
      fun p hp => ⟨mem_univ p, lt_of_lt_of_le hp (le_add_of_nonneg_right hR)⟩

end

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}

/-- The same two-form on the bordism whose ends begin later. -/
def OrientingForm.late (w : X.OrientingForm S S') {R : ℝ} (hR : 0 ≤ R) :
    (X.late hR).OrientingForm S S' where
  toFun := w.toFun
  isOrientingForm := w.isOrientingForm
  exists_incoming i := by
    obtain ⟨r, hr⟩ := w.exists_incoming i
    refine ⟨max r 0, fun p hp => ?_⟩
    obtain ⟨b, hb, h⟩ := hr (p.1 + -R, p.2) (by
      linarith [le_max_left r 0, show p.1 < -max r 0 from hp])
    have h0 : p.1 < 0 := by linarith [le_max_right r 0, show p.1 < -max r 0 from hp]
    have h1 := (N i).frame.isIdentification_translate (-R)
    exact ⟨b, ((h1.isPulledBackAt (a := fun _ => b) (mem_univ p)).trans hb).congr
      (((X.late hR).source_incoming i).ge h0) (.of_forall fun _ => rfl), h⟩
  exists_outgoing k := by
    obtain ⟨r, hr⟩ := w.exists_outgoing k
    refine ⟨max r 0, fun p hp => ?_⟩
    obtain ⟨b, hb, h⟩ := hr (p.1 + R, p.2) (by
      linarith [le_max_left r 0, show max r 0 < p.1 from hp])
    have h0 : 0 < p.1 := by linarith [le_max_right r 0, show max r 0 < p.1 from hp]
    have h1 := (N' k).frame.isIdentification_translate R
    exact ⟨b, ((h1.isPulledBackAt (a := fun _ => b) (mem_univ p)).trans hb).congr
      (((X.late hR).source_outgoing k).ge h0) (.of_forall fun _ => rfl), h⟩

/-- **Common numbers of solutions** on a bordism and on the one whose ends begin later. -/
theorem exists_isOrbitCount_late [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : ι → ℕ}
    {r' : κ → ℕ} (hr : Injective r) (hr' : Injective r') (w : X.OrientingForm S S') {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ c, X.IsOrbitCount r r' w c ∧ (X.late hR).IsOrbitCount r r' (w.late hR) c := by
  have (e : ι ⊕ κ) : ConnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (ConnectedSpace (Sum.elim N N' e).datum.Slice)
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨v, hv, hvW⟩ := w.exists_isPartOf m
  have hN (e : ι ⊕ κ) : (slice N N' e).term.IsRegular := (Sum.elim N N' e).isRegular
  obtain ⟨R₀, hR₀, h⟩ := m.ends.exists_isRegularTo_commutingData (G := groups S S')
    (Sum.rec (fun i => (S i).isSymmetryGroup) fun k => (S' k).isSymmetryGroup)
    (Sum.rec (fun i => (S i).isSlight_compl_regular) fun k => (S' k).isSlight_compl_regular)
    (fun _ hU => m.exists_time_pos (isClopenOnStrata hU)) hN
  obtain ⟨P, h0, hPw, hPs, hPc, hP, hk⟩ := h (max R₀ (R + 1)) (le_max_left _ _)
  obtain ⟨o, ho, ho'⟩ := hvW.exists_isOrientedBy (r := Sum.elim r r') hN (eq_of_order_eq hr hr') hPc
    (d := fun e => (Sum.elim N N' e).degree)
    (Sum.rec (fun i => (S i).degree_inl) fun k => (S' k).degree_inl)
    (o₀ := fun e => (Sum.elim N N' e).signs)
    (Sum.rec (fun i => (S i).isGivenBy) fun k => (S' k).isGivenBy)
  have h1 := m.ends.isShift_late hR
  have h2 : R < max R₀ (R + 1) := (lt_add_one R).trans_le (le_max_right _ _)
  have h3 := hPc.isRegularOver hP
  let m' : (X.late hR).Model :=
    { frame := m.frame
      bundle := m.bundle
      agreesAlong := m.agreesAlong
      ends := m.ends.late hR
      exists_incoming := fun i => (m.exists_incoming i).imp fun r hr p hp =>
        (hr (p.1 + -1 * R, p.2) (by linarith [show p.1 < -r from hp])).trans
          (congrArg (fun t => X.incoming i (p.1 + t, p.2)) (neg_one_mul R))
      exists_outgoing := fun k => (m.exists_outgoing k).imp fun r hr p hp =>
        (hr (p.1 + 1 * R, p.2) (by linarith [show r < p.1 from hp])).trans
          (congrArg (fun t => X.outgoing k (p.1 + t, p.2)) (one_mul R)) }
  refine ⟨_, ⟨hr, hr', m, v, P, o, h0, ⟨_, hR₀.trans_le (le_max_left _ _), hPs⟩, h3, hk, hv, ho,
    ho', rfl⟩, hr, hr', m', v, P, h1.signs o, h0, ⟨_, sub_pos.2 h2, hPs.late hPw hR h2⟩,
    h3.of_withLimits (hPc.late hR) fun x => ⟨x, h1.withLimits_eq x⟩,
    (h1.symmetries_eq _).symm ▸ hk, hv, ho.late hR, h1.isOrientedBy ho', funext fun s => funext
      fun t => congr (congrArg₂ (fun 𝒰 K => QuaternionBundle.orbitNumber 𝒰
        (P.problem fun _ _ => ()) {z | z.2 ∈ K}) (h1.symmetries_eq _).symm (Set.ext fun A =>
          exists_congr fun x => and_congr_right fun _ =>
            (congrArg (A ∈ ·) (h1.withLimits_eq x)).symm.to_iff)) (funext fun z => ?_)⟩
  by_cases h4 : ∃ x, z.2 ∈ m.ends.withLimits x
  · have h5 : ∃ x, z.2 ∈ (m.ends.late hR).withLimits x :=
      h4.imp fun x hx => (h1.withLimits_eq x).superset hx
    refine (dif_pos h4).trans (.trans ?_ (dif_pos h5).symm)
    rw [QuaternionBundle.Ends.eq_of_mem_withLimits h4.choose_spec
      ((h1.withLimits_eq _).subset h5.choose_spec)]
    exact (Problem.Signs.sgn_mono _ _ h5.choose_spec _).symm
  · refine (dif_neg h4).trans (.symm (dif_neg ?_))
    exact fun ⟨x, hx⟩ => h4 ⟨x, (h1.withLimits_eq x).subset hx⟩

end Bordism

end FurtherProofs.Orbifold
