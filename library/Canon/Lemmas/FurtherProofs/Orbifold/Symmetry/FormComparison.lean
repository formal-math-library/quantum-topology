/-
Comparison of numbers of solutions whose signs belong to a two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Laws
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CommutingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormFamilies

/-!
# Comparison of data whose signs belong to a two-form

Groups of automorphisms act on the slices at the ends of a bordism.  Consider two data which these
automorphisms keep, with signs which belong to one two-form.  A path of such data joins them, so the
numbers of solutions differ by the boundary of the numbers of solutions on this path.  So do the
numbers of solutions modulo automorphisms.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.exists_sub_eq`: **two data** are joined by a
  path.
* `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.toOrbits_sub_mem_range`: sums over the limits
  of the solutions.
* `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.sub_mem_range_boundary`: **the numbers of
  solutions modulo automorphisms**.
-/

open scoped Manifold Quaternion
open Set Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Orientations which belong to a two-form, for problems which agree at fields. -/
theorem QuaternionBundle.Ends.IsOrientedBy.signs {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ Λ : Type*} [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}
    {w : F.TwoForm} {P P' : Family F Λ} {o : ∀ x, P.Signs (W.withLimits x)}
    (ho : W.IsOrientedBy D r w o)
    (h : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ())) :
    W.IsOrientedBy D r w fun x => h.signs (o x) := by
  obtain ⟨σ, hσ, h1⟩ := ho
  exact ⟨σ, hσ, fun l G hG B A hA hB p q R hR hi =>
    h1 l G ((congrFun h.metric_eq l).symm.trans hG) B hA hB R (hR.trans h.fieldOperator_eq) hi⟩

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ}

/-- Matrices which differ by a boundary do so after a division. -/
private theorem ediv_sub_ediv_eq {f f' b : Entries N N'} {d e : ℤ} (hf : ∀ x y, d ∣ f x y)
    (hb : ∀ x y, d ∣ b x y) (h : f' - f = e • Entries.boundary r r' b) :
    ((fun x y => f' x y / d) - fun x y => f x y / d : Entries N N') =
      e • Entries.boundary r r' fun x y => b x y / d := by
  let B : Entries N N' := fun x y => b x y / d
  have h1 : d • B = b := funext₂ fun x y => Int.mul_ediv_cancel' (hb x y)
  rw [← h1, map_zsmul, smul_comm] at h
  refine funext₂ fun x y => (Int.sub_ediv_of_dvd _ (hf x y)).symm.trans ?_
  refine (congrArg (· / d) (congrFun₂ h x y)).trans ?_
  rcases eq_or_ne d 0 with rfl | hd
  · have h2 : B = 0 := funext₂ fun x y => Int.ediv_zero _
    exact (Int.ediv_zero _).trans (congrFun₂ (show 0 = e • Entries.boundary r r' B by
      rw [h2, map_zero, smul_zero]) x y)
  · exact Int.mul_ediv_cancel_left _ hd

open QuaternionBundle.Ends in
/-- **The numbers of solutions for two data on a bordism**, whose signs belong to one two-form,
differ by the boundary of the numbers of solutions on a path. -/
theorem Model.IsFormFamily.exists_sub_eq {m : X.Model} {w : m.bundle.TwoForm} (hr : Injective r)
    (hr' : Injective r') (hw : m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w)
    {P P' : Family m.bundle Unit} {o o'} (h : m.IsFormFamily S S' r r' w P o univ)
    (hPm : P.metric () = 1) (hP : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R)
    (h' : m.IsFormFamily S S' r r' w P' o' univ)
    (hP' : ∃ R, (P'.metric (), P'.term ()) ∈ m.ends.continuationData R) :
    ∃ (Q : Family m.bundle (Unit × ℝ)) (q : ∀ x, Q.Signs (m.ends.withLimits x))
      (V : Set (Unit × ℝ)),
      m.IsFormFamily S S' r r' w Q q V ∧ (∃ l, Q.metric l = 1) ∧
        entries o' (P'.problem fun _ _ => ()) univ - entries o (P.problem fun _ _ => ()) univ =
          homotopySign Unit • Entries.boundary r r' (entries q (Q.problem fun _ _ => ()) V) := by
  have (e : ι ⊕ κ) : ConnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (ConnectedSpace (Sum.elim N N' e).datum.Slice)
  have hN (e : ι ⊕ κ) : (slice N N' e).term.IsRegular := (Sum.elim N N' e).isRegular
  have hG : ∀ e, (slice N N' e).IsSymmetryGroup (groups S S' e) :=
    Sum.rec (fun i => (S i).isSymmetryGroup) fun k => (S' k).isSymmetryGroup
  have hM (U : Set X.Space) (hU : IsClopen U) := m.exists_time_pos (isClopenOnStrata hU)
  -- one late term for both data
  have key {P : Family m.bundle Unit} {o} (h : m.IsFormFamily S S' r r' w P o univ)
      (hP : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R) :
      ∃ R₀, ∀ R ≥ R₀, ∀ {Q : Perturbation m.bundle}, (∀ x ∈ Q.support, R ≤ m.ends.time x) →
        Q.IsLocalOver m.ends.time → (∀ e, (m.ends.toEnd e).IsSliceTermAfter Q.toFun (R + 1)) →
        ∀ σ : SignSystem m.ends Q r r', (∀ {P : Family m.bundle Unit} (hP : P.IsOver m.ends Q),
          m.ends.IsOrientedBy (normalSigns S S') (Sum.elim r r') w (σ.signs hP)) →
        ∃ (P' : Family m.bundle Unit) (hP' : P'.IsRegularIn m.ends Q (m.ends.continuationData R ∩
            m.bundle.commutingData (m.ends.symmetries (groups S S'))) 0),
          P'.metric () = P.metric () ∧ ∀ x y, entries o (P.problem fun _ _ => ()) univ x y =
            σ.number hP'.toIsOver univ (limits x y) := by
    obtain ⟨R₁, hR₁⟩ := hP
    obtain ⟨R₂, hR₂⟩ := (P.isCompact_core.image m.ends.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨max R₁ (R₂ + 1), fun R hR Q hQR hQl hQ σ hσ => ?_⟩
    obtain ⟨P', h1, h2⟩ := h.isRegularOver.isCylindrical.exists_isOver (fun x hx =>
      (hR₂ (mem_image_of_mem _ hx)).trans_lt (by linarith [(max_le_iff.1 hR).2])) hQR hQl hQ
    have h3 : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
      ⟨funext fun l => (h2 l).1, rfl,
        fun l hA hw => (h2 l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
    refine ⟨P', ⟨⟨h1, fun l => ⟨?_, fun U hU b hb A hA x => ?_⟩⟩, fun x =>
      h3.isRegularTo_iff.2 ((h.isRegularOver.isRegularTo x).mono fun z hz =>
        ⟨hz, subset_closure trivial⟩)⟩, (h2 ()).1, fun x y => ?_⟩
    · rw [(h2 l).1]
      exact mem_continuationData_congr
        (continuationData_mono ((le_max_left _ _).trans hR) hR₁) (h2 l).2
    · show P'.term l _ x = InstantonKnot.formMap 1 _ (P'.term l A x)
      rw [(h2 l).2 _ (hb.isConnection_carry.2 hA), (h2 l).2 A hA]
      exact h.mem_commutingData l U hU b hb A hA x
    · exact (h3.number_eq_mul (e := 1) ((hσ h1).isMultiple (h.isOrientedBy.signs h3)
        (σ.isCoherent h1) (h.isCoherent.signs h3) h1.toIsCylindrical hN (limits x y))).trans
          (one_mul _)
  obtain ⟨R₁, h1⟩ := key h hP
  obtain ⟨R₂, h2⟩ := key h' hP'
  obtain ⟨R₃, -, h3⟩ := m.ends.isAmple_commutingData hG
    (Sum.rec (fun i => (S i).isSlight_compl_regular) fun k => (S' k).isSlight_compl_regular) hM hN
  obtain ⟨R, hR, hR₁, hR₂, hR₃⟩ : ∃ R, 1 < R ∧ R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R :=
    ⟨max 2 (max R₁ (max R₂ R₃)), by simp, by simp, by simp, by simp⟩
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQw, -⟩ := m.ends.exists_isLate_isSmoothTerm (one_pos.trans hR)
  obtain ⟨σ, hσ⟩ := hw.exists_signSystem (r := Sum.elim r r') hN (eq_of_order_eq hr hr')
    (d := fun e => (Sum.elim N N' e).degree)
    (Sum.rec (fun i => (S i).degree_inl) fun k => (S' k).degree_inl)
    (o₀ := fun e => (Sum.elim N N' e).signs)
    (Sum.rec (fun i => (S i).isGivenBy) fun k => (S' k).isGivenBy) Q
  obtain ⟨p, hp, hpm, hp'⟩ := h1 R hR₁ hQR hQl hQ' σ hσ
  obtain ⟨q, hq, -, hq'⟩ := h2 R hR₂ hQR hQl hQ' σ hσ
  -- the path between them
  have h4 : m.ends.IsContinuationClass (m.ends.continuationData R) R :=
    isContinuationClass_continuationData
  have h5 := isPathClosed_continuationData hM hQ
  have h6 := h3 R hR₃ _ h4 Q h5
    (mem_commutingData_of_isWeightedTerm hG (fun x hx => hR.trans_le (hQR x hx)) hQw 1)
  have h7 : ComparisonLaws σ (m.ends.continuationData R ∩
      m.bundle.commutingData (m.ends.symmetries (groups S S'))) := { h6 with
    number_level_eq := (comparisonLaws_of_isContinuationClass σ X.isLocallyDouble.hasIndexStep
      (by norm_num) (fun _ => m.exists_time_pos) h4 h5).number_level_eq }
  obtain ⟨K, hK, hpq⟩ := h6.exists_isPathTo hp hq
  have h8 := h7.number_sub_eq hp.toIsOver hq.toIsOver
    ⟨K, hK, hpq.agreesAt_left, hpq.agreesAt_right, rfl⟩
  have h9 (x) (z) (hz : z ∈ (K.problem fun _ _ => ()).solutions {z | z.2 ∈ m.ends.withLimits x})
      (h0 : (K.problem fun _ _ => ()).HasDimension z 0) : ‖z.1‖ < 1 := by
    rw [Prod.norm_def, Subsingleton.elim z.1.1 0, norm_zero, Real.norm_eq_abs]
    exact max_lt one_pos (hpq.abs_lt_one (hK.isRegularTo x) hz h0)
  have h10 (k : ℤ) (hk : k ≤ 1) (x) :
      (K.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x ∧
        z.1 ∈ closure (Metric.ball 0 1)} k :=
    fun z hz L hL hF hi => hK.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hi.trans hk)
  refine ⟨K, σ.signs hK.toIsOver, Metric.ball 0 1, ⟨⟨hK.toIsCylindrical,
    m.bundle.theory.isCondition_of_contDiff contDiff_const, Metric.isOpen_ball,
    Metric.isBounded_ball.isCompact_closure, h10 0 zero_le_one, h10 (-1) (by norm_num),
    fun x z hz hf => ?_⟩, fun l => (hK.mem l).2, σ.isCoherent _, hσ _⟩,
      ⟨_, (hpq.agreesAt_left _ le_rfl).self_of_nhds.1.trans (hpm.trans hPm)⟩, ?_⟩
  · have h11 := mem_sphere_zero_iff_norm.1 (Metric.frontier_ball_subset_sphere hf)
    exact (h9 x z ⟨hz.1, hz.2.1⟩ hz.2.2).ne h11
  · funext x y
    have h11 (x y) : entries (σ.signs hK.toIsOver) (K.problem fun _ _ => ()) (Metric.ball 0 1) x y =
        σ.number hK.toIsOver univ (limits x y) := σ.number_congr hK.toIsOver fun z hz h0 =>
      ⟨fun _ => trivial, fun _ => mem_ball_zero_iff.2 (h9 _ z hz h0)⟩
    rw [Pi.sub_apply, Pi.sub_apply, hp', hq', h8, funext₂ h11]
    rfl

/-- **The sums over limits for two data** on a bordism, whose signs belong to one two-form, differ
by a boundary. -/
theorem Model.IsFormFamily.toOrbits_sub_mem_range {m : X.Model} {w : m.bundle.TwoForm}
    (hr : Injective r) (hr' : Injective r')
    (hw : m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w) {P P' : Family m.bundle Unit}
    {o o'} (h : m.IsFormFamily S S' r r' w P o univ) (hPm : P.metric () = 1)
    (hP : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R)
    (h' : m.IsFormFamily S S' r r' w P' o' univ)
    (hP' : ∃ R, (P'.metric (), P'.term ()) ∈ m.ends.continuationData R) :
    toOrbits m.ends S S' (fun x y => entries o' (P'.problem fun _ _ => ()) univ x y /
        m.ends.hiddenOrder) - toOrbits m.ends S S' (fun x y =>
          entries o (P.problem fun _ _ => ()) univ x y / m.ends.hiddenOrder) ∈
      (OrbitEntries.boundary r r').range := by
  obtain ⟨Q, q, V, hQ, hQm, h1⟩ := h.exists_sub_eq hr hr' hw hPm hP h' hP'
  have h2 := ediv_sub_ediv_eq (h.hiddenOrder_dvd_entries ⟨(), hPm⟩) (hQ.hiddenOrder_dvd_entries hQm)
    h1
  have h3 (e : ι ⊕ κ) : Finite (slice N N' e).CriticalClass := (Sum.elim N N' e).isMorse.finite
  let φ : Entries N N' →+ OrbitEntries S S' :=
    AddMonoidHom.mk' (toOrbits m.ends S S') fun f g => funext₂ fun s t => by
      refine Eq.trans (finsum_congr fun c => ?_) (finsum_add_distrib (toFinite _) (toFinite _))
      split_ifs
      exacts [rfl, (add_zero 0).symm]
  have h4 (z z') (hz : m.ends.limitSetoid (groups S S') z z') :=
    congrArg (· / (m.ends.hiddenOrder : ℤ)) (hQ.entries_congr hQm hz)
  refine ((map_sub φ _ _).symm.trans ((congrArg φ h2).trans (map_zsmul φ _ _))).symm ▸ zsmul_mem
    (AddMonoidHom.mem_range.2 ⟨_, (congrArg₂ (· + ·) (differentialRight_toOrbits h4 r)
      (differentialLeft_toOrbits h4 r')).trans (map_add φ _ _).symm⟩) _

/-- **The numbers of solutions modulo automorphisms for two data** on a bordism, whose signs belong
to one two-form, differ by a boundary. -/
theorem Model.IsFormFamily.sub_mem_range_boundary {m : X.Model} {w : m.bundle.TwoForm}
    (hr : Injective r) (hr' : Injective r')
    (hw : m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) w) {P P' : Family m.bundle Unit}
    {o o'} (h : m.IsFormFamily S S' r r' w P o univ) (hPm : P.metric () = 1)
    (hP : ∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R)
    (h' : m.IsFormFamily S S' r r' w P' o' univ) (hPm' : P'.metric () = 1)
    (hP' : ∃ R, (P'.metric (), P'.term ()) ∈ m.ends.continuationData R) :
    ((fun s t => QuaternionBundle.orbitNumber (m.ends.symmetries (groups S S'))
        (P'.problem fun _ _ => ()) {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)}
          (solutionSign o')) - fun s t => QuaternionBundle.orbitNumber
            (m.ends.symmetries (groups S S')) (P.problem fun _ _ => ())
              {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)} (solutionSign o) :
        OrbitEntries S S') ∈ (OrbitEntries.boundary r r').range := by
  rw [h.orbitNumber_eq hPm, h'.orbitNumber_eq hPm']
  exact toOrbits_sub_mem_range hr hr' hw h hPm hP h' hP'

end Bordism

end FurtherProofs.Orbifold
