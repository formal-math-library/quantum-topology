/-
Families of equations whose fixed terms begin late, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationCut
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedData
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices

/-!
# Families with a late fixed term over orbifolds

Far out on the ends of a four-dimensional orbifold the terms of an equation are those of the slices.
So the fixed terms of two families of equations on the orbifold differ by a term with compact
support.  Each family is equal to one whose fixed term is a given perturbation which begins late on
the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isLate`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isLate_isSmoothTerm`: late
  perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isPathClosed_slicedData`: sliced data are
  joined by paths.
* `FurtherProofs.Orbifold.Family.IsCylindrical.exists_isOver_of_eventually`: the family with
  the given fixed term.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (exists_step)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- A function which is one before the time `R` on the ends and zero after the next unit of time. -/
private theorem exists_cutoff (W : F.Ends N ε) (R : ℝ) : ∃ χ : M → ℝ, IsSmoothFunction I χ ∧
    HasCompactSupport χ ∧ (∀ x, W.time x ≤ R → χ x = 1) ∧ ∀ x, R + 1 ≤ W.time x → χ x = 0 := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (R + 1 - t) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun x => Real.smoothTransition (R + 1 - W.time x), h1.contMDiff.comp
    W.isEndSystem.contMDiff, (W.isEndSystem.isCompact_le (R + 1)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx => ?_) (isClosed_le
        W.isEndSystem.contMDiff.continuous continuous_const)),
    fun x hx => Real.smoothTransition.one_of_one_le (by linarith),
    fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  by_contra h
  exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_le.1 h).le))

/-- Terms agree where both are those of the slices. -/
private theorem eq_of_isSliceTermAfter {W : F.Ends N ε} {q q' : (M → FormSpace) → M → FormSpace}
    {R R' : ℝ} (h : ∀ k, (W.toEnd k).IsSliceTermAfter q R)
    (h' : ∀ k, (W.toEnd k).IsSliceTermAfter q' R') {A : M → FormSpace} (hA : F.IsConnection A)
    {x : M} (h0 : 0 < W.time x) (hR : R < W.time x) (hR' : R' < W.time x) : q A x = q' A x := by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  have h1 : W.time ((W.toEnd k).toEnd.map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
  exact (h k A hA p.1 p.2 (hR.trans_eq h1)).trans (h' k A hA p.1 p.2 (hR'.trans_eq h1)).symm

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Sums of perturbations only depend on the connection on the fibres. -/
theorem Perturbation.IsLocalOver.add {P Q : Perturbation F} {π : M → ℝ} (hP : P.IsLocalOver π)
    (hQ : Q.IsLocalOver π) : (P + Q).IsLocalOver π := fun f h x hfh =>
  congrArg₂ (· + ·) (hP f h x hfh) (hQ f h x hfh)

/-- **Late perturbations** with the terms of the slices on the ends.  They are not larger than these
terms, and smooth if these are. -/
theorem QuaternionBundle.Ends.exists_isLate_isSmoothTerm [SigmaCompactSpace M] [J.Boundaryless]
    [Finite κ] (W : F.Ends N ε) {R : ℝ} (hR : 0 < R) : ∃ Q : Perturbation F,
    (∀ x ∈ Q.support, R ≤ W.time x) ∧ Q.IsLocalOver W.time ∧ W.IsLate Q.toFun R ∧
      (∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun (R + 1)) ∧
      (∀ k, ∃ φ, (W.toEnd k).IsWeightedTerm (N k).term φ {t | 0 < ε k * t} Q.toFun) ∧
      (∀ C, 0 ≤ C → (∀ k B, (N k).bundle.IsConnection B → ∀ y, ‖(N k).term.toFun B y‖ ≤ C) →
        ∀ A, F.IsConnection A → ∀ x, ‖Q.toFun A x‖ ≤ C) ∧
        ∀ [T2Space M], (∀ k, (N k).term.IsSmoothTerm) → Q.IsSmoothTerm := by
  have := Fintype.ofFinite κ
  have h (s : Finset κ) : ∃ P : Perturbation F, (∀ x ∈ P.support, R ≤ W.time x) ∧
      P.IsLocalOver W.time ∧
      (∀ k ∉ s, ∀ A, ∀ x ∈ (W.toEnd k).toEnd.map.target, P.toFun A x = 0) ∧
      (∀ k ∈ s, ∃ φ : ℝ → ℝ, ((∀ t, R + 1 ≤ ε k * t → φ t = 1) ∧ ∀ t, |φ t| ≤ 1) ∧
        (W.toEnd k).IsWeightedTerm (N k).term φ {t | 0 < ε k * t} P.toFun) ∧
          ∀ [I.Boundaryless] [T2Space M], (∀ k, (N k).term.IsSmoothTerm) → P.IsSmoothTerm := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, fun _ h => h.elim, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, by simp,
        fun _ => Perturbation.hasSmoothBounds_zero.isSmoothTerm⟩
    | cons k s hk ih =>
      obtain ⟨P, hPR, hPl, hP0, hP, hPs⟩ := ih
      obtain ⟨φ, hφ, hφ', hφ2, hφ0, hφ1⟩ := exists_step (W.sign_mul_self k) (lt_add_one R)
      obtain ⟨Q, hQ, hQs, -, hQl, hQ'⟩ := W.isEndSystem.exists_isWeightedTerm (Φ := W.toEnd) k
        (W.toEnd k).term hφ hφ' hR hφ0
      have hQR (x) (hx : x ∈ Q.support) : x ∈ (W.toEnd k).toEnd.map.target ∧ R ≤ W.time x := by
        obtain ⟨p, hp, rfl⟩ := hQs ▸ hx
        have h1 := ((W.toEnd k).toEnd.mem_source_map p).2 (hR.trans_le (hφ0 _ hp))
        exact ⟨(W.toEnd k).toEnd.map.map_source h1, (hφ0 _ hp).trans_eq
          (W.isEndSystem.apply_map k p h1).symm⟩
      have hd {l m : κ} (hlm : l ≠ m) {x : M} (hx : x ∈ (W.toEnd l).toEnd.map.target) :
          x ∉ (W.toEnd m).toEnd.map.target := (W.isEndSystem.disjoint hlm).notMem_of_mem_left hx
      have hy {l : κ} {t : ℝ} (ht : 0 < ε l * t) (y : (N l).Slice) :
          (W.toEnd l).toEnd.map (t, y) ∈ (W.toEnd l).toEnd.map.target :=
        (W.toEnd l).toEnd.map.map_source (((W.toEnd l).toEnd.mem_source_map (t, y)).2 ht)
      have hQ0 {l : κ} (hl : l ≠ k) (A) {x} (hx : x ∈ (W.toEnd l).toEnd.map.target) :
          Q.toFun A x = 0 := Q.eq_zero fun h => hd hl hx (hQR x h).1
      refine ⟨P + Q, fun x hx => hx.elim (hPR x) fun h => (hQR x h).2, hPl.add hQl,
        fun l hl A x hx => ?_, fun l hl => ?_, fun h => (hPs h).add (hQ' (h k)).isSmoothTerm⟩
      · rw [Finset.mem_cons, not_or] at hl
        exact (congrArg₂ (· + ·) (hP0 l hl.2 A x hx) (hQ0 hl.1 A hx)).trans (add_zero _)
      · rcases Finset.mem_cons.1 hl with rfl | hl
        · exact ⟨φ, ⟨hφ1, hφ2⟩, fun A hA t ht y =>
            (congrArg₂ (· + ·) (hP0 l hk A _ (hy ht y)) (hQ A hA t ht y)).trans (zero_add _)⟩
        · obtain ⟨ψ, hψ1, hψ⟩ := hP l hl
          exact ⟨ψ, hψ1, fun A hA t ht y => (congrArg₂ (· + ·) (hψ A hA t ht y)
            (hQ0 (ne_of_mem_of_not_mem hl hk) A (hy ht y))).trans (add_zero _)⟩
  obtain ⟨P, hPR, hPl, -, hP, hPs⟩ := h Finset.univ
  have hw (k : κ) := (hP k (Finset.mem_univ k)).imp fun _ h => h.2
  refine ⟨P, hPR, hPl, W.isLate_of_isWeightedTerm
    (fun A x hx => P.eq_zero fun h => (hPR x h).not_gt hx) fun k => ⟨_, hw k⟩,
    fun k A hA t y ht => ?_, hw, fun C hC h A hA x => ?_, hPs⟩
  · obtain ⟨φ, ⟨hφ1, -⟩, hφ⟩ := hP k (Finset.mem_univ k)
    have ht' : R + 1 < ε k * t := ht
    refine (hφ A hA t (hR.trans ((lt_add_one R).trans ht')) y).trans ?_
    rw [hφ1 t ht'.le, one_smul]
    rfl
  · by_cases hx : x ∈ P.support
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_le (hPR x hx))
      obtain ⟨φ, ⟨-, hφ⟩, h1⟩ := hP k (Finset.mem_univ k)
      have hp' := ((W.toEnd k).toEnd.mem_source_map p).1 hp
      refine (congrArg norm (h1 A hA p.1 hp' p.2)).trans_le ?_
      rw [norm_smul, InstantonKnot.norm_liftForm]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _)).trans
        (h k _ ((W.toEnd k).isConnection_slice hA hp') p.2)
    · rw [P.eq_zero hx, norm_zero]
      exact hC

/-- **Late perturbations** with the terms of the slices on the ends. -/
theorem QuaternionBundle.Ends.exists_isLate [SigmaCompactSpace M] [J.Boundaryless] [Finite κ]
    (W : F.Ends N ε) {R : ℝ} (hR : 0 < R) : ∃ Q : Perturbation F,
    (∀ x ∈ Q.support, R ≤ W.time x) ∧ Q.IsLocalOver W.time ∧ W.IsLate Q.toFun R ∧
      ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun (R + 1) :=
  let ⟨Q, hQR, hQl, hQ, hQ', _⟩ := W.exists_isLate_isSmoothTerm hR
  ⟨Q, hQR, hQl, hQ, hQ'⟩

/-- **Sliced data are joined by paths.** -/
theorem QuaternionBundle.Ends.isPathClosed_slicedData
    [∀ k, PreconnectedSpace (N k).Slice] {W : F.Ends N ε} {Q : Perturbation F} {R₀ : ℝ}
    (hQ : W.IsLate Q.toFun R₀) : Q.IsPathClosed (W.slicedData R₀) where
  switch_mem h _ hτ := mem_slicedData_of_switch h hQ hτ
  shrink_mem := by
    rintro G G' τ c ⟨R, R', hR, hRR', hR', η, Ω, t, N', J', h, -⟩ - hG
    refine mem_slicedData_of_isLate hQ (R := R) (fun x hx => ?_) hR (hRR'.trans_le hR')
    rw [hG, h.eq_one hx, ← add_smul, sub_add_cancel, one_smul]

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {W : F.Ends N ε}
  {Q : Perturbation F} {R R' : ℝ}

/-- **The data of a sliced family** are sliced. -/
theorem Family.IsSliced.mem_slicedData (h : P.IsSliced W R) (l : Λ) :
    (P.metric l, P.term l) ∈ W.slicedData R := by
  obtain ⟨s, s', hs, hss', hs', h1⟩ := h
  obtain ⟨η, Ω, t, N', J', h2, -, h3⟩ := h1 l
  exact ⟨s, s', hs, hss', hs', η, Ω, t, N', J', h2, h3⟩

omit [I.Boundaryless] in
/-- Families which are cylindrical after an earlier time. -/
theorem Family.IsCylindricalAfter.mono {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} (hP : P.IsCylindricalAfter W R) (hR : R ≤ R') : P.IsCylindricalAfter W R' := by
  have h1 (x y : M) (hxy : max R (W.time y) = max R (W.time x)) :
      max R' (W.time y) = max R' (W.time x) := by
    rw [← max_eq_left hR, max_assoc, hxy, max_assoc]
  exact ⟨hP.isStraight, fun hx => (hP.time_le hx).trans hR, fun k A hA t y ht =>
    hP.isSliceTermAfter k A hA t y (hR.trans_lt ht), hP.isLocalOver.mono h1,
      fun m => (hP.isLocalOver_localTerm m).mono h1⟩

/-- **Families with a late fixed term**, and the places of their other terms.  They are
cylindrical soon after the time after which the given family is. -/
theorem Family.IsCylindricalAfter.exists_isOver_support_subset (hP : P.IsCylindricalAfter W R')
    (h0 : 0 ≤ R') (hc : ∀ {x}, R ≤ W.time x → ∀ᶠ y in 𝓝 x, ∀ l, (P.metric l).toFun y = 1)
    (hQ : ∀ x ∈ Q.support, R ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') : ∃ P' : Family F Λ, P'.IsOver W Q ∧
      P'.IsCylindricalAfter W (R' + 1) ∧
      (∀ l, P'.metric l = P.metric l ∧ ∀ A, F.IsConnection A → P'.term l A = P.term l A) ∧
        (∀ m, (P'.localTerm m).support ⊆
          Q.support ∪ P.fixedTerm.support ∪ ⋃ i, (P.localTerm i).support) ∧
            ∀ S, P.IsWithin S → Q.IsWithin S → P'.IsWithin S := by
  obtain ⟨χ, hχ, hχc, h1, h2⟩ := exists_cutoff W R'
  have h3 : tsupport χ ⊆ {x | W.time x ≤ R' + 1} :=
    closure_minimal (fun x hx => not_lt.1 fun h => hx (h2 x h.le))
      (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const)
  obtain ⟨C, hC, -, hCs, hCc, hCl⟩ := (P.fixedTerm + (-1 : ℝ) • Q).exists_cut hχ hχc
  have hC' {x : M} (h : x ∉ P.fixedTerm.support) (h' : x ∉ Q.support) : x ∉ C.support := fun h2 =>
    (hCs.subset h2).1.elim h h'
  have h5 : Q.IsLocalOver fun x => max R' (W.time x) := hQl.mono fun x y hxy => by rw [hxy]
  have h6 (x y : M) (hxy : max R' (W.time y) = max R' (W.time x)) :
      max (R' + 1) (W.time y) = max (R' + 1) (W.time x) := by
    rw [← max_eq_left (le_add_of_nonneg_right zero_le_one : R' ≤ R' + 1), max_assoc, hxy, max_assoc]
  let P' : Family F Λ :=
    { metric := P.metric
      isSmoothFamily_metric := P.isSmoothFamily_metric
      core := P.core ∪ tsupport χ
      isCompact_core := P.isCompact_core.union hχc
      metric_eq_one := fun l {x} hx => P.metric_eq_one l fun h => hx (.inl h)
      fixedTerm := Q
      Index := Option P.Index
      localTerm := fun m => m.elim C P.localTerm
      hasCompactDomain := Option.rec hCc P.hasCompactDomain
      support_subset := Option.rec (fun x hx => .inr (hCs.subset hx).2) fun m =>
        (P.support_subset m).trans subset_union_left
      coefficient := fun m => m.elim (fun _ => 1) P.coefficient
      contDiff_coefficient := Option.rec contDiff_const P.contDiff_coefficient }
  have hP' : P'.IsCylindricalAfter W (R' + 1) :=
    ⟨hP.isStraight, fun hx => hx.elim (fun hx => (hP.time_le hx).trans (by simp)) (@h3 _),
      fun k A hA t y ht => hQ' k A hA t y ((lt_add_one R').trans ht), h5.mono h6,
      Option.rec (Perturbation.IsLocalOver.mono (fun f h x hfh => hCl (congrArg₂ (· + ·)
        (hP.isLocalOver f h x hfh) (congrArg (_ * ·) (h5 f h x hfh)))) h6)
          fun m => (hP.isLocalOver_localTerm m).mono h6⟩
  refine ⟨P', ⟨hP'.isCylindrical, rfl, fun l x hx => ?_⟩, hP', fun l => ⟨rfl, fun A hA =>
    funext fun x => ?_⟩, Option.rec (fun x hx => .inl ?_) fun i x hx => .inr (mem_iUnion.2 ⟨i, hx⟩),
    fun S h h' => ⟨h', Option.rec ⟨fun x hx => (hCs.subset hx).1.elim
      (@h.fixedTerm.support_subset x) (@h'.support_subset x), fun hfg x hx => hCl (congrArg₂ (· + ·)
        (h.fixedTerm.eqOn hfg hx) (congrArg (_ * ·) (h'.eqOn hfg hx)))⟩ h.localTerm⟩⟩
  · exact (hc (closure_minimal hQ (isClosed_le continuous_const
      W.isEndSystem.contMDiff.continuous) hx)).mono fun y hy => hy l
  · show Q.toFun A x + ∑ m : Option P.Index, _ = _
    rw [Fintype.sum_option, Family.term, ← add_assoc]
    refine congrArg (· + _) ?_
    show Q.toFun A x + (1 : ℝ) • C.toFun A x = _
    rw [hC]
    show Q.toFun A x + (1 : ℝ) • χ x • (P.fixedTerm.toFun A x + (-1 : ℝ) • Q.toFun A x) = _
    rcases le_or_gt (W.time x) R' with hx | hx
    · rw [h1 x hx]
      module
    · rw [eq_of_isSliceTermAfter hQ' hP.isSliceTermAfter hA (h0.trans_lt hx) hx hx]
      module
  · by_contra h
    exact hC' (fun h' => h (.inr h')) (fun h' => h (.inl h')) hx

/-- **Families with a late fixed term**, and the places of their other terms. -/
theorem Family.IsCylindrical.exists_isOver_support_subset (hP : P.IsCylindrical W)
    (hc : ∀ {x}, R ≤ W.time x → ∀ᶠ y in 𝓝 x, ∀ l, (P.metric l).toFun y = 1)
    (hQ : ∀ x ∈ Q.support, R ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') : ∃ P' : Family F Λ, P'.IsOver W Q ∧
      (∀ l, P'.metric l = P.metric l ∧ ∀ A, F.IsConnection A → P'.term l A = P.term l A) ∧
        (∀ m, (P'.localTerm m).support ⊆
          Q.support ∪ P.fixedTerm.support ∪ ⋃ i, (P.localTerm i).support) ∧
            ∀ S, P.IsWithin S → Q.IsWithin S → P'.IsWithin S := by
  obtain ⟨R₁, hR₁, h0, h1⟩ := (hP.eventually.and
    ((eventually_ge_atTop 0).and (eventually_ge_atTop R'))).exists
  obtain ⟨P', h2, -, h3⟩ := hR₁.exists_isOver_support_subset h0 hc hQ hQl fun k A hA t y ht =>
    hQ' k A hA t y (h1.trans_lt ht)
  exact ⟨P', h2, h3⟩

/-- **Families with a late fixed term.**  If the perturbation `Q` is that of the slices far out on
the ends and begins after the metrics of a family have become constant, then the family is also one
with the fixed term `Q`. -/
theorem Family.IsCylindrical.exists_isOver_of_eventually (hP : P.IsCylindrical W)
    (hc : ∀ {x}, R ≤ W.time x → ∀ᶠ y in 𝓝 x, ∀ l, (P.metric l).toFun y = 1)
    (hQ : ∀ x ∈ Q.support, R ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') : ∃ P' : Family F Λ, P'.IsOver W Q ∧
      ∀ l, P'.metric l = P.metric l ∧ ∀ A, F.IsConnection A → P'.term l A = P.term l A :=
  (hP.exists_isOver_support_subset hc hQ hQl hQ').imp fun _ h => ⟨h.1, h.2.1⟩

/-- The same if the perturbation `Q` begins after the part on which the metrics change. -/
theorem Family.IsCylindrical.exists_isOver [T2Space M] (hP : P.IsCylindrical W)
    (hc : ∀ x ∈ P.core, W.time x < R) (hQ : ∀ x ∈ Q.support, R ≤ W.time x)
    (hQl : Q.IsLocalOver W.time) (hQ' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') :
    ∃ P' : Family F Λ, P'.IsOver W Q ∧
      ∀ l, P'.metric l = P.metric l ∧ ∀ A, F.IsConnection A → P'.term l A = P.term l A := by
  refine hP.exists_isOver_of_eventually (fun {x} hx => ?_) hQ hQl hQ'
  filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds fun h => (hc x h).not_ge hx]
    with y hy l using P.metric_eq_one l hy

end FurtherProofs.Orbifold
