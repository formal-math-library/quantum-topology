/-
Regular data on orbifolds with ends whose perturbations begin late.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonWeight
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularPaths

/-!
# Regular data which begin late

A four-dimensional orbifold with ends has regular data which commute with the automorphisms of the
bundle.  Their metric is the given one, and the perturbation lives as far out on the ends as one
likes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSlicewise.isLate`: terms which are given slice
  by slice are late terms.
* `FurtherProofs.Orbifold.ModTwoSlice.exists_isRegularDatum`: **regular data exist**.
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {Q : (M → FormSpace) → M → FormSpace} {R : ℝ}

namespace QuaternionBundle.Ends.IsSlicewise

/-- Terms which are given slice by slice on later ends are so on the ends. -/
theorem of_late [I.Boundaryless] [J.Boundaryless] {hR : 0 ≤ R} (h : (W.late hR).IsSlicewise G Q) :
    W.IsSlicewise G Q where
  eq_zero hA hx := h.eq_zero hA ((sub_le_self _ hR).trans hx)
  exists_eq k t ht := by
    rcases le_or_gt (ε k * t) R with h1 | h1
    · refine ⟨0, fun u _ c h a _ y => (map_zero _).symm, fun A hA y => ?_⟩
      refine (h.eq_zero hA ?_).trans (PiLp.ext (Fin.cases rfl fun _ => rfl))
      rw [time_late, W.time_map k (p := (t, y)) ht]
      exact sub_nonpos.2 h1
    · have h2 : ε k * (t - ε k * R) = ε k * t - R := by
        rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
      obtain ⟨V, hV, h3⟩ := h.exists_eq k (h2.symm ▸ sub_pos.2 h1)
      refine ⟨V, hV, fun A hA y => ?_⟩
      have h4 : t - ε k * R + ε k * R = t := sub_add_cancel _ _
      have h5 : ((W.late hR).toEnd k).slice A (t - ε k * R) = (W.toEnd k).slice A t :=
        congrArg ((W.toEnd k).slice A) h4
      rw [← h5, ← h3 A hA y, late_map, h4]

/-- **Terms which are given slice by slice** and begin after the time `R` are late terms. -/
theorem isLate (h : W.IsSlicewise G Q)
    (h0 : ∀ A x, F.IsConnection A → W.time x < R → Q A x = 0) : W.IsLate Q R := by
  refine ⟨fun hA hx => h0 _ _ hA hx, fun k A B x hA hB hx hAB => ?_⟩
  obtain ⟨⟨s, y⟩, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
  obtain ⟨V, -, hV⟩ := h.exists_eq k (((W.endAt k).mem_source_map (s, y)).1 hp)
  refine (hV A hA y).trans (Eq.trans ?_ (hV B hB y).symm)
  refine congrArg (fun b => liftForm (V b y)) (funext fun z => PiLp.ext fun m => ?_)
  have hz : (s, z) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map (s, z)).2 (((W.endAt k).mem_source_map (s, y)).1 hp)
  exact congrArg (fun a : FormSpace => a m.succ) (hAB _ ((W.endAt k).map.map_source hz)
    ((congrArg Prod.fst ((W.endAt k).map.left_inv hz)).trans
      (congrArg Prod.fst ((W.endAt k).map.left_inv hp)).symm))

end QuaternionBundle.Ends.IsSlicewise

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {C C' : Set M}

/-- **Families within a closed set** also lie in larger sets, if their majorants are cut off. -/
theorem Family.IsWithin.exists_forall_isWithin (hP : P.IsWithin C) (hC : IsClosed C) :
    ∃ P' : Family F Λ, P'.metric = P.metric ∧
      (∀ l A, F.IsConnection A → P'.term l A = P.term l A) ∧
        (P.IsCylindrical W → P'.IsCylindrical W) ∧ ∀ S, C ⊆ S → P'.IsWithin S := by
  obtain ⟨Q, -, h2, h3, h4⟩ := hP.fixedTerm.exists_forall_isWithin hC
  choose L h5 h6 h7 h8 using fun m => (hP.localTerm m).exists_forall_isWithin hC
  refine ⟨{ P with
    fixedTerm := Q
    localTerm := L
    hasCompactDomain := fun m => (P.hasCompactDomain m).imp fun K hK => ⟨hK.1, fun f g hfg => ?_⟩
    support_subset := fun m => (h5 m).trans_subset (P.support_subset m) }, rfl,
    fun l A hA => funext fun x => congrArg₂ (· + ·) (congrFun (h3 A hA) x)
      (Finset.sum_congr rfl fun m _ => congrArg _ (congrFun (h7 m A hA) x)), fun h =>
      ⟨h.isStraight, h.isAdapted.imp fun r hr k A hA t y ht =>
        (congrFun (h3 A hA) _).trans (hr k A hA t y ht), h.exists_isLocalOver.imp fun r hr =>
        ⟨fun f g x hfg => ?_, fun m f g x hfg => ?_⟩⟩, fun S hS => ⟨h4 S hS, fun m => h8 m S hS⟩⟩
  · rw [h6, h6, hK.2 _ (C.indicator g) fun x hx => indicator_eq_indicator .rfl (hfg hx)]
  · rw [h2, h2]
    exact indicator_eq_indicator .rfl
      (hr.1 _ _ x fun y hy => indicator_eq_indicator .rfl (hfg y hy))
  · rw [h6, h6]
    exact indicator_eq_indicator .rfl
      (hr.2 m _ _ x fun y hy => indicator_eq_indicator .rfl (hfg y hy))

/-- **Regular families** on later ends and a smaller set. -/
theorem Family.IsRegularBelow.of_late [J.Boundaryless] [Finite κ] {U : Set Λ} {k : ℤ} {hR : 0 ≤ R}
    (h : P.IsRegularBelow (W.late hR) C' U k) (hC : IsClosed C) (hC' : C' ⊆ C)
    (hW : ∀ x, 0 < W.time x → x ∈ C) (hP : P.IsWithin C) : P.IsRegularBelow W C U k where
  isClosed := hC
  mem := hW
  isWithin := hP
  isRegularTo h' x := by
    have h1 : ((h'.carryFamily hC hP).problem fun _ _ => ()).Coincides
        (((h'.mono hC').carryFamily h.isClosed h.isWithin).problem fun _ _ => ()) := by
      refine Family.coincides fun l => ⟨rfl, fun A hA => ?_⟩
      obtain ⟨B, hB, hBA⟩ := h'.exists_eqOn hC hA
      exact ((h'.mono hC').term_carryFamily h.isClosed h.isWithin hB hA (hBA.mono hC') l).trans
        (h'.term_carryFamily hC hP hB hA hBA l).symm
    have h2 : (h'.ends W hW).IsShift ((h'.mono hC').ends (W.late hR) h.mem) :=
      ⟨fun _ => R, 0, fun _ _ _ => rfl⟩
    refine h1.isRegularTo_iff.1 ((h.isRegularTo (h'.mono hC') x).mono fun z hz => ⟨?_, hz.2⟩)
    exact (h2.withLimits_eq x).ge hz.1

end

namespace ModTwoSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type} [Finite κ] {N : κ → ModTwoSlice} {ε : κ → ℝ}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {C : Set M} {R : ℝ}

/-- **Regular data exist** for the given metric.  Their perturbations begin as late as one likes,
and they are given slice by slice. -/
theorem exists_isRegularDatum (W : F.Ends (fun k => (N k).datum) ε)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U)
    (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C) (hR : 0 < R) :
    ∃ P : Family F Unit, IsRegularDatum P W G C ∧ P.metric () = 1 ∧
      (∀ S, {x | R ≤ W.time x} ⊆ S → P.IsWithin S) ∧ W.IsLate (P.term ()) R ∧
        W.IsSlicewise G (P.term ()) := by
  have hC' : IsClosed {x | R ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  have hCC' : {x | R ≤ W.time x} ⊆ C := fun x hx => hWC x (hR.trans_le hx)
  set W' := W.late hR.le
  have hW' (U : Set M) (hU : IsClopen U) (hne : U.Nonempty) : ∃ k,
      (N k).datum.IsSymmetryGroup (G k) ∧ (N k).datum.IsDetected (G k) ∧
        ∃ p, 0 < ε k * p.1 ∧ (W'.endAt k).map p ∈ U := by
    obtain ⟨k, h2, h3, ⟨s, y⟩, hs, hy⟩ := hW U hU hne
    have h4 : 0 < ε k * (s + ε k * R) := by
      rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
      exact add_pos hs hR
    exact ⟨k, h2, h3, (s, y), hs, (((convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k))
      0).isPreconnected.image (fun t => (W.endAt k).map (t, y)) ((W.endAt k).map.continuousOn.comp
        (by fun_prop) fun _ ht => ((W.endAt k).mem_source_map _).2 ht)).subset_isClopen hU
          ⟨_, ⟨s, hs, rfl⟩, hy⟩ ⟨_, h4, rfl⟩)⟩
  -- the term of the slices on the later ends
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQC, hQG⟩ := exists_late (W := W') hG one_lt_two
  have hc : (Q.family Unit).IsCylindrical W' := ⟨fun _ _ => .one, ⟨_, hQ'⟩, 0,
    hQl.mono fun x y hxy => by rw [hxy], Empty.rec⟩
  have h1 : (Q.family Unit).IsIn W' Q (W'.slicedData 2 ∩ F.commutingData (W'.symmetries G)) := by
    refine ⟨⟨hc, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩, fun l => ?_⟩
    rw [Q.family_term]
    exact ⟨QuaternionBundle.Ends.mem_slicedData_of_isLate hQ (fun _ _ => rfl) le_rfl two_pos,
      hQG.mem_commutingData (fun k => (hG k).le_automorphisms)
        (fun k => (hG k).innerAutomorphisms_le) _⟩
  have h2 : (Q.family Unit).IsWithin {x | R ≤ W.time x} := ⟨hQC _ fun x (hx : 2 ≤ W.time x - R) =>
    sub_nonneg.1 (two_pos.le.trans hx), Empty.rec⟩
  -- a weight makes the data regular
  obtain ⟨τ, q, R', hq, hτ, h⟩ := Family.exists_isWeight_isRegularBelow hG (fun k => (N k).isMorse)
    hW' two_pos (fun _ : Unit => h1) (fun _ k => (Q.family_term ()).symm ▸ hQ' k) hC'
    (fun x hx => (sub_pos.1 hx).le) fun _ => h2
  obtain ⟨P, hP, hPm, hPt, hPr⟩ := h () 0
  obtain ⟨P', h3, h4, h5, h6⟩ := hPr.isWithin.exists_forall_isWithin (W := W') hC'
  have h7 : W'.IsSlicewise G q.toFun :=
    ⟨fun _ hx => q.eq_zero fun h => (two_pos.trans_le (hq.mem_Icc h).1).not_ge hx, fun k t ht =>
      ⟨τ k t, fun u hu c h => hτ k u hu c h t, fun A hA y => hq.apply_map hA k ht y⟩⟩
  have h8 : W.IsSlicewise G (P'.term ()) := ((h7.smul_add hQG 1).congr fun A hA => by
    rw [h4 () A hA, hPt A hA, Q.family_term]
    funext x
    simp [add_comm]).of_late
  have h9 : W.IsLate (P'.term ()) R := h8.isLate fun A x _ hx =>
    (h6 _ subset_rfl).term_eq_zero (not_le.2 hx) () A
  have h10 : P'.metric () = 1 := (congrFun h3 ()).trans hPm
  obtain ⟨r, hr⟩ := (h5 hP.toIsCylindrical).eventually.exists
  exact ⟨P', ⟨hr.of_late.isCylindrical, ⟨R, QuaternionBundle.Ends.mem_slicedData_of_isLate h9
    (fun x _ => by rw [h10]; rfl) le_rfl hR⟩, h8.mem_commutingData
      (fun k => (hG k).le_automorphisms) (fun k => (hG k).innerAutomorphisms_le) _,
    (hPr.congr (h6 _ subset_rfl) fun l => ⟨congrFun h3 l, h4 l⟩).of_late hC hCC' hWC (h6 _ hCC')⟩,
      h10, h6, h9, h8⟩

end ModTwoSlice

end FurtherProofs.Orbifold
