/-
Data which are joined in longer and longer necks of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RowFamilies

/-!
# Data joined in longer necks

Data on the halves of a neck are joined in the same neck with a metric for which it is longer.  If
they lie in closed sets which are products on the neck, then the joined data lie in the union of
these sets.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.IsJoinedAt`: joined data.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_isWithin`: **joined data in a closed set**.
-/

open scoped Manifold ContDiff
open Set Filter
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

/-- A time on ends which begin later. -/
private theorem lt_add_of_isLaterTime {L : Type*} {s₀ s : L → ℝ} {a b : ℝ} (h : IsLaterTime a s₀ s)
    (hb : 0 < b) {x : L} (hx : s x < b) : s₀ x < b + a := by
  rcases le_total (s₀ x) a with h1 | h1
  · linarith
  · linarith [h.eq_sub x h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

section Basic

variable {η : Type} {K : η → SliceDatum J} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Λ Λ' Λ'' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- The families `P'` and `P''` for the parameters `l'` and `l''` are joined to the family `P` for
the parameter `l` in the neck which is longer by `a`. -/
abbrev JoinsEnds.IsJoinedAt (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r)
    {a : ℝ} (ha : 0 ≤ a) (P : Family F Λ) (l : Λ) (P' : Family F' Λ') (l' : Λ')
    (P'' : Family F'' Λ'') (l'' : Λ'') : Prop :=
  (hX.lengthened S ha).IsJoinedAt (hX.longerFrames hW S ha P) l P' l' P'' l''

end Basic

section Constant

variable {V : F.Ends N ε} {P : Family F Unit} {c : ℝ} {C : Set M}

omit [I.Boundaryless] [T2Space M] in
/-- Terms which only depend on the connection on the fibres, with averages which are cut off. -/
private theorem isLocalOver_of_majorant {Q Q' : Perturbation F} {π : M → ℝ} (hQ : Q.IsLocalOver π)
    (h : ∀ f, Q'.majorant.toFun f = C.indicator (Q.majorant.toFun (C.indicator f))) :
    Q'.IsLocalOver π := fun f g x hfg => by
  rw [h, h]
  exact indicator_eq_indicator Iff.rfl
    (hQ _ _ x fun y hy => indicator_eq_indicator Iff.rfl (hfg y hy))

omit [J.Boundaryless] in
/-- Terms which are those of the slices in the frames of another metric. -/
private theorem isSliceTermAfter_of_stretch {G : T.Stretch} {K : Set M} (hK : IsCompact K)
    (hG : ∀ x ∉ K, G.toFun x = 1) (h : ∀ x, 0 < V.time x → G.toFun x = 1) (hc : 0 ≤ c) {k : κ}
    (hP : ((V.stretch le_rfl h).toEnd k).IsSliceTermAfter ((P.stretch hK hG).term ()) c) :
    (V.toEnd k).IsSliceTermAfter (P.term ()) c := fun A hA t y ht => by
  have h1 := hP (G.components A) ((F.isConnection_components G).2 hA) t y ht
  rw [V.slice_stretch le_rfl h A (hc.trans_lt ht), P.term_stretch hK hG, mul_zero, add_zero] at h1
  refine Eq.trans ?_ h1
  show _ = P.term () A ((V.endAt k).map (t + ε k * 0, y))
  rw [mul_zero, add_zero]
  rfl

omit [J.Boundaryless] in
/-- Late data of a cylindrical family without parameters are those of a family which lies in all
larger sets. -/
private theorem exists_coincidesAt [∀ k, PreconnectedSpace (N k).Slice]
    (h : P.IsCylindricalAfter V c) (hc : 0 ≤ c) (h1 : P.metric () = 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hP : V.IsLate (P.term ()) R₀) (hC : IsClosed C) (hPC : P.IsWithin C) :
    ∃ P' : Family F Unit, P'.CoincidesAt () P () ∧ P'.IsCylindricalAfter V c ∧
      P'.IsSlicedAfter V 0 R₀ ∧ ∀ S, C ⊆ S → P'.IsWithin S := by
  have key (s : Finset P.Index) : ∃ q : Perturbation F, q.IsWithin C ∧
      (q.IsLocalOver fun x => max c (V.time x)) ∧ ∀ A x, q.toFun A x =
        (∑ m ∈ s, P.coefficient m () • (P.localTerm m).toFun A x) + P.fixedTerm.toFun A x := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, hPC.fixedTerm, h.isLocalOver, fun _ _ => (zero_add _).symm⟩
    | cons m s hm ih =>
      obtain ⟨q, h1, h2, h3⟩ := ih
      refine ⟨P.coefficient m () • P.localTerm m + q,
        ⟨union_subset (hPC.localTerm m).support_subset h1.support_subset, fun hfg x hx =>
          congrArg₂ (· + ·) (congrArg (_ * ·) ((hPC.localTerm m).eqOn hfg hx)) (h1.eqOn hfg hx)⟩,
        fun f g x hfg => congrArg₂ (· + ·) (congrArg (_ * ·)
          (h.isLocalOver_localTerm m f g x hfg)) (h2 f g x hfg), fun A x => ?_⟩
      rw [Finset.sum_cons, add_assoc, ← h3]
      rfl
  obtain ⟨q₀, h2, h3, h4⟩ := key Finset.univ
  obtain ⟨q, -, hm, hq, hS⟩ := h2.exists_forall_isWithin hC
  have h5 (A) (hA : F.IsConnection A) : q.toFun A = P.term () A :=
    (hq A hA).trans (funext fun x => (h4 A x).trans (add_comm _ _))
  obtain ⟨t, N', J', h6⟩ := V.exists_isProductSystem (G := 1) (fun _ _ => rfl) le_rfl hR₀
  have h7 : F.IsSliced {x | V.time x < R₀} t N' q.toFun := by
    have h8 := hP.isSliced h6 le_rfl hR₀ le_rfl
    refine ⟨fun hA hx => (congrFun (h5 _ hA) _).trans (h8.eq_zero hA ⟨hx, hx⟩),
      fun j A B x hA hB hx hAB => ?_⟩
    rw [h5 A hA, h5 B hB]
    exact h8.eq_of_slice j hA hB hx hAB
  exact ⟨q.family Unit, ⟨h1.symm, fun A hA => (congrFun (q.family_term ()) A).trans (h5 A hA)⟩,
    ⟨fun _ _ => .one, False.elim, fun k A hA t y ht =>
      (congrFun (h5 A hA) _).trans (h.term_map hA hc ht y), isLocalOver_of_majorant h3 hm,
        Empty.rec⟩, fun _ => ⟨κ, _, t, N', J', h6, h7, (q.family_term ()).symm ▸ h7⟩,
    fun S h => ⟨hS S h, Empty.rec⟩⟩

end Constant

variable {K : SliceDatum J}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {Q' : Family F' Unit} {Q'' : Family F'' Unit} (hX : X.JoinsEnds F W' W'')
  (hW : X.HasOuterEnds W' W'' W) (S : Slab r)

/-- **Data on the halves which lie in closed sets** are joined in longer and longer necks to data of
one class which lie in a closed set. -/
theorem JoinsEnds.exists_isWithin [Finite κ] [Finite κ'] (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse) {R₀ : ℝ} (hR₀ : 0 < R₀) (hQ' : Q'.IsCylindrical W')
    (hQ'' : Q''.IsCylindrical W'') (h1' : Q'.metric () = 1) (h1'' : Q''.metric () = 1)
    (hl' : W'.IsLate (Q'.term ()) R₀) (hl'' : W''.IsLate (Q''.term ()) R₀) {C : Set M} {C' : Set L}
    {C'' : Set R} (hWC : ∀ x, 0 < W.time x → x ∈ C) (hC' : IsClosed C') (hC'' : IsClosed C'')
    (hQC' : Q'.IsWithin C') (hQC'' : Q''.IsWithin C'')
    (hCl : ∀ t > 0, ∀ t' > 0, ∀ y, (W'.endAt (.inl 0)).map (t, y) ∈ C' →
      (W'.endAt (.inl 0)).map (t', y) ∈ C')
    (hCr : ∀ t < 0, ∀ t' < 0, ∀ y, (W''.endAt (.inl 0)).map (t, y) ∈ C'' →
      (W''.endAt (.inl 0)).map (t', y) ∈ C'')
    (hl : ∀ x ∈ C', s x < 2 * r → X.left x ∈ C) (hr : ∀ x ∈ C'', s' x < 2 * r → X.right x ∈ C) :
    ∃ (Q : Perturbation F) (R₁ : ℝ) (a₀ : ℝ), 0 < R₁ ∧ ∀ a ≥ a₀, ∀ ha : 0 ≤ a, ∃ P : Family F Unit,
      P.IsIn W Q (W.slicedData R₁) ∧ (∀ k, (W.toEnd k).IsSliceTermAfter (P.term ()) R₁) ∧
        P.IsWithin C ∧ hX.IsJoinedAt hW S ha P () Q' () Q'' () := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have := hK.connectedSpace
  have h' : ∀ k, PreconnectedSpace (Sum.elim (fun _ : Fin 1 => K) N k).Slice :=
    Sum.rec (fun _ => hK.connectedSpace.toPreconnectedSpace)
      fun k => (hN k).connectedSpace.toPreconnectedSpace
  have h'' : ∀ k, PreconnectedSpace (Sum.elim (fun _ : Fin 1 => K) N' k).Slice :=
    Sum.rec (fun _ => hK.connectedSpace.toPreconnectedSpace)
      fun k => (hN' k).connectedSpace.toPreconnectedSpace
  obtain ⟨c, hc', hc'', hc⟩ :=
    (hQ'.eventually.and (hQ''.eventually.and (eventually_gt_atTop 0))).exists
  obtain ⟨P', hP', hPc', hPs', hPC'⟩ := exists_coincidesAt hc' hc.le h1' hR₀ hl' hC' hQC'
  obtain ⟨P'', hP'', hPc'', hPs'', hPC''⟩ := exists_coincidesAt hc'' hc.le h1'' hR₀ hl'' hC'' hQC''
  obtain ⟨s₁, hs₁⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime (.inl : Fin 1 → Fin 1 ⊕ κ)
  obtain ⟨s₁', hs₁'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime (.inl : Fin 1 → Fin 1 ⊕ κ')
  -- the fixed term
  obtain ⟨Q₀, hQ₀, hQl, -, hQ₁, -⟩ := W.exists_isLate_isSmoothTerm hR₀
  have hQ₀' : Q₀.IsWithin {x | R₀ ≤ W.time x} :=
    ⟨hQ₀, fun hfg x hx => hQl _ _ x fun y hy => hfg (hx.trans_eq hy.symm)⟩
  obtain ⟨Q, hQs, hQm, hQ, hQC⟩ := hQ₀'.exists_forall_isWithin
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
  refine ⟨Q, max R₀ c, 2 * (c + 2 - r), hR₀.trans_le (le_max_left _ _), fun a ha' ha => ?_⟩
  obtain ⟨P, r', Y, rfl, hP, -, hPc, hPw, -, -, -, -, hPj⟩ := hX.exists_joined (Q := Q)
    (R₁ := R₀ + 1) hW S hR₀ (fun x hx => hQ₀ x (hQs ▸ hx)) (isLocalOver_of_majorant hQl hQm)
    (fun k A hA t y ht => (congrFun (hQ A hA) _).trans (hQ₁ k A hA t y ht)) hc hs₁ hs₁' hPc' hPc''
    (fun _ x _ => by rw [hP'.1, h1']; rfl) (fun _ x _ => by rw [hP''.1, h1'']; rfl) ha (by linarith)
  obtain ⟨d, h0, h1, h2, h3⟩ := (hPj (W.isEndSystem.isCompact_le 0) fun x hx =>
    hX.longer_eq_one_of_time_pos S ha hW x (not_le.1 hx)).2 () ()
  have h4 : P.IsWithin C := hPw (hPC' _ fun x hx => ?_) (hPC'' _ fun x hx => ?_)
    (hQC C fun x hx => hWC x (hR₀.trans_le hx))
  · have h5 : hX.IsJoinedAt hW S ha (P.comp (f := fun _ : Unit => ((), ())) contDiff_const) ()
        Q' () Q'' () := ⟨d, h0, h1, (h2.congr hP').congr_whole ⟨rfl, fun _ _ => rfl⟩,
      (h3.congr hP'').congr_whole ⟨rfl, fun _ _ => rfl⟩⟩
    have h6' (k) : (W'.toEnd k).IsSliceTermAfter (Q'.term ()) c := fun A hA t y ht =>
      hc'.term_map hA hc.le ht y
    have h6'' (k) : (W''.toEnd k).IsSliceTermAfter (Q''.term ()) c := fun A hA t y ht =>
      hc''.term_map hA hc.le ht y
    have h6 := IsJoinedAt.isSliceTermAfter h5 (hX.joinsEnds_lengthened S ha)
      (hX.hasOuterEnds_lengthened S ha hW) hc.le h6' h6''
    exact ⟨_, ⟨hP.comp contDiff_const, fun _ => QuaternionBundle.Ends.slicedData_mono
      (le_max_left _ _) (QuaternionBundle.Ends.cylindricalData_subset hR₀
        (hPc R₀ hPs' hPs'' ((), ())))⟩, fun k A hA t y ht => isSliceTermAfter_of_stretch _ _
      (hX.longer_eq_one_of_time_pos S ha hW) hc.le (h6 k) A hA t y
        ((le_max_right _ _).trans_lt ht), ⟨h4.fixedTerm, h4.localTerm⟩, h5⟩
  · refine fun hx' => longerHalf_mem _ _ (fun k t t' y ht ht' h => ?_) hl hx ?_
    · obtain rfl := Subsingleton.elim k 0
      exact hCl t (ht.trans_eq (one_mul t)) t' (ht'.trans_eq (one_mul t')) y h
    · have h5 := lt_add_of_isLaterTime (hX.isEndTime_left.isLaterTime hc hs₁) (by linarith) hx'
      rw [Slab.left_toFun, S.flow_of_ge ha S.le]
      linarith
  · refine fun hx' => longerHalf_mem (X := X.swap) _ _ (fun k t t' y ht ht' h => ?_) hr hx ?_
    · obtain rfl := Subsingleton.elim k 0
      have ht : 0 < -1 * t := ht
      have ht' : 0 < -1 * t' := ht'
      exact hCr t (by linarith) t' (by linarith) y h
    · have h5 := lt_add_of_isLaterTime (hX.isEndTime_right.isLaterTime hc hs₁') (by linarith) hx'
      rw [Slab.right_toFun, sub_self, S.flow_of_le S.nonneg]
      linarith

end FurtherProofs.Orbifold.LongNeck
