/-
Images of cylindrical families of equations under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Families
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily

/-!
# Images of cylindrical families

Let two four-manifolds with ends be equivalent, by a diffeomorphism which is the identity far out on
the ends.  Then the image of a cylindrical family is cylindrical, and the image of a sliced family
is sliced.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsCylindrical.carry`: the image of a cylindrical family.
* `FurtherProofs.InstantonKnot.Family.IsOver.carry`: the image of a family over a perturbation.
* `FurtherProofs.InstantonKnot.Family.IsSliced.carry`: **the image of a sliced family is sliced**.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀}

/-- Far out the times correspond. -/
theorem QuaternionBundle.IsEquivalence.max_time_eq {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends S ε} {W' : F'.Ends S ε} {r : ℝ} (h : F'.IsEquivalence F j U K)
    (hj : ∀ k t y, r < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y)) {R : ℝ}
    (hr : r ≤ R) (hR : 0 ≤ R) (x : N) : max R (W.time (j x)) = max R (W'.time x) := by
  have h1 {k : κ} {p : ℝ × (S k).Slice} (hp : p ∈ (W'.endAt k).map.source) (hp' : R < ε k * p.1) :
      W.time (j ((W'.endAt k).map p)) = W'.time ((W'.endAt k).map p) := by
    rw [hj k p.1 p.2 (hr.trans_lt hp')]
    exact (W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 (hR.trans_lt hp'))).trans
      (W'.isEndSystem.apply_map k p hp).symm
  obtain h2 | h2 := le_or_gt (W'.time x) R
  · rw [max_eq_left h2, max_eq_left]
    by_contra! h3
    obtain ⟨k, p, hp, h4⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt h3)
    have h5 : R < ε k * p.1 := by
      rw [← h4] at h3
      exact h3.trans_eq (W.isEndSystem.apply_map k p hp)
    have h6 : x = (W'.endAt k).map p := by
      rw [← h.symm_apply_apply x, ← h.symm_apply_apply ((W'.endAt k).map p)]
      exact congrArg j.symm (h4.symm.trans (hj k p.1 p.2 (hr.trans_lt h5)).symm)
    have h7 := W'.isEndSystem.apply_map k p (((W'.endAt k).mem_source_map p).2 (hR.trans_lt h5))
    exact h2.not_gt (h6 ▸ h5.trans_eq h7.symm)
  · obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (hR.trans_lt h2)
    exact congrArg (max R) (h1 hp (h2.trans_eq (W'.isEndSystem.apply_map k p hp)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] {C : Set M}

/-- Terms which correspond depend on the slices of the ends. -/
private theorem isSliced_of_carry {κ : Type} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε}
    {W' : F'.Ends S ε} {r b : ℝ} (h : F'.IsEquivalence F j U K)
    (hj : ∀ k t y, r < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hKr : ∀ x ∈ K, W'.time x ≤ r) (hr : 0 ≤ r) (hrb : r < b) (hb : ∀ y ∈ C, b ≤ W.time y)
    {Q : (M → FormSpace) → M → FormSpace} {Q' : (N → FormSpace) → N → FormSpace}
    (hQ : ∀ A, F.IsConnection A → ∀ x, Q' (h.carry A) x = Q A (j x))
    (h0 : ∀ A, ∀ y ∉ C, Q A y = 0) {R R' : ℝ} (hR : R ≤ r) {η : Type} {Ω : Set M}
    {t : η → M → ℝ} {N' : η → Set M} {J' : η → Set ℝ} {G : T.Stretch}
    (hp : W.IsProductSystem G R R' Ω t N' J') (hs : F.IsSliced Ω t N' Q) :
    F'.IsSliced {x | W'.time x < b} (fun k x => ((W'.endAt k).map.symm x).1 - ε k * r)
      (fun k => {x | x ∈ (W'.endAt k).map.target ∧ r < W'.time x}) Q' where
  eq_zero {A x} hA hx := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    refine (hQ A (h.isConnection_carry.1 hA) x).trans (h0 A _ fun hC => ?_)
    have h1 := (hb _ hC).trans ((le_max_right r _).trans_eq (h.max_time_eq hj le_rfl hr x))
    exact h1.not_gt (max_lt hrb hx)
  eq_of_slice k A B x hA hB hx hAB := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    obtain ⟨B, rfl⟩ := h.carry.surjective B
    have hA := h.isConnection_carry.1 hA
    have hB := h.isConnection_carry.1 hB
    rw [hQ A hA, hQ B hB]
    obtain ⟨i, c, h1, h2⟩ := hp.exists_eq k
    obtain ⟨hx, hx'⟩ := hx
    obtain ⟨⟨s, y⟩, h3, rfl⟩ := (W'.endAt k).map.image_source_eq_target.superset hx
    have hrs : r < ε k * s := hx'.trans_eq (W'.isEndSystem.apply_map k (s, y) h3)
    have h4 (z : (S k).Slice) :
        (s, z) ∈ (W.endAt k).map.source ∧ (s, z) ∈ (W'.endAt k).map.source :=
      ⟨((W.endAt k).mem_source_map _).2 (hr.trans_lt hrs),
        ((W'.endAt k).mem_source_map _).2 (hr.trans_lt hrs)⟩
    have h5 (z : (S k).Slice) : W'.time ((W'.endAt k).map (s, z)) = ε k * s :=
      W'.isEndSystem.apply_map k (s, z) (h4 z).2
    have h6 (z : (S k).Slice) : (W.endAt k).map (s, z) ∈ N' i :=
      h1.ge ⟨(W.endAt k).map.map_source (h4 z).1, (hR.trans_lt hrs).trans_eq
        (W.isEndSystem.apply_map k (s, z) (h4 z).1).symm⟩
    have h7 (A : M → FormSpace) (z : (S k).Slice) :
        h.carry A ((W'.endAt k).map (s, z)) = A ((W.endAt k).map (s, z)) :=
      (h.carry_eq fun hK => (hKr _ hK).not_gt (hrs.trans_eq (h5 z).symm)).trans
        (congrArg A (hj k s z hrs))
    rw [hj k s y hrs]
    refine hs.eq_of_slice i hA hB (h6 y) fun z hz hzt => ?_
    obtain ⟨⟨s', z⟩, h8, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset (h1.le hz).1
    rw [h2 _ hz, h2 _ (h6 y), (W.endAt k).map.left_inv h8, (W.endAt k).map.left_inv (h4 y).1] at hzt
    obtain rfl : s' = s := add_right_cancel hzt
    rw [← h7 A, ← h7 B]
    refine hAB _ ⟨(W'.endAt k).map.map_source (h4 z).2, hrs.trans_eq (h5 z).symm⟩ ?_
    rw [(W'.endAt k).map.left_inv (h4 z).2, (W'.endAt k).map.left_inv h3]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [BoundarylessManifold I' N] [SigmaCompactSpace N]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {r : ℝ}

namespace Family

section Cylindrical

variable {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε}
  (hP : P.IsWithin C) (h : F'.IsEquivalence F j U K) (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
  (hj : ∀ k t y, r < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
include hj

/-- The image of an adapted family is adapted. -/
theorem IsAdapted.carry (hW : P.IsAdapted W) : (P.carry hP h hC hK).IsAdapted W' := by
  obtain ⟨R, hR⟩ := hW
  obtain ⟨R', hR'⟩ := (h.isCompact.image W'.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max (max R 0) (max R' r), fun k A hA t y ht => ?_⟩
  obtain ⟨A, rfl⟩ := h.carry.surjective A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (max_lt_iff.1 ht).imp max_lt_iff.1 max_lt_iff.1
  have hA' := h.isConnection_carry.1 hA
  have h5 (z : (S k).Slice) : h.carry A ((W'.endAt k).map (t, z)) = A ((W.endAt k).map (t, z)) := by
    have h6 := W'.isEndSystem.apply_map k (t, z) (((W'.endAt k).mem_source_map _).2 h2)
    exact (h.carry_eq fun hK => (hR' (mem_image_of_mem _ hK)).not_gt (h3.trans_eq h6.symm)).trans
      (congrArg A (hj k t z h4))
  refine (h.carryTerm_carry hC hK hP.fixedTerm hA' _).trans
    ((congrArg (P.fixedTerm.toFun A) (hj k t y h4)).trans ((hR k A hA' t y h1).trans ?_))
  exact congrArg (fun a => liftForm ((S k).term.toFun a y)) (funext fun z =>
    congrArg (fun b : FormSpace => WithLp.toLp 2 fun i : Fin 3 => b i.succ) (h5 z).symm)

/-- **The image of a cylindrical family** is cylindrical. -/
theorem IsCylindrical.carry (hW : P.IsCylindrical W) :
    (P.carry hP h hC hK).IsCylindrical W' where
  posDef := posDef_carry hP h hC hK
  isAdapted := hW.isAdapted.carry hP h hC hK hj
  exists_isLocalOver := by
    obtain ⟨R, h1, h2⟩ := hW.exists_isLocalOver
    have h3 {Q : Perturbation F} (hQ : Q.IsWithin C)
        (h4 : Q.IsLocalOver fun x => max R (W.time x)) :
        (h.carryTerm hC hK hQ).IsLocalOver fun x => max (max R (max r 0)) (W'.time x) := by
      intro f g x hfg
      rw [h.majorant_carryTerm, h.majorant_carryTerm]
      refine indicator_eq_indicator Iff.rfl (h4 _ _ _ fun y hy => indicator_eq_indicator Iff.rfl ?_)
      have h5 (t : ℝ) : max (max R (max r 0)) (max R t) = max (max R (max r 0)) t := by
        rw [← max_assoc, max_eq_left (le_max_left _ _)]
      have h6 := h.max_time_eq hj (R := max R (max r 0))
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      replace hy : max R (W.time y) = max R (W.time (j x)) := hy
      refine hfg _ ?_
      beta_reduce
      rw [← h6, ← h6, h.apply_symm_apply, ← h5, hy, h5]
    exact ⟨_, h3 hP.fixedTerm h1, fun m => h3 (hP.localTerm m) (h2 m)⟩

/-- **The image of a family over a perturbation** is a family over the image. -/
theorem IsOver.carry {Q : Perturbation F} (hQ : Q.IsWithin C) (hW : P.IsOver W Q) :
    (P.carry hP h hC hK).IsOver W' (h.carryTerm hC hK hQ) where
  toIsCylindrical := hW.toIsCylindrical.carry hP h hC hK hj
  fixedTerm_eq := by
    have := hW.fixedTerm_eq
    subst this
    rfl
  eventually_eq_one l x hx := by
    have hx' : j x ∈ closure Q.support := by
      rw [h.support_carryTerm] at hx
      exact map_mem_closure h.contMDiff.continuous hx (mapsTo_preimage _ _)
    have h1 : x ∉ K := fun h => hK x h (closure_minimal hQ.support_subset hC hx')
    filter_upwards [h.contMDiff.continuous.continuousAt.eventually (hW.eventually_eq_one l hx'),
      h.isCompact.isClosed.isOpen_compl.mem_nhds h1] with y hy hy'
    rw [metric_carry hP h hC hK hy' (hW.posDef l _), hy]

end Cylindrical

variable {κ : Type} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε} {b : ℝ}
  (h : F'.IsEquivalence F j U K)
  (hj : ∀ k t y, r < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
  (hKr : ∀ x ∈ K, W'.time x ≤ r) (hr : 0 ≤ r) (hrb : r < b) (hb : ∀ y ∈ C, b ≤ W.time y)
include hj hKr hr hrb hb

/-- **The image of a sliced family** is sliced. -/
theorem IsSliced.carry [J.Boundaryless] [∀ k, PreconnectedSpace (S k).Slice] (hP : P.IsWithin C)
    (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C) (hs : P.IsSliced W r) :
    (P.carry hP h hC hK).IsSliced W' b := by
  obtain ⟨R, R', hR, hRR', hR', h1⟩ := hs
  refine ⟨r, b, hr, hrb, le_rfl, fun l => ?_⟩
  obtain ⟨η, Ω, t, N', J', h2, h3, h4⟩ := h1 l
  refine ⟨κ, {x | W'.time x < b}, fun k x => ((W'.endAt k).map.symm x).1 - ε k * r,
    fun k => {x | x ∈ (W'.endAt k).map.target ∧ r < W'.time x}, fun k => {s | 0 < ε k * s}, ?_,
    isSliced_of_carry h hj hKr hr hrb hb (fun A hA => h.carryTerm_carry hC hK hP.fixedTerm hA)
      (fun A y hy => P.fixedTerm.eq_zero fun h => hy (hP.fixedTerm.support_subset h))
      (hRR'.le.trans hR') h2 h3,
    isSliced_of_carry h hj hKr hr hrb hb (fun A hA => term_carry hP h hC hK hA l)
      (fun A y hy => hP.term_eq_zero hy l A) (hRR'.le.trans hR') h2 h4⟩
  have h5 (x : N) (hx : r < W'.time x) : ((P.carry hP h hC hK).metric l).toFun x = 1 := by
    have h6 : ((P.metric l).toFun (j x)) = 1 := by
      refine h2.eq_one ((hRR'.le.trans hR').trans_lt (not_le.1 fun h6 => ?_))
      have h7 := h.max_time_eq hj le_rfl hr x
      rw [max_eq_left h6, max_eq_right hx.le] at h7
      exact hx.ne h7
    rw [metric_carry hP h hC hK (fun h => (hKr x h).not_gt hx) (h6 ▸ Matrix.PosDef.one), h6]
  have h6 (k : κ) : PreconnectedSpace (((W'.stretch hr h5).endAt k).toEnd
      ((W'.stretch hr h5).sign_mul_self k)).toEnd.Slice :=
    inferInstanceAs (PreconnectedSpace (S k).Slice)
  have h7 := (W'.stretch hr h5).isEndSystem.isProductSystem (sub_pos.2 hrb)
  have h8 : {x | W'.time x < b} = {x | W'.time x - r < b - r} := by
    simp only [sub_lt_sub_iff_right]
  have h9 : (fun k => {x | x ∈ (W'.endAt k).map.target ∧ r < W'.time x}) =
      fun k => ((W'.stretch hr h5).endAt k).map.target := by
    funext k
    ext x
    exact ⟨fun h => ⟨h.2, h.1, trivial⟩, fun h => ⟨h.2.1, h.1⟩⟩
  refine ⟨?_, fun {x} hx => h5 x hx, fun _ hx => hx, fun k => ⟨k, -(ε k * r), rfl, fun x _ => rfl⟩⟩
  rw [h8, h9]
  exact h7

end Family

end FurtherProofs.InstantonKnot
