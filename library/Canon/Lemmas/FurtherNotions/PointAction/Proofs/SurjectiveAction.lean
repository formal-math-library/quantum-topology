/-
The skeins of a surface with coloured points act on its space by all endomorphisms.
-/
import Canon.Lemmas.FurtherNotions.PointAction.FactorDescent
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ClosedMaps
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CutFlat
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ExactLinks
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.FlatStretch
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.GluedHalves
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.HalfLinks

/-!
# The skeins of a surface with coloured points act by all endomorphisms

The skeins of a thickened surface without marked points act on the vector space `V_p` of the
surface with coloured banded points at these places.  When the surface is connected and the colours
are those of the theory, every endomorphism is the operator of a skein.

Weighted rings round the points, beside a flat link with as many strips near each point as its
colour says, act by an operator that factors through the space of the surface without points.  There
the skeins give all endomorphisms, and by flat links of this kind the identity is made of such
operators.

## Main results

* `FurtherNotions.PointAction.surjective_markedMap`
-/

noncomputable section

open BordismB hiding cylinder
open Function Manifold Metric Set
open Skein (FramedLink SkeinModule)
open WRT (BandedPoints PointStateSpace)
open FurtherNotions.FlatCrossing
open FurtherNotions.MarkedPoints (theoryColours)
open FurtherNotions.QuantumAction (cylinder squeeze)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- Embedded planes which agree outside the unit disc have the same unit disc. -/
theorem image_ball_subset {X : Type*} [TopologicalSpace X] [T2Space X] {E G : ℂ → X}
    (hE : Continuous E) (hEo : IsOpenMap E) (hG : Continuous G) (hGi : Injective G)
    (h : ∀ z, 1 ≤ ‖z‖ → G z = E z) : G '' ball 0 1 ⊆ E '' ball 0 1 := by
  have hdis : ∀ z ∈ ball (0 : ℂ) 1, ∀ y, 1 ≤ ‖y‖ → G z ≠ E y := fun z hz y hy hzy => by
    rw [← h y hy] at hzy
    rw [mem_ball_zero_iff, hGi hzy] at hz
    exact hy.not_gt hz
  have hcl : IsClosed (E '' closedBall 0 1) := ((isCompact_closedBall _ _).image hE).isClosed
  refine ((convex_ball (0 : ℂ) 1).isPreconnected.image _
    hG.continuousOn).subset_left_of_subset_union (hEo _ isOpen_ball) hcl.isOpen_compl ?_ ?_ ?_
  · exact disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)
  · rintro _ ⟨z, hz, rfl⟩
    by_cases hz' : G z ∈ E '' closedBall 0 1
    · obtain ⟨y, hy, hyz⟩ := hz'
      refine .inl ⟨y, ?_, hyz⟩
      rw [mem_ball_zero_iff]
      exact lt_of_not_ge fun h1 => hdis z hz y h1 hyz.symm
    · exact .inr hz'
  · -- close to the circle the two discs meet
    have h1 : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      simp
    obtain ⟨z, ⟨y, hy⟩, hzb⟩ := mem_closure_iff.1 h1 (G ⁻¹' range E)
      (hEo.isOpen_range.preimage hG) ⟨1, (h 1 (by simp)).symm⟩
    refine ⟨G z, ⟨z, hzb, rfl⟩, y, ?_, hy⟩
    rw [mem_ball_zero_iff]
    exact lt_of_not_ge fun h1 => hdis z hzb y h1 hy.symm

variable {S : ExtendedSurface} {P Q W : BandedPoints S} {p : ℕ} {A : ℂˣ}

section Planes

variable {E : ℂ → S.surface.carrier} {F : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

/-- The circle round a wide interval. -/
theorem image_ellipse_eq (hFE : ∀ z, 1 ≤ ‖z‖ → F !₂[4 / 3 * z.re, z.im / 6] = E z) :
    (F ∘ ellipse) '' sphere 0 1 = E '' sphere 0 9 := by
  have h : ∀ z : ℂ, ‖z‖ = 1 → F (ellipse z) = E (9 * (starRingEnd ℂ) z) := fun z hz => by
    rw [← hFE _ (by simp [hz]), ellipse]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring_nf
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨_, by simp [hz], (h z hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨(starRingEnd ℂ) z / 9, by simp [hz], (h _ (by simp [hz])).trans (congrArg E ?_)⟩
    rw [map_div₀, Complex.conj_conj, map_ofNat]
    ring

/-- A disc round a wide interval. -/
theorem image_closedBall_subset (hE : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ E)
    (hF : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ F) (hFi : Injective F)
    (hFE : ∀ z, 1 ≤ ‖z‖ → F !₂[4 / 3 * z.re, z.im / 6] = E z) :
    F '' closedBall 0 13 ⊆ E '' closedBall 0 80 := by
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ 13 ^ 2 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)] at hw
    simpa using hw
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨3 / 4 * w 0, 6 * w 1⟩ := ⟨_, rfl⟩
  have h1 : w = !₂[4 / 3 * z.re, z.im / 6] := by
    ext i
    fin_cases i
    · simp [hz]
      ring
    · simp [hz]
  rw [h1]
  rcases le_or_gt 1 ‖z‖ with h2 | h2
  · refine ⟨z, ?_, (hFE z h2).symm⟩
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_left (by norm_num),
      hz]
    nlinarith [sq_nonneg (w 0)]
  · have hG : Continuous fun z : ℂ => (!₂[4 / 3 * z.re, z.im / 6] : EuclideanSpace ℝ (Fin 2)) := by
      fun_prop
    refine image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
      (image_ball_subset hE.contMDiff.continuous hE.isOpenMap (hF.contMDiff.continuous.comp hG)
        (fun x y hxy => ?_) hFE ⟨z, mem_ball_zero_iff.2 h2, rfl⟩)
    have h3 := hFi hxy
    have h4 := congrArg (· 0) h3
    have h5 := congrArg (· 1) h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
    exact Complex.ext (by linarith) (by linarith)

end Planes

/-- A framed link of the thickened surface runs through. -/
theorem isThrough_squeeze (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)) :
    IsThrough (BandedPoints.empty S) (BandedPoints.empty S) (cylinder S).toBordismB
      (squeeze S.surface '' K) :=
  isThrough_link (FramedLink.coe_map (QuantumAction.contMDiff_squeeze _)
    (QuantumAction.injective_squeeze _) (QuantumAction.preserves_squeeze _) K)

/-- A framed link off the strands of banded points, beside the straight strands, runs through. -/
theorem isThrough_squeeze_union {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    (hK : ∀ y ∈ K, y.1 ∉ Q.cableSet) :
    IsThrough Q Q (cylinder S).toBordismB (squeeze S.surface '' K ∪ Q.strands) :=
  (isJoin_empty Q).symm.isThrough_union (isJoin_empty Q).symm (isThrough_squeeze K)
    (isThrough_strands Q) (disjoint_left.2 fun w hw hwQ => by
      obtain ⟨y, hy, rfl⟩ := hw
      exact hK y hy ((cylinderDiffeomorph_squeeze y).2 ▸ hwQ))

/-- **Weighted links between two half links** act by a composite.  The half links `L` and `U` are
glued to the links `X k` by the strands of `Q`, and the weighted sum of the `X k` beside the strands
of `P` and `Q` factors under `U`. -/
theorem exists_sum_pointMap_comp_eq (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    (hA' : IsPrimitiveRoot (A : ℂ) (2 * p)) (hj : IsJoin P Q W)
    (hPQ : Disjoint (intervalSet P) Q.cableSet)
    {κ κ' ν ν' : (cylinder S).toBordismB.carrier → (cylinder S).toBordismB.carrier}
    (hκ : (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ')
    (hν : (cylinder S).IsGluing (cylinder S) (cylinder S) ν' ν)
    (hpt : ∀ w, (cylinderDiffeomorph S.surface (κ w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
      (cylinderDiffeomorph S.surface (κ' w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
      (cylinderDiffeomorph S.surface (ν w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
      (cylinderDiffeomorph S.surface (ν' w)).2 = (cylinderDiffeomorph S.surface w).2)
    {L U : Set (cylinder S).toBordismB.carrier}
    (hL : IsThrough (BandedPoints.empty S) Q (cylinder S).toBordismB L)
    (hLP : ∀ w ∈ L, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P)
    (hU : IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U)
    (hUP : ∀ w ∈ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) {σ : Type*}
    {s : Finset σ} {w : σ → ℂ}
    {X : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    (hXP : ∀ k, ∀ y ∈ X k, y.1 ∉ intervalSet P) (hXW : ∀ k, ∀ y ∈ X k, y.1 ∉ W.cableSet)
    {Y : Module.End ℂ (RawSpace p A W)}
    (hY : toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' hU hUP) ∘ₗ
        ∑ k ∈ s, w k • throughMap hp hA' (isThrough_squeeze_union (hXW k)) =
      toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' hU hUP) ∘ₗ Y) :
    ∃ y : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ),
      (∀ k, offSqueeze P '' y k =
        κ '' L ∪ κ' '' (ν' '' (squeeze S.surface '' X k ∪ Q.strands) ∪ ν '' U)) ∧
      (∑ k ∈ s, w k • pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A (y k))) ∘ₗ
          toState p A P =
        toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' hU hUP) ∘ₗ Y ∘ₗ
          throughMap hp hA' (hj.isThrough_strands_union hL hLP) := by
  have hXQ : ∀ k, ∀ y ∈ X k, y.1 ∉ Q.cableSet := fun k y hy hyQ =>
    hXW k y hy (hj.cableSet_eq ▸ .inr hyQ)
  have key : ∀ k, ∃ y : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ),
      offSqueeze P '' y =
        κ '' L ∪ κ' '' (ν' '' (squeeze S.surface '' X k ∪ Q.strands) ∪ ν '' U) ∧
      pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A y) ∘ₗ toState p A P =
        toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' hU hUP) ∘ₗ
          throughMap hp hA' (isThrough_squeeze_union (hXW k)) ∘ₗ
            throughMap hp hA' (hj.isThrough_strands_union hL hLP) := fun k => by
    have hX := hL.union hκ.1 ((isThrough_squeeze_union (hXQ k)).union hν.1 hU)
    have hXP' : ∀ w ∈ κ '' L ∪ κ' '' (ν' '' (squeeze S.surface '' X k ∪ Q.strands) ∪ ν '' U),
        (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P := by
      rintro _ (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv | hv, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩)
      · exact (hpt v).1 ▸ hLP v hv
      · obtain ⟨x, hx, rfl⟩ := hv
        have h := hXP k x hx
        rw [← (cylinderDiffeomorph_squeeze x).2] at h
        exact (hpt (ν' (squeeze S.surface x))).2.1 ▸ (hpt (squeeze S.surface x)).2.2.2 ▸ h
      · exact (hpt (ν' v)).2.1 ▸ (hpt v).2.2.2 ▸ fun hi => disjoint_left.1 hPQ hi hv
      · exact (hpt (ν v)).2.1 ▸ (hpt v).2.2.1 ▸ hUP v hv
    obtain ⟨y, hy⟩ := exists_offSqueeze_eq hX hXP'
    have hyP : IsThrough P P (cylinder S).toBordismB (offSqueeze P '' y ∪ P.strands) :=
      (isJoin_empty P).symm.isThrough_union (isJoin_empty P).symm (hy ▸ hX) (isThrough_strands P)
        (disjoint_left.2 fun w hw hwP =>
          hXP' w (hy ▸ hw) (cableSet_subset_intervalSet P hwP))
    refine ⟨y, hy, ?_⟩
    rw [← toState_comp_throughMap hp hA hA' y hyP, throughMap_halves hp hA' hj hκ hν hpt
      (hj.isThrough_strands_union hL hLP) (hj.isThrough_strands_union' hU hUP)
      (isThrough_squeeze_union (hXW k)) hyP (congrArg (· ∪ P.strands) hy)]
  choose y hy hy' using key
  refine ⟨y, hy, ?_⟩
  ext x
  have h := LinearMap.congr_fun hY (throughMap hp hA' (hj.isThrough_strands_union hL hLP) x)
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul] at h ⊢
  exact (Finset.sum_congr rfl fun k _ => congrArg _ (LinearMap.congr_fun (hy' k) x)).trans h

/-- **The skeins of a surface with coloured points act by all endomorphisms** of its vector space,
for the colours of the theory. -/
theorem surjective_markedMap [ConnectedSpace S.surface.carrier] [Nonempty (Fin P.count)]
    (hp : 3 ≤ p) (hA : orderOf A = 2 * p) (hP : ∀ i, P.colour i ∈ theoryColours p) :
    Surjective (markedMap P hp hA) := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨E, hE, hEi, hEd, hEt, hEF⟩ := exists_wideCharts P
  obtain ⟨q, r, T, hq0, hq, hr, hT⟩ := exists_ringWeights hp hA
  obtain ⟨e, L, he, hL, h1⟩ :=
    exists_markedMap_mem_span_isFlat hp hA hP hE hEi hEd hEt hEF hq hr hT hq0
  obtain ⟨F, hF, hFi, hFd, hFo, hFE, hFP, hFQ⟩ := hEF P.colour P.colour
  -- further strands beside those of the points
  have hv0 : ((1 / 8 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hw0 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    simpa using congrArg (· 0) h
  let Q := segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 P.colour
  let W := segmentPoints hF hFi hFd 0 hw0 fun i => P.colour i + P.colour i
  have hj : IsJoin P Q W := isJoin_segmentPoints P hE hEi hEd hF hFi hFd hFP hFQ rfl hv0 rfl hw0
  have hPQ : Disjoint (intervalSet P) Q.cableSet :=
    (disjoint_intervalSet_segmentPoints hE hEi hEd hEt rfl hv0 _).mono_right
      (cableSet_subset_intervalSet Q)
  have hWD : ∀ x : S.surface.carrier, (∀ i, x ∉ E i '' ball 0 1) →
      x ∉ intervalSet P ∧ x ∉ W.cableSet := fun x hx => by
    have h1 : x ∉ intervalSet P := fun hxP => by
      obtain ⟨i, t, ht, rfl⟩ := (mem_intervalSet P).1 hxP
      refine hx i ⟨_, ?_, hEt i t ht⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    refine ⟨h1, fun hxW => ?_⟩
    rcases hj.cableSet_eq ▸ hxW with hxP | hxQ
    · exact h1 (cableSet_subset_intervalSet P hxP)
    · obtain ⟨i, t, ht, rfl⟩ := (mem_intervalSet Q).1 (cableSet_subset_intervalSet Q hxQ)
      refine hx i ⟨(5 / 8 + 1 / 8 * t : ℝ), ?_, congrArg (E i) ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      · push_cast [Complex.real_smul]
        ring
  obtain ⟨κ, κ', ν, ν', hκ, hν, hpt, hcut⟩ := exists_cut S
  obtain ⟨u, l, hul⟩ := exists_halfMaps (W := W) hp hA' hF hFi hFd hFo hFP rfl hw0
    (fun i => (hq _ (hP i) _ (hP i)).1) (fun i => (hq _ (hP i) _ (hP i)).2) hr
    (fun j hj => (hT j hj).1) (fun j hj => (hT j hj).2.1) (fun j hj => (hT j hj).2.2) rfl
  -- the rings as framed links of the thickened surface
  let s := Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1)
  have hR : ∀ k, ∃ R : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
      (∀ y ∈ R, |y.2| ≤ 1 ∧ (∀ i, y.1 ∉ E i '' ball 0 1) ∧ ∃ i, y.1 ∈ E i '' closedBall 0 80) ∧
      (k ∈ s → (R : Set (S.surface.carrier × ℝ)) =
          ⋃ i, (E i '' sphere 0 9) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) := fun k => by
    by_cases hk : k ∈ s
    · have hR := (FramedLink.coe_map_prodMap_id contMDiff_subtype_val Subtype.val_injective
        (S.surface.orientation.restrictOpens_preserves _) (L k)).trans (hL k hk)
      refine ⟨_, fun y hy => ?_, fun _ => hR⟩
      have hy' := (Set.ext_iff.1 hR y).1 hy
      obtain ⟨h2, h3⟩ := ring_notMem hEi hEd hT hk hy'
      obtain ⟨i, hi, -⟩ := mem_iUnion.1 hy'
      refine ⟨h2, ?_, i, image_mono (sphere_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) hi⟩
      rintro j ⟨v, hv, hvy⟩
      exact h3 j v ((mem_ball_zero_iff.1 hv).trans (by norm_num)) hvy
    · exact ⟨∅, fun y hy => hy.elim, fun h => (hk h).elim⟩
  choose R hRd hRs using hR
  -- half links with a link and the rings between them
  have key : ∀ {L₁ U₁ : Set (cylinder S).toBordismB.carrier}
      (hL₁ : IsThrough (BandedPoints.empty S) Q (cylinder S).toBordismB L₁)
      (hLP : ∀ w ∈ L₁, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P)
      (hU₁ : IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U₁)
      (hUP : ∀ w ∈ U₁, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P)
      (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ))
      (_ : ∀ y ∈ K, |y.2| ≤ 1 ∧ ∀ i, y.1 ∉ E i '' closedBall 0 80),
      ∃ y : (Fin P.count → ℕ) →
          FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ),
        (∀ k, offSqueeze P '' y k = κ '' L₁ ∪ κ' '' (ν' '' (squeeze S.surface ''
          ((K : Set (S.surface.carrier × ℝ)) ∪ R k) ∪ Q.strands) ∪ ν '' U₁)) ∧
        (∑ k ∈ s, (∏ i, q.coeff (k i)) •
            pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A (y k))) ∘ₗ toState p A P =
          (toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' hU₁ hUP) ∘ₗ u) ∘ₗ
            throughMap hp hA' (isThrough_squeeze K) ∘ₗ
              l ∘ₗ throughMap hp hA' (hj.isThrough_strands_union hL₁ hLP) := by
    intro L₁ U₁ hL₁ hLP hU₁ hUP K hK
    have hX : ∀ k, ∃ X : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
        (X : Set (S.surface.carrier × ℝ)) = (K : Set (S.surface.carrier × ℝ)) ∪ R k := fun k =>
      ⟨K.union (R k), FramedLink.coe_union (disjoint_left.2 fun y hy hy' =>
        let ⟨i, hi⟩ := (hRd k y hy').2.2
        (hK y hy).2 i hi)⟩
    choose X hX using hX
    have hXW : ∀ k, ∀ y ∈ X k, y.1 ∉ intervalSet P ∧ y.1 ∉ W.cableSet := fun k y hy => by
      refine hWD _ fun i hi => ?_
      rcases (Set.ext_iff.1 (hX k) y).1 hy with h | h
      · exact (hK y h).2 i (image_mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num))) hi)
      · exact (hRd k y h).2.1 i hi
    have hXs : ∀ k ∈ s, (X k : Set (S.surface.carrier × ℝ)) = (K : Set (S.surface.carrier × ℝ)) ∪
        ⋃ i, ((F i ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r) :=
      fun k hk => by
        rw [hX, hRs k hk]
        simp only [image_ellipse_eq (hFE _)]
    obtain ⟨y, hy, hy'⟩ := exists_sum_pointMap_comp_eq hp hA hA' hj hPQ hκ hν hpt hL₁ hLP hU₁ hUP
      (s := s) (w := fun k => ∏ i, q.coeff (k i)) (fun k y hy => (hXW k y hy).1)
      (fun k y hy => (hXW k y hy).2) (hul K (fun y hy => ⟨(hK y hy).1, fun i hi => (hK y hy).2 i
        (image_closedBall_subset (hE i) (hF i) (hFi i) (hFE i) hi)⟩) (isThrough_squeeze K) _
        (fun k hk => congrArg (fun Y => squeeze S.surface '' Y ∪ W.strands) (hXs k hk))
          hj hU₁ hUP _)
    exact ⟨y, fun k => hX k ▸ hy k, hy'⟩
  -- the operators factor through the surface without points
  have hrange : LinearMap.range (pointMap hp hA P) = ⊤ := by
    refine eq_top_of_mem_span_comp (q := toState p A P) surjective_toState
      (U := {g | ∃ (U₁ : _) (h₁ : IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U₁)
        (h₂ : ∀ w ∈ U₁, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P),
        toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' h₁ h₂) ∘ₗ u = g})
      (L := {f | ∃ (L₁ : _) (h₁ : IsThrough (BandedPoints.empty S) Q (cylinder S).toBordismB L₁)
        (h₂ : ∀ w ∈ L₁, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P),
        throughMap hp hA' (isThrough_squeeze ∅) ∘ₗ
          l ∘ₗ throughMap hp hA' (hj.isThrough_strands_union h₁ h₂) = f}) ?_ ?_
    · rintro _ ⟨U₁, hU₁, hUP, rfl⟩ _ ⟨L₁, hL₁, hLP, rfl⟩ Z
      have hZ : Z ∘ₗ throughMap hp hA' (isThrough_squeeze ∅) ∈ (⊤ : Submodule ℂ (Module.End ℂ
        (RawSpace p A (BandedPoints.empty S)))) := trivial
      rw [← span_throughMap_link_eq_top hp hA' hE hEi hEd 80] at hZ
      suffices h : ∀ Y : Module.End ℂ (RawSpace p A (BandedPoints.empty S)),
          Y ∈ Submodule.span ℂ _ → ∃ T ∈ LinearMap.range (pointMap hp hA P), T ∘ₗ toState p A P =
            (toState p A P ∘ₗ throughMap hp hA' (hj.isThrough_strands_union' hU₁ hUP) ∘ₗ u) ∘ₗ Y ∘ₗ
              l ∘ₗ throughMap hp hA' (hj.isThrough_strands_union hL₁ hLP) from h _ hZ
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨K, hK, hK', rfl⟩ := hY
        obtain ⟨y, -, hy⟩ := key hL₁ hLP hU₁ hUP K hK
        exact ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ⟨_, rfl⟩, hy⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add Y Y' _ _ h h' =>
        obtain ⟨T, hT, hTY⟩ := h
        obtain ⟨T', hT', hTY'⟩ := h'
        exact ⟨T + T', add_mem hT hT', by
          rw [LinearMap.add_comp, hTY, hTY', LinearMap.add_comp, LinearMap.comp_add]⟩
      | smul a Y _ h =>
        obtain ⟨T, hT, hTY⟩ := h
        exact ⟨a • T, Submodule.smul_mem _ _ hT, by
          rw [LinearMap.smul_comp, hTY, LinearMap.smul_comp, LinearMap.comp_smul]⟩
    · have h2 := Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.lcomp ℂ (PointStateSpace p A P) (toState p A P)) (h1 1)
      rw [markedMap_one] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨J, ⟨hJ, hJe⟩, rfl⟩, rfl⟩
      obtain ⟨J₁, hJ₁, hJ₁e, hJ₁P, hJK⟩ := exists_isFlat_off hE hEi hEd hEt he hJ hJe
      obtain ⟨L₁, U₁, hL₁, hU₁, hLU, hset⟩ := hcut (Q := Q) (E := E) (fun i t _ =>
        congrArg (E i) (by push_cast [Complex.real_smul]; ring)) J₁ hJ₁ hJ₁e hJ₁P
      obtain ⟨y, hy, hy'⟩ := key hL₁ (fun w hw => hLU w (.inl hw)) hU₁
        (fun w hw => hLU w (.inr hw)) ∅ (fun _ h => h.elim)
      refine ⟨_, ⟨U₁, hU₁, fun w hw => hLU w (.inr hw), rfl⟩, _,
        ⟨L₁, hL₁, fun w hw => hLU w (.inl hw), rfl⟩, hy'.symm.trans ?_⟩
      refine congrArg (· ∘ₗ toState p A P) (Finset.sum_congr rfl fun k hk => congrArg _ ?_)
      -- the flat link with the rings, off the intervals
      have h3 : QuantumRep.shadow (L k) = R k := (hL k hk).trans (hRs k hk).symm
      have h4 : Disjoint (L k : Set (QuantumRep.punctured (markedPoints P) × ℝ)) J :=
        disjoint_left.2 fun x hx hxJ => by
          have hxR := (Set.ext_iff.1 h3 _).1 (mem_image_of_mem _ hx)
          obtain ⟨i, v, hv, hvx⟩ := hJe x hxJ ((hRd k _ hxR).1.trans (by norm_num))
          exact (hRd k _ hxR).2.1 i ⟨v, mem_ball_zero_iff.2 hv.2, congrArg Prod.fst
            ((he i v hv x.2).symm.trans (congrArg (Prod.map Subtype.val id) hvx))⟩
      have h5 : squeeze S.surface '' QuantumRep.shadow (y k) = offSqueeze P '' y k :=
        image_image _ _ _
      rw [hJK (R k) (fun x hx => (hRd k x hx).2.1) ((L k).union J) (y k) ?_ ?_, markedMap_offEquiv]
      · rw [QuantumRep.shadow, FramedLink.coe_union h4, image_union, ← h3]
        rfl
      · refine (QuantumAction.injective_squeeze _).image_injective (h5.trans ((hy k).trans ?_))
        have h6 : ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)) :
            Set (S.surface.carrier × ℝ)) ∪ R k = R k := empty_union _
        rw [h6]
        exact (hset _ fun x hx => (hRd k x hx).1).symm
  intro Z
  obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.1 hrange Z
  exact ⟨offEquiv P A x, markedMap_offEquiv hp hA x⟩

end FurtherNotions.PointAction
