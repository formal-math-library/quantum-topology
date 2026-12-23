/-
Perturbations by the holonomies through discs in a row.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmallMultiple
import Canon.Lemmas.FurtherProofs.SplitCircles.Coordinates
import Canon.Lemmas.FurtherProofs.SplitCircles.DiscGradient
import Canon.Lemmas.FurtherProofs.SplitCircles.DiscWeights
import Canon.Lemmas.FurtherProofs.SplitCircles.Isolated

/-!
# Perturbations by the holonomies through discs in a row

Off two circles an orbifold may have two angles and a height as coordinates, where the other
singular circles are the boundaries of discs in a row.  There is a perturbation of the Chern-Simons
function whose gradient is given by the holonomies of the loops through the discs.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.pullArea_eq_of_turns`: two-forms in coordinates
  after some turns.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_isDiscTerm_indicator`: the perturbation
  and those for some of the discs.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace SplitCircles

/-- The transport after a turn of the second angle. -/
theorem IsConnection.angleTransport_turn {D : Set (ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
    (hA : IsConnection D A) (hD : IsOpen D) {y z : ℝ} (hx : (y, z) ∈ D)
    (hx' : (y + 2 * Real.pi, z) ∈ D) (t : ℝ) : angleTransport A (y + 2 * Real.pi, z) t =
      star unitJ * angleTransport A (y, z) t * unitJ := by
  have h0 := (hA.isImaginaryPath hD hx).continuous
  have h1 := (hA.isImaginaryPath hD hx').eq_transport_mul
    (u := fun s => star unitJ * angleTransport A (y, z) s * unitJ) (fun s => ?_) t
  · rw [h1, show angleTransport A (y, z) 0 = 1 from PropertyP.transport_zero h0, mul_one,
      star_unitJ_mul, mul_one]
    rfl
  · refine (((PropertyP.hasDerivAt_transport h0 s).const_mul (star unitJ)).mul_const
      unitJ).congr_deriv ?_
    have h2 : A (s, y + 2 * Real.pi, z) (1, 0) = star unitJ * A (s, y, z) (1, 0) * unitJ :=
      (hA.isTwisted (1, 0)).turn (.inr fun h => (hD.frontier_eq ▸ h).2 hx)
    rw [h2]
    simp only [mul_assoc, mul_neg, neg_mul]
    rw [← mul_assoc unitJ (star unitJ), unitJ_mul_star, one_mul]
    rfl

end SplitCircles

namespace Orbifold.QuaternionBundle.IsSplit

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {D : Set (ℝ × ℝ)}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set ℝ} {r R : ℝ}

/-- Two-forms in coordinates after some turns. -/
theorem pullArea_eq_of_turns (h : F.IsSplit D q U) {p p' : ℝ × ℝ × ℝ} (hp : p ∈ wide D)
    (hp' : p' ∈ wide D) (k l : ℤ) (he : p' = p + (k * (2 * Real.pi), l * (2 * Real.pi), 0))
    {L : ℍ[ℝ] → ℍ[ℝ]} (hL : ∀ a, U p' a = L (U p a))
    (b : RegularPart I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (v w : ℝ × ℝ × ℝ) :
    T.onRegular.pullArea q U b p' v w = L (T.onRegular.pullArea q U b p v w) := by
  have h1 (i : Fin 3) (v : ℝ × ℝ × ℝ) :
      T.onRegular.coeff i (q p') (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p' v) =
        T.onRegular.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p v) := by
    have h2 (p : ℝ × ℝ × ℝ) :
        T.onRegular.pullForm q U (fun _ => WithLp.toLp 2 (Pi.single i 1)) p v =
          U p (T.onRegular.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p v) • 1) := by
      refine congrArg (U p) ((T.onRegular.value_apply _ _ _).trans
        ((Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans ?_))
      exact congrArg (_ • ·) (Pi.single_eq_same (M := fun _ : Fin 3 => ℍ[ℝ]) i 1)
    have h3 := h.pullForm_eq_of_turns hp hp' k l he (L := fun a => U p' ((U p).symm a))
      (fun a => by rw [LinearIsometryEquiv.symm_apply_apply])
      (fun _ => WithLp.toLp 2 (Pi.single i 1)) v
    rw [h2, h2, LinearIsometryEquiv.symm_apply_apply] at h3
    exact smul_left_injective ℝ one_ne_zero ((U p').injective h3)
  have h2 : q p' = q p := ((h.eq_iff hp hp').2 ⟨k, l, he⟩).symm
  rw [InstantonKnot.MetricFrame.pullArea, hL, InstantonKnot.MetricFrame.pullArea]
  simp only [h1, h2]

/-- The points where a weight of one disc and its translates is not zero. -/
private theorem exists_int_mem_disc {g : ℝ × ℝ → ℝ} {c ρ : ℝ}
    (hg : ∀ y z, g (y + 2 * Real.pi, z) = g (y, z))
    (h : ∀ x, |x.1 - c| ≤ Real.pi → g x ≠ 0 → x ∈ disc c ρ) {x : ℝ × ℝ} (hx : g x ≠ 0) :
    ∃ l : ℤ, (x.1 + l * (2 * Real.pi), x.2) ∈ disc c ρ := by
  obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x.1 (c - Real.pi)
  rw [zsmul_eq_mul] at hl
  have h1 : Function.Periodic (fun y => g (y, x.2)) (2 * Real.pi) := fun y => hg y x.2
  exact ⟨l, h _ (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩)
    ((h1.int_mul l x.1).trans_ne hx)⟩

/-- The gradient at the point `x` is given by the holonomies, with the weight `g`. -/
private def IsGradientAt (T : MetricFrame I X 3) (q : ℝ × ℝ × ℝ → RegularPart I X)
    (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : RegularPart I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (α : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) (g : ℝ × ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  (∀ v, T.onRegular.pullArea q U b (t, x) (1, 0) (0, v) = 0) ∧
    T.onRegular.pullArea q U b (t, x) (0, 1, 0) (0, 0, 1) = -(g x • (angleTransport α x t *
      angleTransport α x (2 * Real.pi) * star (angleTransport α x t)).im)

/-- The gradient after a turn of the second angle. -/
private theorem isGradientAt_turn (h : F.IsSplit D q U) {α : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
    (hα : SplitCircles.IsConnection D α) (hD : IsOpen D) {y z : ℝ} (hx : (y, z) ∈ D)
    (hx' : (y + 2 * Real.pi, z) ∈ D) {g : ℝ × ℝ → ℝ} (hg : g (y + 2 * Real.pi, z) = g (y, z))
    (b : RegularPart I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ) :
    IsGradientAt T q U b α g t (y + 2 * Real.pi, z) ↔ IsGradientAt T q U b α g t (y, z) := by
  have hw {x : ℝ × ℝ} (hx : x ∈ D) : (t, x) ∈ wide D := .inr fun h => (hD.frontier_eq ▸ h).2 hx
  have h1 := h.pullArea_eq_of_turns (hw hx) (hw hx') 0 1 (by ext <;> simp)
    (L := fun a => star unitJ * a * unitJ) (fun a => h.apply_turn a (hw hx)) b
  have h0 : unitJ ≠ 0 := fun h => by simpa using congrArg QuaternionAlgebra.imJ h
  have h2 : Function.Injective fun a : ℍ[ℝ] => star unitJ * a * unitJ :=
    (mul_left_injective₀ h0).comp (mul_right_injective₀ (star_ne_zero.2 h0))
  have h3 (a : ℍ[ℝ]) : star unitJ * a.im * unitJ = (star unitJ * a * unitJ).im := by ext <;> simp
  refine and_congr (forall_congr' fun v => ?_) ?_
  · rw [h1]
    simpa using h2.eq_iff (a := T.onRegular.pullArea q U b (t, y, z) (1, 0) (0, v)) (b := 0)
  · rw [h1, hα.angleTransport_turn hD hx hx', hα.angleTransport_turn hD hx hx', conj_mul_star
      unitJ_mul_star, ← h3, hg, ← smul_mul_assoc, ← mul_smul_comm, ← neg_mul, ← mul_neg]
    exact h2.eq_iff

/-- The loops through different points of a disc do not meet. -/
private theorem injOn_disc (h : F.IsSplit (discs K r) q U) {c : ℝ} (hr0 : 0 < r) (hr : r < Real.pi)
    (hs : ∀ t, ∀ x ∈ disc c r, (t, x) ∈ wide (discs K r)) :
    InjOn q (Ioo 0 (2 * Real.pi) ×ˢ disc c r) := fun p hp p' hp' he => by
  have h0 {l : ℤ} (hl : |l * (2 * Real.pi)| < 2 * Real.pi) : l = 0 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hl
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hl)
  obtain ⟨k, l, rfl⟩ := (h.eq_iff (p := p) (p' := p') (hs _ _ hp.2) (hs _ _ hp'.2)).1 he
  have h2 := (abs_lt_of_mem_disc hr0 hp.2).1.trans hr
  have h3 := (abs_lt_of_mem_disc hr0 hp'.2).1.trans hr
  obtain ⟨h4, h5⟩ := hp.1
  obtain ⟨h6, h7⟩ := hp'.1
  simp only [Prod.fst_add, Prod.snd_add] at h3 h6 h7
  rw [abs_lt] at h2 h3
  rw [h0 (l := k) (abs_lt.2 ⟨by linarith, by linarith⟩),
    h0 (l := l) (abs_lt.2 ⟨by linarith, by linarith⟩)]
  simp

variable [I.Boundaryless] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X]

omit [I.Boundaryless] [CompactSpace X] in
/-- Multiples of perturbations by the holonomies. -/
private theorem isDiscTerm_smul {S W : SliceTerm F} {ψ : ℝ × ℝ → ℝ} {c : ℝ}
    (hS : S.IsDiscTerm q U ψ) (hW : W.toFun = c • S.toFun) :
    W.IsDiscTerm q U fun x => c * ψ x := fun A hA t ht x => by
  have h1 (v w : ℝ × ℝ × ℝ) : T.onRegular.pullArea q U (W.toFun A ∘ val) (t, x) v w =
      c • T.onRegular.pullArea q U (S.toFun A ∘ val) (t, x) v w := by
    rw [hW, InstantonKnot.MetricFrame.pullArea, InstantonKnot.MetricFrame.pullArea, ← map_smul,
      Finset.smul_sum]
    exact congrArg (U (t, x)) (Finset.sum_congr rfl fun i _ => smul_comm _ c _)
  obtain ⟨h2, h3⟩ := hS A hA t ht x
  refine ⟨fun v => by rw [h1, h2, smul_zero], ?_⟩
  rw [h1, h3]
  dsimp only
  rw [smul_neg, smul_smul]

/-- Sums of perturbations by the holonomies. -/
private theorem exists_isDiscTerm_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ × ℝ → ℝ}
    (hg : ∀ i ∈ s, ∃ S : SliceTerm F, S.IsSmoothTerm ∧ S.IsDiscTerm q U (g i) ∧
      ∀ A, F.IsConnection A → S.function 0 ≤ S.function A) :
    ∃ S : SliceTerm F, S.IsSmoothTerm ∧ S.IsDiscTerm q U (fun x => ∑ i ∈ s, g i x) ∧
      ∀ A, F.IsConnection A → S.function 0 ≤ S.function A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, SliceTerm.isSmoothTerm_ofField .zero, fun A _ t _ x => ?_, fun A _ => le_rfl⟩
    have h1 (y : RegularPart I X) : (0 : SliceTerm F).toFun A y.val = 0 := rfl
    simp [InstantonKnot.MetricFrame.pullArea, h1]
  | insert i s hi ih =>
    obtain ⟨S, hS, h1, hSf⟩ := hg i (Finset.mem_insert_self i s)
    obtain ⟨S', hS', h2, hSf'⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    refine ⟨S + S', SliceTerm.isSmoothTerm_ofField (hS.add hS'), fun A hA t ht x => ?_,
      fun A hA => add_le_add (hSf A hA) (hSf' A hA)⟩
    have h3 (y : RegularPart I X) : (S + S').toFun A y.val = S.toFun A y.val + S'.toFun A y.val :=
      rfl
    have h4 (v w : ℝ × ℝ × ℝ) : T.onRegular.pullArea q U ((S + S').toFun A ∘ val) (t, x) v w =
        T.onRegular.pullArea q U (S.toFun A ∘ val) (t, x) v w +
          T.onRegular.pullArea q U (S'.toFun A ∘ val) (t, x) v w := by
      simp only [InstantonKnot.MetricFrame.pullArea, Function.comp_apply, h3, PiLp.add_apply,
        smul_add, Finset.sum_add_distrib, map_add]
    obtain ⟨h5, h6⟩ := h1 A hA t ht x
    obtain ⟨h7, h8⟩ := h2 A hA t ht x
    refine ⟨fun v => by rw [h4, h5, h7, add_zero], ?_⟩
    rw [h4, h6, h8]
    dsimp only
    rw [Finset.sum_insert hi, add_smul, neg_add]

variable [T2Space X]

/-- **Perturbations by the holonomies through one disc and its translates.** -/
theorem exists_isDiscTerm_disc (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U) {c : ℝ}
    (hc : c ∈ K) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y z, g (y + 2 * Real.pi, z) = g (y, z))
    (hgr : ∀ x, |x.1 - c| ≤ Real.pi → g x ≠ 0 → x ∈ disc c (r / 4)) :
    ∃ S : SliceTerm F, S.IsSmoothTerm ∧ S.IsDiscTerm q U g ∧
      ((∀ x, 0 ≤ g x) → ∀ A, F.IsConnection A → S.function 0 ≤ S.function A) := by
  have hD := isOpen_discs K r
  have hD' (y z : ℝ) := hK.add_mem_discs_iff (y := y) (z := z)
  have hr := hK.pos
  have hr2 : r / 2 * 2 = r := by ring
  have hrpi : r < Real.pi := by
    have h1 := hK.le (hK.add_mem_iff.2 hc) hc (by simp [Real.pi_pos.ne'])
    rw [add_sub_cancel_left, abs_of_pos Real.two_pi_pos] at h1
    linarith [hK.lt]
  have hcD : disc c r ⊆ discs K r := subset_biUnion_of_mem (u := fun c => disc c r) hc
  have hs (t : ℝ) {x : ℝ × ℝ} (hx : x ∈ discs K r) : (t, x) ∈ wide (discs K r) :=
    .inr fun h => (hD.frontier_eq ▸ h).2 hx
  have hd : disc c (r / 2) ⊆ discs K r :=
    (disc_subset_disc (by positivity) (half_le_self hr.le)).trans hcD
  -- the weight near the disc
  let B : ContDiffBump ((c, 0) : ℝ × ℝ) := ⟨r / 4, r / 3, by positivity, by linarith⟩
  have hB : tsupport (fun x => B x * g x) ⊆ disc c (r / 2) := fun x hx => by
    have h1 := B.tsupport_eq.subset (tsupport_mul_subset_left hx)
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : (x.1 - c) ^ 2 ≤ (r / 3) ^ 2 := sq_le_sq' (abs_le.1 h1.1).1 (abs_le.1 h1.1).2
    have h3 : x.2 ^ 2 ≤ (r / 3) ^ 2 := sq_le_sq' (abs_le.1 h1.2).1 (abs_le.1 h1.2).2
    show (x.1 - c) ^ 2 + x.2 ^ 2 < (r / 2) ^ 2
    nlinarith [pow_pos hr 2]
  have hBg {x : ℝ × ℝ} (hx : x ∈ disc c (r / 2)) : B x * g x = g x := by
    by_cases h0 : g x = 0
    · rw [h0, mul_zero]
    have h1 := abs_lt_of_mem_disc (by positivity) (hgr x (by
      linarith [(abs_lt_of_mem_disc (by positivity) hx).1]) h0)
    rw [B.one_of_mem_closedBall, one_mul]
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨h1.1.le, h1.2.le⟩
  obtain ⟨P, ⟨hP, C, hC, hPC⟩, hPf, hPA⟩ := h.toIsFlatSheet.exists_sliceTerm (c := c) (ρ := r / 2)
    (φ := fun x => B x * g x) (by positivity) (fun t x hx => hs t (hcD (hr2 ▸ hx)))
    (fun t x hx => ((h.eq_iff (hs t (hcD (hr2 ▸ hx))) (hs _ (hcD (hr2 ▸ hx)))).2
      ⟨1, 0, by simp [Prod.ext_iff]⟩).symm)
    (fun t x hx a => h.apply_add_of_mem a (hcD (hr2 ▸ hx)))
    (by rw [hr2]; exact h.injOn_disc hr hrpi fun t x hx => hs t (hcD hx))
    (fun p hp => h.det_pos hp) (B.contDiff.mul hg) hB
  have hw := F.toMetricBundle.isWindow_onRegular
  refine ⟨hw.extendTerm P hC hPC, hw.isSmoothTerm_extendField hP hC hPC, fun A hA t ht x => ?_,
    fun h0 A hA => hPf (fun x => mul_nonneg B.nonneg (h0 x)) _ hA.comp_val⟩
  obtain ⟨h1, h2⟩ := hPA _ hA.comp_val
  set b := P.toFun (A ∘ val)
  set α := T.onRegular.pullForm q U (A ∘ val)
  have hα : SplitCircles.IsConnection (discs K r) α := h.isConnection hD hD' hA
  have hS : (hw.extendTerm P hC hPC).toFun A ∘ val = b :=
    funext fun x => hw.isOpenEmbedding.injective.extend_apply _ _ x
  rw [hS]
  by_cases hx : ∃ l : ℤ, (x.1 + l * (2 * Real.pi), x.2) ∈ disc c (r / 2)
  · obtain ⟨l, hl⟩ := hx
    have h3 : Function.Periodic (fun y => (y, x.2) ∈ discs K r ∧
        IsGradientAt T q U b α g t (y, x.2)) (2 * Real.pi) := fun y =>
      propext ((and_congr_left fun _ => hD' y x.2).trans (and_congr_right fun hy =>
        isGradientAt_turn h hα hD hy ((hD' y x.2).2 hy) (hg' y x.2) b t))
    refine ((h3.int_mul l x.1).mp ⟨hd hl, ?_⟩).2
    obtain ⟨h4, h5⟩ := h1 t ht _ hl
    rw [hBg hl] at h5
    exact ⟨fun v => h4 _, h5⟩
  · have h3 : g x = 0 := by
      by_contra h0
      obtain ⟨l, hl⟩ := exists_int_mem_disc hg' hgr h0
      exact hx ⟨l, disc_subset_disc (by positivity) (by linarith) hl⟩
    have h4 : b (q (t, x)) = 0 := h2 _ fun ⟨p, hp, he⟩ => by
      obtain ⟨k, l, he⟩ := (h.eq_iff (hs p.1 (hd (hB hp.2))) (.inl ⟨ht, mem_univ x⟩)).1 he
      have h5 : x = p.2 + (l * (2 * Real.pi), 0) := congrArg Prod.snd he
      refine hx ⟨-l, ?_⟩
      rw [show (x.1 + (-l : ℤ) * (2 * Real.pi), x.2) = p.2 by ext <;> simp [h5]]
      exact hB hp.2
    simp [InstantonKnot.MetricFrame.pullArea, h3, h4]

omit [CompactSpace X] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] in
/-- The weight of one disc belongs to some of the discs or not. -/
private theorem indicator_discs_eq (hK : IsRow K r R) {L : Set ℝ} (hL : L ⊆ K)
    (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) {c : ℝ} (hc : c ∈ K) {g : ℝ × ℝ → ℝ}
    (hg : ∀ x, g x ≠ 0 → ∃ l : ℤ, (x.1 + l * (2 * Real.pi), x.2) ∈ disc c (r / 4)) :
    (discs L r).indicator g = g ∨ (discs L r).indicator g = 0 := by
  have hr := hK.pos
  have h1 : IsRow L r R := ⟨hr, hK.lt, fun h h' => hK.le (hL h) (hL h'), hL' _⟩
  have h2 (z : ℝ) : Function.Periodic (fun y => (y, z) ∈ discs L r) (2 * Real.pi) := fun y =>
    propext h1.add_mem_discs_iff
  by_cases hcL : c ∈ L
  · refine .inl (indicator_eq_self.2 fun x hx => ?_)
    obtain ⟨l, hl⟩ := hg x hx
    exact ((h2 x.2).int_mul l x.1).mp
      (mem_biUnion hcL (disc_subset_disc (by positivity) (by linarith) hl))
  · refine .inr (indicator_eq_zero.2 (disjoint_left.2 fun x hx hxL => hcL ?_))
    obtain ⟨l, hl⟩ := hg x hx
    obtain ⟨c', hc', hx'⟩ := mem_iUnion₂.1 (((h2 x.2).int_mul l x.1).mpr hxL)
    have h3 := (abs_lt_of_mem_disc (by positivity) hl).1
    rwa [hK.eq_of_abs_lt hc (hL hc') (by linarith [hK.lt])
      ((abs_lt_of_mem_disc hr hx').1.trans hK.lt)]

/-- Perturbations by the holonomies through some of the discs. -/
private theorem exists_forall_isDiscTerm (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U) :
    ∃ ψ : ℝ × ℝ → ℝ, Continuous ψ ∧ tsupport ψ ⊆ discs K r ∧
      (∀ c ∈ K, ∫ x in disc c r, ψ x ∈ Ioo 0 Real.pi) ∧
      ∀ L ⊆ K, (∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) → ∃ S : SliceTerm F, S.IsSmoothTerm ∧
        S.IsDiscTerm q U ((discs L r).indicator ψ) ∧
          ∀ A, F.IsConnection A → S.function 0 ≤ S.function A := by
  obtain ⟨s, g, hg, h1, h2⟩ := hK.exists_weights
  refine ⟨_, continuous_finsetSum _ fun c hc => (hg c hc).2.1.continuous, h1, h2,
    fun L hL hL' => ?_⟩
  have h3 : (discs L r).indicator (fun x => ∑ c ∈ s, g c x) =
      fun x => ∑ c ∈ s, (discs L r).indicator (g c) x :=
    funext fun x => by by_cases hx : x ∈ discs L r <;> simp [hx]
  rw [h3]
  refine exists_isDiscTerm_sum s fun c hc => ?_
  obtain ⟨hcK, h4, h5, h6, h7⟩ := hg c hc
  rcases indicator_discs_eq hK hL hL' hcK fun x => exists_int_mem_disc h6 h7 with h8 | h8
  · obtain ⟨S, hS, hSg, hSf⟩ := h.exists_isDiscTerm_disc hK hcK h4 h6 h7
    exact ⟨S, hS, h8 ▸ hSg, hSf h5⟩
  · obtain ⟨S, hS, hSg, hSf⟩ := h.exists_isDiscTerm_disc hK hcK (g := 0) contDiff_const
      (fun _ _ => rfl) fun _ _ h0 => (h0 rfl).elim
    exact ⟨S, hS, h8 ▸ hSg, hSf fun _ => le_rfl⟩

/-- **Perturbations by the holonomies through the discs**, with a small constant, and through some
of the discs. -/
theorem exists_isDiscTerm_indicator (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U) {η : ℝ≥0}
    (hη : 0 < η) : ∃ (S : SliceTerm F) (ψ : ℝ × ℝ → ℝ), S.IsSmoothTerm ∧ S.bound ≤ η ∧
      S.IsDiscTerm q U ψ ∧ Continuous ψ ∧ tsupport ψ ⊆ discs K r ∧
      (∀ c ∈ K, ∫ x in disc c r, ψ x ∈ Ioo 0 Real.pi) ∧
      ∀ L ⊆ K, (∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) → ∃ P : SliceTerm F,
        P.IsDiscTerm q U ((discs L r).indicator ψ) ∧
          ∀ A, F.IsConnection A → P.function 0 ≤ P.function A := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := h.exists_forall_isDiscTerm hK
  obtain ⟨S, hS, hSψ, -⟩ := h4 K subset_rfl fun _ => hK.add_mem_iff
  rw [indicator_eq_self.2 ((subset_tsupport ψ).trans h2)] at hSψ
  obtain ⟨M, hM⟩ := hS.exists_isBound 0
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := SliceTerm.exists_forall_smul_bound_le (F := F) M hη
  obtain ⟨W, hW, hWη, -, hWS, -⟩ := hκ S hS hM
  refine ⟨W, fun x => κ * ψ x, hW, hWη, isDiscTerm_smul hSψ hWS, continuous_const.mul h1,
    tsupport_mul_subset_right.trans h2, fun c hc => ?_, fun L hL hL' => ?_⟩
  · obtain ⟨h5, h6⟩ := h3 c hc
    rw [integral_const_mul]
    exact ⟨mul_pos hκ0 h5, (mul_le_of_le_one_left h5.le hκ1).trans_lt h6⟩
  · obtain ⟨P, -, hP, hPf⟩ := h4 L hL hL'
    refine ⟨(κ : ℝ) • P, ?_, fun A hA => mul_le_mul_of_nonneg_left (hPf A hA) κ.2⟩
    convert isDiscTerm_smul (W := (κ : ℝ) • P) hP rfl using 1
    exact funext fun x => by by_cases hx : x ∈ discs L r <;> simp [hx]

end Orbifold.QuaternionBundle.IsSplit

end FurtherProofs
