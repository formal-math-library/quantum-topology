/-
Removable singularities at the points where a four-orbifold is a cone.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ChangedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ExactLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Conjugations

/-!
# Removable singularities over punctured four-orbifolds

Near some of its points the metric of a four-orbifold is a cone.  A solution of the equation of
anti-self-duality without these points is, after a gauge transformation, a smooth connection on the
whole orbifold, if the automorphisms of the bundles over the links of the points join all flat
connections.  The bundle may have to be changed near the points.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_carry_eq`: automorphisms which join all critical
  connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isGaugeEquivalent_pull`: removable
  singularities.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (norm_liftForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

namespace SliceDatum

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : SliceDatum J}

/-- If the automorphisms of the bundle **join all classes of critical connections**, then they join
all critical connections. -/
theorem exists_carry_eq (hN : Subsingleton (N.Orbit N.bundle.automorphisms))
    (A B : {B // N.term.IsCritical B}) :
    ∃ u c, ∃ h : N.bundle.IsTurn N.bundle u c, h.carry A.1 = B.1 := by
  have key (x y : N.CriticalClass) : ∃ u c, ∃ h : N.bundle.IsTurn N.bundle u c, Carries h x y := by
    have h1 := Quot.eq.1 (hN.elim (orbit _ x) (orbit _ y))
    induction h1 with
    | rel x y h =>
      obtain ⟨u, -, c, h⟩ := h
      exact ⟨u, c, h⟩
    | refl x =>
      obtain ⟨c, h⟩ := N.bundle.exists_isTurn (one_mem _)
      exact ⟨1, c, h, carries_self ⟨1, one_mem _, fun x q => by simp; rfl⟩ x⟩
    | symm x y _ h1 =>
      obtain ⟨u, c, h, A, B, hA, hB, hAB⟩ := h1
      exact ⟨_, _, h.symm, B, A, hB, hA, h.carry.injective (h.carry_symm_carry.trans hAB.symm)⟩
    | trans x y z _ _ h1 h2 =>
      obtain ⟨u, c, h, A, B, hA, hB, h3⟩ := h1
      obtain ⟨v, d, h', h4⟩ := h2
      obtain ⟨C, hC, h5⟩ := h4.exists_eq hB
      obtain ⟨e, h6, h7⟩ := h.exists_mul h'
      exact ⟨_, e, h6, A, C, hA, hC, by rw [h7, h3, h5]⟩
  obtain ⟨u, c, h, h1⟩ := key ⟦A⟧ ⟦B⟧
  obtain ⟨C, hC, h2⟩ := h1.exists_eq rfl
  obtain ⟨w, hw, h3⟩ := Quotient.exact hC
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hw
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hw.2 y)
  obtain ⟨d, h4⟩ := N.bundle.exists_isTurn ⟨_, QuaternionBundle.isBundleMap_of_mem_gaugeGroup hw
    fun y q => (V y).symm_apply_eq.2 (by simp [hV, mul_assoc, h0])⟩
  obtain ⟨e, h5, h6⟩ := h.exists_mul h4
  refine ⟨_, e, h5, (h6 _).trans ((congrArg h4.carry h2).trans (Eq.trans (funext fun y => ?_) h3))⟩
  exact h4.carry_eq_gaugeTransform (.of_forall fun y => ⟨hw.1.isSmoothAt y, hw.2 y, hV y⟩)

end SliceDatum

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- The curvature of connections which differ by a small one-form. -/
private theorem norm_curvature_le {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
    (hB : F.IsConnection B) {x : M} {m : ℝ}
    (hm : F.forms.orderSize 1 (fun y => A y - B y) x ≤ ENNReal.ofReal m) (hm0 : 0 ≤ m)
    (i j : Fin n) : ‖F.curvature A i j x‖ ≤
      ‖F.curvature B i j x‖ + (2 + 4 * ‖B x‖ + 2 * m) * m := by
  have h1 : ‖A x - B x‖ ≤ m ∧ ‖F.forms.gradient (fun y => A y - B y) x‖ ≤ m := by
    rw [MetricBundle.orderSize_succ] at hm
    constructor <;> rw [← ENNReal.ofReal_le_ofReal_iff hm0, ofReal_norm]
    exacts [le_self_add.trans hm, le_add_self.trans hm]
  have h2 (i j : Fin n) : ‖F.forms.deriv i (fun y => A y - B y) x j‖ ≤ m :=
    (PiLp.norm_apply_le _ j).trans ((PiLp.norm_apply_le
      (F.forms.gradient (fun y => A y - B y) x) i).trans h1.2)
  have h3 (i : Fin n) : ‖A x i - B x i‖ ≤ m := (PiLp.norm_apply_le (A x - B x) i).trans h1.1
  have h4 (i : Fin n) : ‖B x i‖ ≤ ‖B x‖ := PiLp.norm_apply_le (B x) i
  have h5 {a b : ℍ[ℝ]} {c d : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ d) : ‖⁅a, b⁆‖ ≤ 2 * (c * d) := by
    have h6 := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
    rw [Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖b‖]
    linarith
  have h6 := curvature_add (hB.1.isDiffAt x) ((hA.1.sub hB.1).isDiffAt x) i j
  simp only [add_sub_cancel] at h6
  rw [h6, covExtDeriv, MetricBundle.extDeriv]
  refine (norm_add_le_of_le (norm_add_le_of_le le_rfl (norm_sub_le_of_le (norm_add_le_of_le
    (norm_sub_le_of_le (h2 i j) (h2 j i)) (h5 (h4 i) (h3 j))) (h5 (h4 j) (h3 i))))
      (h5 (h3 i) (h3 j))).trans_eq ?_
  ring

end QuaternionBundle

namespace QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M'] [OrbifoldSpace I M'] [T2Space M']
  [MeasurableSpace M'] [BorelSpace M'] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} [Finite κ] [Finite ι]
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice]
  [∀ i, ConnectedSpace (N₀ i).Slice] {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

include p in
/-- **Removable singularities.**  A solution without the points extends over them, to a connection
with the same limits on a bundle which is the same off the points. -/
theorem exists_isGaugeEquivalent_pull (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
    (hN : ∀ k, (N k).term.IsRegular) (hN₀ : ∀ i, (N₀ i).term.IsRegular)
    (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms)) {A' : M' → FormSpace}
    (hA' : F'.IsConnection A') {B : ∀ k, {B // (Sum.elim N N₀ k).term.IsCritical B}}
    (hB : A' ∈ W'.near B) (h : ∀ k, ∃ R, (W'.toEnd k).IsSolutionAfter A' R) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F (interior K)ᶜ)
      (hW : ∀ x, 0 < W.time x → x ∈ (interior K)ᶜ) (p₁ : Puncture W' (h.ends W hW) j q K)
      (A : M → FormSpace), (F₁.theory.IsField A ∧ A ∈ (h.ends W hW).near fun k => B (.inl k)) ∧
        F'.IsGaugeEquivalent (p₁.pull A) A' := by
  have hc : ∀ k, ConnectedSpace (Sum.elim N N₀ k).Slice :=
    Sum.rec (fun k => inferInstanceAs (ConnectedSpace (N k).Slice))
      fun i => inferInstanceAs (ConnectedSpace (N₀ i).Slice)
  -- the solution in a temporal gauge, far out
  obtain ⟨g, hg, hg0, A₂, hA₂, hAB, δ, hδ, hd⟩ :=
    W'.exists_temporal_orderSize_sub_le_exp_of_mem_near (Sum.rec hN hN₀) hA' hB h
  have hA := hA'.gaugeTransform hg
  obtain ⟨C, hC⟩ := hd 1
  -- a bundle with a connection which has the same limits at the points
  obtain ⟨A₀, R, hA₀, hβ⟩ := p.exists_static
  choose β hβ using hβ
  choose v c hv hvB using fun i => SliceDatum.exists_carry_eq (ht i)
    ⟨β i, p.isCritical hA₀ (h0 i) (hβ i)⟩ (B (.inr i))
  obtain ⟨T₁, F₁, hF, hW, p₁, A₁, R₁, hA₁, h1⟩ :=
    p.exists_carry_eq hv hA₀ fun i z hz => hβ i z _ hz rfl
  obtain ⟨A₃, hA₃, h2⟩ := p₁.exists_pull_eq hA hA₁ fun i => by
    obtain ⟨R₂, hR₂⟩ := hg0 (.inr i)
    obtain ⟨R₃, hR₃⟩ := h (.inr i)
    obtain ⟨D, hD⟩ := p₁.exists_norm_curvature_le hA₁ i
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
      (B (.inr i)).2.1.1.continuous_norm.continuousOn
    refine ⟨max C (|D| + (2 + 4 * L + 2 * C) * C), min δ 1, max (max 1 R₁) (max R₂ (max R₃ 0)),
      lt_min hδ one_pos, fun z y hz hy => ?_⟩
    simp only [max_lt_iff] at hz
    obtain ⟨⟨hz1, hzR⟩, hz2, hz3, hz0⟩ := hz
    have hs : z ∈ (W'.endAt (.inr i)).map.source :=
      ((W'.endAt (.inr i)).mem_source_map z).2 ((one_mul z.1).symm ▸ hz0)
    have h3 : W'.time y = z.1 := hy ▸ (W'.isEndSystem.apply_map (.inr i) z hs).trans (one_mul z.1)
    have h4 {w : ℝ × (N₀ i).Slice} (hw : max 1 R₁ < w.1) :
        p₁.pull A₁ ((W'.endAt (.inr i)).map w) = liftForm ((B (.inr i)).1 w.2) ∧
          A₂ ((W'.endAt (.inr i)).map w) = liftForm ((B (.inr i)).1 w.2) :=
      ⟨hvB i ▸ h1 i w ((le_max_right _ _).trans_lt hw),
        hAB (.inr i) w.1 w.2 ((le_max_left 1 R₁).trans_lt (hw.trans_eq (one_mul w.1).symm))⟩
    have h5 : (fun x => F'.gaugeTransform g A' x - p₁.pull A₁ x) =ᶠ[𝓝 y]
        fun x => F'.gaugeTransform g A' x - A₂ x := by
      rw [← hy, ← (W'.endAt (.inr i)).map.map_nhds_eq hs]
      refine eventually_map.2 ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (max_lt hz1 hzR)]
        with w hw using congrArg (_ - ·) ((h4 hw).1.trans (h4 hw).2.symm)
    have h6 : p₁.pull A₁ y = liftForm ((B (.inr i)).1 z.2) := hy ▸ (h4 (max_lt hz1 hzR)).1
    have hm := (MetricBundle.orderSize_congr_of_eventuallyEq 1 h5).trans_le (hC y)
    rw [h3, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hm
    have he : Real.exp (-δ * z.1) ≤ Real.exp (-min δ 1 * z.1) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left δ 1])
    have he' : Real.exp (-z.1) ^ 2 ≤ Real.exp (-min δ 1 * z.1) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; nlinarith [min_le_right δ 1])
    have hm0 : 0 ≤ C * Real.exp (-δ * z.1) := by positivity
    have hmC : C * Real.exp (-δ * z.1) ≤ C :=
      mul_le_of_le_one_right C.coe_nonneg (Real.exp_le_one_iff.2 (by nlinarith))
    refine ⟨?_, ?_, fun a b => ?_, fun a => ?_⟩
    · rw [h6]
      exact sub_eq_zero.2 (hy ▸ hR₂ z (hz2.trans_eq (one_mul z.1).symm))
    · have h7 := (F'.forms.enorm_le_orderSize 1 _ y).trans hm
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hm0] at h7
      exact h7.trans (mul_le_mul (le_max_left _ _) he (Real.exp_pos _).le (by positivity))
    · have h7 := norm_curvature_le hA (p₁.isConnection_pull hA₁) hm hm0 a b
      have h8 : ‖p₁.pull A₁ y‖ ≤ L := by
        rw [h6, norm_liftForm]
        exact (norm_norm _).symm.trans_le (hL z.2 trivial)
      have hL0 := (norm_nonneg _).trans h8
      refine h7.trans ((add_le_add ((hD z y hz0 hy a b).trans (mul_le_mul (le_abs_self D) he'
        (by positivity) (abs_nonneg D))) (mul_le_mul (d := C * Real.exp (-min δ 1 * z.1))
          (b := 2 + 4 * L + 2 * C) (by linarith) (by gcongr) hm0 (by positivity))).trans ?_)
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have h7 := End.IsSolutionAfter.gaugeTransform (e := W'.toEnd (.inr i)) (R := max R₃ 0)
        (fun t y ht => hR₃ t y ((le_max_left _ _).trans_lt ht)) (le_max_right _ _) hA' hg z.1 z.2
          ((max_lt hz3 hz0).trans_eq (one_mul z.1).symm) a
      exact hy ▸ (add_zero _).symm.trans ((congrArg (_ + ·)
        (congrArg (fun w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => w a) (h0 i _ _)).symm).trans h7)
  refine ⟨T₁, F₁, hF, hW, p₁, A₃, (hF.ends W hW).mem_near_of_exp hA₃ dense_univ (R := 1) (C := C)
    hδ fun k z hz _ => ?_, h2 ▸ .symm ⟨g, hg, rfl⟩⟩
  have h3 : W'.time ((W'.endAt (.inl k)).map z) = ε k * z.1 := W'.isEndSystem.apply_map (.inl k) z
    (((W'.endAt (.inl k)).mem_source_map z).2 (one_pos.trans hz))
  have h4 : A₂ ((W'.endAt (.inl k)).map z) = _ := hAB (.inl k) z.1 z.2 hz
  have h5 := (exists_norm_le_of_exp (hA.1.sub hA₂.1) hδ hC).1 ((W'.endAt (.inl k)).map z)
  rwa [h3, h4, ← h2, p₁.pull_map_inl (one_pos.trans hz)] at h5

end QuaternionBundle.Ends.Puncture

end FurtherProofs.Orbifold
