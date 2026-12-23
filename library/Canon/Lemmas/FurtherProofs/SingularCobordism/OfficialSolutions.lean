/-
Solutions over the orbifold of a cobordism of links are solutions over the cobordism.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeightedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularCobordism.CobordismSections
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.Perturbation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Reference
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice

/-!
# Solutions over the orbifold of a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  A
solution of the perturbed equation of anti-self-duality over this orbifold with limits on the two
ends tends to critical connections of the links, after a gauge transformation.  So it is a solution
over the cobordism between these connections.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isSmoothSection_add_ofPath`,
  `FurtherProofs.Orbifold.IsCobordism.equation_ofPath`: the connection over the complement of the
  surface and the sheet, and its equation.
* `FurtherProofs.Orbifold.IsCobordism.exists_orderSize_sub_le`,
  `FurtherProofs.Orbifold.IsCobordism.sub_mem_cobordismSections`,
  `FurtherProofs.Orbifold.IsCobordism.exists_mem_cobordismSections`: its limits.
* `SingularInstanton.CobordismData.isInstanton_ofPath`,
  `SingularInstanton.CobordismData.exists_isInstanton`: solutions over a cobordism.
-/

open scoped Manifold Quaternion Topology NNReal
open Set SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (continuous_proj lift proj proj_lift)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The deformation operator is bounded by the first derivatives. -/
private theorem norm_deformation_le {b : X → FormSpace} {x : X} {c : ℝ}
    (h : F.forms.orderSize 1 b x ≤ ENNReal.ofReal c) (hc : 0 ≤ c) :
    ‖F.deformation 0 b x‖ ≤ 4 * c := by
  have h1 (k : Fin 4) : ‖F.forms.deriv k b x‖ ≤ c := by
    have h2 : ‖F.forms.gradient b x‖ₑ ≤ ENNReal.ofReal c := le_add_self.trans h
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hc] at h2
    exact (PiLp.norm_apply_le (F.forms.gradient b x) k).trans h2
  rw [QuaternionBundle.deformation_eq, Pi.zero_apply, map_zero, zero_apply, add_zero]
  refine (norm_sum_le_of_le _ fun k _ => ((InstantonKnot.isDiracSymbol_valueSymbol
    (V := ℍ[ℝ])).norm_map k _).trans_le (h1 k)).trans_eq ?_
  simp

/-- **Connections over the orbifold** are smooth connections over the complement. -/
theorem IsCobordism.isSmoothSection_add_ofPath (h : IsCobordism V G A₀ R F r)
    {a : X → FormSpace} (ha : F.IsConnection a) :
    IsSmoothSection V fun t => restrict (V t) ((A₀ + ofPath V R r a) t) := by
  have h1 := h.isSmoothSection_ofPath ha
  have h1' (μ : Fin 4) : IsSmoothOver V (component (ofPath V R r a) μ) := μ.cases h1.1 h1.2.1
  have h2 (μ : Fin 4) {t : ℝ} {q : ℍ[ℝ]} (hq : q ∈ V t) :
      component (fun t => restrict (V t) ((A₀ + ofPath V R r a) t)) μ t q =
        component A₀ μ t q + component (ofPath V R r a) μ t q :=
    μ.cases (indicator_of_mem hq _) fun _ => indicator_of_mem hq _
  have h3 (μ : Fin 4) : IsSmoothOver V
      (component (fun t => restrict (V t) ((A₀ + ofPath V R r a) t)) μ) :=
    ((h.isSmoothOver μ).add (h1' μ)).congr fun p hp => h2 μ hp
  have h4 (μ : Fin 4) (t : ℝ) (q : ℍ[ℝ]) :
      (component (fun t => restrict (V t) ((A₀ + ofPath V R r a) t)) μ t q).re = 0 ∧
        (q ∉ V t → component (fun t => restrict (V t) ((A₀ + ofPath V R r a) t)) μ t q = 0) := by
    have h5 (hq : q ∉ V t) :
        component (fun t => restrict (V t) ((A₀ + ofPath V R r a) t)) μ t q = 0 :=
      μ.cases (indicator_of_notMem hq _) fun _ => indicator_of_notMem hq _
    refine ⟨?_, h5⟩
    by_cases hq : q ∈ V t
    · rw [h2 μ hq, Quaternion.re_add, h.re_eq_zero μ hq, zero_add]
      exact μ.cases (h1.2.2 t q).1 fun k => ((h1.2.2 t q).2.2 k).1
    · rw [h5 hq, Quaternion.re_zero]
  exact ⟨h3 0, fun k => h3 k.succ, fun t q => ⟨(h4 0 t q).1, (h4 0 t q).2, fun k => h4 k.succ t q⟩⟩

/-- The equation over the orbifold and over the complement. -/
private theorem IsCobordism.isSolution_ofPath_iff (h : IsCobordism V G A₀ R F r)
    {P : ℝ → Form → Form} {Q : (X → FormSpace) → X → FormSpace} (hP : IsPathTermOf F V R A₀ r P Q)
    {a : X → FormSpace} (ha : F.IsConnection a) (hQ : F.values.IsSmooth (Q a)) :
    F.IsSolution Q a ↔ ∀ t k, ∀ x ∈ V t,
      selfDualPart G (curvatureElectric (A₀ + ofPath V R r a))
        (fun s => curvatureForm ((A₀ + ofPath V R r a) s).2) t k x +
          P t ((A₀ + ofPath V R r a) t).2 k x = 0 := by
  have h1 := h.isSmoothSection_ofPath ha
  refine h.isSolution_iff ha (fun x hx => ?_) (fun μ => ?_) hP hQ
  · rw [add_sub_cancel_left, h.readPath_ofPath hx]
  · rw [add_sub_cancel_left]
    exact μ.cases h1.1 h1.2.1

/-- **Solutions over the orbifold** solve the equation over the complement. -/
theorem IsCobordism.equation_ofPath (h : IsCobordism V G A₀ R F r)
    {P : ℝ → Form → Form} {Q : (X → FormSpace) → X → FormSpace} (hP : IsPathTermOf F V R A₀ r P Q)
    {a : X → FormSpace} (hQ : F.values.IsSmooth (Q a)) (ha : F.IsSolution Q a) : ∀ t k, ∀ x ∈ V t,
      selfDualPart G (curvatureElectric (A₀ + ofPath V R r a))
        (fun s => curvatureForm ((A₀ + ofPath V R r a) s).2) t k x +
          P t ((A₀ + ofPath V R r a) t).2 k x = 0 :=
  (h.isSolution_ofPath_iff hP ha.isConnection hQ).1 ha

/-- The solutions depend only on the values of the perturbation over the complement. -/
theorem IsCobordism.isSolution_congr (h : IsCobordism V G A₀ R F r) {P : ℝ → Form → Form}
    {Q Q' : (X → FormSpace) → X → FormSpace} (hQ : IsPathTermOf F V R A₀ r P Q)
    (hQ' : IsPathTermOf F V R A₀ r P Q') {a : X → FormSpace} (hs : F.values.IsSmooth (Q a))
    (hs' : F.values.IsSmooth (Q' a)) (ha : F.IsSolution Q a) : F.IsSolution Q' a :=
  (h.isSolution_ofPath_iff hQ' ha.isConnection hs').2 (h.equation_ofPath hQ hs ha)

variable {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ς : κ → ℝ} {W : F.Ends N ς} {c : κ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- Two times on the ends differ by a bounded function. -/
private theorem exists_abs_le [Finite κ] {τ : X → ℝ} (h : W.IsClock τ c) :
    ∃ L, ∀ x, |τ x| ≤ W.time x + L := by
  have h1 : Continuous fun x => |τ x| - W.time x :=
    h.contMDiff.continuous.abs.sub W.isEndSystem.contMDiff.continuous
  obtain ⟨L, hL⟩ := ((W.isEndSystem.isCompact_le 0).image h1).bddAbove
  obtain ⟨K, hK⟩ := (finite_range fun k => |c k|).bddAbove
  refine ⟨max L K, fun x => ?_⟩
  rcases le_or_gt (W.time x) 0 with hx | hx
  · have h2 := (hL (mem_image_of_mem _ hx)).trans (le_max_left L K)
    linarith
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have hp' : 0 < ς k * p.1 := ((W.endAt k).mem_source_map p).1 hp
    have h2 : W.time ((W.endAt k).map p) = ς k * p.1 := W.isEndSystem.apply_map k p hp
    have h3 : |ς k * p.1| = |p.1| := by
      rw [abs_mul, abs_eq_abs.2 (mul_self_eq_one_iff.1 (W.sign_mul_self k)), abs_one, one_mul]
    have h4 : |τ ((W.endAt k).map p)| ≤ W.time ((W.endAt k).map p) + max L K := by
      rw [h2, h.apply_map k p hp', ← abs_of_pos hp', h3]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((hK ⟨k, rfl⟩).trans (le_max_right L K)))
    exact h4

variable [MeasurableSpace X] [BorelSpace X]

/-- **Connections which decay with their first derivatives** are sections on which the linearised
equations act. -/
theorem IsCobordism.ofPath_mem_cobordismSections [Finite κ] (h : IsCobordism V G A₀ R F r)
    (hr : W.IsClock (fun x => (r x).1) c) {P : ℝ → Form → Form} {S : Perturbation F}
    (hP : IsPathTermOf F V R A₀ r P S.toFun) {b : X → FormSpace} (hb : F.IsConnection b)
    (hS : ∀ x, HasDerivAt (fun s : ℝ => S.toFun (s • b) x) (S.deriv 0 b x) 0) {δ C' : ℝ}
    (hδ : 0 < δ) {C : ℝ≥0}
    (hC : ∀ x, F.forms.orderSize 1 b x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x)))
    (hC' : ∀ x, ‖S.deriv 0 b x‖ ≤ C' * Real.exp (-δ * W.time x)) :
    ofPath V R r b ∈ cobordismSections V G P A₀ := by
  obtain ⟨L, hL⟩ := exists_abs_le hr
  have h0 := QuaternionBundle.isConnection_zero (F := F)
  have h1 (x : X) : Real.exp (-δ * W.time x) ≤ Real.exp (δ * L) * Real.exp (-δ * |(r x).1|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [hL x]
  have h2 (x : X) : F.forms.orderSize 1 b x ≤ ENNReal.ofReal (C * Real.exp (-δ * W.time x)) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hC x
  have h3 (x : X) : ‖b x‖ ≤ C * Real.exp (-δ * W.time x) := by
    have h4 := (F.forms.enorm_le_orderSize 1 b x).trans (h2 x)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 (x : X) : (4 * C + |C'|) * Real.exp (-δ * W.time x) ≤
      (4 * C + |C'|) * Real.exp (δ * L) * Real.exp (-δ * |(r x).1|) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 x) (by positivity)
  refine h.mem_cobordismSections hP hb (fun x hx => (h.readPath_ofPath hx).symm)
    (h.isSmoothSection_ofPath hb) (S.isSmooth_deriv h0 hb) (fun x μ => ?_) hS hδ
    (C := (4 * C + |C'|) * Real.exp (δ * L)) (fun x => ?_) fun x => ?_
  · have h4 (p : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) p = p.re := by simp [Quaternion.inner_def]
    refine (h4 _).symm.trans (((innerSL ℝ (1 : ℍ[ℝ]) ∘L PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin 4 => ℍ[ℝ]) μ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hS x)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_)))
    exact (h4 _).trans (S.re_eq_zero x μ (hb.const_smul s))
  · refine ((h3 x).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)).trans (h5 x)
    linarith [C.coe_nonneg, abs_nonneg C']
  · refine ((norm_add_le _ _).trans (add_le_add (norm_deformation_le (h2 x) (by positivity))
      (hC' x))).trans (le_trans ?_ (h5 x))
    rw [add_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)

section Cobordism

variable {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {c₁ c₀ : ℝ} {f₁ f₀ : Form → ℝ} {P : ℝ → Form → Form} {S : Perturbation F}
  {a : X → FormSpace} {x₁ : Fin 1 → N₁.CriticalClass} {x₀ : Fin 1 → N₀.CriticalClass}

section Limits

variable {β₁ β₀ : Form} {A₁ b : X → FormSpace} {B : PairPath} {δ : ℝ} {C₀ : ℝ≥0}
  (h : IsCobordism V G A₀ R F r)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ c₁)
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ c₀)
  (ha : F.IsConnection a) (hA : F.IsConnection A₁)
  (hA₁ : ∀ t y, 1 < -1 * t → A₁ ((W.endAt (.inl 0)).map (t, y)) =
    liftForm (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁) y))
  (hA₀ : ∀ t y, 1 < 1 * t → A₁ ((W.endAt (.inr 0)).map (t, y)) =
    liftForm (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀) y)) (hδ : 0 < δ)
  (hb : F.IsConnection b) (hbB : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (B - A₀) x)
  (hb₁ : ∀ t < c₁ - 1, B t = A₀ t + (0, β₁ - M₁))
  (hb₀ : ∀ t > c₀ + 1, B t = A₀ t + (0, β₀ - M₀))
include h hk₁ hk₀ ha hA hA₁ hA₀ hδ hb hbB hb₁ hb₀

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Connections over the orbifold which decay** to one with given limits decay to each of them. -/
theorem IsCobordism.exists_orderSize_sub_le {m : ℕ} (h1 : ∀ x, F.forms.orderSize m
    (fun x => a x - A₁ x) x ≤ C₀ * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    ∃ C : ℝ≥0, ∀ x, F.forms.orderSize m (a - b) x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  have h2 (x : X) (hx : 1 < W.time x) (hxV : (r x).2 ∈ V (r x).1) : b x = A₁ x := by
    refine (hbB x hxV).trans ?_
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_pos.trans hx)
    have hp' := (W.isEndSystem.apply_map k p hp).symm.trans_gt hx
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
    · have hp' : 1 < -1 * p.1 := hp'
      have hp0 : 0 < -1 * p.1 := one_pos.trans hp'
      have h3 : r₁ p.2 ∈ V₁ := hk₁.slice_eq p.1 hp0 ▸
        (congrArg (fun q : ℝ × ℍ[ℝ] => q.2 ∈ V q.1) (hk₁.map_eq p hp0)).mp hxV
      refine (hk₁.readPath_map hp0 h3 _).trans (Eq.trans ?_ (hA₁ p.1 p.2 hp').symm)
      rw [Pi.sub_apply, hb₁ _ (by linarith), add_sub_cancel_left]
      exact congrArg liftForm (toForm_apply _ h3).symm
    · have hp' : 1 < 1 * p.1 := hp'
      have hp0 : 0 < 1 * p.1 := one_pos.trans hp'
      have h3 : r₀ p.2 ∈ V₀ := hk₀.slice_eq p.1 hp0 ▸
        (congrArg (fun q : ℝ × ℍ[ℝ] => q.2 ∈ V q.1) (hk₀.map_eq p hp0)).mp hxV
      refine (hk₀.readPath_map hp0 h3 _).trans (Eq.trans ?_ (hA₀ p.1 p.2 hp').symm)
      rw [Pi.sub_apply, hb₀ _ (by linarith), add_sub_cancel_left]
      exact congrArg liftForm (toForm_apply _ h3).symm
  have h2 (x : X) (hx : 1 < W.time x) : b x = A₁ x := by
    have h3 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense (F := F.onCover.forms)
      (s := b ∘ proj) (t := A₁ ∘ proj) (x := lift x) (hb.1.isSmoothAt x) (hA.1.isSmoothAt x)
      h.dense <| by
        have h4 := (continuous_proj (I := I) (X := X)).continuousAt (x := lift x)
        rw [ContinuousAt, proj_lift] at h4
        filter_upwards [h4.eventually
          (W.isEndSystem.contMDiff.continuous.continuousAt.eventually_const_lt hx)] with y hy hyV
          using h2 _ hy hyV
    rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h3
  exact exists_orderSize_le_exp (W := W) (ha.sub hb).1 (δ := fun _ => δ) hδ
    (fun _ => le_rfl) fun k => ⟨C₀, 2, fun p hp => by
      have hp' := ((W.endAt k).mem_source_map p).2 (two_pos.trans_le hp)
      have h3 : W.time ((W.endAt k).map p) = _ := W.isEndSystem.apply_map k p hp'
      have h4 : a - b =ᶠ[𝓝 ((W.endAt k).map p)] fun x => a x - A₁ x := by
        filter_upwards [W.isEndSystem.contMDiff.continuous.continuousAt.eventually_const_lt
          (one_lt_two.trans_le (hp.trans_eq h3.symm))] with x hx
        exact congrArg (a x - ·) (h2 x hx)
      rw [MetricBundle.orderSize_congr_of_eventuallyEq m h4]
      exact (h1 _).trans_eq (congrArg (fun t => C₀ * ENNReal.ofReal (Real.exp (-δ * t))) h3)⟩

/-- **Connections over the orbifold which decay** to one with given limits differ from each of them
by a section on which the linearised equations act. -/
theorem IsCobordism.sub_mem_cobordismSections
    (hP : IsPathTermOf F V R A₀ r P S.toFun) (hS : QuaternionBundle.Ends.PreservesDecay W S)
    (h1 : ∀ x, F.forms.orderSize 1 (fun x => a x - A₁ x) x ≤
      C₀ * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    (fun t => restrict (V t) ((A₀ + ofPath V R r a) t - B t)) ∈ cobordismSections V G P A₀ := by
  have hab := ha.sub hb
  obtain ⟨C, hC⟩ := h.exists_orderSize_sub_le hk₁ hk₀ ha hA hA₁ hA₀ hδ hb hbB hb₁ hb₀ h1
  have h3 (x : X) : ‖(a - b) x‖ ≤ C * Real.exp (-δ * W.time x) :=
    (exists_norm_le_of_exp hab.1 hδ hC).1 x
  obtain ⟨C', hC'⟩ := hS.exists_norm_deriv_le hab hδ h3
  have hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1)
      (Sum.elim (fun _ => c₁) fun _ => c₀) := by
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).contDiff.contMDiff.comp h.isReading.contMDiff, ?_⟩
    rintro (k | k) p hp <;> obtain rfl := Subsingleton.elim k 0
    exacts [congrArg Prod.fst (hk₁.map_eq p hp), congrArg Prod.fst (hk₀.map_eq p hp)]
  refine (h.restrict_eq_ofPath fun x hx => ?_).symm ▸ h.ofPath_mem_cobordismSections hr hP hab
    (fun x => hS.hasDerivAt x hab) hδ hC hC'
  refine (eq_sub_of_add_eq ?_).trans (congrArg (a x - ·) (hbB x hx).symm)
  rw [← InstantonKnot.readPath_add, ← h.readPath_ofPath (a := a) hx]
  refine congrArg (fun u => readPath R r u x) (funext fun t => ?_)
  exact (sub_add_sub_cancel _ _ _).trans (add_sub_cancel_left _ _)

end Limits

variable [T2Space X] [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]

/-- **Solutions over the orbifold** tend to critical connections of the ends, after a gauge
transformation. -/
theorem IsCobordism.exists_mem_cobordismSections (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ c₀)
    (hf₁ : IsTermOf V₁ R₁ r₁ G₁ M₁ f₁ N₁.term) (hf₀ : IsTermOf V₀ R₀ r₀ G₀ M₀ f₀ N₀.term)
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    (hP : IsPathTermOf F V R A₀ r P S.toFun) (hS : QuaternionBundle.Ends.PreservesDecay W S)
    (ha : F.IsSolution S.toFun a) (hx : a ∈ W.between x₁ x₀) :
    ∃ g ∈ F.gaugeGroup, ∃ β₁ ∈ criticalSet V₁ G₁ M₁ f₁, ∃ β₀ ∈ criticalSet V₀ G₀ M₀ f₀,
      ∃ hβ₁ hβ₀, x₁ 0 = ⟦⟨toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁), hβ₁⟩⟧ ∧
        x₀ 0 = ⟦⟨toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀), hβ₀⟩⟧ ∧
          ∀ (B : PairPath) (b : X → FormSpace), F.IsConnection b →
            (∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (B - A₀) x) →
            (∀ t < c₁ - 1, B t = A₀ t + (0, β₁ - M₁)) → (∀ t > c₀ + 1, B t = A₀ t + (0, β₀ - M₀)) →
              (fun t => restrict (V t) ((A₀ + ofPath V R r (F.gaugeTransform g a)) t - B t)) ∈
                cobordismSections V G P A₀ := by
  have hW (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice := by
    rcases k with k | k <;> assumption
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).term.IsRegular := by
    rcases k with k | k <;> assumption
  obtain ⟨g, hg, B, A₁, hA₁, hA₁B, hB, δ, hδ, h1⟩ :=
    QuaternionBundle.Ends.exists_orderSize_sub_le_exp (W := W) hN ha.isConnection hx
      fun k => (hS.exists_isSliceTermAfter k).imp fun R hR => hR.isSolutionAfter ha
  have hβ₁ := h₁.add_ofForm_mem_criticalSet hf₁ (B (.inl 0)).2
  have hβ₀ := h₀.add_ofForm_mem_criticalSet hf₀ (B (.inr 0)).2
  have e₁ : toForm V₁ R₁ r₁ N₁.bundle (M₁ + ofForm V₁ R₁ r₁ (B (.inl 0)).1 - M₁) =
      (B (.inl 0)).1 := by
    rw [add_sub_cancel_left]
    exact h₁.toForm_ofForm (B (.inl 0)).2.1
  have e₀ : toForm V₀ R₀ r₀ N₀.bundle (M₀ + ofForm V₀ R₀ r₀ (B (.inr 0)).1 - M₀) =
      (B (.inr 0)).1 := by
    rw [add_sub_cancel_left]
    exact h₀.toForm_ofForm (B (.inr 0)).2.1
  refine ⟨g, hg, _, hβ₁, _, hβ₀, e₁.symm ▸ (B (.inl 0)).2, e₀.symm ▸ (B (.inr 0)).2, ?_, ?_,
    fun B' b hb hbB hb₁ hb₀ => ?_⟩
  · exact (hB (.inl 0)).symm.trans (congrArg _ (Subtype.ext e₁.symm))
  · exact (hB (.inr 0)).symm.trans (congrArg _ (Subtype.ext e₀.symm))
  obtain ⟨C, hC⟩ := h1 1
  exact h.sub_mem_cobordismSections hk₁ hk₀ (ha.isConnection.gaugeTransform hg) hA₁
    (fun t y ht => (hA₁B (.inl 0) t y ht).trans (congrArg (fun B => liftForm (B y)) e₁.symm))
    (fun t y ht => (hA₁B (.inr 0) t y ht).trans (congrArg (fun B => liftForm (B y)) e₀.symm)) hδ
    hb hbB hb₁ hb₀ hP hS hC

end Cobordism

section Data

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {M₁ M₀ : Form}
  {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle} {Q : (ConeManifold D → FormSpace) → ConeManifold D → FormSpace}
  {a : ConeManifold D → FormSpace} {x₁ : Fin 1 → N₁.CriticalClass} {x₀ : Fin 1 → N₀.CriticalClass}

omit [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice] in
/-- **Solutions over the orbifold with given limits** are solutions over the cobordism. -/
theorem _root_.SingularInstanton.CobordismData.isInstanton_ofPath
    (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1) {P : Perturbation F}
    (hP : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation P.toFun) {β₁ β₀ : Form}
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) (ha : F.IsSolution P.toFun a)
    (hs : ∀ (B : PairPath) (b : ConeManifold D → FormSpace), F.IsConnection b →
      (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 → b q = readPath R
        (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (B - c.model) q) →
      (∀ t < 0 - 1, B t = c.model t + (0, β₁ - M₁)) →
      (∀ t > 1 + 1, B t = c.model t + (0, β₀ - M₀)) →
        (fun t => restrict (c.complement t) ((c.model + ofPath c.complement R
          (fun q : ConeManifold D => (q.1, toQuaternion q.2)) a) t - B t)) ∈
            cobordismSections c.complement c.metric c.perturbation c.model) :
    c.IsInstanton β₁ β₀ (c.model + ofPath c.complement R
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) a) := by
  obtain ⟨b, hb, hbr, -⟩ := h.exists_isConnection_reference h₁ h₀ hk₁ hk₀ hβ₁ hβ₀
  refine ⟨hD.isOrbifoldForm h (fun t x hx => hx.2.1) ha.isConnection fun q hq => ?_,
    hs _ b hb.1 hbr (fun t ht => ?_) fun t ht => ?_,
    h.equation_ofPath hP (P.isSmooth ha.isConnection) ha⟩
  · rw [add_sub_cancel_left]
    exact (h.readPath_ofPath hq).symm
  · simp [reference, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
  · simp [reference, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]

/-- **Solutions over the orbifold** are solutions over the cobordism, after a gauge
transformation. -/
theorem _root_.SingularInstanton.CobordismData.exists_isInstanton
    (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
    (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀)
    (hQ : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation Q)
    (hQs : F.values.IsSmooth (Q a)) (ha : F.IsSolution Q a) (hx : a ∈ W.between x₁ x₀) :
    ∃ g ∈ F.gaugeGroup, ∃ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
      ∃ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation, ∃ hβ₁ hβ₀,
        x₁ 0 = ⟦⟨toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁), hβ₁⟩⟧ ∧
        x₀ 0 = ⟦⟨toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀), hβ₀⟩⟧ ∧
          c.IsInstanton β₁ β₀ (c.model + ofPath c.complement R
            (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (F.gaugeTransform g a)) := by
  obtain ⟨P, hP, hW⟩ := h.exists_preservesDecay h₁ h₀ hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t (le_of_lt ht) x hx).2) hf₁ hf₀ hS₁ hS₀
  have hs := h.isSolution_congr hQ hP hQs (P.isSmooth ha.isConnection) ha
  obtain ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hβ₁', hβ₀', e₁, e₀, h1⟩ := h.exists_mem_cobordismSections h₁ h₀
    hk₁ hk₀ hf₁ hf₀ (h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1)
    (h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1) hP hW hs hx
  exact ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hβ₁', hβ₀', e₁, e₀, c.isInstanton_ofPath hD h h₁ h₀ hk₁ hk₀ hP
    hβ₁.1 hβ₀.1 (Perturbation.isSolution_gaugeTransform hs hg) h1⟩

end Data

end FurtherProofs.Orbifold
