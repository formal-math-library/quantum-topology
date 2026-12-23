/-
The number of integral values of a winding function on trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ParameterSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Number
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Crossings
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Linearization
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Regular

/-!
# Numbers of integral values

Let the winding function `f` grow from each critical point to another by the flow between them.  On
a trajectory of index one it takes integral values an odd number of times, and once if the signs are
counted.  So the solutions on the cylinder with the condition that `f` is an integer are counted as
the trajectories in the complex.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.number_eq`.
-/

open scoped Manifold ContDiff Real
open Set Filter Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

open Classical in
/-- The signed number of the elements of a set as a sum over finite sets of total sign one. -/
private theorem finsum_eq_mul_signedCount_of_sum {X Y : Type*} {r : X → Prop} {F : X → ℤ}
    {S : Set Y} {R : Y → ℤ → Prop} {T : Y → Finset ℝ} {ε : Y → ℝ → ℤ} {e : X → (_ : Y) × ℝ} {c : ℤ}
    (he : BijOn e {x | r x} {p | p.1 ∈ S ∧ p.2 ∈ T p.1}) (hε : ∀ y ∈ S, ∑ t ∈ T y, ε y t = 1)
    (h : ∀ x, r x → F x ≠ 0 ∧ ∃ σ, (∀ σ', R (e x).1 σ' ↔ σ' = σ) ∧
      F x = c * ε (e x).1 (e x).2 * σ) :
    ∑ᶠ x, (if r x then F x else 0) = c * signedCount S R := by
  let G (y : Y) : ℤ := if h : ∃! σ, R y σ then h.choose else 0
  have h1 (x) (hx : r x) : F x = c * ε (e x).1 (e x).2 * G (e x).1 := by
    obtain ⟨-, σ, hσ, h1⟩ := h x hx
    have h2 : ∃! σ', R (e x).1 σ' := ⟨σ, (hσ σ).2 rfl, fun σ' => (hσ σ').1⟩
    have h3 : G (e x).1 = σ := (dif_pos h2).trans ((hσ _).1 h2.choose_spec.1)
    exact h3.symm ▸ h1
  have h2 : ∑ᶠ x, (if r x then F x else 0) =
      ∑ᶠ p ∈ {p : (_ : Y) × ℝ | p.1 ∈ S ∧ p.2 ∈ T p.1}, c * ε p.1 p.2 * G p.1 := by
    rw [← finsum_mem_eq_of_bijOn (g := fun p => c * ε p.1 p.2 * G p.1) e he fun x hx => h1 x hx,
      finsum_mem_def]
    exact finsum_congr fun x => (indicator_apply {x | r x} F x).symm
  rw [h2]
  by_cases hS : S.Finite
  · have h3 : {p : (_ : Y) × ℝ | p.1 ∈ S ∧ p.2 ∈ T p.1} = ↑(hS.toFinset.sigma T) := by
      ext p
      simp
    refine Eq.trans ?_ (congrArg (c * ·) (if_pos hS).symm)
    rw [h3, finsum_mem_coe_finset, Finset.sum_sigma, finsum_mem_eq_finite_toFinset_sum _ hS,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    change ∑ t ∈ T y, c * ε y t * G y = c * G y
    rw [← Finset.sum_mul, ← Finset.mul_sum, hε y (hS.mem_toFinset.1 hy), mul_one]
  · refine (finsum_mem_eq_zero_of_infinite fun h3 => hS ((h3.image Sigma.fst).subset
      fun y hy => ?_)).trans ((congrArg (c * ·) (if_neg hS)).trans (mul_zero c)).symm
    obtain ⟨t, ht, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hε y hy).trans_ne one_ne_zero)
    obtain ⟨x, hx, h5⟩ := he.surjOn (a := ⟨y, t⟩) ⟨hy, ht⟩
    refine ⟨⟨y, t⟩, ⟨⟨hy, ht⟩, ?_⟩, rfl⟩
    have h6 := h1 x hx
    rw [h5] at h6
    exact h6.symm.trans_ne (h x hx).1

/-- Finite sets are not invariant under translations. -/
private theorem eq_zero_of_forall_add_mem {T : Finset ℝ} {a : ℝ} (hT : T.Nonempty)
    (h : ∀ t ∈ T, t + a ∈ T) : a = 0 := by
  have h1 := T.le_max' _ (h _ (T.max'_mem hT))
  have h2 := T.min'_le _ (h _ (T.min'_mem hT))
  linarith

variable {D : SliceDatum} {f : MonopoleFloer.Field D.Slice → ℝ} {s t : D.CriticalClass}
  {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- The path `z` is a trajectory of index one from the class `s` to the class `t`. -/
private structure IsIndexOne (s t : D.CriticalClass) (x y : MonopoleFloer.Field D.Slice)
    (z : ℝ → MonopoleFloer.Field D.Slice) : Prop where
  left : s.IsRepresentedBy x
  right : t.IsRepresentedBy y
  isFlowLine : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z
  flow_eq : D.flow x y = 1

private theorem IsIndexOne.shift (h : IsIndexOne s t x y z) (a : ℝ) :
    IsIndexOne s t x y fun θ => z (θ + a) :=
  ⟨h.left, h.right, h.isFlowLine.shift h.left.isMonopole.smooth
    h.right.isMonopole.smooth a, h.flow_eq⟩

/-- Trajectories of index one are not constant. -/
private theorem IsIndexOne.exists_ne (h : IsIndexOne s t x y z) :
    ∃ τ, z τ ≠ z 0 := by
  by_contra! h0
  have h1 (l : Filter ℝ) : TendsToField D.frame l z (z 0) :=
    ⟨fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε,
      fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε⟩
  have h2 := h.flow_eq
  rw [TendsToField.eq h.isFlowLine.tendsto_atBot (h1 _),
    TendsToField.eq h.isFlowLine.tendsto_atTop (h1 _),
    flow_self (isSmoothField_slice h.isFlowLine.smooth 0)] at h2
  exact zero_ne_one h2

/-- Trajectories as fields on the cylinder. -/
private theorem IsIndexOne.mem_solutions (h : IsIndexOne s t x y z) (hD : D.IsRegular) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (l : Λ) : (l, D.pathEquiv (0, z)) ∈
      (D.family Λ).solutions (withLimits D.cylinder.toEnd (limits s t)) :=
  have h1 := hD.mem_between (Λ := Λ) (C := fun _ _ => ()) (l := l) h.left h.right h.isFlowLine
  ⟨⟨h1.1, h1.2.1, rfl⟩, (between_eq s t).subset h1.2.2⟩

/-- Trajectories have linearised problems. -/
private theorem IsIndexOne.exists_isLinearization (h : IsIndexOne s t x y z) (hD : D.IsRegular)
    {C : Unit → (ℝ × D.Slice → PairSpace) → ℝ} (hC : D.spinc.theory.IsCondition C) :
    ∃ L, ((D.family Unit).problem C).IsLinearization ((), D.pathEquiv (0, z)) L := by
  have hx := hD.isNondegenerate h.left.isMonopole
  have hy := hD.isNondegenerate h.right.isMonopole
  obtain ⟨L, hL, -⟩ := hasDimension_family (l := ()) hC hx hy
    (isAsymptotic_flowLine h.isFlowLine hx hy)
  exact ⟨L, hL⟩

section

variable {m : ℤ} (hf : D.IsWinding f) (hD : D.IsRegular) (h : IsIndexOne s t x y z)
  (h0 : f (z 0) = m)
  (hr : ((D.family (Unit × ℝ)).problem (windingCondition f)).IsRegularTo
    {u | u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ -2 < u.1.2} 0)

include hf hD h h0 hr

/-- A trajectory on which `f` is an integer at time zero is a regular solution. -/
private theorem IsIndexOne.isRegular : ((D.family (Unit × ℝ)).problem
    (windingCondition f)).IsRegular (((), 0), D.pathEquiv (0, z)) := by
  have hx := hD.isNondegenerate h.left.isMonopole
  have hy := hD.isNondegenerate h.right.isMonopole
  have h1 := hasDimension_family (l := ((), (0 : ℝ))) hf.isCondition hx hy
    (isAsymptotic_flowLine h.isFlowLine hx hy)
  have h2 : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
  rw [h.flow_eq, finrank_prod, finrank_prod, finrank_self, h2] at h1
  have h3 := h.mem_solutions hD ((), (0 : ℝ))
  exact hr.isRegular ⟨⟨h3.1.1, h3.1.2, (windingCondition_eq_zero_iff (by norm_num)).2
    ⟨rfl, m, (congrArg f (slice_pathEquiv 0 z 0)).trans h0⟩⟩, h3.2, by norm_num⟩ h1 le_rfl

/-- The linearised problem without the further parameter. -/
private theorem IsIndexOne.exists_isInvertible :
    ∃ L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × ℝ,
      ((D.family Unit).problem fun _ v => Real.sin (2 * π * f (D.neck.slice v 0))).IsLinearization
        ((), D.pathEquiv (0, z)) L ∧ L.IsInvertible ∧
          ((D.family (Unit × ℝ)).problem (windingCondition f)).IsLinearization
            (((), 0), D.pathEquiv (0, z)) (withParameter L 1) := by
  have h1 := h.isRegular hf hD h0 hr
  refine (h.exists_isLinearization hD (hf.isCondition_sin Unit)).imp fun L hL => ?_
  have h2 := hf.isLinearization h0 hL (isSmoothField_slice h.isFlowLine.smooth 0)
  refine ⟨hL, (isInvertible_withParameter_iff one_ne_zero).1 ?_, h2⟩
  have h3 := h1.choose_spec
  rw [h3.1.eq h2] at h3
  exact h3.2

/-- **The sign of a trajectory** of index one on which `f` is an integer at time zero. -/
private theorem IsIndexOne.exists_sgn_eq {d : D.OrientationData} {o : D.Signs}
    (ho : D.HasOfficialSigns d o) (hi : (o.withParameter (limits s t)).IsInvariant)
    {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)} (hu : u ∈ (D.family (Unit × ℝ)).solutions
      (withLimits D.cylinder.toEnd (limits s t))) (hu0 : u.1 = ((), 0))
    (huz : IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, z))) :
    ((D.family (Unit × ℝ)).problem (windingCondition f)).IsRegular u ∧
      deriv (fun τ => f (z τ)) 0 ≠ 0 ∧ ∃ σ : ℤ, σ ≠ 0 ∧
      (∀ σ', d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
        β.m = 0) s t (unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
          fun τ => blowUp D.frame (z τ)) σ' ↔ σ' = σ) ∧
      (o.withParameter (limits s t)).sgn u (((D.family (Unit × ℝ)).problem
        (windingCondition f)).linearization u) =
          -(lastSign Unit * lastSign ℝ) * (SignType.sign (deriv (fun τ => f (z τ)) 0) : ℤ) * σ := by
  have hx := hD.isNondegenerate h.left.isMonopole
  have hy := hD.isNondegenerate h.right.isMonopole
  obtain ⟨L, hL, h1, h2⟩ := h.exists_isInvertible hf hD h0 hr
  obtain ⟨J, hJ⟩ := exists_isJet_timeDeriv h.isFlowLine hx hy
  obtain ⟨σ, hσ, h3⟩ := ho h.isFlowLine h.left h.right
    ((hD.hasDimension_iff h.left.isGenerator h.right.isGenerator h.isFlowLine).2 h.flow_eq.symm)
      h.exists_ne
  have h10 : SignType.sign (L ((), J)).2 = SignType.sign (deriv (fun τ => f (z τ)) 0) := by
    rw [hf.linearization_apply_timeDeriv h0 hL h.isFlowLine.smooth hJ, sign_mul,
      sign_pos Real.two_pi_pos, one_mul]
  have h4 := (h3 _ L hL h1 J hJ).trans (congrArg (fun a : SignType => -(a : ℤ) * σ) h10)
  have hv := h.mem_solutions hD ()
  have h5 := SpincBundle.Family.fst_comp_eq_fieldOperator hL hv.1.1
  have h6 := sgn_ne_zero (o (limits s t)) hv h5 h1
  have h7 := hi.sgn_eq hf.isCondition (z := (((), 0), D.pathEquiv (0, z))) (w := u)
    (h.mem_solutions hD ((), (0 : ℝ))) hu hu0.symm (D.spinc.theory.equivalence.symm huz)
      (h.isRegular hf hD h0 hr)
  have h8 := (o.sgn_withParameter hv h5 h1 one_pos).trans
    (congrArg (lastSign Unit * lastSign ℝ * ·) h4)
  have h9 := congrArg ((o.withParameter (limits s t)).sgn (Ψ := ℝ × ℝ)
    (((), 0), D.pathEquiv (0, z))) h2.linearization_eq
  rw [h4] at h6
  refine ⟨h7.1, fun h10 => h6 (by simp [h10]), σ, right_ne_zero_of_mul h6, hσ,
    h7.2.symm.trans (h9.trans (h8.trans ?_))⟩
  ring

omit h0 in
/-- **A trajectory of index one takes integral values once**, if the signs are counted. -/
private theorem IsIndexOne.exists_times {d : D.OrientationData} {o : D.Signs}
    (ho : D.HasOfficialSigns d o) (hi : (o.withParameter (limits s t)).IsInvariant)
    (hfl : f y = f x + D.flow x y) (hfx : ∀ m : ℤ, f x ≠ m) :
    ∃ T : Finset ℝ, (∀ τ, τ ∈ T ↔ ∃ m : ℤ, f (z τ) = m) ∧
      ∑ τ ∈ T, ((SignType.sign (deriv (fun τ => f (z τ)) τ) : SignType) : ℤ) = 1 := by
  have hx := h.left.isMonopole.smooth
  have hy := h.right.isMonopole.smooth
  have hs := isSmoothField_slice h.isFlowLine.smooth
  rw [h.flow_eq, Int.cast_one] at hfl
  have h1 : ⌊f y⌋ - ⌊f x⌋ = 1 := by
    rw [hfl, Int.floor_add_one]
    ring
  rw [← h1]
  refine exists_finset_sum_sign_deriv hfx (fun m hm => hfx (m - 1) ?_)
    (hf.tendsto hs hx h.isFlowLine.tendsto_atBot) (hf.tendsto hs hy h.isFlowLine.tendsto_atTop)
    (fun τ => ?_) fun τ ⟨m, hm⟩ => ?_
  · push_cast
    linarith
  · obtain ⟨a, -, ha⟩ := hf.exists_hasDerivAt h.isFlowLine.smooth τ
    exact ha.differentiableAt
  · have h2 := ((h.shift τ).exists_sgn_eq hf hD (m := m) (by rwa [zero_add]) hr ho hi
      ((h.shift τ).mem_solutions hD ((), (0 : ℝ))) rfl (D.spinc.theory.equivalence.refl _)).2.1
    rwa [deriv_comp_add_const (fun θ => f (z θ)) τ 0, zero_add] at h2

end

section Orbits

/-- Gauge transformations keep the integral values. -/
private theorem IsWinding.exists_eq_iff (hf : D.IsWinding f) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (hx : IsSmoothField x) :
    (∃ m : ℤ, f (gaugeField D.isLocalFrameOn D.field g x) = m) ↔ ∃ m : ℤ, f x = m := by
  rw [hf.apply_gaugeField hx hg]
  refine ⟨fun ⟨m, hm⟩ => ⟨m - D.flow x (gaugeField D.isLocalFrameOn D.field g x), ?_⟩,
    fun ⟨m, hm⟩ => ⟨m + D.flow x (gaugeField D.isLocalFrameOn D.field g x), ?_⟩⟩
  · push_cast
    linarith
  · push_cast
    linarith

variable (hD : D.IsRegular) (h : IsIndexOne s t x y z)

include hD in
/-- Each trajectory of the complex is given by a path. -/
private theorem exists_isIndexOne {O : Set (ℝ → BlownUp D.Slice)}
    (hO : O ∈ rigidTrajectories D.isLocalFrameOn D.field D.perturbation s t) : ∃ x y z,
      IsIndexOne s t x y z ∧ unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
        (fun τ => blowUp D.frame (z τ)) = O := by
  obtain ⟨γ, hγ, -, hγ1, rfl⟩ := hO
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := isTrajectory_iff.1 hγ
  have h1 := (hD.hasDimension_iff hx.isGenerator hy.isGenerator hz).1 hγ1
  exact ⟨x, y, z, ⟨hx, hy, hz, h1.symm⟩, rfl⟩

include h

include hD in
/-- Trajectories of index one are counted in the complex. -/
private theorem IsIndexOne.mem_rigidTrajectories :
    unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (fun τ => blowUp D.frame (z τ)) ∈
      rigidTrajectories D.isLocalFrameOn D.field D.perturbation s t := by
  obtain ⟨τ, hτ⟩ := h.exists_ne
  exact ⟨_, isTrajectory_iff.2 ⟨_, _, _, h.left, h.right, h.isFlowLine, rfl⟩, fun hc =>
      hτ ((isConstantModuloGauge_blowUp_iff D.contMDiff_field D.field_ne_zero D.isTame
        h.isFlowLine h.left.isMonopole.spinor_ne_zero).1 hc τ),
    (hD.hasDimension_iff h.left.isGenerator h.right.isGenerator h.isFlowLine).2 h.flow_eq.symm, rfl⟩

/-- Paths give the same trajectory of the complex if they differ by a translation. -/
private theorem IsIndexOne.unparametrisedOrbit_eq_iff {x' y' : MonopoleFloer.Field D.Slice}
    {z' : ℝ → MonopoleFloer.Field D.Slice} (h' : IsIndexOne s t x' y' z') :
    unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (fun τ => blowUp D.frame (z τ)) =
        unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
          (fun τ => blowUp D.frame (z' τ)) ↔
      ∃ a, IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, fun τ => z (τ + a)))
        (D.pathEquiv (0, z')) := by
  refine (unparametrisedOrbit_blowUp_eq_iff D.contMDiff_field D.field_ne_zero D.isTame
    h.isFlowLine h.left.isMonopole.spinor_ne_zero h'.isFlowLine
      h'.left.isMonopole.spinor_ne_zero).trans (exists_congr fun a => ?_)
  rw [D.isGaugeEquivalent_pathEquiv_iff]
  simp only [eq_comm]

/-- Translates of a path give the same trajectory of the complex. -/
private theorem IsIndexOne.unparametrisedOrbit_shift (a : ℝ) :
    unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (fun τ => blowUp D.frame (z τ)) =
      unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
        fun τ => blowUp D.frame (z (τ + a)) :=
  (h.unparametrisedOrbit_eq_iff (h.shift a)).2 ⟨a, D.spinc.theory.equivalence.refl _⟩

/-- Different times of a trajectory at which `f` is an integer give different solutions. -/
private theorem IsIndexOne.eq_of_isGaugeEquivalent (hf : D.IsWinding f) {T : Finset ℝ}
    (hT : ∀ τ, τ ∈ T ↔ ∃ m : ℤ, f (z τ) = m) {a b : ℝ} (ha : a ∈ T)
    (hab : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, fun τ => z (τ + a)))
      (D.pathEquiv (0, fun τ => z (τ + b)))) : a = b := by
  obtain ⟨g, hg, h1⟩ := D.isGaugeEquivalent_pathEquiv_iff.1 hab
  have h2 : b - a = 0 := eq_zero_of_forall_add_mem ⟨a, ha⟩ fun τ hτ => (hT _).2 <| by
    have h3 := h1 (τ - a)
    rw [sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] at h3
    rw [← h3]
    exact (hf.exists_eq_iff hg (isSmoothField_slice h.isFlowLine.smooth τ)).2 ((hT τ).1 hτ)
  linarith

end Orbits

/-- Regular solutions with a parameter near zero are trajectories of index one on which `f` is an
integer at time zero. -/
private theorem IsWinding.exists_isIndexOne_of_isRegular (hf : D.IsWinding f) (hD : D.IsRegular)
    {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)}
    (hu : ((D.family (Unit × ℝ)).problem (windingCondition f)).IsSolution u)
    (hu' : u.2 ∈ withLimits D.cylinder.toEnd (limits s t)) (hl : -2 < u.1.2)
    (hr : ((D.family (Unit × ℝ)).problem (windingCondition f)).IsRegular u) :
    u.1 = ((), 0) ∧ ∃ x y z, IsIndexOne s t x y z ∧
      IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, z)) ∧ ∃ m : ℤ, f (z 0) = m := by
  obtain ⟨x, y, z, hx, hy, hz, huz⟩ := hD.exists_isFlowLine (a := s) (b := t) hu.isField
    hu.equation_eq_zero ((between_eq s t).superset hu')
  obtain ⟨h1, h2, h3⟩ := hf.eq_zero hu hl hr.hasDimension (hD.isNondegenerate hx.isMonopole)
    (hD.isNondegenerate hy.isMonopole) hz huz
  exact ⟨h1, x, y, z, ⟨hx, hy, hz, h2⟩, huz, h3⟩

/-- **The integral values on trajectories** are counted as in the complex, up to a sign. -/
theorem IsWinding.number_eq (hf : D.IsWinding f) (hD : D.IsRegular)
    (hfl : ∀ {x y : MonopoleFloer.Field D.Slice},
      D.IsGenerator x → D.IsGenerator y → f y = f x + D.flow x y)
    (hf0 : ∀ {x : MonopoleFloer.Field D.Slice}, D.IsGenerator x → ∀ m : ℤ, f x ≠ m)
    (hr : ((D.family (Unit × ℝ)).problem (windingCondition f)).IsRegularTo
      {u | u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ -2 < u.1.2} 0)
    {d : D.OrientationData} {o : D.Signs} (ho : D.HasOfficialSigns d o)
    (hi : (o.withParameter (limits s t)).IsInvariant) {U : Set (Unit × ℝ)} (hU0 : ((), 0) ∈ U)
    (hU : ∀ l ∈ U, -2 < l.2) : ((D.family (Unit × ℝ)).problem (windingCondition f)).number
      {u | u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ u.1 ∈ U}
        (o.withParameter (limits s t)).sgn =
          -(lastSign Unit * lastSign ℝ) * integralRigid d s t := by
  classical
  let P := (D.family (Unit × ℝ)).problem (windingCondition f)
  let K := {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace) |
    u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ u.1 ∈ U}
  let S := rigidTrajectories D.isLocalFrameOn D.field D.perturbation s t
  have hE := D.spinc.theory.equivalence
  choose! x y z hz hzO using fun O (hO : O ∈ S) => exists_isIndexOne hD hO
  choose! T hT hT1 using fun O (hO : O ∈ S) => (hz O hO).exists_times hf hD hr ho hi
    (hfl (hz O hO).left.isGenerator (hz O hO).right.isGenerator) (hf0 (hz O hO).left.isGenerator)
  have h1 (q : Quotient (P.setoid K)) (hq : P.IsRegular q.out.1) : q.out.1.1 = ((), 0) ∧
      ∃ p : (_ : Set (ℝ → BlownUp D.Slice)) × ℝ, (p.1 ∈ S ∧ p.2 ∈ T p.1) ∧
        IsGaugeEquivalent D.metric.cylinder q.out.1.2
          (D.pathEquiv (0, fun θ => z p.1 (θ + p.2))) := by
    obtain ⟨h0, x', y', z', h, hqz, h1⟩ := hf.exists_isIndexOne_of_isRegular hD q.out.2.1
      q.out.2.2.1 (hU _ q.out.2.2.2) hq
    have hO := h.mem_rigidTrajectories hD
    obtain ⟨a, ha⟩ := ((hz _ hO).unparametrisedOrbit_eq_iff h).1 (hzO _ hO)
    refine ⟨h0, ⟨_, a⟩, ⟨hO, (hT _ hO a).2 ?_⟩, hE.trans hqz (hE.symm ha)⟩
    obtain ⟨g, hg, h2⟩ := D.isGaugeEquivalent_pathEquiv_iff.1 ha
    rw [← h2 0, zero_add] at h1
    exact (hf.exists_eq_iff hg (isSmoothField_slice (hz _ hO).isFlowLine.smooth a)).1 h1
  choose! hq0 e he heq using h1
  have h2 (q : Quotient (P.setoid K)) (hq : q.out.1.1 = ((), 0)) {O} (hO : O ∈ S) {τ} (hτ : τ ∈ T O)
      (h : IsGaugeEquivalent D.metric.cylinder q.out.1.2 (D.pathEquiv (0, fun θ => z O (θ + τ)))) :=
    ((hz O hO).shift τ).exists_sgn_eq hf hD (m := ((hT O hO τ).1 hτ).choose)
      ((congrArg (fun a => f (z O a)) (zero_add τ)).trans ((hT O hO τ).1 hτ).choose_spec) hr ho hi
        ⟨⟨q.out.2.1.isField, q.out.2.1.equation_eq_zero, rfl⟩, q.out.2.2.1⟩ hq h
  have h3 : BijOn e {q : Quotient (P.setoid K) | P.IsRegular q.out.1}
      {p | p.1 ∈ S ∧ p.2 ∈ T p.1} := by
    refine ⟨he, fun q hq q' hq' h => Quotient.out_equiv_out.1 ⟨(hq0 q hq).trans (hq0 q' hq').symm,
      hE.trans (heq q hq) (hE.symm (h ▸ heq q' hq'))⟩, fun ⟨O, τ⟩ ⟨hO, hτ⟩ => ?_⟩
    have h3 := (hz O hO).shift τ
    have h4 := h3.mem_solutions hD ((), (0 : ℝ))
    obtain ⟨m, hm⟩ := (hT O hO τ).1 hτ
    have h5 : (((), 0), D.pathEquiv (0, fun θ => z O (θ + τ))) ∈ P.solutions K :=
      ⟨⟨h4.1.1, h4.1.2, (windingCondition_eq_zero_iff (by norm_num)).2 ⟨rfl, m,
        (congrArg f ((slice_pathEquiv 0 (fun θ => z O (θ + τ)) 0).trans
          (congrArg (z O) (zero_add τ)))).trans hm⟩⟩,
          h4.2, hU0⟩
    let q : Quotient (P.setoid K) := ⟦⟨_, h5⟩⟧
    have h6 := Quotient.mk_out (s := P.setoid K) ⟨_, h5⟩
    have h7 := (h2 q h6.1 hO hτ h6.2).1
    have h8 := hE.trans (hE.symm h6.2) (heq q h7)
    have h9 := he q h7
    refine ⟨q, h7, ?_⟩
    generalize e q = p at h8 h9
    have h10 := (hz _ h9.1).shift p.2
    obtain rfl : O = p.1 := (hzO O hO).symm.trans (((hz O hO).unparametrisedOrbit_shift τ).trans
      (((h3.unparametrisedOrbit_eq_iff h10).2 ⟨0, by simp only [add_zero]; exact h8⟩).trans
        (((hz _ h9.1).unparametrisedOrbit_shift p.2).symm.trans (hzO _ h9.1))))
    exact Sigma.ext rfl (heq_of_eq
      ((hz _ hO).eq_of_isGaugeEquivalent hf (hT _ hO) hτ h8).symm)
  have h4 (O : Set (ℝ → BlownUp D.Slice)) (τ : ℝ) : deriv (fun θ => f (z O (θ + τ))) 0 =
      deriv (fun θ => f (z O θ)) τ := by
    rw [deriv_comp_add_const (fun θ => f (z O θ)) τ 0, zero_add]
  rw [integralRigid_eq_signedCount]
  refine finsum_eq_mul_signedCount_of_sum h3 hT1 fun q hq => ?_
  obtain ⟨hO, hτ⟩ := he q hq
  obtain ⟨-, h5, σ, h6, hσ, h7⟩ := h2 q (hq0 q hq) hO hτ (heq q hq)
  rw [h4] at h5 h7
  rw [← (hz _ hO).unparametrisedOrbit_shift, hzO _ hO] at hσ
  have h8 : lastSign Unit * lastSign ℝ ≠ 0 := by
    rcases lastSign_eq Unit with h | h <;> rcases lastSign_eq ℝ with h' | h' <;> simp [h, h']
  have h9 : ((SignType.sign (deriv (fun θ => f (z (e q).1 θ)) (e q).2) : SignType) : ℤ) ≠ 0 := by
    rcases lt_or_gt_of_ne h5 with h | h <;> simp [h]
  exact ⟨h7.trans_ne (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h8) h9) h6), σ, hσ, h7⟩

end FurtherProofs.MonopoleKnot.SliceDatum
