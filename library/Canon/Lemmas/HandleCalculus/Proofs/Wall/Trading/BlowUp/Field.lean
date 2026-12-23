/-
The field on a blown-up manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Sum
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The field on a blown-up manifold

Over the chart of a blow-up the field is blended with the model field, whose lifts to the two
charts of the blow-up agree on their overlap.  So there is a smooth field upstairs which covers
the blended field off the exceptional sphere and is the model lift near it.

## Main definitions

* `HandleCalculus.Wall.BlowUp.weight`: the weight of the model field.
* `HandleCalculus.Wall.BlowUp.IsBlowUpField`: a field upstairs covering the blended field.

## Main results

* `HandleCalculus.Wall.BlowUp.exists_blowUpField`: the field.
-/

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall.BlowUp

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight of the model field: `1` up to squared radius eight, `0` from nine. -/
def weight (q : C2) : ℝ := Real.smoothTransition (9 - rad q)

/-- The weight lies between zero and one. -/
theorem weight_mem (q : C2) : 0 ≤ weight q ∧ weight q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight is one near the origin. -/
theorem weight_eq_one {q : C2} (h : rad q ≤ 8) : weight q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The weight vanishes far from the origin. -/
theorem weight_eq_zero {q : C2} (h : 9 ≤ rad q) : weight q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The squared radius is continuous. -/
theorem continuous_rad : Continuous rad :=
  (contDiff_normSq.continuous.comp continuous_fst).add
    (contDiff_normSq.continuous.comp continuous_snd)

/-- The weight is smooth. -/
theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_normSq.comp contDiff_fst).add (contDiff_normSq.comp contDiff_snd)))

/-- Points of squared radius below nine are in the domain where the chart is affine. -/
theorem norm_lt_of_rad_lt {q : C2} (h : rad q < 9) : ‖q‖ < 4 := by
  rw [rad, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  rw [Prod.norm_def, max_lt_iff]
  constructor <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]

/-- The two collapses are smooth. -/
theorem contDiff_collapse : ContDiff ℝ ∞ collapseA ∧ ContDiff ℝ ∞ collapseB :=
  ⟨(contDiff_fst.mul contDiff_snd).prodMk contDiff_snd,
    contDiff_snd.prodMk (contDiff_fst.mul contDiff_snd)⟩

/-- Off the exceptional line the collapses do not meet the origin. -/
theorem collapse_ne_zero {q : C2} (h : q.2 ≠ 0) : collapseA q ≠ 0 ∧ collapseB q ≠ 0 :=
  ⟨fun e => h (Prod.ext_iff.1 e).2, fun e => h (Prod.ext_iff.1 e).1⟩

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
  {Ψ : C2 → M} {π : P → M} {bA bB : C2 → P}

/-- A field upstairs which covers the blend of the field with the model field and is the model
lift where the weight is one. -/
structure IsBlowUpField (X : M → E4) (Ψ : C2 → M) (π : P → M) (bA bB : C2 → P) (Y : P → E4) :
    Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) P))
  /-- Off the chart it covers the old field. -/
  push_off : ∀ p, π p ∉ Ψ '' {q | rad q < 9} → differential (𝓡 4) (𝓡 4) π p (Y p) = X (π p)
  /-- In the chart it covers the blend. -/
  push_chart : ∀ p q, q ≠ 0 → π p = Ψ q → differential (𝓡 4) (𝓡 4) π p (Y p) =
    (1 - weight q) • X (Ψ q) + weight q • differential 𝓘(ℝ, C2) (𝓡 4) Ψ q (field q)
  /-- Where the weight is one it is the first lift. -/
  liftB : ∀ q, rad (collapseB q) ≤ 8 → Y (bB q) = mfderiv 𝓘(ℝ, C2) (𝓡 4) bB q (liftB q)
  /-- Where the weight is one it is the second lift. -/
  liftA : ∀ q, rad (collapseA q) ≤ 8 → Y (bA q) = mfderiv 𝓘(ℝ, C2) (𝓡 4) bA q (liftA q)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ P] in
/-- A vector pushed through a chart of the blow-up and collapsed is pushed through the chart
below. -/
theorem push_collapse (hπ : ContMDiff (𝓡 4) (𝓡 4) ∞ π)
    (hΨ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ) {b c : C2 → C2} {β : C2 → P}
    (hβ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ β) (hc : ContDiff ℝ ∞ c)
    (hcomm : ∀ q, π (β q) = Ψ (c q)) (q v : C2) (hb : fderiv ℝ c q v = b (c q)) :
    differential (𝓡 4) (𝓡 4) π (β q) (mfderiv 𝓘(ℝ, C2) (𝓡 4) β q v) =
      (mfderiv 𝓘(ℝ, C2) (𝓡 4) Ψ (c q) (b (c q)) : E4) := by
  have h1 := mfderiv_comp q (hπ.mdifferentiableAt (x := β q) (by simp))
    ((hβ q).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp q ((hΨ (c q)).mdifferentiableAt (by simp))
    (hc.contMDiff.mdifferentiableAt (x := q) (by simp))
  rw [show π ∘ β = Ψ ∘ c from funext hcomm, h2, mfderiv_eq_fderiv] at h1
  exact (DFunLike.congr_fun h1 v).symm.trans (congrArg (mfderiv 𝓘(ℝ, C2) (𝓡 4) Ψ (c q)) hb)

omit [IsManifold (𝓡 4) ∞ M] in
/-- The field pushed through a local diffeomorphism of `ℂ × ℂ` is smooth. -/
theorem contMDiffAt_chartPush {β : C2 → P} (hβ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ β)
    (hβi : Injective β) {v : C2 → C2} (hv : ContDiff ℝ ∞ v) {p : P} (hp : p ∈ range β) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,
      mfderiv 𝓘(ℝ, C2) (𝓡 4) β (invFun β x) (v (invFun β x))⟩ : TangentBundle (𝓡 4) P)) p := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨Φ, hq, hΦ⟩ := hβ q
  have h1 : ContMDiff 𝓘(ℝ, C2) (𝓡 4).tangent ∞ fun x : C2 =>
      (tangentMap 𝓘(ℝ, C2) (𝓡 4) β ⟨x, v x⟩) :=
    (hβ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
      (contMDiff_vectorSpace_iff_contDiff.2 hv)
  have hev : invFun β =ᶠ[𝓝 (β q)] Φ.symm := by
    filter_upwards [Φ.open_target.mem_nhds ((hΦ hq).symm ▸ Φ.map_source hq)] with x hx
    refine hβi ((invFun_eq ⟨Φ.symm x, ?_⟩).trans ?_)
    · exact (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
    · exact ((hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)).symm
  have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, C2) ∞ (invFun β) (β q) :=
    (Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds ((hΦ hq).symm ▸ Φ.map_source hq))).congr_of_eventuallyEq hev
  refine ((h1.contMDiffAt).comp (β q) h2).congr_of_eventuallyEq ?_
  filter_upwards [hev, Φ.open_target.mem_nhds ((hΦ hq).symm ▸ Φ.map_source hq)] with x he hx
  refine Bundle.TotalSpace.ext ?_ HEq.rfl
  show x = β (invFun β x)
  rw [he]
  exact ((hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)).symm

omit [IsManifold (𝓡 4) ∞ M] in
/-- The lifts of the model field to the two charts agree where they overlap. -/
theorem push_liftB_eq_push_liftA (hΨ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ)
    (hΨi : Injective Ψ) (hbl : IsBlowUpAt Ψ π bA bB) (a b : C2) (hab : bA a = bB b) :
    (mfderiv 𝓘(ℝ, C2) (𝓡 4) bB b (liftB b) : E4) =
      mfderiv 𝓘(ℝ, C2) (𝓡 4) bA a (liftA a) := by
  set O : Set C2 := bA ⁻¹' range bB
  have hO : IsOpen O := hbl.localB.isOpen_range.preimage hbl.localA.contMDiff.continuous
  let V : ∀ x : P, TangentSpace (𝓡 4) x := fun x =>
    mfderiv 𝓘(ℝ, C2) (𝓡 4) bB (invFun bB x) (liftB (invFun bB x))
  let W : C2 → C2 := VectorField.mpullback 𝓘(ℝ, C2) (𝓡 4) bA V
  have hbij : ∀ x, Bijective (mfderiv 𝓘(ℝ, C2) (𝓡 4) bA x) := fun x =>
    ((hbl.localA x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hinv : ∀ x, (mfderiv 𝓘(ℝ, C2) (𝓡 4) bA x).IsInvertible := fun x =>
    Manifold.isInvertible_mfderiv_of_bijective (hbij x)
  have hW : ContinuousOn W O := fun x hx => by
    have h := ContMDiffAt.mpullback_vectorField_preimage (V := V) (m := ∞) (n := ∞)
      (contMDiffAt_chartPush hbl.localB hbl.injB contDiff_liftB hx)
      (hbl.localA.contMDiff.contMDiffAt (x := x)) (hinv x) le_rfl
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 h).continuousAt.continuousWithinAt
  have happ : ∀ x, mfderiv 𝓘(ℝ, C2) (𝓡 4) bA x (W x) = V (bA x) := fun x =>
    ContinuousLinearMap.IsInvertible.self_apply_inverse (hinv x) _
  have heq : ∀ x ∈ O, x.2 ≠ 0 → W x = liftA x := fun x ⟨y, hy⟩ h0 => by
    refine (hbij x).1 ((happ x).trans ?_)
    have hyi : invFun bB (bA x) = y := by rw [← hy, leftInverse_invFun hbl.injB y]
    show mfderiv 𝓘(ℝ, C2) (𝓡 4) bB (invFun bB (bA x)) (liftB (invFun bB (bA x))) = _
    rw [hyi]
    have hxy : collapseA x = collapseB y :=
      hΨi (((hbl.commA x).symm.trans (congrArg π hy.symm)).trans (hbl.commB y))
    have hy0 : y.2 ≠ 0 := fun h => (collapse_ne_zero h0).1 (hxy.trans (Prod.ext (by
      simp [collapseB, h]) (by simp [collapseB, h])))
    have hne : π (bA x) ≠ Ψ 0 := fun e =>
      (collapse_ne_zero h0).1 (hΨi ((hbl.commA x).symm.trans e))
    refine (bijective_differential (hbl.localOff _ hne) (by simp)).1 ?_
    have h1 := push_collapse hbl.contMDiff hΨ hbl.localB contDiff_collapse.2 hbl.commB y
      (liftB y) (fderiv_collapseB_liftB hy0)
    have h2 := push_collapse hbl.contMDiff hΨ hbl.localA contDiff_collapse.1 hbl.commA x
      (liftA x) (fderiv_collapseA_liftA h0)
    rw [hy, ← hxy] at h1
    exact h1.trans h2.symm
  have ha : a ∈ O := ⟨b, hab.symm⟩
  have hWa : W a = liftA a := by
    have hc : ContinuousAt W a := (hW a ha).continuousAt (hO.mem_nhds ha)
    have hu : Tendsto (fun n : ℕ => ((a.1, a.2 + ((1 / (n + 1) : ℝ) : ℂ)) : C2)) atTop (𝓝 a) := by
      have h := ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).const_add a.2
      simpa using (tendsto_const_nhds (x := a.1)).prodMk_nhds h
    refine tendsto_nhds_unique (hc.tendsto.comp hu)
      ((contDiff_liftA.continuous.tendsto a).comp hu |>.congr' ?_)
    have hne : ∀ᶠ n : ℕ in atTop, a.2 + ((1 / (n + 1) : ℝ) : ℂ) ≠ 0 := by
      rcases eq_or_ne a.2 0 with h | h
      · exact Eventually.of_forall fun n => by
          rw [h, zero_add, Complex.ofReal_ne_zero]
          positivity
      · exact ((continuous_snd.tendsto a).comp hu).eventually_ne h
    filter_upwards [hu.eventually (hO.mem_nhds ha), hne] with n hn hn0
    exact (heq _ hn hn0).symm
  rw [← hWa, happ a]
  show _ = mfderiv 𝓘(ℝ, C2) (𝓡 4) bB (invFun bB (bA a)) (liftB (invFun bB (bA a)))
  rw [hab, leftInverse_invFun hbl.injB b]

open scoped Classical in
/-- **The field on a blown-up manifold**: it covers the blend of the field with the model field,
and is the model lift where the weight is one. -/
theorem exists_blowUpField [T2Space M] {X : M → E4}
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hΨ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ) (hΨi : Injective Ψ)
    (hbl : IsBlowUpAt Ψ π bA bB) :
    ∃ Y : P → E4, IsBlowUpField X Ψ π bA bB Y := by
  set wt : M → ℝ := extend Ψ weight 0
  have hwtΨ : ∀ q, wt (Ψ q) = weight q := fun q => hΨi.extend_apply _ _ q
  have hwt0 : ∀ x, x ∉ Ψ '' {q | rad q < 9} → wt x = 0 := fun x hx => by
    by_cases h : ∃ q, Ψ q = x
    · obtain ⟨q, rfl⟩ := h
      rw [hwtΨ]
      exact weight_eq_zero (not_lt.1 fun h' => hx ⟨q, h', rfl⟩)
    · exact extend_apply' _ _ _ h
  set K : Set M := Ψ '' {q | rad q ≤ 9}
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ hΨ.contMDiff.continuous).isClosed
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_rad continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : C2)) (r := 3)).subset fun q (hq : rad q ≤ 9) => ?_)
    rw [rad, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  have hwtK : ∀ x, x ∉ K → wt x = 0 := fun x hx => hwt0 x fun ⟨q, hq, e⟩ =>
    hx ⟨q, le_of_lt (show rad q < 9 from hq), e⟩
  have hwts : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ wt := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨q, -, rfl⟩ := hx
      obtain ⟨Φ, hq, hΦ⟩ := hΨ q
      have ht : Φ.target ∈ 𝓝 (Ψ q) := Φ.open_target.mem_nhds ((hΦ hq).symm ▸ Φ.map_source hq)
      refine ((contDiff_weight.contMDiff.contMDiffAt).comp (Ψ q)
        (Φ.contMDiffOn_invFun.contMDiffAt ht)).congr_of_eventuallyEq ?_
      filter_upwards [ht] with y hy
      have e : Ψ (Φ.symm y) = y := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
      conv_lhs => rw [← e, hwtΨ]
      rfl
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hwtK)
  let VB : P → E4 := fun x =>
    mfderiv 𝓘(ℝ, C2) (𝓡 4) bB (invFun bB x) (liftB (invFun bB x))
  let VA : P → E4 := fun x =>
    mfderiv 𝓘(ℝ, C2) (𝓡 4) bA (invFun bA x) (liftA (invFun bA x))
  let L : P → E4 := fun x => if x ∈ range bB then VB x else VA x
  have hLB : ∀ q, L (bB q) = mfderiv 𝓘(ℝ, C2) (𝓡 4) bB q (liftB q) := fun q => by
    refine (if_pos (mem_range_self q)).trans ?_
    simp only [VB]
    rw [leftInverse_invFun hbl.injB q]
  have hLA : ∀ q, L (bA q) = mfderiv 𝓘(ℝ, C2) (𝓡 4) bA q (liftA q) := fun q => by
    by_cases h : bA q ∈ range bB
    · obtain ⟨b, hb⟩ := h
      rw [← hb, hLB]
      exact push_liftB_eq_push_liftA hΨ hΨi hbl q b hb.symm
    · refine (if_neg h).trans ?_
      simp only [VA]
      rw [leftInverse_invFun hbl.injA q]
  have hLs : ∀ p, π p ∈ range Ψ →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, L x⟩ : TangentBundle (𝓡 4) P)) p := by
    intro p hp
    rcases hbl.cover hp with h | h
    · refine (contMDiffAt_chartPush hbl.localA hbl.injA contDiff_liftA h).congr_of_eventuallyEq ?_
      filter_upwards [hbl.localA.isOpen_range.mem_nhds h] with x ⟨a, ha⟩
      subst ha
      rw [hLA, leftInverse_invFun hbl.injA a]
    · refine (contMDiffAt_chartPush hbl.localB hbl.injB contDiff_liftB h).congr_of_eventuallyEq ?_
      filter_upwards [hbl.localB.isOpen_range.mem_nhds h] with x ⟨a, ha⟩
      subst ha
      rw [hLB, leftInverse_invFun hbl.injB a]
  let P1 : P → E4 := fun p => VectorField.mpullback (𝓡 4) (𝓡 4) π X p
  have hP1 : ∀ p, π p ≠ Ψ 0 → differential (𝓡 4) (𝓡 4) π p (P1 p) = X (π p) := fun p hp =>
    ContinuousLinearMap.IsInvertible.self_apply_inverse
      (Manifold.isInvertible_mfderiv_of_bijective (I := 𝓡 4) (I' := 𝓡 4)
        ((hbl.localOff p hp).mfderivToContinuousLinearEquiv (by simp)).bijective) _
  have hπc : Continuous π := hbl.contMDiff.continuous
  have hwtπ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p => wt (π p) := hwts.comp hbl.contMDiff
  let Y : P → E4 := fun p => (1 - wt (π p)) • P1 p + wt (π p) • L p
  have hzero : ∀ {F : P → E4} {p : P}, (∀ᶠ x in 𝓝 p, F x = 0) →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, F x⟩ : TangentBundle (𝓡 4) P)) p :=
    fun {F p} h => (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 4) (M := P))).contMDiffAt
      |>.congr_of_eventuallyEq (h.mono fun x hx => Bundle.TotalSpace.ext rfl (heq_of_eq hx))
  have hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) P) := by
    intro p
    refine ContMDiffAt.add_section (V := TangentSpace (𝓡 4) (M := P)) ?_ ?_
    · by_cases hp : π p = Ψ 0
      · refine hzero ?_
        have h8 : Ψ '' {q | rad q < 8} ∈ 𝓝 (π p) := hp ▸ (hΨ.isOpenMap _
          (isOpen_lt continuous_rad continuous_const)).mem_nhds ⟨0, by simp [rad], rfl⟩
        filter_upwards [hπc.continuousAt.preimage_mem_nhds h8] with x ⟨q, hq, e⟩
        rw [← e, hwtΨ, weight_eq_one (le_of_lt (show rad q < 8 from hq)), sub_self, zero_smul]
      · exact ((contMDiffAt_const.sub (hwtπ p)).smul_section
          (ContMDiffAt.mpullback_vectorField_preimage (V := fun x : M => X x) (m := ∞) (n := ∞)
            (hX (π p)) (hbl.contMDiff p)
            (Manifold.isInvertible_mfderiv_of_bijective (I := 𝓡 4) (I' := 𝓡 4)
              ((hbl.localOff p hp).mfderivToContinuousLinearEquiv (by simp)).bijective) le_rfl))
    · by_cases hp : π p ∈ range Ψ
      · exact (hwtπ p).smul_section (hLs p hp)
      · refine hzero ?_
        filter_upwards [hπc.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds
          fun ⟨q, _, e⟩ => hp ⟨q, e⟩)] with x hx
        rw [hwtK _ hx, zero_smul]
  refine ⟨Y, hY, fun p hp => ?_, fun p q hq e => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have hne : π p ≠ Ψ 0 := fun e => hp ⟨0, by simp [rad], e.symm⟩
    simp only [Y, hwt0 _ hp, sub_zero, one_smul, zero_smul, add_zero]
    exact hP1 p hne
  · have hne : π p ≠ Ψ 0 := fun e' => hq (hΨi (e.symm.trans e'))
    have hL : differential (𝓡 4) (𝓡 4) π p (L p) =
        differential 𝓘(ℝ, C2) (𝓡 4) Ψ q (field q) := by
      rcases hbl.cover (show π p ∈ range Ψ from ⟨q, e.symm⟩) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have hc : collapseA a = q := hΨi ((hbl.commA a).symm.trans e)
        have ha : a.2 ≠ 0 := fun h => hq (hc ▸ Prod.ext (by simp [collapseA, h]) h)
        rw [hLA, push_collapse hbl.contMDiff hΨ hbl.localA contDiff_collapse.1 hbl.commA a
          (liftA a) (fderiv_collapseA_liftA ha), hc]
        rfl
      · have hc : collapseB a = q := hΨi ((hbl.commB a).symm.trans e)
        have ha : a.2 ≠ 0 := fun h =>
          hq (hc ▸ Prod.ext (by simp [collapseB, h]) (by simp [collapseB, h]))
        rw [hLB, push_collapse hbl.contMDiff hΨ hbl.localB contDiff_collapse.2 hbl.commB a
          (liftB a) (fderiv_collapseB_liftB ha), hc]
        rfl
    simp only [Y]
    rw [map_add, map_smul, map_smul, hP1 p hne, hL, e, hwtΨ]
  · simp only [Y]
    rw [hbl.commB, hwtΨ, weight_eq_one hq, sub_self, zero_smul, zero_add, one_smul, hLB]
  · simp only [Y]
    rw [hbl.commA, hwtΨ, weight_eq_one hq, sub_self, zero_smul, zero_add, one_smul, hLA]

end HandleCalculus.Wall.BlowUp

end
