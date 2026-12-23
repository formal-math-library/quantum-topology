/-
Two balls of a three-manifold are joined by a neck.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Neck
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Necks exist

Two disjoint balls of an oriented three-manifold, one in a positive and one in a negative
parametrisation, are joined by a neck: the manifold without the centres is glued to a shell in
three-space, the outer half of the shell to the one punctured ball and the inner half to the other.

## Main results

* `FurtherNotions.KnotFloer.exists_isNeck`.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

universe u

variable {M : Type u} {b : Bool → EuclideanSpace ℝ (Fin 3) → M}

/-- Two disjoint balls have different points. -/
theorem eq_of_ball_eq (hinj : ∀ j, InjOn (b j) (ball 0 1))
    (hdis : Disjoint (b true '' ball 0 1) (b false '' ball 0 1)) {j j' : Bool}
    {y y' : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ball 0 1) (hy' : y' ∈ ball 0 1)
    (e : b j y = b j' y') : j = j' ∧ y = y' := by
  rcases j with _ | _ <;> rcases j' with _ | _
  · exact ⟨rfl, hinj _ hy hy' e⟩
  · exact (disjoint_left.1 hdis ⟨y', hy', e.symm⟩ ⟨y, hy, rfl⟩).elim
  · exact (disjoint_left.1 hdis ⟨y, hy, e⟩ ⟨y', hy', rfl⟩).elim
  · exact ⟨rfl, hinj _ hy hy' e⟩

/-- On which side of a number a real number lies is locally constant. -/
private theorem eventually_decide_lt {s t : ℝ} (h : t ≠ s) :
    ∀ᶠ u in 𝓝 t, decide (s < u) = decide (s < t) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [Iio_mem_nhds h] with u hu
    simp [h.not_gt, not_lt_of_gt (mem_Iio.1 hu)]
  · filter_upwards [Ioi_mem_nhds h] with u hu
    simp [h, mem_Ioi.1 hu]

/-- The shell about the unit sphere, mapped to two balls in polar coordinates: the distance from the
unit sphere becomes the distance from the centre of the first ball outside of the unit sphere, of
the second inside. -/
private def shellMap (b : Bool → EuclideanSpace ℝ (Fin 3) → M) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  b (decide (1 < ‖y‖)) (|‖y‖ - 1| • ‖y‖⁻¹ • y)

/-- The map of the shell in polar coordinates. -/
private theorem shellMap_radial {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : -1 < p.1) :
    shellMap b (Manifold.radial p) =
      b (decide (0 < p.1)) (|p.1| • (p.2 : EuclideanSpace ℝ (Fin 3))) := by
  rw [shellMap, Manifold.norm_radial hp, Manifold.radial, inv_smul_smul₀ (by linarith)]
  simp

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map of the shell is smooth off the unit sphere. -/
private theorem contMDiffAt_shellMap (hb : ∀ j, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (b j) (ball 0 1))
    {y : EuclideanSpace ℝ (Fin 3)} (h0 : y ≠ 0) (h1 : ‖y‖ ≠ 1) (h2 : ‖y‖ < 2) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (shellMap b) y := by
  have hn := contDiffAt_norm ℝ (n := ∞) h0
  have hn0 := norm_pos_iff.2 h0
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z : EuclideanSpace ℝ (Fin 3) =>
      |‖z‖ - 1| • ‖z‖⁻¹ • z) y :=
    (((contDiffAt_abs (sub_ne_zero.2 h1)).comp y (hn.sub contDiffAt_const)).smul
      ((hn.inv hn0.ne').smul contDiffAt_id)).contMDiffAt
  have hy : |‖y‖ - 1| • ‖y‖⁻¹ • y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne',
      mul_one, norm_abs_eq_norm, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine (((hb (decide (1 < ‖y‖))).contMDiffAt (isOpen_ball.mem_nhds hy)).comp y
    hc).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (eventually_decide_lt h1)] with z hz
  rw [shellMap, hz, comp_apply]

/-- The map of the shell turns the orientation of three-space to that of the manifold, if the first
ball is in a negative and the second in a positive parametrisation. -/
private theorem preservesAt_shellMap [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hb : ∀ j, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (b j) (ball 0 1))
    (ho : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y)
    {y : EuclideanSpace ℝ (Fin 3)} (h0 : y ≠ 0) (h1 : ‖y‖ ≠ 1) (h2 : ‖y‖ < 2) :
    (-Manifold.Orientation.euclidean 3).PreservesAt o (shellMap b) y := by
  let oS := Manifold.lineOrientation.prod (Manifold.sphereOrientation 2)
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      -1 < p.1 ∧ Manifold.radial p = y :=
    ⟨_, by linarith [norm_pos_iff.2 h0], Manifold.radial_sub_one_retraction h0⟩
  have hc := contMDiffAt_shellMap hb h0 h1 h2
  rw [Manifold.norm_radial hp] at h1 h2
  have hp0 : p.1 ≠ 0 := fun h => h1 (by rw [h, add_zero])
  have hr := Manifold.preservesAt_radial two_pos hp
  have hrd := (Manifold.contMDiff_radial (n := 2)).contMDiffAt (x := p)
  rw [Manifold.Orientation.preservesAt_neg_left_iff]
  refine Manifold.Orientation.PreservesAt.of_comp_right hr ?_ (hc.mdifferentiableAt (by simp))
    (hrd.mdifferentiableAt (by simp))
  let q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Prod.map (fun t => |t| - 1) id
  have hq1 : -1 < (q p).1 := by
    show -1 < |p.1| - 1
    linarith [abs_pos.2 hp0]
  have hmem : Manifold.radial (q p) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_ball_zero_iff, Manifold.norm_radial hq1]
    show 1 + (|p.1| - 1) < 1
    rw [add_sub_cancel, abs_lt]
    constructor <;> linarith
  have hq : oS.PreservesAt (bif decide (0 < p.1) then oS else -oS) q p ∧
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) q p := by
    have hid := Manifold.Orientation.preservesAt_id (Manifold.sphereOrientation 2) p.2
    rcases lt_or_gt_of_ne hp0 with h | h
    · have hd := (hasDerivAt_abs_neg h).sub_const 1
      have hd' := hd.differentiableAt.mdifferentiableAt
      rw [decide_eq_false h.not_gt, cond_false, ← Manifold.Orientation.neg_prod]
      exact ⟨Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd (by simp) _) hid hd'
        mdifferentiableAt_id, hd'.prodMap mdifferentiableAt_id⟩
    · have hd := (hasDerivAt_abs_pos h).sub_const 1
      have hd' := hd.differentiableAt.mdifferentiableAt
      rw [decide_eq_true h]
      exact ⟨Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd one_pos _) hid hd'
        mdifferentiableAt_id, hd'.prodMap mdifferentiableAt_id⟩
  have hb' : ∀ j, (bif j then oS else -oS).PreservesAt (-o) (b j ∘ Manifold.radial) (q p) := by
    intro j
    have hbd := ((hb j).contMDiffAt (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hrd' := (Manifold.contMDiff_radial (n := 2)).contMDiffAt (x := q p)
    cases j
    · exact ((ho false _ hmem).neg).comp (Manifold.preservesAt_radial two_pos hq1).neg hbd
        (hrd'.mdifferentiableAt (by simp))
    · exact (ho true _ hmem).comp (Manifold.preservesAt_radial two_pos hq1) hbd
        (hrd'.mdifferentiableAt (by simp))
  have hbd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) (b (decide (0 < p.1)) ∘ Manifold.radial)
      (q p) := (((hb _).contMDiffAt (isOpen_ball.mem_nhds hmem)).comp (q p)
        (Manifold.contMDiff_radial (n := 2)).contMDiffAt).mdifferentiableAt (by simp)
  refine ((hb' _).comp hq.1 hbd hq.2).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (eventually_decide_lt hp0),
    continuousAt_fst.eventually (Ioi_mem_nhds hp)] with p' h h'
  rw [comp_apply, comp_apply, comp_apply, shellMap_radial h', h]
  simp [q, Manifold.radial]

/-- **Necks exist.** Two disjoint balls of an oriented three-manifold, the first in a negative and
the second in a positive parametrisation, are joined by a neck, compatibly with the
orientations. -/
theorem exists_isNeck [T2Space M] [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (hb : ∀ j, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (b j) (ball 0 1)) (hinj : ∀ j, InjOn (b j) (ball 0 1))
    (hdis : Disjoint (b true '' ball 0 1) (b false '' ball 0 1))
    (ho : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (i : N → M)
      (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N),
      IsNeck i G b ∧ ∀ x ∉ G '' ({0} ×ˢ univ), oN.PreservesAt o i x := by
  have h01 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_ball_self one_pos
  let P : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨{y | y ≠ 0 ∧ ‖y‖ < 2}, isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)⟩
  let A : TopologicalSpace.Opens M :=
    ⟨(range fun j => b j 0)ᶜ, (finite_range _).isClosed.isOpen_compl⟩
  let U : TopologicalSpace.Opens P :=
    ⟨{y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ ≠ 1},
      isOpen_ne_fun (continuous_norm.comp continuous_subtype_val) continuous_const⟩
  -- the points of the shell in radial coordinates
  let T := ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hP : ∀ q : T, q.1 ∈ Ioo (-1 : ℝ) 1 → Manifold.radial q ∈ P := fun q hq => by
    have hn := Manifold.norm_radial hq.1
    refine ⟨fun h => ?_, by show ‖Manifold.radial q‖ < 2; linarith [hq.2]⟩
    rw [h, norm_zero] at hn
    linarith [hq.1]
  have hPr : ∀ y : P, ∃ q : T, ∃ hq : q.1 ∈ Ioo (-1 : ℝ) 1, y = ⟨Manifold.radial q, hP q hq⟩ := by
    rintro ⟨y, hy, hy'⟩
    exact ⟨_, ⟨by linarith [norm_pos_iff.2 hy], by show ‖y‖ - 1 < 1; linarith⟩,
      Subtype.ext (Manifold.radial_sub_one_retraction hy).symm⟩
  have hU : ∀ {q : T} (hq : q.1 ∈ Ioo (-1 : ℝ) 1), ⟨Manifold.radial q, hP q hq⟩ ∈ U ↔ q.1 ≠ 0 := by
    intro q hq
    show ‖Manifold.radial q‖ ≠ 1 ↔ _
    rw [Manifold.norm_radial hq.1, ne_eq, add_eq_left]
  have hw : ∀ {q : T}, q.1 ∈ Ioo (-1 : ℝ) 1 →
      |q.1| • (q.2 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro q hq
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
    exact abs_lt.2 hq
  have hw0 : ∀ {q : T}, q.1 ≠ 0 → |q.1| • (q.2 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h =>
    smul_ne_zero (abs_ne_zero.2 h) (ne_zero_of_mem_unit_sphere _)
  have hA : ∀ {j : Bool} {w : EuclideanSpace ℝ (Fin 3)}, w ∈ ball 0 1 → w ≠ 0 → b j w ∈ A := by
    rintro j w hw hw0 ⟨j', hj'⟩
    exact hw0 (eq_of_ball_eq hinj hdis h01 hw hj').2.symm
  -- the gluing
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : Nonempty A := ⟨⟨b true (|(1 / 2 : ℝ)| • v₀), hA (hw (q := ((1 / 2 : ℝ), v₀)) (by norm_num))
    (hw0 (q := ((1 / 2 : ℝ), v₀)) (by norm_num))⟩⟩
  have : Nonempty P := ⟨⟨_, hP ((0 : ℝ), v₀) (by norm_num)⟩⟩
  classical
  let σ : P → A := fun y =>
    if h : shellMap b (y : EuclideanSpace ℝ (Fin 3)) ∈ A then ⟨_, h⟩ else Classical.arbitrary A
  have hσ : ∀ y ∈ U, (σ y : M) = shellMap b (y : EuclideanSpace ℝ (Fin 3)) := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hPr y
    refine congrArg Subtype.val (dif_pos ?_)
    rw [shellMap_radial hq.1]
    exact hA (hw hq) (hw0 ((hU hq).1 hy))
  have hσd : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ σ y ∧
      ((-Manifold.Orientation.euclidean 3).restrictOpens P).PreservesAt
        (o.restrictOpens A) σ y := by
    intro y hy
    have hso := preservesAt_shellMap hb ho y.2.1 hy y.2.2
    have hs : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (shellMap b) (y : EuclideanSpace ℝ (Fin 3)) := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ hso.bijective_mfderiv
      filter_upwards [P.isOpen.mem_nhds y.2, (isOpen_ne_fun continuous_norm
        (continuous_const (y := (1 : ℝ)))).mem_nhds hy] with z hz hz'
      exact contMDiffAt_shellMap hb hz.1 hz' hz.2
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) P y
    have hev : (fun z : P => shellMap b (z : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 y]
        fun z => (σ z : M) :=
      eventually_of_mem (U.isOpen.mem_nhds hy) fun z hz => (hσ z hz).symm
    have hdσ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ σ y :=
      Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (Manifold.isLocalDiffeomorph_subtype_val A (σ y))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp _ _ hv hs) hev)
    exact ⟨hdσ, Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : A → M))
      (o.restrictOpens_preserves A (σ y))
      ((Manifold.Orientation.PreservesAt.comp hso
        (Manifold.Orientation.restrictOpens_preserves _ P y) (hs.mdifferentiableAt (by simp))
        (hv.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A (σ y)).mdifferentiableAt (by simp))
      (hdσ.mdifferentiableAt (by simp))⟩
  have hσi : InjOn σ U := by
    intro y hy y' hy' e
    have e' := congrArg Subtype.val e
    rw [hσ y hy, hσ y' hy'] at e'
    obtain ⟨q, hq, rfl⟩ := hPr y
    obtain ⟨q', hq', rfl⟩ := hPr y'
    rw [shellMap_radial hq.1, shellMap_radial hq'.1] at e'
    obtain ⟨h₁, h₂⟩ := eq_of_ball_eq hinj hdis (hw hq) (hw hq') e'
    have hn : |q.1| = |q'.1| := by
      simpa [norm_smul] using congrArg norm h₂
    have h0 := (hU hq).1 hy
    have h₃ : q.1 = q'.1 := by
      rcases abs_eq_abs.1 hn with h | h
      · exact h
      · have h₄ := decide_eq_decide.1 h₁
        rcases lt_or_gt_of_ne h0 with h' | h'
        · linarith [h₄.2 (by linarith)]
        · linarith [h₄.1 h']
    have h₅ : q = q' := Prod.ext h₃ (Subtype.ext
      (smul_right_injective _ (abs_ne_zero.2 h0) (h₂.trans (by rw [hn]))))
    subst h₅
    rfl
  have hsurj : ∀ {j : Bool} {w : EuclideanSpace ℝ (Fin 3)} {x : A}, w ∈ ball 0 1 → b j w = x →
      x ∈ σ '' U := by
    intro j w x hw' hwx
    have h0 : w ≠ 0 := fun h => x.2 ⟨j, by rw [← hwx, h]⟩
    have hn := norm_pos_iff.2 h0
    have hn' := mem_ball_zero_iff.1 hw'
    let q : T := (bif j then ‖w‖ else -‖w‖, Schoenflies.sphereRetraction 2 w)
    have hq : q.1 ∈ Ioo (-1 : ℝ) 1 := by
      cases j <;> constructor <;> simp [q] <;> linarith
    have hq0 : q.1 ≠ 0 := by
      cases j <;> simp [q, h0]
    refine ⟨⟨_, hP q hq⟩, (hU hq).2 hq0, Subtype.ext ?_⟩
    rw [hσ _ ((hU hq).2 hq0), shellMap_radial hq.1, ← hwx]
    cases j <;> simp [q, Schoenflies.coe_sphereRetraction h0, h0, hn, hn.not_gt]
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ hσi
    fun y hy => (hσd y hy).1
  have := Manifold.OpenGluing.isManifold hD
  have hD1 : D.IsSmooth (𝓡 3) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have : T2Space D.Space := D.t2Space fun y x hy hx => by
    let K : Set M := ⋃ j, b j '' closedBall 0 (1 / 2)
    have hK : IsCompact K := isCompact_iUnion fun j =>
      (isCompact_closedBall _ _).image_of_continuousOn ((hb j).continuousOn.mono
        (closedBall_subset_ball (by norm_num)))
    rw [hDU] at hy
    obtain ⟨q, hq, rfl⟩ := hPr y
    have hq0 : q.1 = 0 := of_not_not fun h => hy ((hU hq).2 h)
    refine ⟨{y | |‖(y : EuclideanSpace ℝ (Fin 3))‖ - 1| < 1 / 2}, Subtype.val ⁻¹' Kᶜ,
      isOpen_lt (by fun_prop) continuous_const,
      hK.isClosed.isOpen_compl.preimage continuous_subtype_val, ?_, fun hxK => hx ?_, ?_⟩
    · show |‖Manifold.radial q‖ - 1| < 1 / 2
      rw [Manifold.norm_radial hq.1, hq0]
      norm_num
    · obtain ⟨j, w, hw', hwx⟩ := mem_iUnion.1 hxK
      exact hDV.ge (hsurj (closedBall_subset_ball (by norm_num) hw') hwx)
    · intro y' hy' hyU
      rw [hDU] at hyU
      obtain ⟨q', hq', rfl⟩ := hPr y'
      rw [hDσ]
      refine fun h => h (mem_iUnion.2 ⟨decide (0 < q'.1),
        |q'.1| • (q'.2 : EuclideanSpace ℝ (Fin 3)), ?_, ?_⟩)
      · have h' : |‖Manifold.radial q'‖ - 1| < 1 / 2 := hy'
        rw [Manifold.norm_radial hq'.1, add_sub_cancel_left] at h'
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
        exact h'.le
      · rw [hσ _ hyU, shellMap_radial hq'.1]
  obtain ⟨oN, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    ((-Manifold.Orientation.euclidean 3).restrictOpens P) (o.restrictOpens A) fun y hy => by
      rw [hDσ]
      exact (hσd y (hDU ▸ hy)).2
  have hi : ∀ y ∈ D.U, shellMap b (y : EuclideanSpace ℝ (Fin 3)) = (D.σ y : M) := fun y hy => by
    rw [hDσ, hσ y (hDU ▸ hy)]
  let i : D.Space → M := D.desc (fun y => shellMap b (y : EuclideanSpace ℝ (Fin 3))) Subtype.val
  let E : EuclideanSpace ℝ (Fin 3) → D.Space :=
    extend (Subtype.val : P → EuclideanSpace ℝ (Fin 3)) D.inl fun _ => D.inr (Classical.arbitrary A)
  have hE : ∀ y : P, E y = D.inl y := fun y => Subtype.val_injective.extend_apply _ _ y
  have hG : ∀ (q : T) (hq : q.1 ∈ Ioo (-1 : ℝ) 1), E (Manifold.radial q) = D.inl ⟨_, hP q hq⟩ :=
    fun q hq => hE ⟨_, hP q hq⟩
  have hGd : ∀ q : T, q.1 ∈ Ioo (-1 : ℝ) 1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (E ∘ Manifold.radial) q := fun q hq =>
    IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_radial hq.1)
      (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := (Subtype.val : P → _))
        (w := ⟨_, hP q hq⟩) (Manifold.isLocalDiffeomorph_subtype_val P _)
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hE))
  have hmid : ((E ∘ Manifold.radial) '' ({0} ×ˢ univ))ᶜ = range D.inr := by
    ext z
    constructor
    · intro hz
      obtain ⟨y | x, rfl⟩ := D.surjective_proj z
      · obtain ⟨q, hq, rfl⟩ := hPr y
        have h0 : q.1 ≠ 0 := fun h => hz ⟨q, ⟨h, mem_univ _⟩, hG q hq⟩
        exact ⟨_, D.inr_σ (hDU ▸ (hU hq).2 h0)⟩
      · exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩ ⟨q, ⟨hq0, -⟩, e⟩
      have hq0 : q.1 = 0 := hq0
      have hq : q.1 ∈ Ioo (-1 : ℝ) 1 := by rw [hq0]; norm_num
      have h := (D.inl_eq_inr_iff.1 ((hG q hq).symm.trans e)).1
      rw [hDU] at h
      exact (hU hq).1 h hq0
  have hir : ∀ x, i (D.inr x) = x := D.desc_inr hi
  have hid : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i (D.inr x) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD x)
      (Manifold.isLocalDiffeomorph_subtype_val A x) (Eventually.of_forall hir)
  refine ⟨D.Space, inferInstance, this, inferInstance, inferInstance, oN, i, E ∘ Manifold.radial,
    ⟨fun q hq => (hGd q hq.1).contMDiffAt.contMDiffWithinAt,
      fun q hq => ((hGd q hq.1).mfderivToContinuousLinearEquiv (by simp)).bijective,
      ?_, hb, fun j y hy => (ho j y hy).bijective_mfderiv, hinj, hdis, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro q hq q' hq' e
    have e' : Manifold.radial q = Manifold.radial q' := congrArg Subtype.val
      (D.inl_injective ((hG q hq.1).symm.trans (Eq.trans e (hG q' hq'.1))))
    have hn := congrArg norm e'
    rw [Manifold.norm_radial hq.1.1, Manifold.norm_radial hq'.1.1, add_right_inj] at hn
    rw [Manifold.radial, Manifold.radial, ← hn] at e'
    exact Prod.ext hn (Subtype.ext (smul_right_injective _ (by linarith [hq.1.1]) e'))
  · rintro ⟨z, hz⟩
    rw [hmid] at hz
    obtain ⟨x, rfl⟩ := hz
    exact hid x
  · rw [hmid]
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ e
    rw [hir, hir] at e
    rw [Subtype.ext e]
  · rw [hmid, ← range_comp, show i ∘ D.inr = Subtype.val from funext hir, Subtype.range_val]
    rfl
  · intro s hs v
    have h : ∀ t ∈ Ioo (-1 : ℝ) 1, i (E (Manifold.radial (t, v))) =
        b (decide (0 < t)) (|t| • (v : EuclideanSpace ℝ (Fin 3))) := fun t ht =>
      (congrArg i (hG (t, v) ht)).trans (shellMap_radial ht.1)
    refine ⟨(h s ⟨by linarith [hs.1], hs.2⟩).trans ?_,
      (h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans ?_⟩
    · rw [decide_eq_true hs.1, abs_of_pos hs.1]
    · rw [decide_eq_false (by linarith [hs.1]), abs_neg, abs_of_pos hs.1]
  · intro z hz
    have hz : z ∈ range D.inr := hmid ▸ hz
    obtain ⟨x, rfl⟩ := hz
    refine Manifold.Orientation.PreservesAt.of_comp_right (hor x) ?_
      ((hid x).mdifferentiableAt (by simp))
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD x).mdifferentiableAt (by simp))
    rw [show i ∘ D.inr = Subtype.val from funext hir]
    exact o.restrictOpens_preserves A x

end FurtherNotions.KnotFloer
