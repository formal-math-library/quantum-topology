/-
The complement of a pushed surface in the open ball.
-/
import Canon.Lemmas.Knot.AlexanderOne.Push
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The complement of a pushed surface in the open ball

A radial clip below the depth moves the complement of a pushed surface in the closed ball into
the open ball, so the two complements are homotopy equivalent: in the open ball, too, the
complement is path connected with infinite cyclic fundamental group.

## Main results

* `Knot.AlexanderOne.exists_homotopyEquiv_openBall`: the inclusion is a homotopy equivalence.
* `Knot.AlexanderOne.pathConnectedSpace_openBall_compl`,
  `Knot.AlexanderOne.nonempty_mulEquiv_int_openBall`: path connected, with group `ℤ`.
-/

open Set Metric Topology unitInterval
open scoped ContinuousMap

noncomputable section

namespace Knot.AlexanderOne

variable {G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}

/-- The points of the open ball off the pushed surface. -/
def openBallCompl (G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) :
    Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | p ∉ pushedSurface G d ∧ ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1}

/-- The depth of a clip: continuous, zero exactly on `C`, below half the depth on `G`. -/
theorem exists_clipDepth (hd : IsPushDepth G C d) (hG : IsCompact G) (hC : IsClosed C)
    (hCne : C.Nonempty) :
    ∃ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, Continuous η ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x, η x ≤ 2⁻¹) ∧ (∀ x, η x = 0 ↔ x ∈ C) ∧ ∀ x ∈ G, η x ≤ d x / 2 := by
  obtain ⟨d', hd'⟩ := ContinuousMap.exists_restrict_eq hG.isClosed
    ⟨G.domRestrict d, continuousOn_iff_continuous_domRestrict.1 hd.continuousOn⟩
  have heq : ∀ x ∈ G, d' x = d x := fun x hx => congrArg (fun f : C(G, ℝ) => f ⟨x, hx⟩) hd'
  have hGne : G.Nonempty := hCne.mono hd.subset
  refine ⟨fun x => min (min (infDist x C) (max (d' x) (infDist x G))) 1 / 2,
    ((((continuous_infDist_pt C).min (d'.continuous.max (continuous_infDist_pt G))).min
      continuous_const).div_const 2), fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact div_nonneg (le_min (le_min infDist_nonneg (le_max_of_le_right infDist_nonneg))
      zero_le_one) zero_le_two
  · rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  · constructor
    · intro h
      by_contra hx
      refine (lt_min (lt_min ((hC.notMem_iff_infDist_pos hCne).1 hx) ?_) one_pos).ne'
        (by linarith)
      by_cases hxG : x ∈ G
      · exact lt_max_of_lt_left ((heq x hxG).symm ▸ hd.pos x ⟨hxG, hx⟩)
      · exact lt_max_of_lt_right ((hG.isClosed.notMem_iff_infDist_pos hGne).1 hxG)
    · intro hx
      have h := infDist_zero_of_mem hx (s := C)
      have h2 : (0 : ℝ) ≤ max (d' x) (infDist x G) := le_max_of_le_right infDist_nonneg
      simp only [h, min_eq_left h2, min_eq_left zero_le_one, zero_div]
  · refine div_le_div_of_nonneg_right ((min_le_left _ _).trans ((min_le_right _ _).trans ?_))
      zero_le_two
    rw [heq x hx, infDist_zero_of_mem hx]
    exact max_le le_rfl (hd.nonneg hx)

/-- The factor of the clip at depth `η`. -/
def clipFactor (η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 - η (pushDir p)) / max ‖p‖ (1 - η (pushDir p))

/-- The factor of a clip is continuous. -/
theorem continuous_clipFactor {η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hη : Continuous η) (hη2 : ∀ x, η x ≤ 2⁻¹) : Continuous (clipFactor η) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
      (show (0 : ℝ) < 2⁻¹ by norm_num)] with q hq
    have h := hη2 (pushDir q)
    rw [clipFactor, max_eq_right (by linarith [mem_ball_zero_iff.1 hq]),
      div_self (by linarith : (1 - η (pushDir q)) ≠ 0)]
  · have h1 : ContinuousAt (fun q => 1 - η (pushDir q)) p :=
      continuousAt_const.sub (hη.continuousAt.comp
        (continuousOn_pushDir.continuousAt (isOpen_ne.mem_nhds hp)))
    exact h1.div (continuous_norm.continuousAt.max h1)
      (lt_max_of_lt_left (norm_pos_iff.2 hp)).ne'

/-- A scalar between the clip and `1` keeps a point of the closed ball off the pushed surface in
the closed ball and off the pushed surface; the clip itself lands in the open ball. -/
theorem clipFactor_spec (hd : IsPushDepth G C d)
    {η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ} (h0 : ∀ x, 0 ≤ η x)
    (h2 : ∀ x, η x ≤ 2⁻¹) (hC : ∀ x, η x = 0 ↔ x ∈ C) (hG : ∀ x ∈ G, η x ≤ d x / 2)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∉ pushedSurface G d) (τ : I) :
    ∃ q : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∉ pushedSurface G d ∧
      (q : EuclideanSpace ℝ (Fin 4)) =
        ((1 - (τ : ℝ)) + τ * clipFactor η p) • (p : EuclideanSpace ℝ (Fin 4)) ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖(p : EuclideanSpace ℝ (Fin 4))‖ ∧
      ((τ : ℝ) = 1 → ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1) := by
  set v := (p : EuclideanSpace ℝ (Fin 4)) with hv
  have hp1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2
  set a := 1 - η (pushDir v) with ha
  have ha2 : 2⁻¹ ≤ a := by rw [ha]; linarith [h2 (pushDir v)]
  have hτ0 := τ.2.1
  have hτ1 := τ.2.2
  rcases le_or_gt ‖v‖ a with hle | hlt
  · have hc : clipFactor η v = 1 := by
      rw [clipFactor, max_eq_right hle, div_self (by linarith)]
    refine ⟨p, hp, by rw [hc, mul_one, sub_add_cancel, one_smul], le_rfl, fun _ =>
      lt_of_le_of_ne hp1 fun h1 => hp ?_⟩
    have hne : v ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    have hdirC : pushDir v ∈ C := (hC _).1 (le_antisymm (by linarith) (h0 _))
    exact (mem_pushedSurface_iff hd).2
      ⟨hne, hd.subset hdirC, by rw [← hv, h1, hd.eq_zero _ hdirC, sub_zero]⟩
  · have hc : clipFactor η v = a / ‖v‖ := by rw [clipFactor, max_eq_left hlt.le]
    have hvpos : 0 < ‖v‖ := by linarith
    set r := (1 - (τ : ℝ)) * ‖v‖ + τ * a with hr
    have hra : a ≤ r := by
      nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 hlt.le)]
    have hrv : r ≤ ‖v‖ := by nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hlt.le)]
    have hq : ((1 - (τ : ℝ)) + τ * clipFactor η v) • v =
        r • (pushDir v : EuclideanSpace ℝ (Fin 4)) := by
      conv_lhs => rw [← norm_smul_pushDir v]
      rw [smul_smul, hr, norm_smul_pushDir, hc]
      congr 1
      field_simp
    have hrn : ‖r • (pushDir v : EuclideanSpace ℝ (Fin 4))‖ = r :=
      norm_smul_sphere (by linarith) _
    refine ⟨⟨r • (pushDir v : EuclideanSpace ℝ (Fin 4)),
      mem_closedBall_zero_iff.2 (by rw [hrn]; linarith)⟩, fun h => ?_, hq.symm,
      hrn.le.trans hrv, fun h1 => ?_⟩
    · obtain ⟨-, hG', hn⟩ := (mem_pushedSurface_iff hd).1 h
      simp only [pushDir_smul (show (0 : ℝ) < r by linarith), hrn] at hG' hn
      have hda : d (pushDir v) ≤ η (pushDir v) := by linarith
      have hd0 : d (pushDir v) = 0 := le_antisymm (by linarith [hG _ hG']) (hd.nonneg hG')
      have : η (pushDir v) = 0 := le_antisymm (by linarith [hG _ hG']) (h0 _)
      linarith
    · rw [hrn, hr, h1]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      linarith [h0 (pushDir v)]

/-- **The complement in the open ball is homotopy equivalent to the complement in the closed
ball** by the inclusion. -/
theorem exists_homotopyEquiv_openBall (hd : IsPushDepth G C d) (hG : IsCompact G)
    (hC : IsClosed C) (hCne : C.Nonempty) :
    ∃ e : ↥(openBallCompl G d) ≃ₕ ↥(pushedSurface G d)ᶜ, ∀ p, (e p).1 = p.1 := by
  obtain ⟨η, hη, h0, h2, hηC, hηG⟩ := exists_clipDepth hd hG hC hCne
  choose q hq hqv hqn hq1 using fun (p : ↥(pushedSurface G d)ᶜ) τ =>
    clipFactor_spec hd h0 h2 hηC hηG p.2 τ
  have hcq : Continuous fun z : I × ↥(pushedSurface G d)ᶜ =>
      (⟨q z.2 z.1, hq z.2 z.1⟩ : ↥(pushedSurface G d)ᶜ) := by
    refine Continuous.subtype_mk ?_ _
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    have hv : Continuous fun z : I × ↥(pushedSurface G d)ᶜ =>
        ((z.2 : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
      fun_prop
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_clipFactor hη h2).comp hv))).smul hv).congr fun z => (hqv z.2 z.1).symm
  have hq0 : ∀ p, q p 0 = p.1 := fun p => Subtype.ext (by rw [hqv]; simp)
  let incl : C(↥(openBallCompl G d), ↥(pushedSurface G d)ᶜ) :=
    ⟨Set.inclusion fun _ hp => hp.1, continuous_inclusion _⟩
  let clip : C(↥(pushedSurface G d)ᶜ, ↥(openBallCompl G d)) :=
    ⟨fun p => ⟨q p 1, hq p 1, hq1 p 1 rfl⟩, Continuous.subtype_mk
      (continuous_subtype_val.comp (hcq.comp (continuous_const.prodMk continuous_id))) _⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(pushedSurface G d)ᶜ) (incl.comp clip) :=
    { toFun := fun z => ⟨q z.2 z.1, hq z.2 z.1⟩
      continuous_toFun := hcq
      map_zero_left := fun p => Subtype.ext (hq0 p)
      map_one_left := fun p => rfl }
  let H' : ContinuousMap.Homotopy (ContinuousMap.id ↥(openBallCompl G d)) (clip.comp incl) :=
    { toFun := fun z => ⟨q (incl z.2) z.1, hq _ _, (hqn _ _).trans_lt z.2.2.2⟩
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (hcq.comp (continuous_fst.prodMk (incl.continuous.comp continuous_snd)))) _
      map_zero_left := fun p => Subtype.ext (hq0 _)
      map_one_left := fun p => rfl }
  exact ⟨⟨incl, clip, ⟨H'.symm⟩, ⟨H.symm⟩⟩, fun _ => rfl⟩

/-- The two complements are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_openBall (hd : IsPushDepth G C d) (hG : IsCompact G)
    (hC : IsClosed C) (hCne : C.Nonempty) :
    Nonempty (↥(openBallCompl G d) ≃ₕ ↥(pushedSurface G d)ᶜ) :=
  let ⟨e, _⟩ := exists_homotopyEquiv_openBall hd hG hC hCne
  ⟨e⟩

variable {Φ : ↥(G \ C) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The complement in the open ball is path connected. -/
theorem pathConnectedSpace_openBall_compl (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ)
    (hG : IsCompact G) (hC : IsClosed C) (hCne : C.Nonempty) :
    PathConnectedSpace ↥(openBallCompl G d) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_openBall hd hG hC hCne
  have := pathConnectedSpace_pushedSurface_compl hd hΦ
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨z⟩ := (inferInstance : Nonempty ↥(pushedSurface G d)ᶜ)
  refine ⟨⟨e.invFun z⟩, fun a b => ?_⟩
  have h : ∀ u, Joined (e.invFun (e.toFun u)) u := fun u => ⟨H.evalAt u⟩
  exact ((h a).symm.trans ((PathConnectedSpace.joined (e.toFun a) (e.toFun b)).map
    e.invFun.continuous)).trans (h b)

/-- **The complement in the open ball has infinite cyclic fundamental group.** -/
theorem nonempty_mulEquiv_int_openBall (hd : IsPushDepth G C d) (hΦ : IsSideCollar G C Φ)
    (hG : IsCompact G) (hC : IsClosed C) (hCne : C.Nonempty) (hc : IsPathConnected (G \ C))
    (x : ↥(openBallCompl G d)) :
    Nonempty (FundamentalGroup ↥(openBallCompl G d) x ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_openBall hd hG hC hCne
  let E : FundamentalGroupoid ↥(openBallCompl G d) ≌ FundamentalGroupoid ↥(pushedSurface G d)ᶜ :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  obtain ⟨f⟩ := nonempty_mulEquiv_int_pushedSurface hd hΦ hG hc
    (E.functor.obj (FundamentalGroupoid.mk x)).as
  exact ⟨(E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)).trans f⟩

end Knot.AlexanderOne
