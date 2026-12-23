/-
Windings of a pair and of its moving map.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedMap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Curves
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.TupleFamily

/-!
# Windings off the support

The static twist is turned off along the strip from the right, which deforms the moving map of a
pair into the pair.  At a point off the support of the twist and off the curves the windings of the
two tautological maps therefore agree.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsLowerMap.hasWindingAt`: equal windings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type}
  [TopologicalSpace X] {Pm Pp E : Set X} {u U : X → H.Surface} {v : X → ℂ}

open scoped Classical in
/-- Turning off the static twist from the right is continuous. -/
theorem continuous_turn [T1Space X] (hu : Continuous u) (hv : ContinuousOn v (Pm ∪ Pp)ᶜ)
    (hP : (Pm ∪ Pp).Finite) (hs : ∀ q ∈ Pm ∪ Pp, u q ∉ H.twist.support) :
    Continuous fun p : ℝ × X => if p.2 ∈ Pm ∪ Pp then u p.2 else
      H.twist.bot ((1 - p.1) * v p.2 + p.1) (u p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ Pm ∪ Pp
  · have h1 : ContinuousAt (fun p : ℝ × X => u p.2) p := (hu.comp continuous_snd).continuousAt
    refine h1.congr ?_
    filter_upwards [h1 (H.twist.isClosed_support.isOpen_compl.mem_nhds (hs _ hp))] with r hr
    split_ifs
    · rfl
    · exact (H.twist.bot.toFun_of_notMem _ _ hr).symm
  · have hPo := hP.isClosed.isOpen_compl.mem_nhds hp
    have hv2 : ContinuousAt (fun p : ℝ × X => v p.2) p :=
      (hv.continuousAt hPo).comp continuous_snd.continuousAt
    have h1 : ContinuousAt (fun p : ℝ × X => ((1 - p.1 : ℝ) : ℂ) * v p.2 + p.1) p :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousAt.mul
        hv2).add (Complex.continuous_ofReal.comp continuous_fst).continuousAt
    have h2 := (H.twist.bot.contMDiff_toFun.continuous.continuousAt).comp
      (f := fun p : ℝ × X => (((1 - p.1 : ℝ) : ℂ) * v p.2 + p.1, u p.2))
      (h1.prodMk (hu.comp continuous_snd).continuousAt)
    refine h2.congr ?_
    filter_upwards [continuous_snd.continuousAt hPo] with r hr
    rw [if_neg hr]
    simp

/-- **Off the support the pair and its moving map have the same windings.** -/
theorem IsLowerMap.hasWindingAt [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
    [CompactSpace X] (h : H.IsLowerMap Pm Pp u v U) (hv : IsStripMap v Pm Pp)
    (hPm : Pm.ncard = H.genus) (hu : Continuous u) (hs : ∀ q ∈ Pm ∪ Pp, u q ∉ H.twist.support)
    {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H.toAnalyticBorderedDiagram Pm Pp u v w)
    (hw' : Strips.IsTautological H.toAnalyticBorderedDiagram Pm Pp U v w') {b : H.Surface}
    (hb : b ∉ H.twist.support) (hbd : ∀ q ∈ (𝓡∂ 2).boundary X, u q ≠ b) {n : ℤ}
    (hn : HasWindingAt b w n) : HasWindingAt b w' n := by
  classical
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨G, hG, -, hGw⟩ := Strips.exists_tuple_of_isStripMap
    (H := H.toAnalyticBorderedDiagram) hv hPm
  have hΦ := continuous_turn (H := H) hu hv.continuousOn hv.finite hs
  set Φ : ℝ × X → H.Surface := fun p => if p.2 ∈ Pm ∪ Pp then u p.2 else
    H.twist.bot ((1 - p.1) * v p.2 + p.1) (u p.2)
  have hΦ0 : ∀ q, Φ (0, q) = U q := fun q => by
    by_cases hq : q ∈ Pm ∪ Pp
    · simp only [Φ, if_pos hq, h.eq_of_mem hq]
    · simp only [Φ, if_neg hq, h.eq_apply q hq]
      simp
  have hΦ1 : ∀ q, Φ (1, q) = u q := fun q => by
    by_cases hq : q ∈ Pm ∪ Pp
    · simp only [Φ, if_pos hq]
    · simp only [Φ, if_neg hq]
      exact H.twist.bot.toFun_right _ (by norm_num) _
  have hΦb : ∀ p, Φ p = b → u p.2 = b := fun p hp => by
    by_cases hq : p.2 ∈ Pm ∪ Pp
    · simpa only [Φ, if_pos hq] using hp
    · simp only [Φ, if_neg hq] at hp
      exact (H.twist.bot.apply_eq_iff hb).1 hp
  let rot : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨Complex.I * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_I, one_mul]; exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  set F : ℝ × ℂ → SymmetricProductSpace H.Surface H.genus := fun p =>
    SymmetricProductSpace.map (fun q => Φ (1 - p.1, q)) (diskExtension (G.comp rot) p.2) with hF
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) :=
    (SymmetricProductSpace.continuous_map_family hΦ).comp_continuousOn
      (f := fun p : ℝ × ℂ => (1 - p.1, diskExtension (G.comp rot) p.2))
      ((continuous_const.sub continuous_fst).continuousOn.prodMk
        ((MultiplicityUnique.continuousOn_diskExtension _).comp continuousOn_snd fun p hp => hp.2))
  have hval : ∀ {u₁ : X → H.Surface} (hu₁ : Continuous u₁)
      {w₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
      (hw₁ : Strips.IsTautological H.toAnalyticBorderedDiagram Pm Pp u₁ v w₁),
      ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension w₁ z =
        SymmetricProductSpace.map u₁ (diskExtension (G.comp rot) z) := by
    intro u₁ hu₁ w₁ hw₁ z hz
    obtain ⟨w₂, hw₂, he⟩ := hGw u₁ hu₁
    rw [hw₁.unique hw₂, diskExtension, diskExtension, dif_pos hz, dif_pos hz]
    exact he _ _ rfl
  have h0 : HasDiscWinding SymmetricProductSpace.mk b (fun z => F (0, z)) n :=
    hn.congr fun z hz => by
      rw [hval hu hw z hz, hF]
      simp only [sub_zero, hΦ1]
  have h1 := h0.of_homotopy SymmetricProductSpace.isQuotientMap_mk mk_fibres hFc ?_
  · have hUc : Continuous U := (h.continuous_iff hv.continuousOn hv.finite).2 hu
    refine h1.congr fun z hz => ?_
    rw [hval hUc hw' z hz, hF]
    simp only [sub_self, hΦ0]
  · intro s _ z hz p hp i hi
    have hzc : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h2 : b ∈ SymmetricProductSpace.points (F (s, z)) :=
      hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩
    rw [hF, SymmetricProductSpace.points_map, Multiset.mem_map] at h2
    obtain ⟨q, hq, hqb⟩ := h2
    rw [diskExtension, dif_pos hzc] at hq
    refine hbd q (hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant ?_) (hΦb _ hqb)
    rw [(hG _ q).1 hq]
    show ‖Complex.I * z‖ = 1
    rw [norm_mul, Complex.norm_I, one_mul, mem_sphere_zero_iff_norm.1 hz]

end BorderedFloer.Isotopy.TwistedDiagram
