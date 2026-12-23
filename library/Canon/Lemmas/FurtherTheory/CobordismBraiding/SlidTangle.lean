/-
The framed tangle whose bottom arcs have been slid about near the floor.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidTubes
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle

/-!
# Slid tangles

The slid tubes belong to a framed tangle with the same framing, in the same box.
-/

open Set FiniteTypeFoundations
open scoped unitInterval ContDiff

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f f' k : ℕ} {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} {d : Fin f → I → ℝ × ℝ} {e : Fin f ≃ Fin f'}
  {S : FramedTangleB (g + f') k} {K : ArcIndex g f' → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}
  {ζ ζ' : ℝ} {μ : C(ℝ, I)}

/-- The tubes `K` with the bottom ones renamed by `e` and slid along `d`. -/
def slidTube (d : Fin f → I → ℝ × ℝ) (μ : ℝ → I) (e : Fin f ≃ Fin f')
    (K : ArcIndex g f' → ℝ × ℂ → Space) (a : ArcIndex g f) : ℝ × ℂ → Space :=
  heightShift (footShift d μ a) ∘ K (renameBottom g e a)

/-- The framed tangle `S'` is the tangle `S` with its bottom arcs renumbered by `e` and **slid**
along `d` near the floor, in the box of width and height two. -/
structure IsSlidAlong (d : Fin f → I → ℝ × ℝ) (μ : ℝ → I) (e : Fin f ≃ Fin f')
    (S : FramedTangleB (g + f') k) (S' : FramedTangleB (g + f) k) : Prop where
  width : S'.width = 2
  height : S'.height = 2
  circle : S'.circle = S.circle
  circleFrame : S'.circleFrame = S.circleFrame
  arc : ∀ a t, S'.arc (finSumFinEquiv a) t = S.arc (finSumFinEquiv (renameBottom g e a)) t +
    Knot.coords3 (footShift d μ a ((S.arc (finSumFinEquiv (renameBottom g e a)) t).2.2 - 1))
  arcFrame : ∀ a, S'.arcFrame (finSumFinEquiv a) = S.arcFrame (finSumFinEquiv (renameBottom g e a))

/-- **The slid tangle** exists, with the slid tubes. -/
theorem SlidesFeet.exists_isSlidAlong (h : SlidesFeet Φ d e) (hw : S.width = 2) (hh : S.height = 2)
    (hT : AreTubesOf S K J) (hζ : HasStraightFloor K J ζ) (hζ' : ζ' < ζ) (h0 : μ (-1) = 0)
    (h1 : ∀ z, ζ' - 1 ≤ z → μ z = 1) (hμ : ∀ i, ContDiff ℝ ∞ fun z => d i (μ z))
    (hf : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < ζ ∨ 1 - ζ < t → S.arcFrame i t = (0, -1, 0)) :
    ∃ S' : FramedTangleB (g + f) k,
      IsSlidAlong d μ e S S' ∧ AreTubesOf S' (slidTube d μ e K) J := by
  have h1' : μ 1 = 1 := h1 1 (by linarith [hζ.lt_half])
  have hs := fun a => contDiff_footShift (g := g) hμ a
  have hbt := coords3_boxToCube hw hh
  have hbl : ∀ v, Knot.coords3 (boxLinear S.toTangleB v) = v := fun v => by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show 2 * v.1 / S.width = v.1
      rw [hw]
      ring
    · show 2 * v.2.2 / S.height = v.2.2
      rw [hh]
      ring
  have hbl0 : boxLinear S.toTangleB (0, -1, 0) = !₂[0, -1, 0] := by
    refine space_ext ?_ rfl ?_
    · show 2 * (0 : ℝ) / S.width = 0
      rw [mul_zero, zero_div]
    · show 2 * (0 : ℝ) / S.height = 0
      rw [mul_zero, zero_div]
  -- a slid tube is read by straightening
  have key := fun (a : ArcIndex g f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : ℂ) (hw : ‖w‖ ≤ 2) =>
    h.exists_straighten_tube hT hζ (fun z hz => h1 z (by linarith)) a ht hw
  have hends : ∀ (a : ArcIndex g f) (b : Bool) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 →
      K (renameBottom g e a) (t, w) = (endPoint (renameBottom g e a) b w : Space) →
      slidTube d μ e K a (t, w) = (endPoint a b w : Space) := fun a b t w ht hw hK => by
    obtain ⟨hq, e1⟩ := key a t ht w hw
    have hE := (mem_modelSurface_zero.1 (endPoint a b w).2).1
    have e2 := h.coe_straightenBoundary μ (p := endPoint a b w) (q := ⟨_, hE⟩) rfl
    rw [h.straightenBoundary_endPoint h0 h1' a b hw, ← hK, ← e1] at e2
    exact congrArg Subtype.val ((h.straighten μ).injective (Subtype.ext e2))
  -- the slide keeps the framing
  have hframe : ∀ (a : ArcIndex g f), ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (heightShift (footShift d μ a))
          (boxToCube S.toTangleB (S.arc (finSumFinEquiv (renameBottom g e a)) t))
          (boxLinear S.toTangleB (S.arcFrame (finSumFinEquiv (renameBottom g e a)) t)) =
        boxLinear S.toTangleB (S.arcFrame (finSumFinEquiv (renameBottom g e a)) t) :=
    fun a t ht => by
      rw [fderiv_heightShift (hs a), add_eq_left, smul_eq_zero]
      have hz : K (renameBottom g e a) (t, 0) =
          boxToCube S.toTangleB (S.arc (finSumFinEquiv (renameBottom g e a)) t) :=
        ((hT.1 (renameBottom g e a)).2 t ht).1
      rw [← hz]
      rcases lt_or_ge (K (renameBottom g e a) (t, 0) 2) (ζ - 1) with hlt | hge
      · refine Or.inl ?_
        rw [hf _ t ht ((hζ.arc _ t ht 0 (by norm_num) hlt).2.imp (fun h => h.2)
          fun h => by linarith [h.2])]
        show 2 * (0 : ℝ) / S.height = 0
        rw [mul_zero, zero_div]
      · refine Or.inr ?_
        have : footShift d μ a =ᶠ[nhds (K (renameBottom g e a) (t, 0) 2)] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds (show ζ' - 1 < K (renameBottom g e a) (t, 0) 2 by linarith)]
            with z hz'
          exact footShift_of_eq_one d a (h1 z (le_of_lt hz'))
        rw [this.deriv_eq, deriv_const]
  have hγ : ∀ a : ArcIndex g f, ContDiff ℝ ∞ fun t =>
      boxToCube S.toTangleB (S.arc (finSumFinEquiv (renameBottom g e a)) t) :=
    fun a => contDiff_boxToCube_comp _ (S.arc_contDiff _)
  have hder : ∀ (a : ArcIndex g f) t, deriv (heightShift (footShift d μ a) ∘ fun t =>
      boxToCube S.toTangleB (S.arc (finSumFinEquiv (renameBottom g e a)) t)) t =
      fderiv ℝ (heightShift (footShift d μ a))
        (boxToCube S.toTangleB (S.arc (finSumFinEquiv (renameBottom g e a)) t))
        (boxLinear S.toTangleB (deriv (S.arc (finSumFinEquiv (renameBottom g e a))) t)) :=
    fun a t => by
      rw [fderiv_comp_deriv t ((contDiff_heightShift (hs a)).differentiable (by norm_num) _)
        ((hγ a).differentiable (by norm_num) _), deriv_boxToCube_comp _ (S.arc_contDiff _)]
  have hinj := fun (a : ArcIndex g f) (q : Space) =>
    fderiv_heightShift_injective (hs a) (footShift_two d μ a) q
  refine (exists_framedTangle_of_tubes
    (fun a => heightShift (footShift d μ a) ∘ fun t =>
      boxToCube S.toTangleB (S.arc (finSumFinEquiv (renameBottom g e a)) t))
    (fun a t => boxLinear S.toTangleB (S.arcFrame (finSumFinEquiv (renameBottom g e a)) t))
    (fun j t => boxToCube S.toTangleB (S.circle j t))
    (fun j t => boxLinear S.toTangleB (S.circleFrame j t)) (slidTube d μ e K) J
    (fun a => (contDiff_heightShift (hs a)).comp (hγ a))
    (fun a => (boxLinear S.toTangleB).contDiff.comp (S.arcFrame_contDiff _))
    (fun j => contDiff_boxToCube_comp _ (S.circle_contDiff j))
    (fun j => (boxLinear S.toTangleB).contDiff.comp (S.circleFrame_contDiff j))
    (fun a t ht => ?_) (fun j t => ?_) (fun a t ht c => ?_) (fun j t c => ?_) (fun a => ?_)
    (fun a => ?_) (fun j t => ?_) (fun j t => ?_) (fun a => ?_) hT.2.1 (fun a w hw => ?_)
    (fun a t ht w hw => ?_) hT.2.2.2.2.1 ?_ hT.2.2.2.2.2.2.1
    (fun a j t w t' w' ht hw hw' => ?_)).imp fun S' ⟨hT', hc, hcf, hw', hh', ha⟩ =>
      ⟨⟨hw', hh', funext fun j => (hc j).trans (funext fun t => hbt _),
        funext fun j => (hcf j).trans (funext fun t => hbl _), fun a t => ?_,
        fun a => (ha a).2.trans (funext fun t => hbl _)⟩, hT'⟩
  · rw [hder]
    exact fun h0 => S.arc_deriv_ne_zero _ t ht
      (boxLinear_injective _ (hinj a _ (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  · rw [deriv_boxToCube_comp _ (S.circle_contDiff j)]
    exact fun h0 => S.circle_deriv_ne_zero j t
      (boxLinear_injective _ (h0.trans (map_zero _).symm))
  · rw [hder, ← hframe a t ht, ← map_smul, ← map_smul]
    exact fun h0 => S.arcFrame_not_tangent _ t ht c (boxLinear_injective _ (hinj a _ h0))
  · rw [deriv_boxToCube_comp _ (S.circle_contDiff j), ← map_smul]
    exact fun h0 => S.circleFrame_not_tangent j t c (boxLinear_injective _ h0)
  · rw [S.arcFrame_zero]
    exact hbl0
  · rw [S.arcFrame_one]
    exact hbl0
  · exact congrArg (boxToCube S.toTangleB) (S.circle_periodic j t)
  · exact congrArg (boxLinear S.toTangleB) (S.circleFrame_periodic j t)
  · have hK := isTubeAlong_comp (contDiff_heightShift (hs a)) (hγ a) (hT.1 (renameBottom g e a))
    refine ⟨hK.1, fun t ht => ?_⟩
    obtain ⟨e0, c, r, hc, e1⟩ := hK.2 t ht
    exact ⟨e0, c, r, hc, e1.trans (congrArg (fun v => c • v + r • _) (hframe a t ht))⟩
  · exact ⟨hends a false 0 w ⟨le_rfl, zero_le_one⟩ hw (hT.2.2.1 _ w hw).1,
      hends a true 1 w ⟨zero_le_one, le_rfl⟩ hw (hT.2.2.1 _ w hw).2⟩
  · obtain ⟨hq, e1⟩ := key a t (Ioo_subset_Icc_self ht) w hw
    refine (h.straighten_mem_openCube μ (q := ⟨_, hq⟩)).1 ?_
    rw [e1]
    exact hT.2.2.2.1 _ t ht w hw
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨a', t', w'⟩ ⟨ht', hw'⟩ heq
    obtain ⟨hq, e1⟩ := key a t ht w hw
    obtain ⟨hq', e1'⟩ := key a' t' ht' w' hw'
    have e2 : K (renameBottom g e a) (t, w) = K (renameBottom g e a') (t', w') := by
      rw [← e1, ← e1']
      exact congrArg (fun q => (h.straighten μ q : Space)) (Subtype.ext heq)
    have e3 := hT.2.2.2.2.2.1 (x₁ := (renameBottom g e a, t, w))
      (x₂ := (renameBottom g e a', t', w')) ⟨ht, hw⟩ ⟨ht', hw'⟩ e2
    rw [Prod.mk.injEq, (renameBottom g e).injective.eq_iff] at e3
    exact Prod.ext e3.1 e3.2
  · intro heq
    obtain ⟨hq, e1⟩ := key a t ht w hw
    refine hT.2.2.2.2.2.2.2 (renameBottom g e a) j t w t' w' ht hw hw' ?_
    have hz : ζ' - 1 ≤ slidTube d μ e K a (t, w) 2 := by
      rw [heq]
      linarith [hζ.circle j t' w' hw']
    rw [← heq, ← e1, h.straighten_of_eq_one μ (q := ⟨_, hq⟩) (h1 _ hz)]
    rfl
  · rw [(ha a).1]
    show Knot.coords3 (boxToCube S.toTangleB _ + footShift d μ a _) + (1, 0, 1) = _
    rw [map_add, add_right_comm, hbt]
    refine congrArg (S.arc _ t + ·) (congrArg (fun z => Knot.coords3 (footShift d μ a z)) ?_)
    show 2 * (S.arc _ t).2.2 / S.height - 1 = _
    rw [hh]
    ring

end FurtherTheory.FootSlide

end
