/-
The class of a framed tangle whose bottom arcs have been slid about near the floor.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.FloorStrands
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidSurgery
import Canon.Lemmas.Tangle.BlackboardFlat
import Canon.Lemmas.Tangle.Ribbon.SlabSplit
import Canon.Tangle.FramedCategory

/-!
# The class of a slid tangle

Above the slide nothing has changed, and below it there is a braid of graphs.  So the class of the
slid tangle is that of this braid, followed by the class of the tangle before the slide.
-/

open CategoryTheory TangleB Set FiniteTypeFoundations
open scoped unitInterval ContDiff

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f f' k : ℕ} {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} {d : Fin f → I → ℝ × ℝ} {e : Fin f ≃ Fin f'}

/-- **A tangle with straight tubes** consists of vertical strands near the floor. -/
theorem hasFloorStrands_of_straight {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
    {J : Fin k → ℝ × ℂ → Space} {ζ δ : ℝ} (hw : S.width = 2) (hh : S.height = 2)
    (hT : AreTubesOf S K J) (hζ : HasStraightFloor K J ζ) (hδ : ζ < δ)
    (hf : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ ∨ 1 - δ < t → S.arcFrame i t = (0, -1, 0)) :
    HasFloorStrands S ζ (fun i : Fin f => finSumFinEquiv (.inr i : ArcIndex g f))
      fun i b _ => (1 + pairPoint f i (!b), 0) := by
  have hz1 : ∀ z ∈ Icc 0 ζ, z ∈ Icc (0 : ℝ) 1 ∧ 1 - z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨⟨hz.1, by linarith [hz.2, hζ.lt_half]⟩, by linarith [hz.2, hζ.lt_half], by linarith [hz.1]⟩
  have harc : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      S.arc (finSumFinEquiv a) t = Knot.coords3 (K a (t, 0)) + (1, 0, 1) := fun a t ht => by
    rw [((hT.1 a).2 t ht).1]
    exact (coords3_boxToCube hw hh _).symm
  have hend : ∀ (i : Fin f) (b : Bool) (z : ℝ),
      Knot.coords3 (flatEnd (.inr i : ArcIndex g f) b 0 + z • vertical) + (1, 0, 1) =
        (1 + pairPoint f i (!b), 0, z) := fun i b z => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show pairPoint f i (!b) + 1 / (6 * ((f : ℝ) + 1)) * (if !b then 0 else -0) + z * 0 + 1 = _
      cases b <;> simp <;> ring
    · show -((0 : ℝ) / 12) + z * 0 + 0 = 0
      ring
    · show -1 + z * 1 + 1 = z
      ring
  refine ⟨hζ.pos, by linarith [hζ.lt_half], fun i b => contDiff_const, fun i z hz => ?_,
    fun i z hz => ?_, fun j t ht hz => ?_, fun j t => ?_, fun i z hz => ?_⟩
  · rw [harc _ z (hz1 z hz).1, (hζ.straight i 0 z hz).1]
    exact hend i false z
  · rw [harc _ _ (hz1 z hz).2, (hζ.straight i 0 z hz).2]
    exact hend i true z
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
    rw [harc a t ht] at hz
    have hz' : K a (t, 0) 2 + 1 < ζ := hz
    obtain ⟨⟨i, rfl⟩, h⟩ := hζ.arc a t ht 0 (by norm_num) (by linarith)
    exact ⟨⟨i, rfl⟩, h⟩
  · have h1 := ((hT.2.1 j).2 t (mem_univ t)).1
    have h2 := hζ.circle j t 0 (by norm_num)
    rw [h1] at h2
    have h3 : ζ - 1 ≤ 2 * (S.circle j t).2.2 / S.height - 1 := h2
    rw [hh] at h3
    linarith
  · exact ⟨hf _ z (hz1 z hz).1 (Or.inl (hz.2.trans_lt hδ)),
      hf _ _ (hz1 z hz).2 (Or.inr (by linarith [hz.2]))⟩

/-- A tangle with straight tubes has vertical ends. -/
theorem hasVerticalEnds_of_straight {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
    {J : Fin k → ℝ × ℂ → Space} {δ : ℝ} (hw : S.width = 2) (hh : S.height = 2)
    (hT : AreTubesOf S K J) (hδ : 0 < δ) (hK : TubesStraight K (fun _ => 1) δ) :
    S.toTangleB.HasVerticalEnds := by
  intro i
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  have key : ∀ {lo hi : ℝ}, lo < hi → Icc lo hi ⊆ Icc (0 : ℝ) 1 → ∀ (A : Space) (c : ℝ),
      (∀ s ∈ Icc lo hi, K a (s, 0) = A + (c * s) • inward a) → ∀ t ∈ Icc lo hi,
        (deriv (S.arc (finSumFinEquiv a)) t).1 = 0 ∧
          (deriv (S.arc (finSumFinEquiv a)) t).2.1 = 0 := by
    intro lo hi hlt hsub A c hA t ht
    have hg : HasDerivAt (fun s => Knot.coords3 (A + (c * s) • inward a) + ((1, 0, 1) : ℝ × ℝ × ℝ))
        (Knot.coords3 ((c * 1) • inward a)) t :=
      (Knot.coords3.hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_id' t).const_mul c).smul_const (inward a)).const_add A)).add_const _
    rw [Curve.deriv_eq_of_eqOn_Icc hlt ht ((S.arc_contDiff _).differentiable (by norm_num) t)
      hg.differentiableAt fun s hs => ?_, hg.deriv]
    · exact ⟨mul_zero _, mul_zero _⟩
    · rw [← hA s hs, ((hT.1 a).2 s (hsub hs)).1]
      exact (coords3_boxToCube hw hh _).symm
  have hε : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  have hε1 := min_le_right (δ / 2) 1
  have hεδ : min (δ / 2) 1 < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨min (δ / 2) 1, hε, fun t ht => ?_⟩
  rcases ht with ht | ht
  · refine key hε (Icc_subset_Icc_right hε1) (flatEnd a false 0) 1 (fun s hs => ?_) t ht
    exact (hK a 0 s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt hεδ)).1
  · refine key (sub_lt_self 1 hε) (Icc_subset_Icc_left (by linarith))
      (flatEnd a true 0 + inward a) (-1) (fun s hs => ?_) t ht
    have h := (hK a 0 (s - 1) (by
      rw [abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1])).2
    rw [add_sub_cancel] at h
    rw [h, one_mul, sub_smul, one_smul, neg_one_mul, neg_smul]
    abel

/-- The curve, in the box of width two, over which the beginning (`b = false`) or the end of the
bottom arc `i` runs while its feet slide along `d`. -/
def slidStrand (d : Fin f → I → ℝ × ℝ) (μ : ℝ → I) (i : Fin f) (b : Bool) (z : ℝ) : ℝ × ℝ :=
  (1 + pairPoint f i (!b) + 2 / ((f : ℝ) + 1) * (d i (μ (z - 1))).1, (d i (μ (z - 1))).2)

section Slid

variable {μ : ℝ → I} {S : FramedTangleB (g + f') k} {S' : FramedTangleB (g + f) k} {ζ : ℝ}

theorem IsSlidAlong.arc_height (ha : IsSlidAlong d μ e S S') (a : ArcIndex g f) (t : ℝ) :
    (S'.arc (finSumFinEquiv a) t).2.2 = (S.arc (finSumFinEquiv (renameBottom g e a)) t).2.2 := by
  rw [ha.arc]
  show _ + footShift d μ a _ 2 = _
  rw [footShift_two, add_zero]

/-- **A slid tangle** consists near the floor of strands which follow the feet. -/
theorem IsSlidAlong.hasFloorStrands (ha : IsSlidAlong d μ e S S')
    (he : ∀ i, d i 1 = (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ), 0))
    (hμ : ∀ i, ContDiff ℝ ∞ fun z => d i (μ z))
    (hS : HasFloorStrands S ζ (fun i : Fin f' => finSumFinEquiv (.inr i : ArcIndex g f'))
      fun i b _ => (1 + pairPoint f' i (!b), 0)) :
    HasFloorStrands S' ζ (fun i : Fin f => finSumFinEquiv (.inr i : ArcIndex g f))
      (slidStrand d μ) := by
  have hp : ∀ (i : Fin f) (b : Bool) (z : ℝ),
      ((1 + pairPoint f' (e i) (!b), 0, z) : ℝ × ℝ × ℝ) +
        Knot.coords3 (footShift d μ (.inr i : ArcIndex g f) (z - 1)) =
          ((slidStrand d μ i b z).1, (slidStrand d μ i b z).2, z) := fun i b z => by
    refine Prod.ext ?_ (Prod.ext ?_ (add_zero _))
    · show 1 + pairPoint f' (e i) (!b) +
        2 / ((f : ℝ) + 1) * ((d i (μ (z - 1))).1 - (d i 1).1) = _
      rw [he, pairPoint_rename, slidStrand]
      ring
    · show 0 + ((d i (μ (z - 1))).2 - (d i 1).2) = _
      rw [he, sub_zero, zero_add]
      rfl
  refine ⟨hS.pos, hS.le_one, fun i b => ?_, fun i z hz => ?_, fun i z hz => ?_, fun j t ht hz => ?_,
    fun j t => ?_, fun i z hz => ?_⟩
  · have hd := (hμ i).comp (contDiff_id.sub (contDiff_const (c := (1 : ℝ))))
    exact (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp hd))).prodMk
      (contDiff_snd.comp hd)
  · have e1 : S.arc (finSumFinEquiv (renameBottom g e (.inr i))) z = _ := hS.start (e i) z hz
    rw [ha.arc, e1]
    exact hp i false z
  · have e1 : S.arc (finSumFinEquiv (renameBottom g e (.inr i))) (1 - z) = _ := hS.last (e i) z hz
    rw [ha.arc, e1]
    exact hp i true z
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
    rw [ha.arc_height] at hz
    obtain ⟨⟨i, hi⟩, ht'⟩ := hS.arc _ t ht hz
    refine ⟨⟨e.symm i, congrArg finSumFinEquiv ((renameBottom g e).injective ?_)⟩, ht'⟩
    refine Eq.trans ?_ (finSumFinEquiv.injective hi)
    exact congrArg Sum.inr (e.apply_symm_apply i)
  · rw [ha.circle]
    exact hS.circle j t
  · rw [ha.arcFrame]
    exact hS.frame (e i) z hz

/-- Above the slide the arcs are those of the tangle before. -/
theorem IsSlidAlong.eq_above (ha : IsSlidAlong d μ e S S') (hμ : ∀ z, ζ - 1 ≤ z → μ z = 1)
    {a : ArcIndex g f} {t : ℝ} (ht : ζ < (S.arc (finSumFinEquiv (renameBottom g e a)) t).2.2) :
    S'.arc (finSumFinEquiv a) t = S.arc (finSumFinEquiv (renameBottom g e a)) t ∧
      deriv (S'.arc (finSumFinEquiv a)) t =
        deriv (S.arc (finSumFinEquiv (renameBottom g e a))) t := by
  have h : S'.arc (finSumFinEquiv a) =ᶠ[nhds t] S.arc (finSumFinEquiv (renameBottom g e a)) := by
    have hc := (S.arc_contDiff (finSumFinEquiv (renameBottom g e a))).continuous.snd.snd
    filter_upwards [(hc.tendsto t).eventually (lt_mem_nhds ht)] with s hs
    rw [ha.arc, footShift_of_eq_one d a (hμ _ (by linarith)), map_zero, add_zero]
  exact ⟨h.eq_of_nhds, h.deriv_eq⟩

/-- **Above the slide** the oriented image is that of the tangle before. -/
theorem IsSlidAlong.mem_orientedCarrier_iff (ha : IsSlidAlong d μ e S S')
    (hμ : ∀ z, ζ - 1 ≤ z → μ z = 1) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : ζ < q.1.2.2) :
    q ∈ S'.toTangleB.orientedCarrier ↔ q ∈ S.toTangleB.orientedCarrier := by
  refine or_congr ?_ (by rw [ha.circle])
  constructor
  · rintro ⟨j, t, ht, k, hk, rfl⟩
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨h1, h2⟩ := ha.eq_above hμ (hq.trans_eq (ha.arc_height a t))
    exact ⟨_, t, ht, k, hk, by rw [h1, h2]⟩
  · rintro ⟨j, t, ht, k, hk, rfl⟩
    obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨a, rfl⟩ := (renameBottom g e).surjective a'
    obtain ⟨h1, h2⟩ := ha.eq_above hμ hq
    exact ⟨_, t, ht, k, hk, by rw [h1, h2]⟩

/-- **Above the slide** the framing is that of the tangle before. -/
theorem IsSlidAlong.mem_framing_iff (ha : IsSlidAlong d μ e S S')
    (hμ : ∀ z, ζ - 1 ≤ z → μ z = 1) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : ζ < q.1.2.2) :
    q ∈ S'.framing ↔ q ∈ S.framing := by
  refine or_congr ?_ (by rw [ha.circle, ha.circleFrame])
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨h1, -⟩ := ha.eq_above hμ (hq.trans_eq (ha.arc_height a t))
    exact ⟨_, t, ht, by rw [h1, ha.arcFrame]⟩
  · rintro ⟨j, t, ht, rfl⟩
    obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨a, rfl⟩ := (renameBottom g e).surjective a'
    obtain ⟨h1, -⟩ := ha.eq_above hμ hq
    exact ⟨_, t, ht, by rw [h1, ha.arcFrame]⟩

/-- **The class of a slid tangle** is that of the braid which the feet run through, followed by the
class of the tangle before the slide. -/
theorem IsSlidAlong.isMember_comp (ha : IsSlidAlong d μ e S S') (hd : ∀ i, d i 0 = 0)
    (he : ∀ i, d i 1 = (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ), 0))
    (hμ : ∀ i, ContDiff ℝ ∞ fun z => d i (μ z)) (hw : S.width = 2) (hh : S.height = 2)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds)
    (hS : HasFloorStrands S ζ (fun i : Fin f' => finSumFinEquiv (.inr i : ArcIndex g f'))
      fun i b _ => (1 + pairPoint f' i (!b), 0)) {η ζ₀ ζ₁ : ℝ} (hη : 0 < η) (hη₀ : η ≤ ζ₀)
    (h01 : ζ₀ < ζ₁) (h1 : ζ₁ < ζ) (hμ0 : ∀ z < η - 1, μ z = 0) (hμ1 : ∀ z, ζ₀ - 1 ≤ z → μ z = 1)
    {u v w : FT} {G : u ⟶ v} {F : v ⟶ w} (hF : FT.IsMember F S) (hu : S'.HasEnds u w)
    (hG : ∀ {a₁ k₁ : ℕ} (X : FramedTangleB a₁ k₁), X.width = 2 → X.height = ζ₁ →
      X.toTangleB.orientedCarrier = ⋃ (i) (b), Curve.graphRays ζ₁ (slidStrand d μ i b) b →
      X.framing = ⋃ (i) (b), Curve.graphFrames ζ₁ (slidStrand d μ i b) (fun _ => 0) →
        FT.IsMember G X) : FT.IsMember (G ≫ F) S' := by
  have hS' := ha.hasFloorStrands he hμ hS
  have hζ2 : ζ ≤ 1 := hS.le_one
  have hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (ζ₀ + ζ₁) / 2 ≤ q.1.2.2 →
      (q ∈ S'.toTangleB.orientedCarrier ↔ q ∈ S.toTangleB.orientedCarrier) := fun q hq =>
    ha.mem_orientedCarrier_iff hμ1 (by linarith)
  have hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (ζ₀ + ζ₁) / 2 ≤ q.1.2.2 →
      (q ∈ S'.framing ↔ q ∈ S.framing) := fun q hq => ha.mem_framing_iff hμ1 (by linarith)
  have hrest : ∀ i b, ∀ z < η, (slidStrand d μ i b z).2 = 0 ∧ deriv (slidStrand d μ i b) z = 0 := by
    intro i b z hz
    have h2 : ∀ y < η, slidStrand d μ i b y = (1 + pairPoint f i (!b), 0) := fun y hy => by
      rw [slidStrand, hμ0 _ (by linarith), hd]
      simp
    refine ⟨by rw [h2 z hz], ?_⟩
    have h3 : slidStrand d μ i b =ᶠ[nhds z] fun _ => (1 + pairPoint f i (!b), 0) := by
      filter_upwards [gt_mem_nhds hz] with y hy using h2 y hy
    rw [h3.deriv_eq, deriv_const]
  have hcomp : FramedHom.IsComp G F (FramedHom.mk S' hu) := by
    refine FramedHom.isComp_of_lower_slab (T := S') (T' := S) (hw.trans ha.width.symm)
      (hh.trans ha.height.symm) (ζ₀ := (ζ₀ + ζ₁) / 2) (ζ := ζ₁) (ζ₁ := ζ) (by linarith)
      (by linarith) h1 (by rw [ha.height]; linarith) hoc hfr
      (hS.vertical le_rfl fun i b z _ => ⟨rfl, deriv_const _ _⟩) hS.flat ?_ ?_ ?_ ?_
      (fun X hX _ _ => ?_) hF (FramedHom.isClassOf_mk S' hu)
    · exact FramedTangleB.isVerticalAt_of_forall_mem_orientedCarrier_of_mem_Ioo (z₀ := -1)
        (z₁ := η) ⟨by norm_num, hη⟩ fun q hq hz => hS'.vertical (by linarith) hrest q hq hz.2
    · exact FramedTangleB.isFlatAt_of_forall_mem_framing_of_mem_Ioo (z₀ := -1) (z₁ := ζ)
        ⟨by norm_num, hS.pos⟩ fun q hq hz => hS'.flat q hq hz.2
    · rw [ha.height, ← hh]
      exact FramedTangleB.isVerticalAt_of_orientedCarrier_iff (ζ₀ := (ζ₀ + ζ₁) / 2)
        (by rw [hh]; linarith) (fun q hq => (hoc q hq).symm) (hv.isVerticalAt (Or.inr rfl))
    · rw [ha.height, ← hh]
      exact FramedTangleB.isFlatAt_of_framing_iff (ζ₀ := (ζ₀ + ζ₁) / 2)
        (by rw [hh]; linarith) (fun q hq => (hfr q hq).symm) (hb.isFlatAt (Or.inr rfl))
    · obtain ⟨e1, e2⟩ := hS'.eq_of_isSlabOf h1 hX
      exact hG X (hX.1.trans ha.width) (hX.2.1.trans (sub_zero _)) e1 e2
  have h3 := (FramedHom.isComp_iff G F _).1 hcomp
  have h4 : FT.IsMember (FramedHom.comp G F) S' := by
    rw [← h3]
    exact FramedHom.isClassOf_mk S' hu
  exact h4

end Slid

end FurtherTheory.FootSlide

end
