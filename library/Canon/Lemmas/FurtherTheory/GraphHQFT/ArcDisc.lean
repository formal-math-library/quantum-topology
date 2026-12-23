/-
The cross-sections of the thickened arcs of a ribbon graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Planar
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Tracks

/-!
# Discs across the arcs of a ribbon graph

A thickened arc is a family of discs around the arc.  A circle in the disc at a free end of the arc
is moved along the arc to the meridian.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.disc`

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_homotopic_meridian`
-/

open Set RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {r : Fin Γ.arcs} {e : Bool}
  {t : ℝ} {w : EuclideanSpace ℝ (Fin 2)}

/-- The point at height `t` of a thickened arc, given by its place in the unit disc around the
arc. -/
def disc (r : Fin Γ.arcs) (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : W.W :=
  Γ.arc r ((1 + w 0) / 2, t, w 1)

theorem disc_mem_box (ht : t ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 1) : ((1 + w 0) / 2, t, w 1) ∈ box := by
  have h : ∀ i, |w i| ≤ 1 := fun i => (PiLp.norm_apply_le w i).trans hw
  obtain ⟨h₀, h₀'⟩ := abs_le.1 (h 0)
  exact ⟨⟨by linarith, by linarith⟩, ht, abs_le.1 (h 1)⟩

/-- A point of such a disc other than its centre is off the graph, also in a free end of the arc. -/
theorem disc_notMem (he : ∀ c top, (r, e) ∉ Γ.legs c top) (ht : t ∈ Icc (0 : ℝ) 1)
    (hte : t ≠ level !e) (hw : ‖w‖ ≤ 1) (hw' : w ≠ 0) : Γ.disc r t w ∈ Γ.supportᶜ := by
  have hp := disc_mem_box ht hw
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t', z⟩, ⟨hs, ht', rfl : z = 0⟩, h⟩ := h
    obtain ⟨b, top, hb, h'⟩ := Γ.arc_coupon r c _ hp _ ⟨hs, ht', by norm_num⟩ h.symm
    obtain rfl : b = e := by
      by_contra hbe
      exact hte (h'.trans (congrArg level (Bool.eq_not.2 hbe)))
    exact he c top hb
  · obtain ⟨r', ⟨s, t', z⟩, ⟨rfl : s = 1 / 2, ht', rfl : z = 0⟩, h⟩ := h
    have hq : ((1 / 2 : ℝ), t', (0 : ℝ)) ∈ box := ⟨by norm_num, ht', by norm_num⟩
    by_cases hr : r' = r
    · subst hr
      have h' := Γ.injOn_thick (.inl r') hq hp h
      refine hw' (PiLp.ext fun i => ?_)
      fin_cases i
      · have : 1 / 2 = (1 + w 0) / 2 := congrArg Prod.fst h'
        change w 0 = 0
        linarith
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h').symm
    · exact (Γ.arc_disjoint r' r hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) h

/-- A circle around a free end of an arc, from a point above the arc, is moved along the arc to the
meridian. -/
theorem exists_homotopic_meridian (he : ∀ c top, (r, e) ∉ Γ.legs c top) (hw : ‖w‖ ≤ 1)
    (hw' : 0 < w 1) {b : ↥Γ.supportᶜ} {δ : Path b b}
    (hδ : ∀ s, (δ s : W.W) = Γ.disc r (level e) (rot (2 * Real.pi * s) w)) :
    ∃ ρ : Path b (Γ.copy (.inl r)), (∀ s, (ρ s : W.W) ∈ Γ.above (.inl r)) ∧
      ((ρ.trans (Γ.meridian r)).trans ρ.symm).Homotopic δ := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap w v
  let h : ℝ → ℝ := AffineMap.lineMap (level e) (1 / 2)
  let f : ℝ × ℝ → W.W := fun z => Γ.disc r (h z.1) (rot (2 * Real.pi * z.2) (g z.1))
  have hg : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ 1 ∧ 0 < g u 1 := fun u hu => by
    constructor
    · refine mem_closedBall_zero_iff.1 ((convex_closedBall 0 1).lineMap_mem
        (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 ?_) hu)
      simp [v, EuclideanSpace.norm_eq]
    · have : g u 1 = (1 - u) * w 1 + u := by simp [g, v, AffineMap.lineMap_apply_module]
      rw [this]
      rcases hu.1.eq_or_lt with rfl | h
      · simpa using hw'
      · nlinarith [hu.2]
  have hh : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ Icc (0 : ℝ) 1 ∧ h u ≠ level !e := fun u hu => by
    refine ⟨(convex_Icc (0 : ℝ) 1).lineMap_mem (level_mem e) (by norm_num) hu, fun h₀ => ?_⟩
    have : h u = (1 - u) * level e + u / 2 := by
      simp [h, AffineMap.lineMap_apply_module, div_eq_mul_inv]
    rw [this] at h₀
    cases e <;> simp [level] at h₀ <;> linarith [hu.1, hu.2]
  have hf : ContinuousOn f K := by
    refine (Γ.continuousOn_thick (.inl r)).comp (Continuous.continuousOn ?_) fun z hz =>
      disc_mem_box (hh _ hz.1).1 ((norm_rot _ _).trans_le (hg _ hz.1).1)
    have h₁ : Continuous fun z : ℝ × ℝ => rot (2 * Real.pi * z.2) (g z.1) :=
      continuous_rot.comp (f := fun z : ℝ × ℝ => (2 * Real.pi * z.2, g z.1))
        ((continuous_const.mul continuous_snd).prodMk
          (AffineMap.lineMap_continuous.comp continuous_fst))
    have h₂ : ∀ i, Continuous fun z : ℝ × ℝ => rot (2 * Real.pi * z.2) (g z.1) i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h₁
    exact ((continuous_const.add (h₂ 0)).div_const 2).prodMk
      ((AffineMap.lineMap_continuous.comp continuous_fst).prodMk (h₂ 1))
  have hfK : MapsTo f K Γ.supportᶜ := fun z hz => by
    refine Γ.disc_notMem he (hh _ hz.1).1 (hh _ hz.1).2 ((norm_rot _ _).trans_le (hg _ hz.1).1) ?_
    rw [← norm_pos_iff, norm_rot, norm_pos_iff]
    exact fun h₀ => (hg _ hz.1).2.ne' (by rw [h₀]; rfl)
  have hs : ∀ s t s' t' q, seg s t s' t' q ∈ K := fun s t s' t' q =>
    ⟨Subtype.prop (mix s s' q), Subtype.prop (mix t t' q)⟩
  let ρ : Path b (Γ.copy (.inl r)) :=
    { toFun := fun s => ⟨f (s, 0), hfK ⟨s.2, by norm_num⟩⟩
      continuous_toFun := (hf.comp_continuous (f := fun s : I => ((s : ℝ), (0 : ℝ))) (by fun_prop)
        fun s => ⟨s.2, by norm_num⟩).subtype_mk _
      source' := Subtype.ext (by
        refine Eq.trans ?_ (hδ 0).symm |>.trans (congrArg Subtype.val δ.source)
        simp [f, g, h])
      target' := Subtype.ext (by
        simp [f, g, h, v, disc, copyPoint, centre, thick]) }
  have hm : ∀ q, mix 0 1 q = q := fun q => by rw [mix_zero, one_mul]
  refine ⟨ρ, fun s => ?_, ?_⟩
  · refine ⟨_, ⟨disc_mem_box (hh s s.2).1 ((norm_rot _ _).trans_le (hg s s.2).1), ?_⟩, rfl⟩
    simpa using (hg s s.2).2
  have hK : Convex ℝ K := (convex_Icc 0 1).prod (convex_Icc 0 1)
  refine GraphHQFT.homotopic_of_convex hK hf hfK
    (((seg 0 0 1 0).trans (seg 1 0 1 1)).trans (seg 1 1 0 1)).continuous (seg 0 0 0 1).continuous
    (trans_mem (trans_mem (hs _ _ _ _) (hs _ _ _ _)) (hs _ _ _ _)) (hs _ _ _ _) (by simp)
    (by simp) (trans_eq (trans_eq (fun q => ?_) fun q => ?_) fun q => ?_) fun q => ?_
  · change f (q, 0) = f (mix 0 1 q, mix 0 0 q)
    rw [hm, mix_self]
    rfl
  · change _ = f (mix 1 1 q, mix 0 1 q)
    rw [hm, mix_self]
    simp [f, g, h, v, disc, rot, meridian, add_div, neg_div, sub_eq_add_neg]
  · change f (unitInterval.symm q, 0) = f (mix 1 0 q, mix 1 1 q)
    rw [mix_self]
    simp [f, mix]
  · change _ = f (mix 0 0 q, mix 0 1 q)
    rw [hm, mix_self]
    exact (hδ q).trans (by simp [f, g, h])

end FurtherTheory.GraphHQFT.RibbonGraph
