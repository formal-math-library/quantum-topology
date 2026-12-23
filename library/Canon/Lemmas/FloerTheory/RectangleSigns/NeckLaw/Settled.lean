/-
Families over the triangle that settle at the three ends to tamed paths read at abscissas.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fields
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle

/-!
# Settled families

A family over the triangle is settled when it is smooth and tamed at every point as a tamed family
is, and deep in each of the three ends it is a tamed path read at an abscissa that has a limit with
all derivatives.  A tamed family is settled, with the abscissa of the strip, and so is a family
read at the rotated points, whose abscissa tends to that of the strip or to the reflected one.

## Main definitions

* `FloerTheory.RectangleSigns.SettlesTo`: one end.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily`: settled families.

## Main results

* `FloerTheory.RectangleSigns.endLimit_comp_within`: smooth functions of an abscissa and a value.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.scaled`: scaling keeps settled families.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.isOverTriangle_scaled`: the moved
  representative.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint frameStructure IsOverTriangle
  triangleOperator)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The limit of an abscissa in `[0, 1]` is in `[0, 1]`. -/
theorem endLimit_mem_Icc {a : ℝ × ℝ → ℝ} {α : ℝ → ℝ} {σ : ℤˣ} (ha : EndLimit a α σ) {T₀ : ℝ}
    (hI : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 → a p ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : α s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨T, δ, C, hT, -, -, hδ, -, hd⟩ := ha.exists_bounds_ge T₀
  have hlim : Tendsto (fun t => a (endMap σ (s, t))) atTop (𝓝 (α s)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
      norm_nonneg _) ((eventually_ge_atTop T).mono fun t ht => hd (s, t) ⟨hs, ht⟩) ?_)
    simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
  refine isClosed_Icc.mem_of_tendsto hlim ((eventually_ge_atTop T).mono fun t ht => ?_)
  refine hI _ (Transverse.endMap_mem_strip σ ⟨hs, mem_univ _⟩) (hT.trans (le_of_le_of_eq ht ?_))
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]

/-- **Smooth functions of an abscissa and a value.** A function smooth on the product of `[0, 1]`
and an open set has at an end its value at the limits. -/
theorem endLimit_comp_within {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℝ × ℝ → ℝ}
    {α : ℝ → ℝ} {f : ℝ × ℝ → E} {l : ℝ → E} {σ : ℤˣ} (ha : EndLimit a α σ) {T₀ : ℝ}
    (hI : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 → a p ∈ Icc (0 : ℝ) 1) (hf : EndLimit f l σ)
    {Φ : ℝ × E → G} {V : Set E} (hV : IsOpen V) (hΦ : ContDiffOn ℝ ∞ Φ (Icc (0 : ℝ) 1 ×ˢ V))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, l s ∈ V) :
    EndLimit (fun p => Φ (a p, f p)) (fun s => Φ (α s, l s)) σ := by
  have hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (0 : ℝ) 1 := fun s hs => endLimit_mem_Icc ha hI hs
  have hK : IsCompact (l '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hf.contDiffOn_limit.continuousOn
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_cthickening_subset_open hV (image_subset_iff.2 hl)
  set Y := Metric.thickening ρ (l '' Icc 0 1)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Y) :=
    (uniqueDiffOn_Icc zero_lt_one).prod Metric.isOpen_thickening.uniqueDiffOn
  have hb : HasUniformDerivBounds ⊤ (fun _ : Unit => Φ) (Icc (0 : ℝ) 1 ×ˢ Y) :=
    .of_contDiffOn_isCompact (hΦ.of_le le_rfl) ((uniqueDiffOn_Icc zero_lt_one).prod
      hV.uniqueDiffOn) (isCompact_Icc.prod hK.cthickening) (prod_mono Subset.rfl hsub)
      (prod_mono Subset.rfl (Metric.thickening_subset_cthickening _ _)) hu
  obtain ⟨L, hL0, hL⟩ := hb.exists_norm_fderivWithin_le le_top hu
  obtain ⟨T, δ, C, hTT, -, hC, hδ, hfb, hfd⟩ := (ha.prodMk hf).exists_bounds_ge T₀
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hδ)).const_mul C).eventually
      (gt_mem_nhds (show C * 0 < ρ by simpa using hρ)))
  set T' := max T M
  have hTT' : T ≤ T' := le_max_left _ _
  have hmem : ∀ p ∈ halfStrip T', a (endMap σ p) ∈ Icc (0 : ℝ) 1 ∧
      f (endMap σ p) ∈ Metric.ball (l p.1) ρ := fun p hp => by
    refine ⟨hI _ (Transverse.endMap_mem_strip σ (Transverse.halfStrip_subset_strip T' hp))
      ((hTT.trans hTT').trans (le_of_le_of_eq hp.2 ?_)), mem_ball_iff_norm.2 ?_⟩
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
    · refine ((norm_snd_le _).trans (hfd p (halfStrip_anti hTT' hp))).trans_lt ?_
      simpa [neg_mul] using hM p.2 ((le_max_right _ _).trans hp.2)
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, Metric.ball (l s) ρ ⊆ Y := fun s hs =>
    Metric.ball_subset_thickening (mem_image_of_mem l hs) ρ
  refine ⟨hΦ.comp (ha.contDiffOn_limit.prodMk hf.contDiffOn_limit)
    fun s hs => ⟨hα s hs, hl s hs⟩, T', δ, L * C, hδ, hasBoundedDerivs_of_uniformBounds
      (hb.comp (uniformBounds_of_hasBoundedDerivs (Transverse.hasBoundedDerivs_mono hTT' hfb)) hu
        (uniqueDiffOn_halfStrip T') fun _ p hp =>
          ⟨(hmem p hp).1, hball p.1 hp.1 (hmem p hp).2⟩), fun p hp => ?_⟩
  have h := ((convex_Icc (0 : ℝ) 1).prod (convex_ball (l p.1) ρ))
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderivWithin ℝ Φ (Icc 0 1 ×ˢ Y))
    (fun z hz => (((hb.1 ()).differentiableOn (by simp) z ⟨hz.1, hball p.1 hp.1 hz.2⟩)
      |>.hasFDerivWithinAt).mono (prod_mono Subset.rfl (hball p.1 hp.1)))
    (fun z hz => hL () z ⟨hz.1, hball p.1 hp.1 hz.2⟩)
    (x := (α p.1, l p.1)) (y := (a (endMap σ p), f (endMap σ p)))
    ⟨hα p.1 hp.1, Metric.mem_ball_self hρ⟩ (hmem p hp)
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfd p (halfStrip_anti hTT' hp)) hL0

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Deep in the end `σ` of the coordinates `e` the family is a tamed path for `T`, `T'` read at an
abscissa in `[0, 1]` with a limit. -/
def SettlesTo (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (e : ℝ × ℝ → ℝ × ℝ) (T T' : Set X)
    (σ : ℤˣ) : Prop :=
  ∃ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (a : ℝ × ℝ → ℝ) (α : ℝ → ℝ) (R : ℝ),
    IsTamedPath T T' J ∧ EndLimit a α σ ∧ ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      a p ∈ Icc (0 : ℝ) 1 ∧ K (stripPoint (e p)) = J (a p)

/-- The family is smooth on the triangle, squares to `-1`, at every point one form tames all its
members, the tangent vectors of each of the three subsets being isotropic for it, and deep in each
end it is a tamed path of that end read at an abscissa with a limit. -/
structure IsSettledTriangleFamily (Tα Tβ Tγ : Set X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  /-- The coefficients are smooth in the point of the triangle and the coordinates together. -/
  contDiffOn : ∀ x₀ : X, ContDiffOn ℝ ∞
    (fun a : (ℝ × ℝ) × (Fin d → ℂ) => coefficients (fun _ => K (stripPoint a.1)) x₀ (0, a.2))
    (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
  /-- The members are almost complex structures. -/
  sq : ∀ p ∈ triangleStrip, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    K (stripPoint p) q (K (stripPoint p) q w) = -w
  /-- At every point one form tames the members, the three subsets being isotropic. -/
  tamed : ∀ q : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧
    (∀ p ∈ triangleStrip, ∀ w : Fin d → ℂ, w ≠ 0 →
      0 < β w (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q w)) ∧
    ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
      ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0
  /-- The end at the first vertex. -/
  left : SettlesTo K id Tα Tβ (-1)
  /-- The middle end. -/
  corner : SettlesTo K cornerPoint Tβ Tγ (-1)
  /-- The end at the last vertex. -/
  right : SettlesTo K id Tα Tγ 1

variable {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- A tamed path read at a smooth abscissa in `[0, 1]` is tamed. -/
theorem isTamedPath_reparam {T T' : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedPath T T' J) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ ∞ α (Icc 0 1)) (hm : MapsTo α (Icc 0 1) (Icc 0 1)) :
    IsTamedPath T T' fun s => J (α s) := by
  refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
    ⟨fun s hs q w => hJ.1.1 (α s) (hm hs) q w, fun z => ?_⟩, fun q => ?_⟩
  · exact ((contDiffOn_coefficients hJ.1.2 z).comp
      (f := fun b : ℝ × (Fin d → ℂ) => (α b.1, b.2))
      ((hα.comp contDiff_fst.contDiffOn fun b hb => hb.1).prodMk contDiff_snd.contDiffOn)
      fun b hb => ⟨hm hb.1, hb.2⟩).congr fun b _ => rfl
  · obtain ⟨β, hβ, hpos, hiso, hiso'⟩ := hJ.2 q
    exact ⟨β, hβ, fun s hs => hpos (α s) (hm hs), hiso, hiso'⟩

/-- **A tamed family is settled.** -/
theorem _root_.FarFloer.Signs.IsTamedTriangleFamily.settled
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) : IsSettledTriangleFamily Tα Tβ Tγ K := by
  obtain ⟨Jab, Jbc, Jac, R, -, hab, hbc, hac, hs⟩ := hK.exists_endPaths
  have hfst : ∀ σ : ℤˣ, EndLimit (fun p : ℝ × ℝ => p.1) (fun s => s) σ := fun σ =>
    EndLimit.of_fst contDiffOn_id σ
  refine ⟨hK.contDiffOn, hK.sq, hK.tamed,
    ⟨Jab, _, _, R, hab, hfst _, fun p hp hR => ⟨hp.1, ?_⟩⟩,
    ⟨Jbc, _, _, R, hbc, hfst _, fun p hp hR => ⟨hp.1, ?_⟩⟩,
    ⟨Jac, _, _, R, hac, hfst _, fun p hp hR => ⟨hp.1, ?_⟩⟩⟩ <;> simp at hR
  · exact (hs p.1 hp.1 p.2 (by linarith)).1
  · exact (hs p.1 hp.1 p.2 (by linarith)).2.2
  · simpa using (hs p.1 hp.1 (-p.2) (by linarith)).2.1

namespace IsSettledTriangleFamily

/-- The form at a point tames every member there. -/
theorem exists_form (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (q : X) :
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ p ∈ triangleStrip, IsTamedBy β (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q)) ∧
      ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
        ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0 := by
  obtain ⟨β, hβ, hpos, hiso⟩ := hK.tamed q
  exact ⟨β, fun p hp => ⟨hβ, ContinuousLinearMap.ext fun w => hK.sq p hp q w, hpos p hp⟩, hiso⟩

/-- In a frame the members square to minus one. -/
theorem frameStructure_mul_self (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K₀ ψ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    frameStructure r K p * frameStructure r K p = -1 :=
  frameStructure_sq (hr.2.1 p hp) fun w => hK.sq p hp (r.map p) w

/-- In a frame the members are smooth. -/
theorem contDiffOn_frameStructure (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K₀ ψ) : ContDiffOn ℝ ∞ (frameStructure r K) triangleStrip := by
  intro p hp
  set z := r.map p
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨Tδ, w, ι, φ, hι, hev, -, -⟩ := exists_window hr hp
  obtain ⟨hF, hmem⟩ := contDiffWithinAt_triangleFrameInChart hr hp hz
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q)) triangleStrip p :=
    (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
      |>.comp_contDiffWithinAt p hF
  have hm := contDiffWithinAt_chart_map_of_isFramedOn (isFramedOn_triangle hr) hp hz
  refine ((hi.mul ((hK.contDiffOn z _ ⟨hp, mem_extChartAt_target z⟩)
    |>.comp_of_preimage_mem_nhdsWithin p (contDiffWithinAt_id.prodMk hm) ?_)).mul hF)
    |>.congr_of_eventuallyEq ?_ (frameStructure_eq_chart hr hp hz)
  · filter_upwards [hmem, self_mem_nhdsWithin] with q hq hqs
    exact ⟨hqs, (extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hq⟩
  · filter_upwards [self_mem_nhdsWithin, hmem] with q hqt hqz
    exact frameStructure_eq_chart hr hqt hqz

/-- In a frame a family scaled by one is the family. -/
theorem frameStructure_scaled_one
    (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (r : StripRep d X) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) :
    frameStructure r (FarFloer.Signs.scaledFamily 1 K) p = frameStructure r K p := by
  obtain ⟨β, hβ, -⟩ := hK.exists_form (r.map p)
  exact congrArg (fun J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
    (r.coframe p).comp (J.comp (r.frame p))) (Scaling.scaleToI_one (hβ p hp).sq
      ((hβ p hp).isUnit (right_mem_Icc.2 zero_le_one)).1)

/-- **Scaled by one** the operator is that of the representative. -/
theorem triangleOperator_scaled_one (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    triangleOperator (scaledTriangleRep r K 1) (FarFloer.Signs.scaledFamily 1 K) =
      triangleOperator r K := by
  funext ξ p
  by_cases hp : p ∈ triangleStrip
  · simp only [triangleOperator, if_pos hp]
    rw [scaledTriangleRep_potential_of_eq (hK.frameStructure_scaled_one r hp)
      (hK.frameStructure_mul_self hr hp)]
    show _ • (_ + frameStructure r (FarFloer.Signs.scaledFamily 1 K) p _ + _) = _
    rw [hK.frameStructure_scaled_one r hp]
  · simp [triangleOperator, hp]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {c : ℝ}

/-- **Scaling keeps settled families.** -/
theorem scaled (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (hc : c ∈ Icc (0 : ℝ) 1) :
    IsSettledTriangleFamily Tα Tβ Tγ (FarFloer.Signs.scaledFamily c K) := by
  have hu : ∀ p ∈ triangleStrip, ∀ q : X,
      IsUnit (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q + Scaling.mulI (Fin d → ℂ)) ∧
        IsUnit (1 + c • Scaling.deviation (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q)) :=
    fun p hp q => by
      obtain ⟨β, hβ, -⟩ := hK.exists_form q
      exact (hβ p hp).isUnit hc
  have hend : ∀ {e : ℝ × ℝ → ℝ × ℝ} {T T' : Set X} {σ : ℤˣ}, SettlesTo K e T T' σ →
      SettlesTo (FarFloer.Signs.scaledFamily c K) e T T' σ := fun {e T T' σ} h => by
    obtain ⟨J, a, α, R, hJ, ha, he⟩ := h
    refine ⟨Scaling.scaledPath (fun _ _ => c) J, a, α, R, hJ.scaled hc, ha, fun p hp hR =>
      ⟨(he p hp hR).1, funext fun q => ?_⟩⟩
    show Scaling.scaleToI (E := Fin d → ℂ) c (Scaling.modelMap (K (stripPoint (e p)) q)) = _
    rw [(he p hp hR).2]
    rfl
  refine ⟨fun z b hb => ?_, fun p hp q w => ?_, fun q => ?_, hend hK.left, hend hK.corner,
    hend hK.right⟩
  · have hval := fun (b : (ℝ × ℝ) × (Fin d → ℂ))
        (hb : b ∈ triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) =>
      Scaling.coefficients_scaledPath (J := fun _ => K (stripPoint b.1)) (ρ := fun _ _ => c) z
        (s := 0) hb.2 (hu b.1 hb.1 _).1 (hu b.1 hb.1 _).2
    exact (ContDiffAt.comp_contDiffWithinAt
      (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
      (f := fun b : (ℝ × ℝ) × (Fin d → ℂ) =>
        (c, coefficients (fun _ => K (stripPoint b.1)) z (0, b.2))) b
      (Scaling.contDiffAt_scaleToI (hval b hb).1 (hval b hb).2.1)
      (contDiffWithinAt_const.prodMk (hK.contDiffOn z b hb))).congr
      (fun a ha => (hval a ha).2.2) (hval b hb).2.2
  · exact DFunLike.congr_fun (Scaling.scaleToI_mul_self (hu p hp q).2) w
  · obtain ⟨β, hβ, hiso⟩ := hK.exists_form q
    exact ⟨β, (hβ (1, 0) ⟨⟨by simp, mem_univ _⟩, by simp⟩).form,
      fun p hp w hw => ((hβ p hp).scale hc).pos w hw, hiso⟩

/-- **The moved representative** lies over the class for the scaled family. -/
theorem isOverTriangle_scaled (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (hc : c ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (scaledTriangleRep r K c) (FarFloer.Signs.scaledFamily c K) ψ :=
  isOverTriangle_scaledTriangleRep hr (hK.contDiffOn_frameStructure hr)
    ((hK.scaled hc).contDiffOn_frameStructure hr)
    fun _ hp => (hK.scaled hc).frameStructure_mul_self hr hp

end IsSettledTriangleFamily

end FloerTheory.RectangleSigns

end
