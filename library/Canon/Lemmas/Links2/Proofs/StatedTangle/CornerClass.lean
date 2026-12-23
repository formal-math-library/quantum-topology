/-
The isotopy class of a corner arc.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.CornerChart
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalBands
import Canon.Lemmas.QuantumTrace.BadArc.CornerDepth
import Canon.Lemmas.QuantumTrace.BadArc.CornerNontrivial
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArcShape
import Canon.Published2.StatedSkein.CornerArc

/-!
# The isotopy class of a corner arc

The corner arcs at one boundary puncture with the same two states are isotopic, whatever the chart
at the puncture.  This holds for the corner arcs of the proofs and for the official ones together:
the former represent the latter.

## Main results

* `Published2.Links.StatedTangle.isCornerArc_iff_class`: the class of the corner arcs of a chart.
* `Published2.Links.StatedTangle.class_arcTangle_eq`: it depends only on the puncture.
* `Published2.Links.StatedTangle.represents_cornerArc`: the corner arcs of the proofs.
-/

noncomputable section

open Set Filter Canon Canon.Skein Skein Skein.HalfPlaneBoundary
open Published2.Links.MarkedSurface (puncturedOrientation)
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-- An official corner arc of the chart `ψ` is a stated tangle with the class of the standard
one. -/
theorem isCornerArc_iff_class {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F} (hψ : IsOrientedCorner o ψ)
    {ε ε' : ℤˣ} {T : StatedSurfaceTangle (𝓡∂ 2) F} :
    StatedSkein.IsCornerArc o ψ ε ε' T ↔
      (Quot.mk _ (arcTangle hψ.isTangleParam_arch ε ε') :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) = Quot.mk _ T := by
  constructor
  · rintro ⟨-, f, T₀, hf, h1, h2, h⟩
    refine Eq.trans (Quot.sound (StatedTangle.isotopicB_of_heightChange hf.1 hf.2 ?_)) h
    have e (A : Set (EuclideanHalfSpace 2 × ℝ)) :
        Prod.map (id : F → F) f '' (Prod.map ψ (id : ℝ → ℝ) '' A) = Prod.map ψ f '' A := by
      rw [image_image]
      rfl
    refine Prod.ext ?_ (funext fun l => ?_)
    · rw [h1, arcTangle_arch_bands, e]
    · change T₀.1.2 l = Prod.map (id : F → F) f '' (arcTangle _ ε ε').1.2 l
      rw [h2, arcTangle_arch_ends, image_addEnds, e, e]
      simp only [image_empty]
  · exact fun h => ⟨hψ, id, _, ⟨contDiff_id, fun _ => by simp⟩, arcTangle_arch_bands _ _ _,
      arcTangle_arch_ends _ _ _, h⟩

variable {S : MarkedSurface} {p : S.carrier} {χ : EuclideanHalfSpace 2 → S.carrier}

/-- The standard corner arc of the chart at a puncture. -/
theorem isTangleParam_puncturedChart (h : IsCornerChart S p χ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => puncturedChart h (arch (fun t => 2 * t - 1) t))
        (fun t => t) (1 / 4)) :=
  isTangleParam_verticalBand_arch_of_injOn (contMDiffOn_puncturedChart h)
    (fun _ => preservesAt_puncturedChart h) ((injOn_puncturedChart h).mono fun _ hx => hx.1)
    (fun _ => puncturedChart_mem_boundary_iff h) contDiffOn_id (by norm_num) (by norm_num)

/-- **Corner arcs of one puncture.**  The standard corner arcs of an official chart at a boundary
puncture and of a chart of the proofs at this puncture are isotopic. -/
theorem class_arcTangle_eq (h : IsCornerChart S p χ) {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsOrientedCorner (puncturedOrientation S) ψ)
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p)) (ε ε' : ℤˣ) :
    (Quot.mk _ (arcTangle hψ.isTangleParam_arch ε ε') :
      StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) ℤˣ) =
        Quot.mk _ (arcTangle (isTangleParam_puncturedChart h) ε ε') := by
  obtain ⟨δ, hδ, hG⟩ := exists_pos_forall_eq_puncturedChart h hψ hp
  obtain ⟨c, hc, hcδ, hc3⟩ : ∃ c > 0, c < δ ∧ c < 3 :=
    ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, (min_le_left _ _).trans_lt (half_lt_self hδ),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨T, hT, hTV, e⟩ := CornerDepth.exists_isVerticalArc_class_eq hψ.1 hψ.2.1 hψ.2.2.1
    hψ.2.2.2.1 hc hc3 hψ.isTangleParam_arch ε ε'
  rw [e]
  have hend (s : ℝ) (hs : s ≠ 0) (hsδ : |s| < δ) : ∃ b, |b| < 3 ∧ 0 < s * b ∧
      ψ (halfPlanePt 0 s) = puncturedChart h (halfPlanePt 0 b) := by
    have h0 : (halfPlanePt 0 s).1 0 = 0 := max_self 0
    have hn : ‖(halfPlanePt 0 s).1‖ = |s| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, halfPlanePt_val_one]
      simp [Real.sqrt_sq_eq_abs]
    have hne : halfPlanePt 0 s ≠ 0 := PuncturedHalfPlane.ne_zero_of_val (.inr hs)
    obtain ⟨y, hy, ey, hsy⟩ := hG _ hne (hn.trans_lt hsδ)
    have hy0 : y.1 0 = 0 := by
      rwa [← puncturedChart_mem_boundary_iff h hy.1, ey, hψ.2.2.2.1 _ hne]
    exact ⟨y.1 1, hy.2 1, hsy h0, by rw [← eq_halfPlanePt_zero hy0 rfl, ey]⟩
  obtain ⟨a, ha, has, ea⟩ := hend (-c) (by linarith) (by rwa [abs_neg, abs_of_pos hc])
  obtain ⟨b, hb, hbs, eb⟩ := hend c hc.ne' (by rwa [abs_of_pos hc])
  have ha0 : a < 0 := (neg_iff_neg_of_mul_pos has).1 (neg_neg_of_pos hc)
  have hb0 : 0 < b := (pos_iff_pos_of_mul_pos hbs).1 hc
  refine StatedTangle.class_eq_of_isVerticalArc_cornerSquare (contMDiffOn_puncturedChart h)
    (fun _ => preservesAt_puncturedChart h) ((injOn_puncturedChart h).mono fun _ hx => hx.1)
    (fun _ => puncturedChart_mem_boundary_iff h) hT (isVerticalArc_arcTangle_verticalBand
      (by norm_num) (isTangleParam_puncturedChart h) (injOn_arch_of_injOn_cornerSquare
        ((injOn_puncturedChart h).mono fun _ hx => hx.1)) ε ε') (fun q hq => ?_) (fun q hq => ?_)
    ha hb (a' := -1) (b' := 1) (by norm_num) (by norm_num) (mul_neg_of_neg_of_pos ha0 hb0)
    (by linarith) (by linarith) ea eb (by rw [arch_zero_eq_halfPlanePt])
    (by rw [arch_one_eq_halfPlanePt]) fun _ => by norm_num
  · obtain ⟨x, hx, hxc, ex⟩ := hTV q hq
    obtain ⟨y, hy, ey, -⟩ := hG x hx (hxc.trans_lt hcδ)
    exact ⟨y, hy, ey.trans ex.symm⟩
  · rw [arcTangle_arch_bands] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact ⟨r.1, cornerCurve_subset_cornerSquare hr.1, rfl⟩

/-- The corner arcs of the proofs lie over the punctured half-square of the chart. -/
theorem exists_eq_puncturedChart (h : IsCornerChart S p χ) (ε ε' : ℤˣ)
    {x : FramedPoint S.punctured} (hx : x ∈ (h.cornerArc ε ε').support) :
    ∃ y ∈ cornerSquare, puncturedChart h y = x.proj.1 := by
  obtain ⟨q, ⟨h0, hq, -⟩, e⟩ := (h.image_support_cornerArc ε ε').le (mem_image_of_mem _ hx)
  have e' : χ (halfPlanePoint q) = x.proj.1 := congrArg (fun z => z.1.1) e
  have hv : (halfPlanePoint q).1 0 = q 0 ∧ (halfPlanePoint q).1 1 = q 1 := by
    simp [halfPlanePoint, h0]
  have hne : halfPlanePoint q ≠ 0 := PuncturedHalfPlane.ne_zero_of_val (by
    rw [hv.1, hv.2]
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hq
    norm_num at hq)
  refine ⟨halfPlanePoint q, ⟨hne, fun k => ?_⟩, Subtype.ext ((coe_puncturedChart h hne).trans e')⟩
  fin_cases k
  · exact hv.1 ▸ abs_lt.2 ⟨by linarith, by nlinarith [sq_nonneg (q 1)]⟩
  · exact hv.2 ▸ abs_lt.2 ⟨by nlinarith [sq_nonneg (q 0)], by nlinarith [sq_nonneg (q 0)]⟩

/-- The middle line of a vertical band. -/
theorem uprightBand_zero {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    (r : ℝ) (γ : ℝ → FramedPoint F) (t : ℝ) : uprightBand r γ (t, 0) = (γ t).proj :=
  Prod.ext rfl (show (γ t).proj.2 + r * 0 = _ by rw [mul_zero, add_zero])

/-- **The corner arcs of the proofs** are represented by the standard corner arc of the chart. -/
theorem represents_cornerArc (h : IsCornerChart S p χ) (ε ε' : ℤˣ) :
    Represents (h.cornerArc ε ε') (arcTangle (isTangleParam_puncturedChart h) ε ε') := by
  have he := (h.isCornerArc ε ε').isEmbeddedDiagram
  obtain ⟨T, hT, -⟩ := exists_isEmbedded he
  have hb := (hT.isBandsOf ⟨he.1, he.2.1⟩).represents
  refine (classEquiv_mk_eq_iff S.puncturedOrientation).1
    (((classEquiv_mk_eq_iff S.puncturedOrientation).2 hb).trans ?_)
  obtain ⟨r, hr, hp, hT⟩ := hT
  have e₀ : (fun i : Fin 0 => uprightBand r ((h.cornerArc ε ε').loop i)) = fun i => i.elim0 :=
    funext fun i => i.elim0
  have e₁ : (fun j : Fin 1 => uprightBand r ((h.cornerArc ε ε').arc j)) =
      fun _ => uprightBand r ((h.cornerArc ε ε').arc (0 : Fin 1)) :=
    funext fun j => by rw [Subsingleton.elim j 0]
  have hv : T.IsVerticalArc ((h.cornerArc ε ε').endPoint ((0 : Fin 1), false)).proj
      ((h.cornerArc ε ε').endPoint ((0 : Fin 1), true)).proj ε ε' := by
    refine ⟨uprightBand r ((h.cornerArc ε ε').arc (0 : Fin 1)), ?_, ?_, fun _ _ _ _ => rfl,
      fun t _ s _ s' _ hs => ?_, fun t ht t' ht' e => ?_, ?_, ?_⟩
    · change IsTangleParam _ _ (fun i : Fin 0 => uprightBand r ((h.cornerArc ε ε').loop i))
        (fun j : Fin 1 => uprightBand r ((h.cornerArc ε ε').arc j)) at hp
      rwa [e₀, e₁] at hp
    · change T.1 = (bandSystemSet (fun i : Fin 0 => uprightBand r ((h.cornerArc ε ε').loop i))
        (fun j : Fin 1 => uprightBand r ((h.cornerArc ε ε').arc j)),
        bandEnds (fun j : Fin 1 => uprightBand r ((h.cornerArc ε ε').arc j))
          fun _ b => bif b then ε' else ε) at hT
      rwa [e₀, e₁] at hT
    · exact add_lt_add_right (mul_lt_mul_of_pos_left hs hr) _
    · exact (he.2.2.2.2 (0 : Fin 1) (0 : Fin 1) t ht t' ht' e).2
    · exact uprightBand_zero _ _ _
    · exact uprightBand_zero _ _ _
  have hend (b : Bool) : ((h.cornerArc ε ε').endPoint ((0 : Fin 1), b)).proj =
      (puncturedChart h (halfPlanePt 0 (cond b (1 / 2) (-(1 / 2)))), cond b (3 / 4) (1 / 4)) := by
    have e := h.val_endPoint_cornerArc ε ε' ((0 : Fin 1), b)
    refine Prod.ext (Subtype.ext ?_) (Prod.ext_iff.1 e).2
    have hne : halfPlanePt 0 (cond b (1 / 2) (-(1 / 2))) ≠ 0 :=
      PuncturedHalfPlane.ne_zero_of_val (.inr (by cases b <;> norm_num [halfPlanePt_val_one]))
    refine (Prod.ext_iff.1 e).1.trans ((coe_puncturedChart h hne).trans ?_).symm
    exact congrArg χ (Subtype.ext (by ext i; fin_cases i <;> simp [halfPlanePt, halfPlanePoint]))
  rw [hend, hend] at hv
  refine StatedTangle.class_eq_of_isVerticalArc_cornerSquare (contMDiffOn_puncturedChart h)
    (fun _ => preservesAt_puncturedChart h) ((injOn_puncturedChart h).mono fun _ hx => hx.1)
    (fun _ => puncturedChart_mem_boundary_iff h) hv (isVerticalArc_arcTangle_verticalBand
      (by norm_num) (isTangleParam_puncturedChart h) (injOn_arch_of_injOn_cornerSquare
        ((injOn_puncturedChart h).mono fun _ hx => hx.1)) ε ε') (fun q hq => ?_) (fun q hq => ?_)
    (a := -(1 / 2)) (b := 1 / 2) (a' := -1) (b' := 1) (by norm_num [abs_lt]) (by norm_num [abs_lt])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by rw [arch_zero_eq_halfPlanePt]) (by rw [arch_one_eq_halfPlanePt]) fun _ => by norm_num
  · rw [hT] at hq
    obtain ⟨⟨i, -⟩ | ⟨j, t⟩, hz, -⟩ := (mem_bandSystemSet_uprightBand hr).1 hq
    · exact i.elim0
    · obtain ⟨y, hy, e⟩ := exists_eq_puncturedChart h ε ε' (.inr (mem_iUnion.2 ⟨j, t, t.2, rfl⟩))
      exact ⟨y, hy, e.trans hz⟩
  · rw [arcTangle_arch_bands] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact ⟨r.1, cornerCurve_subset_cornerSquare hr.1, rfl⟩

end Published2.Links.StatedTangle
