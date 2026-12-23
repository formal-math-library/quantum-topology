/-
The region between two Jordan curves joined by two arcs is an annulus.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The annulus between two Jordan curves

Let `J₀` and `J₁` be Jordan curves in the plane, `J₀` in the inside of `J₁`, joined by two
disjoint arcs that run through the region between the curves.  The two arcs cut this region into
two closed Jordan domains (`Jordan.exists_annulus_decomposition`, two applications of the
theta-curve theorem).  By the Schoenflies theorem each of the two domains is mapped onto the unit
square with prescribed values on the boundary, and the two maps glue to a homeomorphism of the
closed region between the curves onto the cylinder `Circle × [0, 1]` that extends a given
parametrisation of `J₀` (`Jordan.exists_annulus_map`), and may send the first joining arc onto a
fibre (`Jordan.exists_annulus_map_cut`).

## Main definitions and statements

* `Jordan.unitSquare`: the closed unit square; its boundary is a Jordan curve whose inside is the
  open square.
* `Jordan.squareGlue`: the map on the boundary of the unit square given by four maps of the unit
  interval, one for each side.
* `Jordan.arcPos`, `Jordan.arcNeg`: the two arcs of the circle between two of its points.
* `Jordan.exists_annulus_decomposition`: the region between two Jordan curves joined by two arcs
  is the union of two closed Jordan domains meeting in the two arcs.
-/

open Set Metric

namespace Jordan

/-- A bounded connected open set that is disjoint from a Jordan curve and whose frontier lies in
the curve is the inside of the curve. -/
theorem IsJordanCurve.inside_eq_of_frontier_subset {J U : Set ℂ} (hJ : IsJordanCurve J)
    (hU : IsOpen U) (hUc : IsConnected U) (hb : Bornology.IsBounded U) (hfr : frontier U ⊆ J)
    (hdisj : Disjoint U J) : inside J = U := by
  obtain ⟨a, ha⟩ := hUc.nonempty
  have haJ : a ∉ J := fun h => hdisj.le_bot ⟨ha, h⟩
  have hUC : U ⊆ connectedComponentIn Jᶜ a :=
    hUc.isPreconnected.subset_connectedComponentIn ha fun x hx hxJ => hdisj.le_bot ⟨hx, hxJ⟩
  have hCU : connectedComponentIn Jᶜ a ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hU
      ⟨a, mem_connectedComponentIn haJ, ha⟩ ?_
    rintro z ⟨hz, hzC⟩
    by_contra hzU
    have hzfr : z ∈ frontier U := ⟨hz, by rwa [hU.interior_eq]⟩
    exact connectedComponentIn_subset _ _ hzC (hfr hzfr)
  have hC : connectedComponentIn Jᶜ a = U := Subset.antisymm hCU hUC
  have hain : a ∈ inside J := ⟨haJ, by rw [hC]; exact hb⟩
  rw [← hC]
  exact Subset.antisymm
    (hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn hain inside_subset_compl)
    (connectedComponentIn_subset_inside hain)

/-- The closed unit square of the plane. -/
def unitSquare : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1}

/-- The closed unit square is the product of the unit interval with itself. -/
theorem unitSquare_eq : unitSquare = Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  ext w
  simp only [unitSquare, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc]
  tauto

/-- The closed unit square is a closed subset of the plane. -/
theorem isClosed_unitSquare : IsClosed unitSquare := by
  rw [unitSquare_eq]
  exact isClosed_Icc.reProdIm isClosed_Icc

/-- The interior of the unit square is the open unit square. -/
theorem interior_unitSquare :
    interior unitSquare = {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1} := by
  rw [unitSquare_eq, Complex.interior_reProdIm, interior_Icc]
  ext w
  simp only [Complex.mem_reProdIm, mem_Ioo, mem_ofPred_eq]
  tauto

/-- The boundary of the unit square consists of the points of the square that lie on one of its
four sides. -/
theorem frontier_unitSquare :
    frontier unitSquare =
      {w | w ∈ unitSquare ∧ (w.im = 0 ∨ w.re = 0 ∨ w.re = 1 ∨ w.im = 1)} := by
  rw [unitSquare_eq, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
  ext w
  simp only [mem_union, Complex.mem_reProdIm, mem_Icc, mem_insert_iff, mem_singleton_iff,
    mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩)
    · exact ⟨⟨h1, by rw [h2]; norm_num⟩, Or.inl h2⟩
    · exact ⟨⟨h1, by rw [h2]; norm_num⟩, Or.inr (Or.inr (Or.inr h2))⟩
    · exact ⟨⟨by rw [h1]; norm_num, h2⟩, Or.inr (Or.inl h1)⟩
    · exact ⟨⟨by rw [h1]; norm_num, h2⟩, Or.inr (Or.inr (Or.inl h1))⟩
  · rintro ⟨⟨h1, h2⟩, h | h | h | h⟩
    · exact Or.inl ⟨h1, Or.inl h⟩
    · exact Or.inr ⟨Or.inl h, h2⟩
    · exact Or.inr ⟨Or.inr h, h2⟩
    · exact Or.inl ⟨h1, Or.inr h⟩

/-- The unit square is convex. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab
  simp only [unitSquare, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hx hy ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨h5, h6, h7, h8⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The unit square is bounded. -/
theorem isBounded_unitSquare : Bornology.IsBounded unitSquare := by
  rw [unitSquare_eq]
  exact (isCompact_Icc.reProdIm isCompact_Icc).isBounded

/-- The open unit square is not empty. -/
theorem interior_unitSquare_nonempty : (interior unitSquare).Nonempty := by
  refine ⟨⟨1 / 2, 1 / 2⟩, ?_⟩
  rw [interior_unitSquare]
  norm_num

/-- The boundary of the unit square is a Jordan curve. -/
theorem isJordanCurve_frontier_unitSquare : IsJordanCurve (frontier unitSquare) := by
  obtain ⟨h, -, -, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_unitSquare interior_unitSquare_nonempty isBounded_unitSquare
  refine ⟨fun ζ : Circle => h.symm (ζ : ℂ), h.symm.continuous.comp continuous_subtype_val,
    h.symm.injective.comp Circle.coe_injective, ?_⟩
  have hr : range (fun ζ : Circle => (ζ : ℂ)) = sphere 0 1 := Subtype.range_coe
  rw [range_comp' h.symm (fun ζ : Circle => (ζ : ℂ)), hr, ← h3, ← image_comp]
  simp

/-- The inside of the boundary of the unit square is the open square. -/
theorem inside_frontier_unitSquare : inside (frontier unitSquare) = interior unitSquare := by
  refine isJordanCurve_frontier_unitSquare.inside_eq_of_frontier_subset isOpen_interior
    ⟨interior_unitSquare_nonempty, convex_unitSquare.interior.isPreconnected⟩
    (isBounded_unitSquare.subset interior_subset) frontier_interior_subset
    disjoint_interior_frontier

/-- The inside of the boundary of the unit square, together with the boundary, is the closed
square. -/
theorem inside_union_frontier_unitSquare :
    inside (frontier unitSquare) ∪ frontier unitSquare = unitSquare := by
  rw [inside_frontier_unitSquare, ← closure_eq_interior_union_frontier,
    isClosed_unitSquare.closure_eq]

section SquareGlue

variable {X : Type*}

/-- The map on the boundary of the unit square that is `b` on the bottom side, `l` on the left
side, `r` on the right side and `t` on the top side, each side being parametrised by its real
or imaginary part. -/
noncomputable def squareGlue (b l r t : ℝ → X) (w : ℂ) : X :=
  if w.im = 0 then b w.re else if w.re = 0 then l w.im else if w.re = 1 then r w.im else t w.re

variable {b l r t : ℝ → X}

/-- On the bottom side of the unit square the glued map is `b`. -/
theorem squareGlue_bottom (x : ℝ) : squareGlue b l r t ⟨x, 0⟩ = b x := by
  simp [squareGlue]

/-- On the left side of the unit square the glued map is `l`, when `b` and `l` agree at the common
corner. -/
theorem squareGlue_left (h00 : b 0 = l 0) (y : ℝ) : squareGlue b l r t ⟨0, y⟩ = l y := by
  by_cases hy : y = 0
  · simp [squareGlue, hy, h00]
  · simp [squareGlue, hy]

/-- On the right side of the unit square the glued map is `r`, when `b` and `r` agree at the
common corner. -/
theorem squareGlue_right (h10 : b 1 = r 0) (y : ℝ) : squareGlue b l r t ⟨1, y⟩ = r y := by
  by_cases hy : y = 0
  · simp [squareGlue, hy, h10]
  · simp [squareGlue, hy]

/-- On the top side of the unit square the glued map is `t`, when `t` agrees with `l` and with `r`
at the two upper corners. -/
theorem squareGlue_top (h01 : t 0 = l 1) (h11 : t 1 = r 1) (x : ℝ) :
    squareGlue b l r t ⟨x, 1⟩ = t x := by
  by_cases hx0 : x = 0
  · simp [squareGlue, hx0, h01]
  · by_cases hx1 : x = 1
    · simp [squareGlue, hx1, h11]
    · simp [squareGlue, hx0, hx1]

/-- Every point of the boundary of the unit square lies on one of the four sides, where the
glued map is given by the corresponding side map. -/
theorem squareGlue_cases (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1) (h11 : t 1 = r 1)
    {w : ℂ} (hw : w ∈ frontier unitSquare) :
    w.re ∈ Icc (0 : ℝ) 1 ∧ w.im ∈ Icc (0 : ℝ) 1 ∧
      ((w.im = 0 ∧ squareGlue b l r t w = b w.re) ∨ (w.re = 0 ∧ squareGlue b l r t w = l w.im) ∨
        (w.re = 1 ∧ squareGlue b l r t w = r w.im) ∨
        (w.im = 1 ∧ squareGlue b l r t w = t w.re)) := by
  rw [frontier_unitSquare] at hw
  obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := hw
  refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ?_⟩
  have hw' : w = ⟨w.re, w.im⟩ := rfl
  rcases h with h | h | h | h
  · exact Or.inl ⟨h, by rw [hw', h]; exact squareGlue_bottom _⟩
  · exact Or.inr (Or.inl ⟨h, by rw [hw', h]; exact squareGlue_left h00 _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [hw', h]; exact squareGlue_right h10 _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [hw', h]; exact squareGlue_top h01 h11 _⟩))

/-- The glued map is continuous on the boundary of the unit square when the four side maps are
continuous on the unit interval and agree at the four corners. -/
theorem continuousOn_squareGlue [TopologicalSpace X] (hb : ContinuousOn b (Icc 0 1))
    (hl : ContinuousOn l (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1)) (ht : ContinuousOn t (Icc 0 1))
    (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1) (h11 : t 1 = r 1) :
    ContinuousOn (squareGlue b l r t) (frontier unitSquare) := by
  have hcover : frontier unitSquare =
      ({w | w ∈ unitSquare ∧ w.im = 0} ∪ {w | w ∈ unitSquare ∧ w.re = 0}) ∪
        ({w | w ∈ unitSquare ∧ w.re = 1} ∪ {w | w ∈ unitSquare ∧ w.im = 1}) := by
    rw [frontier_unitSquare]
    ext w
    simp only [mem_union, mem_ofPred_eq]
    tauto
  rw [hcover]
  have hcl : ∀ f : ℂ → ℝ, Continuous f → ∀ c : ℝ, IsClosed {w | w ∈ unitSquare ∧ f w = c} :=
    fun f hf c => isClosed_unitSquare.inter (isClosed_eq hf continuous_const)
  have hw' : ∀ w : ℂ, w = ⟨w.re, w.im⟩ := fun w => rfl
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
    (hcl _ Complex.continuous_im 0) (hcl _ Complex.continuous_re 0))
    (ContinuousOn.union_of_isClosed ?_ ?_ (hcl _ Complex.continuous_re 1)
      (hcl _ Complex.continuous_im 1))
    ((hcl _ Complex.continuous_im 0).union (hcl _ Complex.continuous_re 0))
    ((hcl _ Complex.continuous_re 1).union (hcl _ Complex.continuous_im 1))
  · refine (hb.comp Complex.continuous_re.continuousOn
      fun w hw => ⟨hw.1.1, hw.1.2.1⟩).congr fun w hw => ?_
    rw [hw' w, hw.2]
    exact squareGlue_bottom _
  · refine (hl.comp Complex.continuous_im.continuousOn
      fun w hw => ⟨hw.1.2.2.1, hw.1.2.2.2⟩).congr fun w hw => ?_
    rw [hw' w, hw.2]
    exact squareGlue_left h00 _
  · refine (hr.comp Complex.continuous_im.continuousOn
      fun w hw => ⟨hw.1.2.2.1, hw.1.2.2.2⟩).congr fun w hw => ?_
    rw [hw' w, hw.2]
    exact squareGlue_right h10 _
  · refine (ht.comp Complex.continuous_re.continuousOn
      fun w hw => ⟨hw.1.1, hw.1.2.1⟩).congr fun w hw => ?_
    rw [hw' w, hw.2]
    exact squareGlue_top h01 h11 _

/-- Two maps of the unit interval, injective on it, whose images meet in a single point: equal
values are taken at the parameters of that point. -/
theorem eq_and_eq_of_image_inter_eq {f g : ℝ → X} (hf : InjOn f (Icc 0 1))
    (hg : InjOn g (Icc 0 1)) {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hy₀ : y₀ ∈ Icc (0 : ℝ) 1)
    (h₀ : f x₀ = g y₀) (hint : f '' Icc 0 1 ∩ g '' Icc 0 1 = {f x₀}) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : f x = g y) : x = x₀ ∧ y = y₀ := by
  have hmem : f x ∈ f '' Icc 0 1 ∩ g '' Icc 0 1 :=
    ⟨mem_image_of_mem f hx, h ▸ mem_image_of_mem g hy⟩
  rw [hint, mem_singleton_iff] at hmem
  exact ⟨hf hx hx₀ hmem, hg hy hy₀ (by rw [← h, hmem, h₀])⟩

/-- The glued map is injective on the boundary of the unit square when the four side maps are
injective on the unit interval and agree at the four corners, opposite sides have disjoint images
and adjacent sides meet only at the image of their common corner. -/
theorem injOn_squareGlue (hb : InjOn b (Icc 0 1)) (hl : InjOn l (Icc 0 1))
    (hr : InjOn r (Icc 0 1)) (ht : InjOn t (Icc 0 1))
    (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1) (h11 : t 1 = r 1)
    (hbt : Disjoint (b '' Icc 0 1) (t '' Icc 0 1)) (hlr : Disjoint (l '' Icc 0 1) (r '' Icc 0 1))
    (hbl : b '' Icc 0 1 ∩ l '' Icc 0 1 = {b 0}) (hbr : b '' Icc 0 1 ∩ r '' Icc 0 1 = {b 1})
    (htl : t '' Icc 0 1 ∩ l '' Icc 0 1 = {t 0}) (htr : t '' Icc 0 1 ∩ r '' Icc 0 1 = {t 1}) :
    InjOn (squareGlue b l r t) (frontier unitSquare) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hBL := fun {x y : ℝ} => eq_and_eq_of_image_inter_eq (x := x) (y := y) hb hl h0 h0 h00 hbl
  have hBR := fun {x y : ℝ} => eq_and_eq_of_image_inter_eq (x := x) (y := y) hb hr h1 h0 h10 hbr
  have hTL := fun {x y : ℝ} => eq_and_eq_of_image_inter_eq (x := x) (y := y) ht hl h0 h1 h01 htl
  have hTR := fun {x y : ℝ} => eq_and_eq_of_image_inter_eq (x := x) (y := y) ht hr h1 h1 h11 htr
  have hBT : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → b x ≠ t y := fun hx hy h =>
    hbt.le_bot ⟨mem_image_of_mem b hx, h ▸ mem_image_of_mem t hy⟩
  have hLR : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → l x ≠ r y := fun hx hy h =>
    hlr.le_bot ⟨mem_image_of_mem l hx, h ▸ mem_image_of_mem r hy⟩
  intro w hw w' hw' h
  obtain ⟨hre, him, hc⟩ := squareGlue_cases h00 h10 h01 h11 hw
  obtain ⟨hre', him', hc'⟩ := squareGlue_cases h00 h10 h01 h11 hw'
  rcases hc with ⟨e, hv⟩ | ⟨e, hv⟩ | ⟨e, hv⟩ | ⟨e, hv⟩ <;>
    rcases hc' with ⟨e', hv'⟩ | ⟨e', hv'⟩ | ⟨e', hv'⟩ | ⟨e', hv'⟩ <;>
    rw [hv, hv'] at h
  · exact Complex.ext (hb hre hre' h) (by rw [e, e'])
  · obtain ⟨h2, h3⟩ := hBL hre him' h
    exact Complex.ext (by rw [h2, e']) (by rw [e, h3])
  · obtain ⟨h2, h3⟩ := hBR hre him' h
    exact Complex.ext (by rw [h2, e']) (by rw [e, h3])
  · exact absurd h (hBT hre hre')
  · obtain ⟨h2, h3⟩ := hBL hre' him h.symm
    exact Complex.ext (by rw [h2, e]) (by rw [e', h3])
  · exact Complex.ext (by rw [e, e']) (hl him him' h)
  · exact absurd h (hLR him him')
  · obtain ⟨h2, h3⟩ := hTL hre' him h.symm
    exact Complex.ext (by rw [h2, e]) (by rw [e', h3])
  · obtain ⟨h2, h3⟩ := hBR hre' him h.symm
    exact Complex.ext (by rw [h2, e]) (by rw [e', h3])
  · exact absurd h.symm (hLR him' him)
  · exact Complex.ext (by rw [e, e']) (hr him him' h)
  · obtain ⟨h2, h3⟩ := hTR hre' him h.symm
    exact Complex.ext (by rw [h2, e]) (by rw [e', h3])
  · exact absurd h.symm (hBT hre' hre)
  · obtain ⟨h2, h3⟩ := hTL hre him' h
    exact Complex.ext (by rw [h2, e']) (by rw [e, h3])
  · obtain ⟨h2, h3⟩ := hTR hre him' h
    exact Complex.ext (by rw [h2, e']) (by rw [e, h3])
  · exact Complex.ext (ht hre hre' h) (by rw [e, e'])

/-- The image of the boundary of the unit square under the glued map is the union of the images
of the unit interval under the four side maps. -/
theorem image_squareGlue (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1) (h11 : t 1 = r 1) :
    squareGlue b l r t '' frontier unitSquare =
      b '' Icc 0 1 ∪ l '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1 := by
  have hmem : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (y = 0 ∨ x = 0 ∨ x = 1 ∨ y = 1) → (⟨x, y⟩ : ℂ) ∈ frontier unitSquare := by
    intro x y hx hy h
    rw [frontier_unitSquare]
    exact ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, h⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hre, him, hc⟩ := squareGlue_cases h00 h10 h01 h11 hw
    rcases hc with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv]
    · exact Or.inl (Or.inl (Or.inl (mem_image_of_mem b hre)))
    · exact Or.inl (Or.inl (Or.inr (mem_image_of_mem l him)))
    · exact Or.inl (Or.inr (mem_image_of_mem r him))
    · exact Or.inr (mem_image_of_mem t hre)
  · rintro _ (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact ⟨⟨x, 0⟩, hmem x 0 hx h0 (Or.inl rfl), squareGlue_bottom x⟩
    · exact ⟨⟨0, x⟩, hmem 0 x h0 hx (Or.inr (Or.inl rfl)), squareGlue_left h00 x⟩
    · exact ⟨⟨1, x⟩, hmem 1 x h1 hx (Or.inr (Or.inr (Or.inl rfl))), squareGlue_right h10 x⟩
    · exact ⟨⟨x, 1⟩, hmem x 1 hx h1 (Or.inr (Or.inr (Or.inr rfl))), squareGlue_top h01 h11 x⟩

end SquareGlue

section CircleArcs

open Real

variable {ζ₁ ζ₂ : Circle}

/-- The anticlockwise arc of the circle from `ζ₁` to `ζ₂`, parametrised by the unit interval. -/
noncomputable def arcPos (ζ₁ ζ₂ : Circle) (x : ℝ) : Circle :=
  Circle.exp (Circle.angleDiff ζ₁ ζ₂ * x) * ζ₁

/-- The clockwise arc of the circle from `ζ₁` to `ζ₂`, parametrised by the unit interval. -/
noncomputable def arcNeg (ζ₁ ζ₂ : Circle) (x : ℝ) : Circle :=
  Circle.exp (-((2 * π - Circle.angleDiff ζ₁ ζ₂) * x)) * ζ₁

/-- The anticlockwise arc from `ζ₁` to `ζ₂` is continuous in its parameter. -/
theorem continuous_arcPos : Continuous (arcPos ζ₁ ζ₂) :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const

/-- The clockwise arc from `ζ₁` to `ζ₂` is continuous in its parameter. -/
theorem continuous_arcNeg : Continuous (arcNeg ζ₁ ζ₂) :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_id).neg).mul continuous_const

/-- The anticlockwise arc from `ζ₁` to `ζ₂` starts at `ζ₁`. -/
@[simp] theorem arcPos_zero : arcPos ζ₁ ζ₂ 0 = ζ₁ := by simp [arcPos]

/-- The anticlockwise arc from `ζ₁` to `ζ₂` ends at `ζ₂`. -/
@[simp] theorem arcPos_one : arcPos ζ₁ ζ₂ 1 = ζ₂ := by simp [arcPos]

/-- The clockwise arc from `ζ₁` to `ζ₂` starts at `ζ₁`. -/
@[simp] theorem arcNeg_zero : arcNeg ζ₁ ζ₂ 0 = ζ₁ := by simp [arcNeg]

/-- The clockwise arc from `ζ₁` to `ζ₂` ends at `ζ₂`. -/
@[simp] theorem arcNeg_one : arcNeg ζ₁ ζ₂ 1 = ζ₂ := by
  have h : -((2 * π - Circle.angleDiff ζ₁ ζ₂) * 1) = Circle.angleDiff ζ₁ ζ₂ - 2 * π := by ring
  rw [arcNeg, h, Circle.exp_sub_two_pi, Circle.exp_angleDiff_mul]

/-- The anticlockwise arc between two distinct points of the circle is injective on the unit
interval. -/
theorem injOn_arcPos (h : ζ₁ ≠ ζ₂) : InjOn (arcPos ζ₁ ζ₂) (Icc 0 1) := by
  have hθ := Circle.angleDiff_pos h
  have hθ' := Circle.angleDiff_lt_two_pi ζ₁ ζ₂
  intro x hx y hy hxy
  have h1 : Circle.exp (Circle.angleDiff ζ₁ ζ₂ * x) = Circle.exp (Circle.angleDiff ζ₁ ζ₂ * y) :=
    mul_right_cancel hxy
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, Circle.angleDiff ζ₁ ζ₂ * u ∈ Icc 0 (Circle.angleDiff ζ₁ ζ₂) :=
    fun u hu => ⟨mul_nonneg hθ.le hu.1, by nlinarith [hu.2]⟩
  have h2 := Circle.exp_injOn_Icc (a := 0) (b := Circle.angleDiff ζ₁ ζ₂) (by linarith)
    (hmem x hx) (hmem y hy) h1
  exact mul_left_cancel₀ hθ.ne' h2

/-- The clockwise arc between two distinct points of the circle is injective on the unit
interval. -/
theorem injOn_arcNeg (h : ζ₁ ≠ ζ₂) : InjOn (arcNeg ζ₁ ζ₂) (Icc 0 1) := by
  have hθ := Circle.angleDiff_pos h
  have hθ' := Circle.angleDiff_lt_two_pi ζ₁ ζ₂
  intro x hx y hy hxy
  have h1 : Circle.exp (-((2 * π - Circle.angleDiff ζ₁ ζ₂) * x)) =
      Circle.exp (-((2 * π - Circle.angleDiff ζ₁ ζ₂) * y)) := mul_right_cancel hxy
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, -((2 * π - Circle.angleDiff ζ₁ ζ₂) * u) ∈
      Icc (-(2 * π - Circle.angleDiff ζ₁ ζ₂)) 0 :=
    fun u hu => ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  have h2 := Circle.exp_injOn_Icc (a := -(2 * π - Circle.angleDiff ζ₁ ζ₂)) (b := 0) (by linarith)
    (hmem x hx) (hmem y hy) h1
  have h3 : (2 * π - Circle.angleDiff ζ₁ ζ₂) * x = (2 * π - Circle.angleDiff ζ₁ ζ₂) * y := by
    linarith
  exact mul_left_cancel₀ (by linarith : (2 * π - Circle.angleDiff ζ₁ ζ₂) ≠ 0) h3

/-- The two arcs from `ζ₁` to `ζ₂` cover the circle. -/
theorem exists_arcPos_or_arcNeg (h : ζ₁ ≠ ζ₂) (ζ : Circle) :
    ∃ x ∈ Icc (0 : ℝ) 1, arcPos ζ₁ ζ₂ x = ζ ∨ arcNeg ζ₁ ζ₂ x = ζ := by
  have hθ := Circle.angleDiff_pos h
  have hθ' := Circle.angleDiff_lt_two_pi ζ₁ ζ₂
  have hφ := Circle.angleDiff_nonneg ζ₁ ζ
  have hφ' := Circle.angleDiff_lt_two_pi ζ₁ ζ
  have hζ : Circle.exp (Circle.angleDiff ζ₁ ζ) * ζ₁ = ζ := Circle.exp_angleDiff_mul
  by_cases hle : Circle.angleDiff ζ₁ ζ ≤ Circle.angleDiff ζ₁ ζ₂
  · refine ⟨Circle.angleDiff ζ₁ ζ / Circle.angleDiff ζ₁ ζ₂, ⟨div_nonneg hφ hθ.le, ?_⟩, Or.inl ?_⟩
    · rw [div_le_one hθ]; exact hle
    · rw [arcPos, mul_div_cancel₀ _ hθ.ne', hζ]
  · have hpos : 0 < 2 * π - Circle.angleDiff ζ₁ ζ₂ := by linarith
    refine ⟨(2 * π - Circle.angleDiff ζ₁ ζ) / (2 * π - Circle.angleDiff ζ₁ ζ₂),
      ⟨div_nonneg (by linarith) hpos.le, ?_⟩, Or.inr ?_⟩
    · rw [div_le_one hpos]; linarith
    · have h1 : -((2 * π - Circle.angleDiff ζ₁ ζ₂) *
          ((2 * π - Circle.angleDiff ζ₁ ζ) / (2 * π - Circle.angleDiff ζ₁ ζ₂))) =
          Circle.angleDiff ζ₁ ζ - 2 * π := by
        rw [mul_div_cancel₀ _ hpos.ne']; ring
      rw [arcNeg, h1, Circle.exp_sub_two_pi, hζ]

/-- The two arcs from `ζ₁` to `ζ₂` meet only in their end points. -/
theorem arcPos_eq_arcNeg (h : ζ₁ ≠ ζ₂) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (he : arcPos ζ₁ ζ₂ x = arcNeg ζ₁ ζ₂ x') :
    (x = 0 ∧ x' = 0) ∨ (x = 1 ∧ x' = 1) := by
  have hθ := Circle.angleDiff_pos h
  have hθ' := Circle.angleDiff_lt_two_pi ζ₁ ζ₂
  have h1 : Circle.exp (Circle.angleDiff ζ₁ ζ₂ * x) =
      Circle.exp (-((2 * π - Circle.angleDiff ζ₁ ζ₂) * x')) := mul_right_cancel he
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpos : 0 < 2 * π - Circle.angleDiff ζ₁ ζ₂ := by linarith
  have hπ : 0 < π := Real.pi_pos
  have hS0 : 0 ≤ Circle.angleDiff ζ₁ ζ₂ * x := mul_nonneg hθ.le hx.1
  have hS0' : 0 ≤ (2 * π - Circle.angleDiff ζ₁ ζ₂) * x' := mul_nonneg hpos.le hx'.1
  have hS1 : Circle.angleDiff ζ₁ ζ₂ * x ≤ Circle.angleDiff ζ₁ ζ₂ := by nlinarith [hx.2]
  have hS1' : (2 * π - Circle.angleDiff ζ₁ ζ₂) * x' ≤ 2 * π - Circle.angleDiff ζ₁ ζ₂ := by
    nlinarith [hx'.2]
  have hm0 : (0 : ℝ) ≤ m := by nlinarith
  have hm1 : (m : ℝ) ≤ 1 := by nlinarith
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl
  · left
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    have e1 : Circle.angleDiff ζ₁ ζ₂ * x = 0 := by linarith
    have e2 : (2 * π - Circle.angleDiff ζ₁ ζ₂) * x' = 0 := by linarith
    exact ⟨by simpa [hθ.ne'] using e1, by simpa [hpos.ne'] using e2⟩
  · right
    simp only [Int.cast_one, one_mul] at hm
    have e1 : Circle.angleDiff ζ₁ ζ₂ * (1 - x) = 0 := by nlinarith
    have e2 : (2 * π - Circle.angleDiff ζ₁ ζ₂) * (1 - x') = 0 := by nlinarith
    have e3 : 1 - x = 0 := by simpa [hθ.ne'] using e1
    have e4 : 1 - x' = 0 := by simpa [hpos.ne'] using e2
    exact ⟨by linarith, by linarith⟩

end CircleArcs

/-- An arc without its end points is connected. -/
theorem IsArc.isPreconnected_diff_endpoints {X : Type*} [TopologicalSpace X] {A : Set X} {p q : X}
    (h : IsArc A p q) : IsPreconnected (A \ {p, q}) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have : γ '' Icc 0 1 \ {γ 0, γ 1} = γ '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl; exact hne (Or.inl rfl)
      · rintro rfl; exact hne (Or.inr rfl)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_image_of_mem γ ⟨ht.1.le, ht.2.le⟩, ?_⟩
      rintro (h | h)
      · have := hinj ⟨ht.1.le, ht.2.le⟩ h0 h
        linarith [ht.1]
      · have := hinj ⟨ht.1.le, ht.2.le⟩ h1 h
        linarith [ht.2]
  rw [this]
  exact isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self)

section Decomposition

variable {J₁ A B A' B' L₁ L₂ : Set ℂ} {p₁ p₂ q₁ q₂ : ℂ}

/-- Two disjoint arcs `L₁`, `L₂` joining a Jordan curve `A ∪ B` to a Jordan curve `J₁` around it
through the region between the two curves meet the curves only in their end points, and together
with the arc `A` they form a crosscut of `J₁`. -/
theorem annulus_crosscut (hA : IsArc A p₁ p₂) (h01 : A ∪ B ⊆ inside J₁) (hq₁ : q₁ ∈ J₁)
    (hq₂ : q₂ ∈ J₁) (hL₁ : IsArc L₁ p₁ q₁) (hL₂ : IsArc L₂ p₂ q₂) (hL₁₂ : Disjoint L₁ L₂)
    (hL₁s : L₁ ⊆ inside J₁ ∩ outside (A ∪ B) ∪ {p₁, q₁})
    (hL₂s : L₂ ⊆ inside J₁ ∩ outside (A ∪ B) ∪ {p₂, q₂}) :
    (∀ z, z ∈ L₁ → z ∈ A ∪ B → z = p₁) ∧ (∀ z, z ∈ L₂ → z ∈ A ∪ B → z = p₂) ∧
      (∀ z, z ∈ L₁ → z ∈ J₁ → z = q₁) ∧ (∀ z, z ∈ L₂ → z ∈ J₁ → z = q₂) ∧
      L₁ ⊆ inside J₁ ∪ J₁ ∧ L₂ ⊆ inside J₁ ∪ J₁ ∧ IsArc (L₁ ∪ A ∪ L₂) q₁ q₂ ∧
      L₁ ∪ A ∪ L₂ ⊆ inside J₁ ∪ {q₁, q₂} := by
  have hp₁A : p₁ ∈ A := hA.left_mem
  have hp₂A : p₂ ∈ A := hA.right_mem
  have hp₁L : p₁ ∈ L₁ := hL₁.left_mem
  have hp₂L : p₂ ∈ L₂ := hL₂.left_mem
  have hAin : A ⊆ inside J₁ := subset_union_left.trans h01
  have hJin : ∀ z, z ∈ J₁ → z ∉ inside J₁ := fun z hz hz' => hz'.1 hz
  have hL₁J₀ : ∀ z, z ∈ L₁ → z ∈ A ∪ B → z = p₁ := by
    intro z hz hz0
    rcases hL₁s hz with h | h | h
    · exact absurd hz0 h.2.1
    · exact h
    · rw [mem_singleton_iff] at h
      exact absurd (h01 hz0) (hJin z (h ▸ hq₁))
  have hL₂J₀ : ∀ z, z ∈ L₂ → z ∈ A ∪ B → z = p₂ := by
    intro z hz hz0
    rcases hL₂s hz with h | h | h
    · exact absurd hz0 h.2.1
    · exact h
    · rw [mem_singleton_iff] at h
      exact absurd (h01 hz0) (hJin z (h ▸ hq₂))
  have hL₁J₁ : ∀ z, z ∈ L₁ → z ∈ J₁ → z = q₁ := by
    intro z hz hz1
    rcases hL₁s hz with h | h | h
    · exact absurd h.1 (hJin z hz1)
    · exact absurd (h ▸ hAin hp₁A) (hJin z hz1)
    · exact h
  have hL₂J₁ : ∀ z, z ∈ L₂ → z ∈ J₁ → z = q₂ := by
    intro z hz hz1
    rcases hL₂s hz with h | h | h
    · exact absurd h.1 (hJin z hz1)
    · exact absurd (h ▸ hAin hp₂A) (hJin z hz1)
    · exact h
  have hL₁in : L₁ ⊆ inside J₁ ∪ J₁ := by
    intro z hz
    rcases hL₁s hz with h | h | h
    · exact Or.inl h.1
    · exact Or.inl (h ▸ hAin hp₁A)
    · rw [mem_singleton_iff] at h
      exact Or.inr (h ▸ hq₁)
  have hL₂in : L₂ ⊆ inside J₁ ∪ J₁ := by
    intro z hz
    rcases hL₂s hz with h | h | h
    · exact Or.inl h.1
    · exact Or.inl (h ▸ hAin hp₂A)
    · rw [mem_singleton_iff] at h
      exact Or.inr (h ▸ hq₂)
  have hL₁₂' : ∀ z, z ∈ L₁ → z ∉ L₂ := fun z h1 h2 => hL₁₂.le_bot ⟨h1, h2⟩
  refine ⟨hL₁J₀, hL₂J₀, hL₁J₁, hL₂J₁, hL₁in, hL₂in, ?_, ?_⟩
  · refine (hL₁.symm.union hA ?_).union hL₂ ?_
    · refine Subset.antisymm (fun z hz => hL₁J₀ z hz.1 (Or.inl hz.2)) ?_
      rintro z rfl
      exact ⟨hp₁L, hp₁A⟩
    · refine Subset.antisymm ?_ ?_
      · rintro z ⟨h | h, h2⟩
        · exact absurd h2 (hL₁₂' z h)
        · exact hL₂J₀ z h2 (Or.inl h)
      · rintro z rfl
        exact ⟨Or.inr hp₂A, hp₂L⟩
  · rintro z ((h | h) | h)
    · rcases hL₁s h with h' | h' | h'
      · exact Or.inl h'.1
      · exact Or.inl (h' ▸ hAin hp₁A)
      · exact Or.inr (Or.inl h')
    · exact Or.inl (hAin h)
    · rcases hL₂s h with h' | h' | h'
      · exact Or.inl h'.1
      · exact Or.inl (h' ▸ hAin hp₂A)
      · exact Or.inr (Or.inr h')

/-- The region between two Jordan curves `A ∪ B` and `J₁ = A' ∪ B'`, the first inside the
second, that are joined by two disjoint arcs `L₁`, `L₂`, is the union of two closed Jordan
domains that meet exactly in `L₁ ∪ L₂`.  Here the arcs `A'`, `B'` of the outer curve are named so
that the open arc `B` lies inside the Jordan curve `B' ∪ L₁ ∪ A ∪ L₂`. -/
theorem annulus_decomposition (hJ₁ : IsJordanCurve J₁) (hA : IsArc A p₁ p₂) (hB : IsArc B p₁ p₂)
    (hAB : A ∩ B = {p₁, p₂}) (hA' : IsArc A' q₁ q₂) (hB' : IsArc B' q₁ q₂) (hun' : A' ∪ B' = J₁)
    (hint' : A' ∩ B' = {q₁, q₂}) (h01 : A ∪ B ⊆ inside J₁) (hL₁ : IsArc L₁ p₁ q₁)
    (hL₂ : IsArc L₂ p₂ q₂) (hL₁₂ : Disjoint L₁ L₂)
    (hL₁s : L₁ ⊆ inside J₁ ∩ outside (A ∪ B) ∪ {p₁, q₁})
    (hL₂s : L₂ ⊆ inside J₁ ∩ outside (A ∪ B) ∪ {p₂, q₂})
    (hBin : B \ {p₁, p₂} ⊆ inside (B' ∪ (L₁ ∪ A ∪ L₂))) :
    IsJordanCurve (A' ∪ (L₁ ∪ A ∪ L₂)) ∧ IsJordanCurve (L₁ ∪ B' ∪ L₂ ∪ B) ∧
      (inside J₁ ∪ J₁) \ inside (A ∪ B) =
        (inside (A' ∪ (L₁ ∪ A ∪ L₂)) ∪ (A' ∪ (L₁ ∪ A ∪ L₂))) ∪
          (inside (L₁ ∪ B' ∪ L₂ ∪ B) ∪ (L₁ ∪ B' ∪ L₂ ∪ B)) ∧
      (inside (A' ∪ (L₁ ∪ A ∪ L₂)) ∪ (A' ∪ (L₁ ∪ A ∪ L₂))) ∩
          (inside (L₁ ∪ B' ∪ L₂ ∪ B) ∪ (L₁ ∪ B' ∪ L₂ ∪ B)) = L₁ ∪ L₂ := by
  -- membership of the end points
  have hp₁A : p₁ ∈ A := hA.left_mem
  have hp₂A : p₂ ∈ A := hA.right_mem
  have hp₁B : p₁ ∈ B := hB.left_mem
  have hp₂B : p₂ ∈ B := hB.right_mem
  have hq₁A' : q₁ ∈ A' := hA'.left_mem
  have hq₂A' : q₂ ∈ A' := hA'.right_mem
  have hq₁B' : q₁ ∈ B' := hB'.left_mem
  have hq₂B' : q₂ ∈ B' := hB'.right_mem
  have hp₁L : p₁ ∈ L₁ := hL₁.left_mem
  have hq₁L : q₁ ∈ L₁ := hL₁.right_mem
  have hp₂L : p₂ ∈ L₂ := hL₂.left_mem
  have hq₂L : q₂ ∈ L₂ := hL₂.right_mem
  have hA'J : A' ⊆ J₁ := hun' ▸ subset_union_left
  have hB'J : B' ⊆ J₁ := hun' ▸ subset_union_right
  have hAin : A ⊆ inside J₁ := subset_union_left.trans h01
  have hBin' : B ⊆ inside J₁ := subset_union_right.trans h01
  have hJin : ∀ z, z ∈ J₁ → z ∉ inside J₁ := fun z hz hz' => hz'.1 hz
  obtain ⟨hL₁J₀, hL₂J₀, hL₁J₁, hL₂J₁, hL₁in, hL₂in, hΛ, hΛin⟩ :=
    annulus_crosscut hA h01 (hA'J hq₁A') (hA'J hq₂A') hL₁ hL₂ hL₁₂ hL₁s hL₂s
  have hL₁₂' : ∀ z, z ∈ L₁ → z ∉ L₂ := fun z h1 h2 => hL₁₂.le_bot ⟨h1, h2⟩
  obtain ⟨hΓA, hK, hd1, he1⟩ := inside_eq_union_of_crosscut hJ₁ hA' hB' hun' hint' hΛ hΛin
  -- the arc `E` of the Jordan curve `K = B' ∪ Λ` complementary to `A`
  have hE : IsArc (L₁ ∪ B' ∪ L₂) p₁ p₂ := by
    refine (hL₁.union hB' ?_).union hL₂.symm ?_
    · refine Subset.antisymm (fun z hz => hL₁J₁ z hz.1 (hB'J hz.2)) ?_
      rintro z rfl
      exact ⟨hq₁L, hq₁B'⟩
    · refine Subset.antisymm ?_ ?_
      · rintro z ⟨h | h, h2⟩
        · exact absurd h2 (hL₁₂' z h)
        · exact hL₂J₁ z h2 (hB'J h)
      · rintro z rfl
        exact ⟨Or.inr hq₂B', hq₂L⟩
  have hAE : A ∪ (L₁ ∪ B' ∪ L₂) = B' ∪ (L₁ ∪ A ∪ L₂) := by
    ext z
    simp only [mem_union]
    tauto
  have hAEint : A ∩ (L₁ ∪ B' ∪ L₂) = {p₁, p₂} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hzA, (h | h) | h⟩
      · exact Or.inl (hL₁J₀ z h (Or.inl hzA))
      · exact absurd (hAin hzA) (hJin z (hB'J h))
      · exact Or.inr (hL₂J₀ z h (Or.inl hzA))
    · rintro z (rfl | rfl)
      · exact ⟨hp₁A, Or.inl (Or.inl hp₁L)⟩
      · exact ⟨hp₂A, Or.inr hp₂L⟩
  have hBK : B ⊆ inside (B' ∪ (L₁ ∪ A ∪ L₂)) ∪ {p₁, p₂} := by
    intro z hz
    by_cases h : z ∈ ({p₁, p₂} : Set ℂ)
    · exact Or.inr h
    · exact Or.inl (hBin ⟨hz, h⟩)
  obtain ⟨hJ₀, hΓB, hd2, he2⟩ := inside_eq_union_of_crosscut hK hA hE hAE hAEint hB hBK
  -- inclusions between the insides
  have hΓBK : inside (L₁ ∪ B' ∪ L₂ ∪ B) ⊆ inside (B' ∪ (L₁ ∪ A ∪ L₂)) := by
    rw [he2]; exact fun z hz => Or.inl (Or.inr hz)
  have hJ₀K : inside (A ∪ B) ⊆ inside (B' ∪ (L₁ ∪ A ∪ L₂)) := by
    rw [he2]; exact fun z hz => Or.inl (Or.inl hz)
  have hKJ₁ : inside (B' ∪ (L₁ ∪ A ∪ L₂)) ⊆ inside J₁ := by
    rw [he1]; exact fun z hz => Or.inl (Or.inr hz)
  have hΓAJ₁ : inside (A' ∪ (L₁ ∪ A ∪ L₂)) ⊆ inside J₁ := by
    rw [he1]; exact fun z hz => Or.inl (Or.inl hz)
  have hnK : ∀ z, z ∈ B' ∪ (L₁ ∪ A ∪ L₂) → z ∉ inside (B' ∪ (L₁ ∪ A ∪ L₂)) :=
    fun z hz hz' => hz'.1 hz
  have hnΓA : ∀ z, z ∈ inside (A' ∪ (L₁ ∪ A ∪ L₂)) → z ∉ inside (B' ∪ (L₁ ∪ A ∪ L₂)) :=
    fun z hz hz' => hd1.le_bot ⟨hz, hz'⟩
  refine ⟨hΓA, hΓB, ?_, ?_⟩
  · -- the region is the union of the two closed domains
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      rcases hz with hz | hz
      · rw [he1] at hz
        rcases hz with (hz | hz) | hz
        · exact Or.inl (Or.inl hz)
        · rw [he2] at hz
          rcases hz with (hz | hz) | hz
          · exact absurd hz hz0
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr (Or.inr hz.1))
        · exact Or.inl (Or.inr (Or.inr hz.1))
      · rw [← hun'] at hz
        rcases hz with hz | hz
        · exact Or.inl (Or.inr (Or.inl hz))
        · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr hz))))
    · rintro ((hz | hz) | (hz | hz))
      · exact ⟨Or.inl (hΓAJ₁ hz), fun h0 => hnΓA z hz (hJ₀K h0)⟩
      · rcases hz with hz | hz
        · exact ⟨Or.inr (hA'J hz), fun h0 => hJin z (hA'J hz) (hKJ₁ (hJ₀K h0))⟩
        · refine ⟨?_, fun h0 => hnK z (Or.inr hz) (hJ₀K h0)⟩
          rcases hΛin hz with h | h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ hA'J hq₁A')
          · rw [mem_singleton_iff] at h
            exact Or.inr (h ▸ hA'J hq₂A')
      · exact ⟨Or.inl (hKJ₁ (hΓBK hz)), fun h0 => hd2.le_bot ⟨h0, hz⟩⟩
      · rcases hz with hz | hz
        · have hzK : z ∈ B' ∪ (L₁ ∪ A ∪ L₂) := hAE ▸ Or.inr hz
          refine ⟨?_, fun h0 => hnK z hzK (hJ₀K h0)⟩
          rcases hz with (hz | hz) | hz
          · exact hL₁in hz
          · exact Or.inr (hB'J hz)
          · exact hL₂in hz
        · exact ⟨Or.inl (hBin' hz), fun h0 => h0.1 (Or.inr hz)⟩
  · -- the two closed domains meet in the two arcs
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hzA | hzA, hzB | hzB⟩
      · exact absurd (hΓBK hzB) (hnΓA z hzA)
      · rcases hzB with ((h | h) | h) | h
        · exact Or.inl h
        · exact absurd (hΓAJ₁ hzA) (hJin z (hB'J h))
        · exact Or.inr h
        · by_cases hpp : z ∈ ({p₁, p₂} : Set ℂ)
          · rcases hpp with rfl | rfl
            · exact Or.inl hp₁L
            · exact Or.inr hp₂L
          · exact absurd (hBin ⟨h, hpp⟩) (hnΓA z hzA)
      · rcases hzA with h | h
        · exact absurd (hKJ₁ (hΓBK hzB)) (hJin z (hA'J h))
        · exact absurd (hΓBK hzB) (hnK z (Or.inr h))
      · by_cases hL : z ∈ L₁ ∪ L₂
        · exact hL
        · have hzA2 : z ∈ A' ∨ z ∈ A := by
            rcases hzA with h | (h | h) | h
            · exact Or.inl h
            · exact absurd (Or.inl h) hL
            · exact Or.inr h
            · exact absurd (Or.inr h) hL
          have hzB2 : z ∈ B' ∨ z ∈ B := by
            rcases hzB with ((h | h) | h) | h
            · exact absurd (Or.inl h) hL
            · exact Or.inl h
            · exact absurd (Or.inr h) hL
            · exact Or.inr h
          rcases hzA2 with h | h <;> rcases hzB2 with h' | h'
          · have : z ∈ ({q₁, q₂} : Set ℂ) := hint' ▸ ⟨h, h'⟩
            rcases this with rfl | rfl
            · exact Or.inl hq₁L
            · exact Or.inr hq₂L
          · exact absurd (hBin' h') (hJin z (hA'J h))
          · exact absurd (hAin h) (hJin z (hB'J h'))
          · have : z ∈ ({p₁, p₂} : Set ℂ) := hAB ▸ ⟨h, h'⟩
            rcases this with rfl | rfl
            · exact Or.inl hp₁L
            · exact Or.inr hp₂L
    · rintro z (h | h)
      · exact ⟨Or.inr (Or.inr (Or.inl (Or.inl h))), Or.inr (Or.inl (Or.inl (Or.inl h)))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl (Or.inr h))⟩

/-- The region between two Jordan curves `A ∪ B` and `J₁`, the first inside the second, that
are joined by two disjoint arcs `L₁`, `L₂`, is the union of two closed Jordan domains that meet
exactly in `L₁ ∪ L₂`: the two arcs `A'`, `B'` of `J₁` between the end points of `L₁`, `L₂` can be
named so that the domains are bounded by `A' ∪ L₁ ∪ A ∪ L₂` and by `L₁ ∪ B' ∪ L₂ ∪ B`. -/
theorem exists_annulus_decomposition (hJ₁ : IsJordanCurve J₁) (hA : IsArc A p₁ p₂)
    (hB : IsArc B p₁ p₂) (hAB : A ∩ B = {p₁, p₂}) (h01 : A ∪ B ⊆ inside J₁) (hq₁ : q₁ ∈ J₁)
    (hq₂ : q₂ ∈ J₁) (hL₁ : IsArc L₁ p₁ q₁) (hL₂ : IsArc L₂ p₂ q₂) (hL₁₂ : Disjoint L₁ L₂)
    (hL₁s : L₁ ⊆ inside J₁ ∩ outside (A ∪ B) ∪ {p₁, q₁})
    (hL₂s : L₂ ⊆ inside J₁ ∩ outside (A ∪ B) ∪ {p₂, q₂}) :
    ∃ A' B' : Set ℂ, IsArc A' q₁ q₂ ∧ IsArc B' q₁ q₂ ∧ A' ∪ B' = J₁ ∧ A' ∩ B' = {q₁, q₂} ∧
      IsJordanCurve (A' ∪ (L₁ ∪ A ∪ L₂)) ∧ IsJordanCurve (L₁ ∪ B' ∪ L₂ ∪ B) ∧
      (inside J₁ ∪ J₁) \ inside (A ∪ B) =
        (inside (A' ∪ (L₁ ∪ A ∪ L₂)) ∪ (A' ∪ (L₁ ∪ A ∪ L₂))) ∪
          (inside (L₁ ∪ B' ∪ L₂ ∪ B) ∪ (L₁ ∪ B' ∪ L₂ ∪ B)) ∧
      (inside (A' ∪ (L₁ ∪ A ∪ L₂)) ∪ (A' ∪ (L₁ ∪ A ∪ L₂))) ∩
          (inside (L₁ ∪ B' ∪ L₂ ∪ B) ∪ (L₁ ∪ B' ∪ L₂ ∪ B)) = L₁ ∪ L₂ := by
  obtain ⟨hL₁J₀, hL₂J₀, -, -, -, -, hΛ, hΛin⟩ :=
    annulus_crosscut hA h01 hq₁ hq₂ hL₁ hL₂ hL₁₂ hL₁s hL₂s
  have hq : q₁ ≠ q₂ := fun h => hL₁₂.le_bot ⟨hL₁.right_mem, h ▸ hL₂.right_mem⟩
  obtain ⟨A₀, B₀, hA₀, hB₀, hun₀, hint₀⟩ := hJ₁.exists_arcs hq₁ hq₂ hq
  obtain ⟨hΓ, hK, hd, he⟩ := inside_eq_union_of_crosscut hJ₁ hA₀ hB₀ hun₀ hint₀ hΛ hΛin
  -- the open arc `B` lies in one of the two domains cut off by the crosscut
  have hBsub : B \ {p₁, p₂} ⊆ inside (A₀ ∪ (L₁ ∪ A ∪ L₂)) ∪ inside (B₀ ∪ (L₁ ∪ A ∪ L₂)) := by
    rintro z ⟨hzB, hzp⟩
    have hz : z ∈ inside J₁ := h01 (Or.inr hzB)
    rw [he] at hz
    rcases hz with hz | hz
    · exact hz
    · exfalso
      rcases hz.1 with (h | h) | h
      · exact hzp (Or.inl (hL₁J₀ z h (Or.inr hzB)))
      · exact hzp (hAB ▸ ⟨h, hzB⟩)
      · exact hzp (Or.inr (hL₂J₀ z h (Or.inr hzB)))
  have hor : ∃ A' B' : Set ℂ, IsArc A' q₁ q₂ ∧ IsArc B' q₁ q₂ ∧ A' ∪ B' = J₁ ∧
      A' ∩ B' = {q₁, q₂} ∧ B \ {p₁, p₂} ⊆ inside (B' ∪ (L₁ ∪ A ∪ L₂)) := by
    rcases hB.isPreconnected_diff_endpoints.subset_or_subset hΓ.isOpen_inside hK.isOpen_inside hd
      hBsub with h | h
    · exact ⟨B₀, A₀, hB₀, hA₀, by rw [union_comm]; exact hun₀, by rw [inter_comm]; exact hint₀, h⟩
    · exact ⟨A₀, B₀, hA₀, hB₀, hun₀, hint₀, h⟩
  obtain ⟨A', B', hA', hB', hun', hint', hBin⟩ := hor
  exact ⟨A', B', hA', hB', hun', hint', annulus_decomposition hJ₁ hA hB hAB hA' hB' hun' hint' h01
    hL₁ hL₂ hL₁₂ hL₁s hL₂s hBin⟩

end Decomposition

section Schoenflies

/-- A closed Jordan domain whose boundary is made of four arcs, parametrised by the unit
interval like the four sides of the unit square, is mapped onto the unit square by a map that is
continuous and injective on the closed domain and sends each arc to the corresponding side, the
parameter being the coordinate along the side. -/
theorem exists_map_unitSquare {b l r t : ℝ → ℂ} (hb : ContinuousOn b (Icc 0 1))
    (hl : ContinuousOn l (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1)) (ht : ContinuousOn t (Icc 0 1))
    (hbi : InjOn b (Icc 0 1)) (hli : InjOn l (Icc 0 1)) (hri : InjOn r (Icc 0 1))
    (hti : InjOn t (Icc 0 1)) (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1)
    (h11 : t 1 = r 1) (hbt : Disjoint (b '' Icc 0 1) (t '' Icc 0 1))
    (hlr : Disjoint (l '' Icc 0 1) (r '' Icc 0 1))
    (hbl : b '' Icc 0 1 ∩ l '' Icc 0 1 = {b 0}) (hbr : b '' Icc 0 1 ∩ r '' Icc 0 1 = {b 1})
    (htl : t '' Icc 0 1 ∩ l '' Icc 0 1 = {t 0}) (htr : t '' Icc 0 1 ∩ r '' Icc 0 1 = {t 1})
    {Γ : Set ℂ} (hΓ : Γ = b '' Icc 0 1 ∪ l '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1) :
    ∃ H : ℂ → ℂ, ContinuousOn H (inside Γ ∪ Γ) ∧ InjOn H (inside Γ ∪ Γ) ∧
      H '' (inside Γ ∪ Γ) = unitSquare ∧ (∀ x ∈ Icc (0 : ℝ) 1, H (b x) = ⟨x, 0⟩) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, H (l y) = ⟨0, y⟩) ∧ (∀ y ∈ Icc (0 : ℝ) 1, H (r y) = ⟨1, y⟩) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, H (t x) = ⟨x, 1⟩ := by
  obtain ⟨γQ, hγQ, hinjQ, hrQ⟩ := isJordanCurve_frontier_unitSquare
  have hmemQ : ∀ ζ, γQ ζ ∈ frontier unitSquare := fun ζ => hrQ ▸ mem_range_self ζ
  have hc : Continuous (squareGlue b l r t ∘ γQ) :=
    (continuousOn_squareGlue hb hl hr ht h00 h10 h01 h11).comp_continuous hγQ hmemQ
  have hi : Function.Injective (squareGlue b l r t ∘ γQ) := fun ζ ζ' h =>
    hinjQ (injOn_squareGlue hbi hli hri hti h00 h10 h01 h11 hbt hlr hbl hbr htl htr (hmemQ ζ)
      (hmemQ ζ') h)
  have hrange : range (squareGlue b l r t ∘ γQ) = Γ := by
    rw [range_comp, hrQ, image_squareGlue h00 h10 h01 h11, hΓ]
  obtain ⟨H, hHc, hHi, hHim, hHb⟩ := schoenflies hc hi hγQ hinjQ
  simp only [cell] at hHc hHi hHim
  rw [hrange] at hHc hHi hHim
  rw [hrQ, inside_union_frontier_unitSquare] at hHim
  have hfr : ∀ w ∈ frontier unitSquare, H (squareGlue b l r t w) = w := by
    intro w hw
    rw [← hrQ] at hw
    obtain ⟨ζ, rfl⟩ := hw
    exact hHb ζ
  have hmem : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (y = 0 ∨ x = 0 ∨ x = 1 ∨ y = 1) → (⟨x, y⟩ : ℂ) ∈ frontier unitSquare := by
    intro x y hx hy h
    rw [frontier_unitSquare]
    exact ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, h⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨H, hHc, hHi, hHim, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [← squareGlue_bottom (b := b) (l := l) (r := r) (t := t) x]
    exact hfr _ (hmem x 0 hx h0 (Or.inl rfl))
  · rw [← squareGlue_left (b := b) (l := l) (r := r) (t := t) h00 y]
    exact hfr _ (hmem 0 y h0 hy (Or.inr (Or.inl rfl)))
  · rw [← squareGlue_right (b := b) (l := l) (r := r) (t := t) h10 y]
    exact hfr _ (hmem 1 y h1 hy (Or.inr (Or.inr (Or.inl rfl))))
  · rw [← squareGlue_top (b := b) (l := l) (r := r) (t := t) h01 h11 x]
    exact hfr _ (hmem x 1 hx h1 (Or.inr (Or.inr (Or.inr rfl))))

/-- **The annulus theorem, with the cut.** The map of the annulus theorem can be taken to send
the first of the two joining arcs onto the fibre over its first end point. -/
theorem exists_annulus_map_cut {γ₀ : Circle → ℂ} (hγ₀ : Continuous γ₀)
    (hinj₀ : Function.Injective γ₀) {J₁ : Set ℂ} (hJ₁ : IsJordanCurve J₁)
    (h01 : range γ₀ ⊆ inside J₁) {ζ₁ ζ₂ : Circle} {q₁ q₂ : ℂ} (hq₁ : q₁ ∈ J₁) (hq₂ : q₂ ∈ J₁)
    {L₁ L₂ : Set ℂ} (hL₁ : IsArc L₁ (γ₀ ζ₁) q₁) (hL₂ : IsArc L₂ (γ₀ ζ₂) q₂)
    (hL₁₂ : Disjoint L₁ L₂) (hL₁s : L₁ ⊆ inside J₁ ∩ outside (range γ₀) ∪ {γ₀ ζ₁, q₁})
    (hL₂s : L₂ ⊆ inside J₁ ∩ outside (range γ₀) ∪ {γ₀ ζ₂, q₂}) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G ((inside J₁ ∪ J₁) \ inside (range γ₀)) ∧
      InjOn G ((inside J₁ ∪ J₁) \ inside (range γ₀)) ∧
      G '' ((inside J₁ ∪ J₁) \ inside (range γ₀)) = univ ×ˢ Icc 0 1 ∧
      (∀ ζ, G (γ₀ ζ) = (ζ, 0)) ∧ G '' J₁ = univ ×ˢ {1} ∧ G '' L₁ = {ζ₁} ×ˢ Icc 0 1 := by
  classical
  have hζ : ζ₁ ≠ ζ₂ := fun h => hL₁₂.le_bot ⟨hL₁.left_mem, h ▸ hL₂.left_mem⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two arcs of the inner curve
  set βA : ℝ → ℂ := fun x => γ₀ (arcPos ζ₁ ζ₂ x) with hβA
  set βB : ℝ → ℂ := fun x => γ₀ (arcNeg ζ₁ ζ₂ x) with hβB
  have hβAc : Continuous βA := hγ₀.comp continuous_arcPos
  have hβBc : Continuous βB := hγ₀.comp continuous_arcNeg
  have hβAi : InjOn βA (Icc 0 1) := fun x hx y hy h => injOn_arcPos hζ hx hy (hinj₀ h)
  have hβBi : InjOn βB (Icc 0 1) := fun x hx y hy h => injOn_arcNeg hζ hx hy (hinj₀ h)
  have hβA0 : βA 0 = γ₀ ζ₁ := by simp [hβA]
  have hβA1 : βA 1 = γ₀ ζ₂ := by simp [hβA]
  have hβB0 : βB 0 = γ₀ ζ₁ := by simp [hβB]
  have hβB1 : βB 1 = γ₀ ζ₂ := by simp [hβB]
  have hA : IsArc (βA '' Icc 0 1) (γ₀ ζ₁) (γ₀ ζ₂) :=
    ⟨βA, hβAc.continuousOn, hβAi, rfl, hβA0, hβA1⟩
  have hB : IsArc (βB '' Icc 0 1) (γ₀ ζ₁) (γ₀ ζ₂) :=
    ⟨βB, hβBc.continuousOn, hβBi, rfl, hβB0, hβB1⟩
  have hAB : βA '' Icc 0 1 ∪ βB '' Icc 0 1 = range γ₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact mem_range_self _
    · rintro _ ⟨ζ, rfl⟩
      obtain ⟨x, hx, h | h⟩ := exists_arcPos_or_arcNeg hζ ζ
      · exact Or.inl ⟨x, hx, congrArg γ₀ h⟩
      · exact Or.inr ⟨x, hx, congrArg γ₀ h⟩
  have hABint : βA '' Icc 0 1 ∩ βB '' Icc 0 1 = {γ₀ ζ₁, γ₀ ζ₂} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨x', hx', h⟩⟩
      rcases arcPos_eq_arcNeg hζ hx hx' (hinj₀ h).symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl hβA0
      · exact Or.inr hβA1
    · rintro _ (rfl | rfl)
      · exact ⟨⟨0, h0, hβA0⟩, ⟨0, h0, hβB0⟩⟩
      · exact ⟨⟨1, h1, hβA1⟩, ⟨1, h1, hβB1⟩⟩
  rw [← hAB] at h01 hL₁s hL₂s ⊢
  obtain ⟨A', B', hA', hB', hun', hint', hΓA, hΓB, hR, hDD⟩ :=
    exists_annulus_decomposition hJ₁ hA hB hABint h01 hq₁ hq₂ hL₁ hL₂ hL₁₂ hL₁s hL₂s
  obtain ⟨hL₁J₀, hL₂J₀, hL₁J₁, hL₂J₁, -, -, -, -⟩ :=
    annulus_crosscut hA h01 hq₁ hq₂ hL₁ hL₂ hL₁₂ hL₁s hL₂s
  rw [hR]
  -- parametrisations of the four other arcs
  obtain ⟨l₁, hl₁c, hl₁i, rfl, hl₁0, hl₁1⟩ := hL₁
  obtain ⟨l₂, hl₂c, hl₂i, rfl, hl₂0, hl₂1⟩ := hL₂
  obtain ⟨τA, hτAc, hτAi, rfl, hτA0, hτA1⟩ := hA'
  obtain ⟨τB, hτBc, hτBi, rfl, hτB0, hτB1⟩ := hB'
  have hJin : ∀ z, z ∈ J₁ → z ∉ inside J₁ := fun z hz hz' => hz'.1 hz
  -- the Schoenflies map of a domain bounded by an arc of the inner curve, the two joining arcs
  -- and an arc of the outer curve
  have key : ∀ β τ : ℝ → ℂ, ContinuousOn β (Icc 0 1) → InjOn β (Icc 0 1) →
      ContinuousOn τ (Icc 0 1) → InjOn τ (Icc 0 1) → β 0 = γ₀ ζ₁ → β 1 = γ₀ ζ₂ → τ 0 = q₁ →
      τ 1 = q₂ → β '' Icc 0 1 ⊆ βA '' Icc 0 1 ∪ βB '' Icc 0 1 → τ '' Icc 0 1 ⊆ J₁ →
      ∀ Γ : Set ℂ, Γ = β '' Icc 0 1 ∪ l₁ '' Icc 0 1 ∪ l₂ '' Icc 0 1 ∪ τ '' Icc 0 1 →
      ∃ H : ℂ → ℂ, ContinuousOn H (inside Γ ∪ Γ) ∧ InjOn H (inside Γ ∪ Γ) ∧
        H '' (inside Γ ∪ Γ) = unitSquare ∧ (∀ x ∈ Icc (0 : ℝ) 1, H (β x) = ⟨x, 0⟩) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, H (l₁ y) = ⟨0, y⟩) ∧ (∀ y ∈ Icc (0 : ℝ) 1, H (l₂ y) = ⟨1, y⟩) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, H (τ x) = ⟨x, 1⟩ := by
    intro β τ hβc hβi hτc hτi hβ0 hβ1 hτ0 hτ1 hβsub hτsub Γ hΓ
    refine exists_map_unitSquare hβc hl₁c hl₂c hτc hβi hl₁i hl₂i hτi (hβ0.trans hl₁0.symm)
      (hβ1.trans hl₂0.symm) (hτ0.trans hl₁1.symm) (hτ1.trans hl₂1.symm) ?_ hL₁₂ ?_ ?_ ?_ ?_ hΓ
    · exact disjoint_left.2 fun z hz hz' => hJin z (hτsub hz') (h01 (hβsub hz))
    · refine Subset.antisymm (fun z hz => ?_) ?_
      · rw [mem_singleton_iff, hβ0]
        exact hL₁J₀ z hz.2 (hβsub hz.1)
      · rintro z rfl
        exact ⟨mem_image_of_mem β h0, ⟨0, h0, (hβ0.trans hl₁0.symm).symm⟩⟩
    · refine Subset.antisymm (fun z hz => ?_) ?_
      · rw [mem_singleton_iff, hβ1]
        exact hL₂J₀ z hz.2 (hβsub hz.1)
      · rintro z rfl
        exact ⟨mem_image_of_mem β h1, ⟨0, h0, (hβ1.trans hl₂0.symm).symm⟩⟩
    · refine Subset.antisymm (fun z hz => ?_) ?_
      · rw [mem_singleton_iff, hτ0]
        exact hL₁J₁ z hz.2 (hτsub hz.1)
      · rintro z rfl
        exact ⟨mem_image_of_mem τ h0, ⟨1, h1, (hτ0.trans hl₁1.symm).symm⟩⟩
    · refine Subset.antisymm (fun z hz => ?_) ?_
      · rw [mem_singleton_iff, hτ1]
        exact hL₂J₁ z hz.2 (hτsub hz.1)
      · rintro z rfl
        exact ⟨mem_image_of_mem τ h1, ⟨1, h1, (hτ1.trans hl₂1.symm).symm⟩⟩
  obtain ⟨HA, hHAc, hHAi, hHAim, hHAb, hHAl, hHAr, hHAt⟩ :=
    key βA τA hβAc.continuousOn hβAi hτAc hτAi hβA0 hβA1 hτA0 hτA1 subset_union_left
      (hun' ▸ subset_union_left) (τA '' Icc 0 1 ∪ (l₁ '' Icc 0 1 ∪ βA '' Icc 0 1 ∪ l₂ '' Icc 0 1))
      (by ac_rfl)
  obtain ⟨HB, hHBc, hHBi, hHBim, hHBb, hHBl, hHBr, hHBt⟩ :=
    key βB τB hβBc.continuousOn hβBi hτBc hτBi hβB0 hβB1 hτB0 hτB1 subset_union_right
      (hun' ▸ subset_union_right) (l₁ '' Icc 0 1 ∪ τB '' Icc 0 1 ∪ l₂ '' Icc 0 1 ∪ βB '' Icc 0 1)
      (by ac_rfl)
  clear key
  set DA : Set ℂ := inside (τA '' Icc 0 1 ∪ (l₁ '' Icc 0 1 ∪ βA '' Icc 0 1 ∪ l₂ '' Icc 0 1)) ∪
    (τA '' Icc 0 1 ∪ (l₁ '' Icc 0 1 ∪ βA '' Icc 0 1 ∪ l₂ '' Icc 0 1)) with hDA
  set DB : Set ℂ := inside (l₁ '' Icc 0 1 ∪ τB '' Icc 0 1 ∪ l₂ '' Icc 0 1 ∪ βB '' Icc 0 1) ∪
    (l₁ '' Icc 0 1 ∪ τB '' Icc 0 1 ∪ l₂ '' Icc 0 1 ∪ βB '' Icc 0 1) with hDB
  have hDAc : IsClosed DA := by rw [hDA, ← hΓA.closure_inside]; exact isClosed_closure
  have hDBc : IsClosed DB := by rw [hDB, ← hΓB.closure_inside]; exact isClosed_closure
  -- membership of the boundary arcs
  have hl₁A : ∀ y ∈ Icc (0 : ℝ) 1, l₁ y ∈ DA := fun y hy =>
    Or.inr (Or.inr (Or.inl (Or.inl ⟨y, hy, rfl⟩)))
  have hl₂A : ∀ y ∈ Icc (0 : ℝ) 1, l₂ y ∈ DA := fun y hy => Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))
  have hl₁B : ∀ y ∈ Icc (0 : ℝ) 1, l₁ y ∈ DB := fun y hy =>
    Or.inr (Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩)))
  have hl₂B : ∀ y ∈ Icc (0 : ℝ) 1, l₂ y ∈ DB := fun y hy => Or.inr (Or.inl (Or.inr ⟨y, hy, rfl⟩))
  have hβAD : ∀ x ∈ Icc (0 : ℝ) 1, βA x ∈ DA := fun x hx =>
    Or.inr (Or.inr (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  have hβBD : ∀ x ∈ Icc (0 : ℝ) 1, βB x ∈ DB := fun x hx => Or.inr (Or.inr ⟨x, hx, rfl⟩)
  have hτAD : ∀ x ∈ Icc (0 : ℝ) 1, τA x ∈ DA := fun x hx => Or.inr (Or.inl ⟨x, hx, rfl⟩)
  have hτBD : ∀ x ∈ Icc (0 : ℝ) 1, τB x ∈ DB := fun x hx =>
    Or.inr (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  -- the values of the two maps lie in the unit square
  have hHAQ : ∀ z ∈ DA, (HA z).re ∈ Icc (0 : ℝ) 1 ∧ (HA z).im ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have h : HA z ∈ unitSquare := hHAim ▸ mem_image_of_mem HA hz
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  have hHBQ : ∀ z ∈ DB, (HB z).re ∈ Icc (0 : ℝ) 1 ∧ (HB z).im ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have h : HB z ∈ unitSquare := hHBim ▸ mem_image_of_mem HB hz
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  -- the glued map
  set G : ℂ → Circle × ℝ := fun z =>
    if z ∈ DA then (arcPos ζ₁ ζ₂ (HA z).re, (HA z).im) else (arcNeg ζ₁ ζ₂ (HB z).re, (HB z).im)
    with hG
  have hGA : ∀ z ∈ DA, G z = (arcPos ζ₁ ζ₂ (HA z).re, (HA z).im) := fun z hz => if_pos hz
  have hGB : ∀ z ∈ DB, G z = (arcNeg ζ₁ ζ₂ (HB z).re, (HB z).im) := by
    intro z hz
    by_cases hzA : z ∈ DA
    · have hzL : z ∈ l₁ '' Icc 0 1 ∪ l₂ '' Icc 0 1 := by rw [← hDD]; exact ⟨hzA, hz⟩
      rcases hzL with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hGA _ hzA, hHAl y hy, hHBl y hy]
        simp
      · rw [hGA _ hzA, hHAr y hy, hHBr y hy]
        simp
    · exact if_neg hzA
  have hGc : ContinuousOn G (DA ∪ DB) := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ hGA) (ContinuousOn.congr ?_ hGB)
      hDAc hDBc
    · exact ((continuous_arcPos.comp Complex.continuous_re).prodMk
        Complex.continuous_im).comp_continuousOn hHAc
    · exact ((continuous_arcNeg.comp Complex.continuous_re).prodMk
        Complex.continuous_im).comp_continuousOn hHBc
  have hAA : ∀ z ∈ DA, ∀ w ∈ DA, G z = G w → z = w := by
    intro z hz w hw h
    rw [hGA z hz, hGA w hw] at h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    exact hHAi hz hw (Complex.ext (injOn_arcPos hζ (hHAQ z hz).1 (hHAQ w hw).1 e1) e2)
  have hBB : ∀ z ∈ DB, ∀ w ∈ DB, G z = G w → z = w := by
    intro z hz w hw h
    rw [hGB z hz, hGB w hw] at h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    exact hHBi hz hw (Complex.ext (injOn_arcNeg hζ (hHBQ z hz).1 (hHBQ w hw).1 e1) e2)
  have hAB' : ∀ z ∈ DA, ∀ w ∈ DB, G z = G w → z = w := by
    intro z hz w hw h
    rw [hGA z hz, hGB w hw] at h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    simp only at e1 e2
    rcases arcPos_eq_arcNeg hζ (hHAQ z hz).1 (hHBQ w hw).1 e1 with ⟨e, e'⟩ | ⟨e, e'⟩
    · have hz' : z = l₁ (HA z).im :=
        hHAi hz (hl₁A _ (hHAQ z hz).2) (by rw [hHAl _ (hHAQ z hz).2]; exact Complex.ext e rfl)
      have hw' : w = l₁ (HB w).im :=
        hHBi hw (hl₁B _ (hHBQ w hw).2) (by rw [hHBl _ (hHBQ w hw).2]; exact Complex.ext e' rfl)
      rw [hz', hw', e2]
    · have hz' : z = l₂ (HA z).im :=
        hHAi hz (hl₂A _ (hHAQ z hz).2) (by rw [hHAr _ (hHAQ z hz).2]; exact Complex.ext e rfl)
      have hw' : w = l₂ (HB w).im :=
        hHBi hw (hl₂B _ (hHBQ w hw).2) (by rw [hHBr _ (hHBQ w hw).2]; exact Complex.ext e' rfl)
      rw [hz', hw', e2]
  refine ⟨G, hGc, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw h
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact hAA z hz w hw h
    · exact hAB' z hz w hw h
    · exact (hAB' w hw z hz h.symm).symm
    · exact hBB z hz w hw h
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz | hz, rfl⟩
      · rw [hGA z hz]
        exact ⟨mem_univ _, (hHAQ z hz).2⟩
      · rw [hGB z hz]
        exact ⟨mem_univ _, (hHBQ z hz).2⟩
    · rintro ⟨ζ, s⟩ ⟨-, hs⟩
      obtain ⟨x, hx, h | h⟩ := exists_arcPos_or_arcNeg hζ ζ
      · have hw : (⟨x, s⟩ : ℂ) ∈ unitSquare := ⟨hx.1, hx.2, hs.1, hs.2⟩
        rw [← hHAim] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        exact ⟨z, Or.inl hz, by rw [hGA z hz, hzw, ← h]⟩
      · have hw : (⟨x, s⟩ : ℂ) ∈ unitSquare := ⟨hx.1, hx.2, hs.1, hs.2⟩
        rw [← hHBim] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        exact ⟨z, Or.inr hz, by rw [hGB z hz, hzw, ← h]⟩
  · intro ζ
    obtain ⟨x, hx, h | h⟩ := exists_arcPos_or_arcNeg hζ ζ
    · have hz : γ₀ ζ = βA x := by rw [← h]
      rw [hz, hGA _ (hβAD x hx), hHAb x hx, ← h]
    · have hz : γ₀ ζ = βB x := by rw [← h]
      rw [hz, hGB _ (hβBD x hx), hHBb x hx, ← h]
  · rw [← hun']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩
      · rw [hGA _ (hτAD x hx), hHAt x hx]
        exact ⟨mem_univ _, rfl⟩
      · rw [hGB _ (hτBD x hx), hHBt x hx]
        exact ⟨mem_univ _, rfl⟩
    · rintro ⟨ζ, s⟩ ⟨-, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      obtain ⟨x, hx, h | h⟩ := exists_arcPos_or_arcNeg hζ ζ
      · exact ⟨τA x, Or.inl ⟨x, hx, rfl⟩, by rw [hGA _ (hτAD x hx), hHAt x hx, ← h]⟩
      · exact ⟨τB x, Or.inr ⟨x, hx, rfl⟩, by rw [hGB _ (hτBD x hx), hHBt x hx, ← h]⟩
  · have hval : ∀ y ∈ Icc (0 : ℝ) 1, G (l₁ y) = (ζ₁, y) := fun y hy => by
      rw [hGA _ (hl₁A y hy), hHAl y hy]
      simp
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      rw [hval y hy]
      exact ⟨rfl, hy⟩
    · rintro ⟨ζ, y⟩ ⟨rfl, hy⟩
      exact ⟨l₁ y, mem_image_of_mem l₁ hy, hval y hy⟩

/-- **The annulus theorem.** Let `γ₀` parametrise a Jordan curve in the inside of a Jordan curve
`J₁`, and let `L₁`, `L₂` be disjoint arcs from two points of the inner curve to two points of
`J₁` that otherwise run between the two curves.  Then the closed region between the two curves is
mapped onto the cylinder `Circle × [0, 1]` by a map `G` that is continuous and injective on the
region, sends `γ₀ ζ` to `(ζ, 0)` and maps `J₁` onto `Circle × {1}`. -/
theorem exists_annulus_map {γ₀ : Circle → ℂ} (hγ₀ : Continuous γ₀)
    (hinj₀ : Function.Injective γ₀) {J₁ : Set ℂ} (hJ₁ : IsJordanCurve J₁)
    (h01 : range γ₀ ⊆ inside J₁) {ζ₁ ζ₂ : Circle} {q₁ q₂ : ℂ} (hq₁ : q₁ ∈ J₁) (hq₂ : q₂ ∈ J₁)
    {L₁ L₂ : Set ℂ} (hL₁ : IsArc L₁ (γ₀ ζ₁) q₁) (hL₂ : IsArc L₂ (γ₀ ζ₂) q₂)
    (hL₁₂ : Disjoint L₁ L₂) (hL₁s : L₁ ⊆ inside J₁ ∩ outside (range γ₀) ∪ {γ₀ ζ₁, q₁})
    (hL₂s : L₂ ⊆ inside J₁ ∩ outside (range γ₀) ∪ {γ₀ ζ₂, q₂}) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G ((inside J₁ ∪ J₁) \ inside (range γ₀)) ∧
      InjOn G ((inside J₁ ∪ J₁) \ inside (range γ₀)) ∧
      G '' ((inside J₁ ∪ J₁) \ inside (range γ₀)) = univ ×ˢ Icc 0 1 ∧
      (∀ ζ, G (γ₀ ζ) = (ζ, 0)) ∧ G '' J₁ = univ ×ˢ {1} := by
  obtain ⟨G, hc, hi, him, hb, ht, -⟩ :=
    exists_annulus_map_cut hγ₀ hinj₀ hJ₁ h01 hq₁ hq₂ hL₁ hL₂ hL₁₂ hL₁s hL₂s
  exact ⟨G, hc, hi, him, hb, ht⟩

end Schoenflies

/-- An arc without its final point is connected. -/
theorem IsArc.isPreconnected_diff_right {X : Type*} [TopologicalSpace X] {A : Set X} {p q : X}
    (h : IsArc A p q) : IsPreconnected (A \ {q}) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have : γ '' Icc 0 1 \ {γ 1} = γ '' Ico 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      rintro rfl
      exact hne rfl
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_image_of_mem γ ⟨ht.1, ht.2.le⟩, fun h => ?_⟩
      have := hinj ⟨ht.1, ht.2.le⟩ h1 h
      linarith [ht.2]
  rw [this]
  exact isPreconnected_Ico.image γ (hγ.mono Ico_subset_Icc_self)

section Round

/-- The norm of a point of a ray through a point of the unit circle. -/
theorem norm_ofReal_mul_circle {t : ℝ} (ht : 0 ≤ t) (u : Circle) : ‖(t : ℂ) * u‖ = t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]

/-- The circle of radius `r` about the origin is parametrised by `ζ ↦ r * ζ`. -/
theorem range_ofReal_mul_circle {r : ℝ} (hr : 0 < r) :
    range (fun ζ : Circle => (r : ℂ) * ζ) = sphere (0 : ℂ) r := by
  ext z
  simp only [mem_range, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨ζ, rfl⟩
    exact norm_ofReal_mul_circle hr.le ζ
  · intro hz
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    refine ⟨⟨z / (r : ℂ), ?_⟩, ?_⟩
    · rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_iff_norm,
        sub_zero, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
    · show (r : ℂ) * (z / (r : ℂ)) = z
      field_simp

/-- A round circle about the origin is a Jordan curve. -/
theorem isJordanCurve_sphere {r : ℝ} (hr : 0 < r) : IsJordanCurve (sphere (0 : ℂ) r) :=
  ⟨fun ζ : Circle => (r : ℂ) * ζ, continuous_const.mul continuous_subtype_val,
    fun _ _ h => Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h),
    range_ofReal_mul_circle hr⟩

/-- The inside of a round circle about the origin is the open disc. -/
theorem inside_sphere {r : ℝ} (hr : 0 < r) : inside (sphere (0 : ℂ) r) = ball 0 r := by
  refine (isJordanCurve_sphere hr).inside_eq_of_frontier_subset isOpen_ball
    ⟨⟨0, mem_ball_self hr⟩, (convex_ball (0 : ℂ) r).isPreconnected⟩ isBounded_ball
    (frontier_ball (0 : ℂ) hr.ne').subset ?_
  exact disjoint_left.2 fun z hz hz' => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_sphere_zero_iff_norm] at hz'
    linarith

/-- The radial segment between the circles of radii `a < b` in the direction `u`. -/
theorem isArc_radial {a b : ℝ} (hab : a < b) {u : ℂ} (hu : u ≠ 0) :
    IsArc ((fun t : ℝ => (t : ℂ) * u) '' Icc a b) (a * u) (b * u) := by
  refine IsArc.of_Icc hab (Continuous.continuousOn (by fun_prop)) fun s _ t _ h => ?_
  exact Complex.ofReal_injective (mul_right_cancel₀ hu h)

/-- The complement of an open disc about the origin that contains the compact set `K` lies in
the outside of `K`. -/
theorem compl_ball_subset_outside {K : Set ℂ} (hK : IsCompact K) {b : ℝ} (hb : K ⊆ ball 0 b) :
    (ball (0 : ℂ) b)ᶜ ⊆ outside K := by
  obtain ⟨R, hRb, hR⟩ : ∃ R < b, K ⊆ closedBall (0 : ℂ) R := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨b - 1, by linarith, empty_subset _⟩
    · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z‖, mem_ball_zero_iff.1 (hb hz), fun w hw => mem_closedBall_zero_iff.2 (hmax hw)⟩
  intro z hz
  refine compl_closedBall_subset_outside hR ?_
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
  linarith

variable {γ : Circle → ℂ}

/-- A Jordan curve around a closed round disc is joined to the boundary circle of the disc by a
radial arc in any direction: the arc runs between the circle and the curve and ends at the first
point of the curve on the ray. -/
theorem exists_radial_cut_inner (hγ : Continuous γ) {a : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) (u : Circle) :
    ∃ q ∈ range γ, ∃ L : Set ℂ, IsArc L ((a : ℂ) * u) q ∧
      L ⊆ inside (range γ) ∩ outside (sphere 0 a) ∪ {(a : ℂ) * u, q} ∧
      L ⊆ (fun t : ℝ => (t : ℂ) * u) '' Ici a := by
  have hJ : IsCompact (range γ) := isCompact_range hγ
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall (0 : ℂ)
  have hab : a < max R a + 1 := by linarith [le_max_right R a]
  have hRb : R < max R a + 1 := by linarith [le_max_left R a]
  have hS := isArc_radial hab (Circle.coe_ne_zero u)
  have hau : (a : ℂ) * u ∈ inside (range γ) :=
    hball (by rw [mem_closedBall_zero_iff, norm_ofReal_mul_circle ha.le])
  have hbu : ((max R a + 1 : ℝ) : ℂ) * u ∈ outside (range γ) :=
    compl_closedBall_subset_outside hR (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_ofReal_mul_circle (by linarith), not_le]
      exact hRb)
  have hne : (((fun t : ℝ => (t : ℂ) * u) '' Icc a (max R a + 1)) ∩ range γ).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hsub := subset_inside_of_isPreconnected hS.isPreconnected
      (disjoint_iff_inter_eq_empty.2 hcon) hS.left_mem hau
    exact (disjoint_inside_outside _).le_bot ⟨hsub hS.right_mem, hbu⟩
  obtain ⟨q, ⟨hqS, hqJ⟩, hq⟩ := hS.exists_first_mem hJ.isClosed hne
  rcases hq with rfl | ⟨L, hLS, hL, hLJ⟩
  · exact absurd hqJ hau.1
  refine ⟨q, hqJ, L, hL, fun z hz => ?_, hLS.trans (image_mono Icc_subset_Ici_self)⟩
  by_cases hzq : z = q
  · exact Or.inr (Or.inr hzq)
  by_cases hza : z = (a : ℂ) * u
  · exact Or.inr (Or.inl hza)
  refine Or.inl ⟨?_, ?_⟩
  · have hdisj : Disjoint (L \ {q}) (range γ) := disjoint_left.2 fun w hw hwJ => hw.2 (by
      have : w ∈ L ∩ range γ := ⟨hw.1, hwJ⟩
      rwa [hLJ] at this)
    exact subset_inside_of_isPreconnected hL.isPreconnected_diff_right hdisj
      ⟨hL.left_mem, fun h => hau.1 (h ▸ hqJ)⟩ hau ⟨hz, hzq⟩
  · obtain ⟨t, ht, rfl⟩ := hLS hz
    have hta : a < t := lt_of_le_of_ne ht.1 fun h => hza (by rw [h])
    exact compl_closedBall_subset_outside sphere_subset_closedBall (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_ofReal_mul_circle (by linarith), not_le]
      exact hta)

/-- A Jordan curve around a closed round disc and inside a round circle is joined to the circle
by a radial arc in any direction: the arc runs between the curve and the circle and starts at the
last point of the curve on the ray. -/
theorem exists_radial_cut_outer (hγ : Continuous γ) {a b : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) (hb : range γ ⊆ ball 0 b)
    (u : Circle) :
    ∃ q ∈ range γ, ∃ L : Set ℂ, IsArc L q ((b : ℂ) * u) ∧
      L ⊆ inside (sphere 0 b) ∩ outside (range γ) ∪ {q, (b : ℂ) * u} ∧
      L ⊆ (fun t : ℝ => (t : ℂ) * u) '' Ici a := by
  have hJ : IsCompact (range γ) := isCompact_range hγ
  have hau : (a : ℂ) * u ∈ inside (range γ) :=
    hball (by rw [mem_closedBall_zero_iff, norm_ofReal_mul_circle ha.le])
  -- the curve lies in a smaller closed disc
  obtain ⟨R, hRb, hR⟩ : ∃ R < b, range γ ⊆ closedBall (0 : ℂ) R := by
    obtain ⟨z, hz, hmax⟩ := hJ.exists_isMaxOn (range_nonempty γ) continuous_norm.continuousOn
    exact ⟨‖z‖, mem_ball_zero_iff.1 (hb hz), fun w hw => mem_closedBall_zero_iff.2 (hmax hw)⟩
  have haR : a ≤ R := by
    by_contra hcon
    have : (a : ℂ) * u ∈ outside (range γ) := compl_closedBall_subset_outside hR (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_ofReal_mul_circle ha.le, not_le]
      exact not_le.1 hcon)
    exact (disjoint_inside_outside _).le_bot ⟨hau, this⟩
  have hab : a < b := lt_of_le_of_lt haR hRb
  have hb0 : 0 < b := ha.trans hab
  have hS := (isArc_radial hab (Circle.coe_ne_zero u)).symm
  have hbu : (b : ℂ) * u ∈ outside (range γ) :=
    compl_closedBall_subset_outside hR (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_ofReal_mul_circle hb0.le, not_le]
      exact hRb)
  have hne : (((fun t : ℝ => (t : ℂ) * u) '' Icc a b) ∩ range γ).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hsub := subset_inside_of_isPreconnected hS.isPreconnected
      (disjoint_iff_inter_eq_empty.2 hcon) hS.right_mem hau
    exact (disjoint_inside_outside _).le_bot ⟨hsub hS.left_mem, hbu⟩
  obtain ⟨q, ⟨hqS, hqJ⟩, hq⟩ := hS.exists_first_mem hJ.isClosed hne
  rcases hq with rfl | ⟨L, hLS, hL, hLJ⟩
  · exact absurd hqJ hbu.1
  refine ⟨q, hqJ, L, hL.symm, fun z hz => ?_, hLS.trans (image_mono Icc_subset_Ici_self)⟩
  by_cases hzq : z = q
  · exact Or.inr (Or.inl hzq)
  by_cases hzb : z = (b : ℂ) * u
  · exact Or.inr (Or.inr hzb)
  refine Or.inl ⟨?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hLS hz
    have htb : t < b := lt_of_le_of_ne ht.2 fun h => hzb (by rw [h])
    rw [inside_sphere hb0, mem_ball_zero_iff, norm_ofReal_mul_circle (ha.le.trans ht.1)]
    exact htb
  · have hdisj : Disjoint (L \ {q}) (range γ) := disjoint_left.2 fun w hw hwJ => hw.2 (by
      have : w ∈ L ∩ range γ := ⟨hw.1, hwJ⟩
      rwa [hLJ] at this)
    exact subset_outside_of_isPreconnected hL.isPreconnected_diff_right hdisj
      ⟨hL.left_mem, fun h => hbu.1 (h ▸ hqJ)⟩ hbu ⟨hz, hzq⟩

/-- Radial arcs in opposite directions are disjoint. -/
theorem disjoint_radial {a : ℝ} (ha : 0 < a) :
    Disjoint ((fun t : ℝ => (t : ℂ) * ((1 : Circle) : ℂ)) '' Ici a)
      ((fun t : ℝ => (t : ℂ) * ((-1 : Circle) : ℂ)) '' Ici a) := by
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
  have ht0 : 0 < t := lt_of_lt_of_le ha ht
  have ht0' : 0 < t' := lt_of_lt_of_le ha ht'
  simp only [Circle.coe_neg, Circle.coe_one, mul_neg, mul_one] at h
  have h2 : ((-t' : ℝ) : ℂ) = (t : ℂ) := by rw [← h]; push_cast; ring
  have h3 : -t' = t := Complex.ofReal_injective h2
  linarith

end Round

section SchoenfliesRound

variable {γ : Circle → ℂ}

/-- **The annulus between a round circle and a Jordan curve around it.** If the closed disc of
radius `a` about the origin lies inside the Jordan curve parametrised by `γ`, the closed region
between the circle of radius `a` and the curve is mapped onto `Circle × [0, 1]` by a map that is
continuous and injective on the region, sends `a * ζ` to `(ζ, 0)` and the curve onto
`Circle × {1}`. -/
theorem exists_annulus_map_inner (hγ : Continuous γ) (hinj : Function.Injective γ) {a : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G ((inside (range γ) ∪ range γ) \ ball 0 a) ∧
      InjOn G ((inside (range γ) ∪ range γ) \ ball 0 a) ∧
      G '' ((inside (range γ) ∪ range γ) \ ball 0 a) = univ ×ˢ Icc 0 1 ∧
      (∀ ζ : Circle, G ((a : ℂ) * ζ) = (ζ, 0)) ∧ G '' range γ = univ ×ˢ {1} := by
  have hrange := range_ofReal_mul_circle ha
  obtain ⟨q₁, hq₁, L₁, hL₁, hL₁s, hL₁r⟩ := exists_radial_cut_inner hγ ha hball 1
  obtain ⟨q₂, hq₂, L₂, hL₂, hL₂s, hL₂r⟩ := exists_radial_cut_inner hγ ha hball (-1)
  have h01 : range (fun ζ : Circle => (a : ℂ) * ζ) ⊆ inside (range γ) := by
    rw [hrange]; exact sphere_subset_closedBall.trans hball
  have key := exists_annulus_map (γ₀ := fun ζ : Circle => (a : ℂ) * ζ)
    (continuous_const.mul continuous_subtype_val)
    (fun _ _ h => Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h))
    ⟨γ, hγ, hinj, rfl⟩ h01 hq₁ hq₂ hL₁ hL₂ ((disjoint_radial ha).mono hL₁r hL₂r)
    (by rw [hrange]; exact hL₁s) (by rw [hrange]; exact hL₂s)
  rwa [hrange, inside_sphere ha] at key

/-- **The annulus between a Jordan curve and a round circle around it.** If the Jordan curve
parametrised by `γ` goes around the closed disc of radius `a` about the origin and lies in the
open disc of radius `b`, the closed region between the curve and the circle of radius `b` is
mapped onto `Circle × [0, 1]` by a map that is continuous and injective on the region, sends
`γ ζ` to `(ζ, 0)` and the circle onto `Circle × {1}`. -/
theorem exists_annulus_map_outer (hγ : Continuous γ) (hinj : Function.Injective γ) {a b : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) (hb : range γ ⊆ ball 0 b) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G (closedBall 0 b \ inside (range γ)) ∧
      InjOn G (closedBall 0 b \ inside (range γ)) ∧
      G '' (closedBall 0 b \ inside (range γ)) = univ ×ˢ Icc 0 1 ∧
      (∀ ζ, G (γ ζ) = (ζ, 0)) ∧ G '' sphere 0 b = univ ×ˢ {1} := by
  have hb0 : 0 < b := (norm_nonneg (γ 1)).trans_lt (mem_ball_zero_iff.1 (hb (mem_range_self 1)))
  obtain ⟨q₁, ⟨ζ₁, rfl⟩, L₁, hL₁, hL₁s, hL₁r⟩ := exists_radial_cut_outer hγ ha hball hb 1
  obtain ⟨q₂, ⟨ζ₂, rfl⟩, L₂, hL₂, hL₂s, hL₂r⟩ := exists_radial_cut_outer hγ ha hball hb (-1)
  have hmem : ∀ u : Circle, (b : ℂ) * u ∈ sphere (0 : ℂ) b := fun u => by
    rw [mem_sphere_zero_iff_norm, norm_ofReal_mul_circle hb0.le]
  have h01 : range γ ⊆ inside (sphere 0 b) := by rw [inside_sphere hb0]; exact hb
  have key := exists_annulus_map hγ hinj (isJordanCurve_sphere hb0) h01 (hmem 1) (hmem (-1))
    hL₁ hL₂ ((disjoint_radial ha).mono hL₁r hL₂r) hL₁s hL₂s
  rwa [inside_sphere hb0, ball_union_sphere] at key

end SchoenfliesRound

end Jordan
