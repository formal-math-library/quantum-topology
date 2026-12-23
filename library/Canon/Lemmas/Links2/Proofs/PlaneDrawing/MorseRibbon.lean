/-
Ribbon tangles with a generic projection and official Morse drawings of ribbon graphs.
-/
import Canon.Lemmas.Links2.PlaneDrawing.RibbonDrawing
import Canon.Lemmas.Links2.Proofs.RibbonGraph.LeftFramed
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlanarEnds

/-!
# Generic projections of ribbon tangles

In the proofs the projection of a ribbon tangle with flat coupons may be generic for the height
(`Canon.Skein.RibbonTangle.IsGenericProjection`).  The official notion is that of a Morse drawing of
a graph (`Published2.PlaneDrawing.IsMorse`), here of a ribbon diagram with its coupons as vertices.
For a tangle and a diagram that are the same ribbon graph the two notions differ only at the extrema
of the height, which are nondegenerate in a Morse drawing.

## Main result

* `Published2.Links.PlaneDrawing.isMorse_ribbon_iff`: the Morse drawings are the generic projections
  whose extrema are nondegenerate.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

namespace Published2.Links.PlaneDrawing

open Canon (CouponColour)
open Canon.Skein.RibbonTangle
open RibbonGraphB (dirParam outward unitSquare)
open RibbonSkein.OtherBridge (slabInv)
open Published2.Links.RibbonGraph (SlabMatch slabVector)
open Published2.PlaneDrawing (IsMorse times)
open Published2.RibbonDrawing (annuli coupon ends strand)

universe v u

/-- Two vectors of the plane are independent when their determinant is not zero. -/
private theorem linearIndependent_plane {v w : ℝ × ℝ} :
    LinearIndependent ℝ ![v, w] ↔ v.1 * w.2 - v.2 * w.1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hd
    have h1 := h w.2 (-v.2) (Prod.ext (by simp; linarith) (by simp; ring))
    have h2 := h (-w.1) v.1 (Prod.ext (by simp; ring) (by simp; linarith))
    have hv : v = 0 := Prod.ext (by simpa using h2.2) (by simpa using h1.2)
    exact one_ne_zero (h 1 0 (by simp [hv])).1
  · intro hd x y hxy
    have h0 : x * v.1 + y * w.1 = 0 := congrArg Prod.fst hxy
    have h1 : x * v.2 + y * w.2 = 0 := congrArg Prod.snd hxy
    exact ⟨(mul_eq_zero.1 (by linear_combination w.2 * h0 - w.1 * h1)).resolve_right hd,
      (mul_eq_zero.1 (by linear_combination v.1 * h1 - v.2 * h0)).resolve_right hd⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {a b : ℝ} {G : Tangle V (CouponColour V)}
  {D : RibbonGraphB.Diagram A B}

private theorem slabInv_injective (hab : a < b) : Function.Injective (slabInv a b) :=
  Function.LeftInverse.injective (RibbonSkein.OtherBridge.slabChart_slabInv hab.ne)

/-- Every parameter of `[0, 1]` stands for one of these. -/
private theorem exists_mem_times {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ s₀ ∈ times (annuli D) r, ∃ k : ℤ, s₀ = s + k ∧ (D.graph.annular r = false → k = 0) := by
  cases hr : D.graph.annular r
  · exact ⟨s, ⟨hs, fun h => by simp [annuli, hr] at h⟩, 0, by simp⟩
  · exact ⟨Int.fract s, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun _ =>
      (Int.fract_lt_one _).ne⟩, -⌊s⌋, by simp [Int.fract, sub_eq_add_neg]⟩

private theorem strand_add {r : Fin D.graph.ribbons} {k : ℤ}
    (hk : D.graph.annular r = false → k = 0) (s : ℝ) : D.strand r (s + k) = D.strand r s := by
  cases hr : D.graph.annular r
  · simp [hk hr]
  · simpa using (D.annular_periodic r hr).1.int_mul k s

variable (m : SlabMatch a b G D)

/-- The point `p` of a strand of the graph is the point `x` of a ribbon of the diagram. -/
private structure SamePoint (p : G.Strand × ℝ) (x : Fin D.graph.ribbons × ℝ) : Prop where
  ribbon_eq : m.ribbon p.1 = x.1
  strand_eq : ∀ u, D.strand x.1 (x.2 + u) = D.strand x.1 (dirParam (D.graph.dir x.1) p.2 + u)

private theorem mem_paramSet_iff {e : G.Strand} {t : ℝ} :
    t ∈ paramSet G e ↔ t ∈ times (annuli D) (m.ribbon e) := by
  simp only [times, annuli, mem_ofPred_eq, m.annular_eq]
  rcases e with i | i
  · simp [paramSet, lt_iff_le_and_ne, and_assoc]
  · simp [paramSet]

private theorem exists_ribbonPoint {p : G.Strand × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    ∃ x : Fin D.graph.ribbons × ℝ, x.2 ∈ times (annuli D) x.1 ∧ SamePoint m p x := by
  obtain ⟨s, hs, k, hk, hk0⟩ := exists_mem_times (D := D) (r := m.ribbon p.1)
    (RibbonGraphB.dirParam_mem_Icc (d := D.graph.dir (m.ribbon p.1)) hp)
  refine ⟨(m.ribbon p.1, s), hs, rfl, fun u => ?_⟩
  rw [hk, add_right_comm]
  exact strand_add hk0 _

private theorem exists_strandPoint {x : Fin D.graph.ribbons × ℝ} (hx : x.2 ∈ times (annuli D) x.1) :
    ∃ p : G.Strand × ℝ, p.2 ∈ paramSet G p.1 ∧ SamePoint m p x := by
  obtain ⟨r, s⟩ := x
  obtain ⟨e, rfl⟩ := m.ribbon.surjective r
  obtain ⟨t, ht, k, hk, hk0⟩ := exists_mem_times (D := D) (r := m.ribbon e)
    (RibbonGraphB.dirParam_mem_Icc (d := D.graph.dir (m.ribbon e)) hx.1)
  refine ⟨(e, t), (mem_paramSet_iff m).2 ht, rfl, fun u => ?_⟩
  simp only [hk, RibbonGraphB.dirParam_add_intCast, RibbonGraphB.dirParam_dirParam]
  rw [add_right_comm]
  exact (strand_add (fun h => by simp [hk0 h]) _).symm

private theorem deriv_drawing (r : Fin D.graph.ribbons) (s : ℝ) :
    deriv (strand D r) s = (deriv (D.strand r) s).2 :=
  ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
    ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).deriv

namespace SamePoint

variable {m} {p : G.Strand × ℝ} {x : Fin D.graph.ribbons × ℝ} (h : SamePoint m p x)

include h

private theorem point_eq (hp : p.2 ∈ G.domain p.1) :
    D.strand x.1 x.2 = slabInv a b (G.curve p.1 p.2) := by
  have h1 := h.strand_eq 0
  rw [add_zero, add_zero] at h1
  obtain ⟨r, s⟩ := x
  obtain rfl := h.ribbon_eq
  exact h1.trans (m.strand_eq _ _ hp)

private theorem deriv_eq (hp : p.2 ∈ G.domain p.1) :
    deriv (D.strand x.1) x.2 = outward (D.graph.dir x.1) • slabVector a b (speed G p.1 p.2) := by
  obtain ⟨r, s⟩ := x
  obtain rfl := h.ribbon_eq
  rw [← m.deriv_strand hp]
  have h1 := congrArg (deriv · 0) (funext h.strand_eq)
  simpa only [deriv_comp_const_add, add_zero] using h1

private theorem deriv_drawing_eq (hp : p.2 ∈ G.domain p.1) :
    deriv (strand D x.1) x.2 = outward (D.graph.dir x.1) •
      (speed G p.1 p.2 0 / 2, speed G p.1 p.2 1 / (b - a)) := by
  rw [deriv_drawing, h.deriv_eq hp]
  rfl

private theorem deriv_deriv_eq (hab : a < b) (hp : p.2 ∈ interior (G.domain p.1)) :
    deriv (fun s => (deriv (strand D x.1) s).2) x.2 =
      deriv (fun t => speed G p.1 t 1) p.2 / (b - a) := by
  obtain ⟨r, s⟩ := x
  obtain rfl := h.ribbon_eq
  set d := D.graph.dir (m.ribbon p.1)
  set w := fun s => (deriv (strand D (m.ribbon p.1)) s).2
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h1 : deriv w s = deriv w (dirParam d p.2) := by
    have h2 (u : ℝ) : w (s + u) = w (dirParam d p.2 + u) := by
      have h3 := congrArg (deriv · u) (funext h.strand_eq)
      simp only [deriv_comp_const_add] at h3
      simp only [w, deriv_drawing, h3, d]
    simpa only [deriv_comp_const_add, add_zero] using congrArg (deriv · 0) (funext h2)
  have hw : Differentiable ℝ w :=
    ((contDiff_infty_iff_deriv.1 (D.strand_contDiff (m.ribbon p.1)).snd).2.snd).differentiable
      (by simp)
  have h4 : (fun t => speed G p.1 t 1) =ᶠ[𝓝 p.2]
      fun t => (b - a) * outward d * w (dirParam d t) := by
    filter_upwards [isOpen_interior.mem_nhds hp] with t ht
    simp only [w, deriv_drawing, m.deriv_strand (interior_subset ht), d, slabVector]
    have h5 := RibbonGraphB.outward_mul_self (D.graph.dir (m.ribbon p.1))
    simp
    field_simp
    rw [sq, h5, mul_one]
  have h5 := RibbonGraphB.deriv_comp_dirParam hw d p.2
  rw [h1, h4.deriv_eq, deriv_const_mul_field, h5, smul_eq_mul, mul_assoc, ← mul_assoc (outward d),
    RibbonGraphB.outward_mul_self, one_mul, mul_div_cancel_left₀ _ hne]

/-- Drawn points of ribbons and projected points of strands. -/
private theorem drawing_eq (hp : p.2 ∈ G.domain p.1) :
    strand D x.1 x.2 = ((G.curve p.1 p.2 0 + 1) / 2, (G.curve p.1 p.2 1 - a) / (b - a)) :=
  congrArg Prod.snd (h.point_eq hp)

/-- The height of a ribbon is critical where that of the strand is. -/
private theorem critical_iff (hab : a < b) (hp : p.2 ∈ G.domain p.1) :
    (deriv (strand D x.1) x.2).2 = 0 ↔ speed G p.1 p.2 1 = 0 := by
  rw [h.deriv_drawing_eq hp]
  simp [RibbonGraphB.outward_ne_zero, (sub_pos.2 hab).ne']

variable {q : G.Strand × ℝ} {y : Fin D.graph.ribbons × ℝ} (h' : SamePoint m q y)

include h'

private theorem height_eq_iff (hab : a < b) (hp : p.2 ∈ G.domain p.1) (hq : q.2 ∈ G.domain q.1) :
    (strand D x.1 x.2).2 = (strand D y.1 y.2).2 ↔ G.curve p.1 p.2 1 = G.curve q.1 q.2 1 := by
  rw [h.drawing_eq hp, h'.drawing_eq hq]
  simp [div_left_inj' (sub_pos.2 hab).ne']

private theorem drawing_eq_iff (hab : a < b) (hp : p.2 ∈ G.domain p.1) (hq : q.2 ∈ G.domain q.1) :
    strand D x.1 x.2 = strand D y.1 y.2 ↔
      G.curve p.1 p.2 0 = G.curve q.1 q.2 0 ∧ G.curve p.1 p.2 1 = G.curve q.1 q.2 1 := by
  rw [← h.height_eq_iff h' hab hp hq, Prod.ext_iff]
  refine and_congr_left fun _ => ?_
  rw [h.drawing_eq hp, h'.drawing_eq hq]
  simp

private theorem eq_iff (hab : a < b) (hp : p.2 ∈ paramSet G p.1) (hq : q.2 ∈ paramSet G q.1)
    (hx : x.2 ∈ times (annuli D) x.1) (hy : y.2 ∈ times (annuli D) y.1) : x = y ↔ p = q := by
  have hp' := paramSet_subset G _ hp
  have hq' := paramSet_subset G _ hq
  constructor
  · rintro rfl
    have h1 := slabInv_injective hab ((h.point_eq hp').symm.trans (h'.point_eq hq'))
    obtain ⟨h2, h3⟩ := curve_injOn G hp hq h1
    exact Prod.ext h2 h3
  · rintro rfl
    obtain ⟨h1, h2⟩ := D.strand_injective _ _ _ _ hx.1 hy.1
      ((h.point_eq hp').trans (h'.point_eq hp').symm)
    exact Prod.ext h1 (h2.resolve_right fun ⟨h3, h4⟩ => (abs_sub_lt_of_nonneg_of_lt hx.1.1
      (hx.1.2.lt_of_ne (hx.2 h3)) hy.1.1 (hy.1.2.lt_of_ne (hy.2 (h1 ▸ h3)))).ne h4)

private theorem linearIndependent_iff (hab : a < b) (hp : p.2 ∈ G.domain p.1)
    (hq : q.2 ∈ G.domain q.1) :
    LinearIndependent ℝ ![deriv (strand D x.1) x.2, deriv (strand D y.1) y.2] ↔
      speed G p.1 p.2 0 * speed G q.1 q.2 1 - speed G p.1 p.2 1 * speed G q.1 q.2 0 ≠ 0 := by
  have hba := (sub_pos.2 hab).ne'
  rw [h.deriv_drawing_eq hp, h'.deriv_drawing_eq hq, linearIndependent_plane,
    show ∀ σ τ u v u' v' : ℝ, (σ • (u / 2, v / (b - a))).1 * (τ • (u' / 2, v' / (b - a))).2 -
      (σ • (u / 2, v / (b - a))).2 * (τ • (u' / 2, v' / (b - a))).1 =
        σ * τ / (2 * (b - a)) * (u * v' - v * u') from fun σ τ u v u' v' => by
          simp only [Prod.smul_mk, smul_eq_mul]
          field_simp]
  simp [RibbonGraphB.outward_ne_zero, hba]

end SamePoint

include m

/-- A free end is vertical. -/
private theorem speed_freeEnd (hab : a < b) {i : Fin G.numEdges} {k : Fin 2}
    (hk : IsFreeEnd G i k) :
    speed G (Sum.inr i) ((k : ℕ) : ℝ) 0 = 0 ∧ speed G (Sum.inr i) ((k : ℕ) : ℝ) 1 ≠ 0 := by
  obtain ⟨top, q, -, he⟩ := (m.isSlabGraph hab).free_end i k hk
  have ht : ((k : ℕ) : ℝ) ∈ G.domain (Sum.inr i) := Canon.arcEnd_mem_Icc k
  have hu := uniqueDiffOn_domain G (Sum.inr i) _ ht
  have h1 := (RibbonGraph.hasFDerivAt_slabInv (a := a) (b := b) _).comp_hasDerivWithinAt _
    (hasDerivWithinAt_curve G (Sum.inr i) ht)
  have h2 : speed G (Sum.inr i) ((k : ℕ) : ℝ) 2 / 2 = 0 :=
    hu.eq_deriv _ h1.fst ((hasDerivWithinAt_const _ _ q.1.1).congr_of_eventuallyEq_of_mem
      (he.vertical.mono fun _ h => h.1) ht)
  have h3 : speed G (Sum.inr i) ((k : ℕ) : ℝ) 0 / 2 = 0 :=
    hu.eq_deriv _ h1.snd.fst ((hasDerivWithinAt_const _ _ q.1.2).congr_of_eventuallyEq_of_mem
      (he.vertical.mono fun _ h => h.2) ht)
  have h4 := D.deriv_strand_ne_zero (m.ribbon (Sum.inr i))
    (RibbonGraphB.dirParam_mem_Icc (d := D.graph.dir (m.ribbon (Sum.inr i))) ht)
  rw [m.deriv_strand ht] at h4
  exact ⟨by linarith, fun h5 => h4 (by simp [slabVector, h2, h3, h5])⟩

omit m

/-- A flat coupon seen in the plane is a rectangle. -/
private theorem exists_coupon_iff (hflat : HasFlatCoupons G) {c : Fin G.numCoupons} {y z : ℝ} :
    (∃ q ∈ unitSquare, G.coupon c q 0 = y ∧ G.coupon c q 1 = z) ↔
      y ∈ Icc (G.coupon c (0, 0) 0) (G.coupon c (1, 0) 0) ∧ z ∈ couponBand G c := by
  obtain ⟨o, r, h, hr, hh, hc⟩ := hflat c
  have e0 (q : ℝ × ℝ) (hq : q ∈ unitSquare) : G.coupon c q 0 = o 0 + r * q.1 := by
    rw [hc q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)]
    simp [Canon.Skein.RibbonExamples.flatCoupon_apply]
  have e1 (q : ℝ × ℝ) (hq : q ∈ unitSquare) : G.coupon c q 1 = o 1 + h * q.2 := by
    rw [hc q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)]
    simp [Canon.Skein.RibbonExamples.flatCoupon_apply]
  rw [couponBand, e0 (0, 0) (by simp [unitSquare]), e0 (1, 0) (by simp [unitSquare]),
    e1 (0, 0) (by simp [unitSquare]), e1 (0, 1) (by simp [unitSquare])]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    rw [e0 q hq, e1 q hq]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [mul_zero, add_zero, mul_one] at h1 h2 h3 h4
    have hq : ((y - o 0) / r, (z - o 1) / h) ∈ unitSquare :=
      ⟨⟨div_nonneg (by linarith) hr.le, (div_le_one hr).2 (by linarith)⟩,
        div_nonneg (by linarith) hh.le, (div_le_one hh).2 (by linarith)⟩
    refine ⟨_, hq, ?_, ?_⟩
    · rw [e0 _ hq, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    · rw [e1 _ hq, mul_div_cancel₀ _ hh.ne', add_sub_cancel]

/-- The heights of a flat coupon. -/
private theorem mem_couponBand_iff (hflat : HasFlatCoupons G) {c : Fin G.numCoupons} {z : ℝ} :
    z ∈ couponBand G c ↔ ∃ q ∈ unitSquare, G.coupon c q 1 = z := by
  constructor
  · intro hz
    have h0 : 0 < (G.coupon c (1, 0) 0 - G.coupon c (0, 0) 0) / 2 := (hflat.halfSides_pos c).1
    obtain ⟨q, hq, -, h⟩ := (exists_coupon_iff hflat (y := G.coupon c (0, 0) 0)).2
      ⟨left_mem_Icc.2 (by linarith), hz⟩
    exact ⟨q, hq, h⟩
  · rintro ⟨q, hq, rfl⟩
    exact ((exists_coupon_iff hflat).1 ⟨q, hq, rfl, rfl⟩).2

include m

/-- The heights of the coupons of the graph and of the diagram. -/
private theorem exists_plaque_height_iff (hab : a < b) (hflat : HasFlatCoupons G) {p : G.Strand × ℝ}
    {x : Fin D.graph.ribbons × ℝ} (h : SamePoint m p x) (hp : p.2 ∈ G.domain p.1) :
    (∃ c, ∃ q ∈ unitSquare, (D.plaque c q).2.2 = (strand D x.1 x.2).2) ↔
      ∃ c, G.curve p.1 p.2 1 ∈ couponBand G c := by
  simp only [mem_couponBand_iff hflat, h.drawing_eq hp]
  have hba := (sub_pos.2 hab).ne'
  have key (z : Space) : (slabInv a b z).2.2 = (G.curve p.1 p.2 1 - a) / (b - a) ↔
      z 1 = G.curve p.1 p.2 1 := by
    simp [slabInv, div_left_inj' hba]
  constructor
  · rintro ⟨c, q, hq, hc⟩
    obtain ⟨c, rfl⟩ := m.coupon.surjective c
    obtain ⟨q', hq', h1⟩ := m.exists_coupon_eq c hq
    exact ⟨c, q', hq', (key _).1 (h1 ▸ hc)⟩
  · rintro ⟨c, q, hq, hc⟩
    obtain ⟨q', hq', h1⟩ := m.exists_plaque_eq c hq
    exact ⟨_, q', hq', h1 ▸ (key _).2 hc⟩

/-- Arcs are not level at their ends. -/
private theorem speed_end (hab : a < b) (hflat : HasFlatCoupons G) (i : Fin G.numEdges)
    (k : Fin 2) : speed G (Sum.inr i) ((k : ℕ) : ℝ) 1 ≠ 0 := by
  cases hk : G.endpoint (i, k) with
  | inl c => exact (hflat.end_data (c := c.1) (p := c.2) hk).2.2.1
  | inr j => exact (speed_freeEnd m hab ⟨j, hk⟩).2

omit m in
/-- A parameter is an interior one or an end of an arc. -/
private theorem mem_interior_or {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) :
    t ∈ interior (G.domain e) ∨ ∃ i, ∃ k : Fin 2, e = Sum.inr i ∧ t = ((k : ℕ) : ℝ) := by
  rcases e with i | i
  · exact .inl ((interior_univ (X := ℝ)).symm ▸ mem_univ t)
  rcases ht.1.eq_or_lt with h | h
  · exact .inr ⟨i, 0, rfl, by simp [← h]⟩
  rcases ht.2.eq_or_lt with h' | h'
  · exact .inr ⟨i, 1, rfl, by simp [h']⟩
  · exact .inl ((interior_Icc (a := (0 : ℝ)) (b := 1)).symm ▸ ⟨h, h'⟩)

/-- A flat coupon is seen from one side. -/
private theorem injOn_plaque (hab : a < b) (hflat : HasFlatCoupons G) (c : Fin D.graph.coupons) :
    InjOn (fun q => (D.plaque c q).2) unitSquare := by
  intro q hq q' hq' h
  obtain ⟨c, rfl⟩ := m.coupon.surjective c
  obtain ⟨z, hz, h1⟩ := m.exists_coupon_eq c hq
  obtain ⟨z', hz', h2⟩ := m.exists_coupon_eq c hq'
  simp only [← h1, ← h2] at h
  have h3 : G.coupon c z 0 = G.coupon c z' 0 ∧ G.coupon c z 1 = G.coupon c z' 1 := by
    simpa [slabInv, div_left_inj' (sub_pos.2 hab).ne'] using h
  obtain ⟨o, r, t, -, -, hc⟩ := hflat c
  have h4 (z) (hz : z ∈ unitSquare) : G.coupon c z 2 = o 2 := by
    rw [hc z (RibbonSkein.OtherBridge.unitSquare_eq ▸ hz)]
    simp [Canon.Skein.RibbonExamples.flatCoupon_apply]
  have h5 : G.coupon c z = G.coupon c z' := by
    ext i
    fin_cases i
    exacts [h3.1, h3.2, (h4 z hz).trans (h4 z' hz').symm]
  exact (D.plaque_injective _ _ _ _ hq hq' (by rw [← h1, ← h2, h5])).2

private theorem isGenericProjection (hD : IsMorse (annuli D) (ends D) (strand D) (coupon D))
    (hab : a < b) (hflat : HasFlatCoupons G) : IsGenericProjection G ∧
      ∀ p, IsCriticalPoint G p → deriv (fun t => speed G p.1 t 1) p.2 ≠ 0 := by
  obtain ⟨hS, hF, hK, hO⟩ := (RibbonDrawing.isMorse_iff (injOn_plaque m hab hflat)).1 hD
  have hcrit : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, speed G e t 1 = 0 →
      t ∈ interior (G.domain e) ∧ deriv (fun t => speed G e t 1) t ≠ 0 := by
    intro e t ht h0
    have ht' : t ∈ G.domain e := unit_subset_domain G e ht
    have hi : t ∈ interior (G.domain e) := (mem_interior_or ht').resolve_right
      fun ⟨i, k, hi, hk⟩ => speed_end m hab hflat i k (by rw [← hi, ← hk, h0])
    obtain ⟨x, hx, h⟩ := exists_ribbonPoint m (p := (e, t)) ht
    refine ⟨hi, fun h1 => hS.nondegenerate x.1 x.2 hx ((h.critical_iff hab ht').2 h0) ?_⟩
    exact (h.deriv_deriv_eq hab hi).trans (by rw [h1, zero_div])
  have hacc {p : G.Strand × ℝ} (hp : p.2 ∈ interior (G.domain p.1)) :=
    (hasDerivAt_speed_one G hp).deriv
  have hdbl : ∀ p q : G.Strand × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
      G.curve p.1 p.2 ≠ G.curve q.1 q.2 →
      planePart (G.curve p.1 p.2) = planePart (G.curve q.1 q.2) →
        p.2 ∈ interior (G.domain p.1) ∧
          speed G p.1 p.2 0 * speed G q.1 q.2 1 - speed G p.1 p.2 1 * speed G q.1 q.2 0 ≠ 0 := by
    intro p q hp hq hne he
    have hp' := unit_subset_domain G p.1 hp
    have hq' := unit_subset_domain G q.1 hq
    obtain ⟨x, hx, h⟩ := exists_ribbonPoint m hp
    obtain ⟨y, hy, h'⟩ := exists_ribbonPoint m hq
    simp only [planePart_apply, Prod.mk.injEq] at he
    have hxy : Published2.PlaneDrawing.IsDoublePoint (times (annuli D)) (strand D) x y :=
      ⟨hx, hy, fun hxy => by
        subst hxy
        exact hne (slabInv_injective hab ((h.point_eq hp').symm.trans (h'.point_eq hq'))),
        (h.drawing_eq_iff h' hab hp' hq').2 he⟩
    have hdet := (h.linearIndependent_iff h' hab hp' hq').1 (hS.transverse x y hxy fun j => j.elim)
    refine ⟨(mem_interior_or hp').resolve_right ?_, hdet⟩
    rintro ⟨i, k, hi, hk⟩
    obtain ⟨e, t⟩ := p
    obtain rfl : e = Sum.inr i := hi
    obtain rfl : t = ((k : ℕ) : ℝ) := hk
    cases hik : G.endpoint (i, k) with
    | inl z =>
      obtain ⟨c, w, hw, hc⟩ := (exists_plaque_height_iff m hab hflat h hp').2 ⟨z.1,
        (mem_couponBand_iff hflat).2 ⟨_, (RibbonGraph.portPoint_mem_side z.2).1,
          (congrArg (· 1) (G.attached i k z.1 z.2 hik).2.2.1).symm⟩⟩
      exact hF x hxy.1 (.inr ⟨y, hxy⟩) c _ ⟨w, hw, rfl⟩ hc.symm
    | inr j =>
      obtain ⟨top, z, -, hz⟩ := (m.isSlabGraph hab).free_end i k ⟨j, hik⟩
      have hz' := congrArg (fun v => v.2.2) hz.curve_eq
      by_cases hq0 : ∃ i', ∃ k' : Fin 2, IsFreeEnd G i' k' ∧ q.1 = Sum.inr i' ∧
          q.2 = ((k' : ℕ) : ℝ)
      · obtain ⟨i', k', hk', h1, h2⟩ := hq0
        refine hdet ?_
        simp only
        rw [(speed_freeEnd m hab ⟨j, hik⟩).1, h1, h2, (speed_freeEnd m hab hk').1]
        ring
      · have h1 := (m.isSlabGraph hab).curve_mem q.1 q.2 hq' fun i' k' hk' h1 h2 =>
          hq0 ⟨i', k', hk', h1, h2⟩
        have h2 : (G.curve q.1 q.2 1 - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := h1.2
        rw [← he.2, show (_ - a) / (b - a) = RibbonGraphB.level top from hz'] at h2
        cases top
        exacts [h2.1.ne rfl, h2.2.ne rfl]
  have hex (p : G.Strand × ℝ) : ∃ x : Fin D.graph.ribbons × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      x.2 ∈ times (annuli D) x.1 ∧ SamePoint m p x := by
    by_cases hp : p.2 ∈ Icc (0 : ℝ) 1
    · exact (exists_ribbonPoint m hp).imp fun _ h _ => h
    · exact ⟨(m.ribbon p.1, 0), fun h => absurd h hp⟩
  choose f hf₀ using hex
  have hf (p : G.Strand × ℝ) (hp : p.2 ∈ Icc (0 : ℝ) 1) := (hf₀ p hp).1
  have hf' (p : G.Strand × ℝ) (hp : p.2 ∈ Icc (0 : ℝ) 1) := (hf₀ p hp).2
  have hu {p : G.Strand × ℝ} (hp : p.2 ∈ paramSet G p.1) := paramSet_subset_unit G p.1 hp
  have hd {p : G.Strand × ℝ} (hp : p.2 ∈ paramSet G p.1) := paramSet_subset G p.1 hp
  have heq {p q : G.Strand × ℝ} (hp : p.2 ∈ paramSet G p.1) (hq : q.2 ∈ paramSet G q.1) :
      f p = f q ↔ p = q :=
    (hf' p (hu hp)).eq_iff (hf' q (hu hq)) hab hp hq (hf p (hu hp)) (hf q (hu hq))
  have hC {p : G.Strand × ℝ} (hp : IsCriticalPoint G p) :
      (deriv (strand D (f p).1) (f p).2).2 = 0 :=
    ((hf' p (hu hp.1)).critical_iff hab (hd hp.1)).2 hp.2
  have hP {p q : G.Strand × ℝ} (h : IsDoublePoint G p q) :
      Published2.PlaneDrawing.IsDoublePoint (times (annuli D)) (strand D) (f p) (f q) :=
    ⟨hf p (hu h.1), hf q (hu h.2.1), (heq h.1 h.2.1).not.2 h.2.2.1,
      ((hf' p (hu h.1)).drawing_eq_iff (hf' q (hu h.2.1)) hab (hd h.1) (hd h.2.1)).2 h.2.2.2⟩
  have hH {p q : G.Strand × ℝ} (hp : p.2 ∈ paramSet G p.1) (hq : q.2 ∈ paramSet G q.1) :
      (strand D (f p).1 (f p).2).2 = (strand D (f q).1 (f q).2).2 ↔
        G.curve p.1 p.2 1 = G.curve q.1 q.2 1 :=
    (hf' p (hu hp)).height_eq_iff (hf' q (hu hq)) hab (hd hp) (hd hq)
  have hreg : IsRegularProjection G := by
    intro e t ht
    obtain ⟨t₀, ht₀, -, -, hs, -⟩ := exists_paramSet G e ht
    rw [← hs, ← not_and_or]
    rintro ⟨h0, h1⟩
    refine hS.immersed _ _ (hf (e, t₀) (hu ht₀)) ?_
    refine ((hf' (e, t₀) (hu ht₀)).deriv_drawing_eq (hd ht₀)).trans ?_
    simp [h0, h1]
  refine ⟨?_, fun p hp => (hcrit p.1 p.2 (hu hp.1) hp.2).2⟩
  exact
    { regular := hreg
      finite_critical := finite_critical_of_simple fun e t ht h0 => by
        obtain ⟨h1, h2⟩ := hcrit e t ht h0
        exact ⟨h1, hacc (p := (e, t)) h1 ▸ h2⟩
      finite_double := finite_double_of_transversal hreg fun e e' s t hs ht hne he => by
        have hne' : G.curve e s ≠ G.curve e' t := fun h => hne (sameParam_of_curve_eq G
          (a := (e, s)) (b := (e', t)) (unit_subset_domain G e hs) (unit_subset_domain G e' ht) h)
        obtain ⟨h1, h2⟩ := hdbl (e, s) (e', t) hs ht hne' he
        exact ⟨h1, (hdbl (e', t) (e, s) ht hs hne'.symm he.symm).1, h2⟩
      extremum := fun p hp => by
        obtain ⟨h1, h2⟩ := hcrit p.1 p.2 (hu hp.1) hp.2
        exact exists_sign_change h1 hp.2 (hacc h1 ▸ h2)
      transversal := fun p q h => ((hf' p (hu h.1)).linearIndependent_iff (hf' q (hu h.2.1)) hab
        (hd h.1) (hd h.2.1)).1 (hS.transverse _ _ (hP h) fun j => j.elim)
      critical_ne := fun p q hp hq hne h => hne ((heq hp.1 hq.1).1 (hS.eq_of_critical
        (hf p (hu hp.1)) (hC hp) (hf q (hu hq.1)) (hC hq) ((hH hp.1 hq.1).2 h)))
      double_ne := fun p q p' q' h h' he => by
        have h1 := hS.pair_eq_pair (hP h) (fun j => j.elim) (hP h') (fun j => j.elim)
          ((hH h.1 h'.1).2 he)
        rwa [pair_eq_pair_iff, heq h.1 h'.1, heq h.2.1 h'.2.1, heq h.1 h'.2.1, heq h.2.1 h'.1] at h1
      critical_ne_double := fun p q q' hp h he => hS.critical_ne_double (hf p (hu hp.1))
        (hC hp) (hP h) (fun j => j.elim) ((hH hp.1 h.1).2 he)
      critical_notMem_band := fun p c hp h => by
        obtain ⟨c', w, hw, hc⟩ :=
          (exists_plaque_height_iff m hab hflat (hf' p (hu hp.1)) (hd hp.1)).2 ⟨c, h⟩
        exact hF (f p) (hf p (hu hp.1)) (.inl (hC hp)) c' _ ⟨w, hw, rfl⟩ hc.symm
      double_notMem_band := fun p q c h h' => by
        obtain ⟨c', w, hw, hc⟩ :=
          (exists_plaque_height_iff m hab hflat (hf' p (hu h.1)) (hd h.1)).2 ⟨c, h'⟩
        exact hF (f p) (hP h).1 (.inr ⟨_, hP h⟩) c' _ ⟨w, hw, rfl⟩ hc.symm
      band_disjoint := fun c c' hne => disjoint_left.2 fun y hy hy' => by
        obtain ⟨q, hq, rfl⟩ := (mem_couponBand_iff hflat).1 hy
        obtain ⟨q', hq', h⟩ := (mem_couponBand_iff hflat).1 hy'
        obtain ⟨z, hz, h1⟩ := m.exists_plaque_eq c hq
        obtain ⟨z', hz', h2⟩ := m.exists_plaque_eq c' hq'
        refine hne (m.coupon.injective (hK _ _ _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ ?_))
        simp only [h1, h2]
        simp [slabInv, h]
      coupon_free := fun e t ht c h0 h1 => by
        obtain ⟨q, hq, h2, h3⟩ := (exists_coupon_iff hflat).2 ⟨h0, h1⟩
        obtain ⟨z, hz, h4⟩ := m.exists_plaque_eq c hq
        have h5 := (hf' (e, t) (hu ht)).point_eq (hd ht)
        have h8 : (D.plaque (m.coupon c) z).2 = strand D (f (e, t)).1 (f (e, t)).2 := by
          rw [strand, h4, h5]
          simp [slabInv, h2, h3]
        obtain ⟨z', hz', h6⟩ := hO _ _ _ (hf (e, t) (hu ht)) ⟨z, hz, h8⟩
        obtain ⟨q', hq', h7⟩ := m.exists_coupon_eq c hz'
        exact ⟨q', RibbonSkein.OtherBridge.unitSquare_eq ▸ hq',
          slabInv_injective hab (h7.trans (h6.trans h5))⟩ }

private theorem isMorse_ribbon (hG : IsGenericProjection G)
    (hG' : ∀ p, IsCriticalPoint G p → deriv (fun t => speed G p.1 t 1) p.2 ≠ 0) (hab : a < b)
    (hflat : HasFlatCoupons G) : IsMorse (annuli D) (ends D) (strand D) (coupon D) := by
  have hba := (sub_pos.2 hab).ne'
  have hd {p : G.Strand × ℝ} (hp : p.2 ∈ paramSet G p.1) := paramSet_subset G p.1 hp
  have hcrit {p : G.Strand × ℝ} {x : Fin D.graph.ribbons × ℝ} (hp : p.2 ∈ paramSet G p.1)
      (h : SamePoint m p x) (hx : (deriv (strand D x.1) x.2).2 = 0) : IsCriticalPoint G p :=
    ⟨hp, (h.critical_iff hab (hd hp)).1 hx⟩
  have hdbl {p q : G.Strand × ℝ} {x y : Fin D.graph.ribbons × ℝ} (hp : p.2 ∈ paramSet G p.1)
      (hq : q.2 ∈ paramSet G q.1) (h : SamePoint m p x) (h' : SamePoint m q y)
      (hxy : Published2.PlaneDrawing.IsDoublePoint (times (annuli D)) (strand D) x y) :
      IsDoublePoint G p q :=
    ⟨hp, hq, (h.eq_iff h' hab hp hq hxy.1 hxy.2.1).not.1 hxy.2.2.1,
      (h.drawing_eq_iff h' hab (hd hp) (hd hq)).1 hxy.2.2.2⟩
  refine (RibbonDrawing.isMorse_iff (injOn_plaque m hab hflat)).2
    ⟨.of_heights (fun r s _ => (RibbonDrawing.contDiff_strand r).contDiffAt) (fun r s hs => ?_)
      (fun r s hs h0 => ?_) (fun x y hxy _ => ?_) (fun x y hx h0 hy h0' he => ?_)
      (fun x y y' hx h0 hy _ => ?_) (fun x x' y y' hx _ hy _ he => ?_) (fun j => j.elim)
      (fun _ _ _ j => j.elim) fun _ _ _ _ j => j.elim, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, h⟩ := exists_strandPoint m (x := (r, s)) hs
    refine (h.deriv_drawing_eq (hd hp)).trans_ne fun h0 => ?_
    have h1 := hG.regular p.1 p.2 (hd hp)
    simp [RibbonGraphB.outward_ne_zero, hba] at h0
    tauto
  · obtain ⟨p, hp, h⟩ := exists_strandPoint m (x := (r, s)) hs
    have hc := hcrit hp h h0
    have hi := (mem_interior_or (hd hp)).resolve_right fun ⟨i, k, hi, hk⟩ =>
      speed_end m hab hflat i k (by rw [← hi, ← hk, hc.2])
    exact (h.deriv_deriv_eq hab hi).trans_ne (div_ne_zero (hG' p hc) hba)
  · obtain ⟨p, hp, h⟩ := exists_strandPoint m hxy.1
    obtain ⟨q, hq, h'⟩ := exists_strandPoint m hxy.2.1
    exact (h.linearIndependent_iff h' hab (hd hp) (hd hq)).2
      (hG.transversal p q (hdbl hp hq h h' hxy))
  · obtain ⟨p, hp, h⟩ := exists_strandPoint m hx
    obtain ⟨q, hq, h'⟩ := exists_strandPoint m hy
    by_contra hne
    exact hG.critical_ne p q (hcrit hp h h0) (hcrit hq h' h0')
      (fun hpq => hne ((h.eq_iff h' hab hp hq hx hy).2 hpq))
        ((h.height_eq_iff h' hab (hd hp) (hd hq)).1 he)
  · obtain ⟨p, hp, h⟩ := exists_strandPoint m hx
    obtain ⟨q, hq, h'⟩ := exists_strandPoint m hy.1
    obtain ⟨q', hq', h''⟩ := exists_strandPoint m hy.2.1
    exact fun he => hG.critical_ne_double p q q' (hcrit hp h h0) (hdbl hq hq' h' h'' hy)
      ((h.height_eq_iff h' hab (hd hp) (hd hq)).1 he)
  · obtain ⟨p, hp, h1⟩ := exists_strandPoint m hx.1
    obtain ⟨p', hp', h1'⟩ := exists_strandPoint m hx.2.1
    obtain ⟨q, hq, h2⟩ := exists_strandPoint m hy.1
    obtain ⟨q', hq', h2'⟩ := exists_strandPoint m hy.2.1
    have h3 := hG.double_ne p p' q q' (hdbl hp hp' h1 h1' hx) (hdbl hq hq' h2 h2' hy)
      ((h1.height_eq_iff h2 hab (hd hp) (hd hq)).1 he)
    rwa [← h1.eq_iff h2 hab hp hq hx.1 hy.1, ← h1'.eq_iff h2' hab hp' hq' hx.2.1 hy.2.1,
      ← h1.eq_iff h2' hab hp hq' hx.1 hy.2.1, ← h1'.eq_iff h2 hab hp' hq hx.2.1 hy.1,
      ← pair_eq_pair_iff] at h3
  · rintro x hx (h0 | ⟨x', hx'⟩) c _ ⟨q, hq, rfl⟩ hc
    · obtain ⟨p, hp, h⟩ := exists_strandPoint m hx
      obtain ⟨c', hc'⟩ := (exists_plaque_height_iff m hab hflat h (hd hp)).1 ⟨c, q, hq, hc.symm⟩
      exact hG.critical_notMem_band p c' (hcrit hp h h0) hc'
    · obtain ⟨p, hp, h⟩ := exists_strandPoint m hx
      obtain ⟨p', hp', h'⟩ := exists_strandPoint m hx'.2.1
      obtain ⟨c', hc'⟩ := (exists_plaque_height_iff m hab hflat h (hd hp)).1 ⟨c, q, hq, hc.symm⟩
      exact hG.double_notMem_band p p' c' (hdbl hp hp' h h' hx') hc'
  · rintro c c' _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ he
    obtain ⟨c, rfl⟩ := m.coupon.surjective c
    obtain ⟨c', rfl⟩ := m.coupon.surjective c'
    obtain ⟨z, hz, h1⟩ := m.exists_coupon_eq c hq
    obtain ⟨z', hz', h2⟩ := m.exists_coupon_eq c' hq'
    simp only [← h1, ← h2] at he
    have he' : G.coupon c z 1 = G.coupon c' z' 1 := by
      simpa [slabInv, div_left_inj' hba] using he
    by_contra hne
    exact disjoint_left.1 (hG.band_disjoint fun h => hne (congrArg _ h))
      ((mem_couponBand_iff hflat).2 ⟨z, hz, rfl⟩) ((mem_couponBand_iff hflat).2 ⟨z', hz', he'.symm⟩)
  · rintro r c s hs ⟨q, hq, he⟩
    obtain ⟨p, hp, h⟩ := exists_strandPoint m (x := (r, s)) hs
    obtain ⟨c, rfl⟩ := m.coupon.surjective c
    obtain ⟨z, hz, h1⟩ := m.exists_coupon_eq c hq
    have h2 : D.strand r s = slabInv a b (G.curve p.1 p.2) := h.point_eq (hd hp)
    simp only [strand, h2, ← h1] at he
    have h3 : G.coupon c z 0 = G.curve p.1 p.2 0 ∧ G.coupon c z 1 = G.curve p.1 p.2 1 := by
      simpa [slabInv, div_left_inj' hba] using he
    obtain ⟨h4, h5⟩ := (exists_coupon_iff hflat).1 ⟨z, hz, h3.1, h3.2⟩
    obtain ⟨z', hz', h6⟩ := hG.coupon_free p.1 p.2 hp c h4 h5
    obtain ⟨q', hq', h7⟩ := m.exists_plaque_eq c (RibbonSkein.OtherBridge.unitSquare_eq ▸ hz')
    exact ⟨q', hq', h7.trans ((congrArg _ h6).trans h2.symm)⟩

/-- **Generic projections are Morse drawings.**  Let the ribbon tangle `G` with flat coupons be the
ribbon diagram `D`, read through a slab.  The drawing of `D` is an official Morse drawing exactly
when the projection of `G` is generic for the height and the height has no degenerate extremum on
the strands. -/
theorem isMorse_ribbon_iff (hab : a < b) (hflat : HasFlatCoupons G) :
    IsMorse (annuli D) (ends D) (strand D) (coupon D) ↔ IsGenericProjection G ∧
      ∀ p, IsCriticalPoint G p → deriv (fun t => speed G p.1 t 1) p.2 ≠ 0 :=
  ⟨fun h => isGenericProjection m h hab hflat, fun h => isMorse_ribbon m h.1 h.2 hab hflat⟩

end Published2.Links.PlaneDrawing
