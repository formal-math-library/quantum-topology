/-
Ribbon tangles framed to the left and ribbon diagrams with the blackboard framing.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlabGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ProjectionFiniteness
import Canon.Published2.ColouredRibbonGraph.Blackboard

/-!
# Ribbon tangles framed to the left

In the proofs a ribbon tangle is framed as in a drawing when its band vectors are parallel to the
page and point to the left of its strands (`Canon.Skein.RibbonTangle.IsLeftFramed`).  The official
notion for ribbon diagrams is the blackboard framing.

## Main result

* `Published2.Links.RibbonGraph.isLeftFramed_iff`: the tangles framed to the left are those with the
  blackboard framing whose band vectors are parallel to the page.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.Skein.RibbonTangle
open RibbonGraphB (det3 level outward dirParam unitSquare)
open Published2.ColouredRibbonGraph (IsBlackboardFramed)

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {a b : ℝ} {G : Tangle V (CouponColour V)}
  {D : RibbonGraphB.Diagram A B}

/-- The vector towards the viewer is on the front side of a band exactly when the band vector points
to the left of the strand in the page. -/
private theorem det3_slabVector_viewer (hab : a < b) (v w : Space) :
    0 < det3 (slabVector a b v) (slabVector a b w) (1, 0, 0) ↔ 0 < v 0 * w 1 - v 1 * w 0 := by
  have h : det3 (slabVector a b v) (slabVector a b w) (1, 0, 0) =
      (v 0 * w 1 - v 1 * w 0) / (2 * (b - a)) := by
    have := (sub_pos.2 hab).ne'
    simp only [det3, slabVector, LinearMap.coe_mk, AddHom.coe_mk]
    field_simp
    ring
  rw [h, div_pos_iff_of_pos_right (mul_pos two_pos (sub_pos.2 hab))]

/-- The tangles framed to the left in terms of the vector towards the viewer. -/
private theorem isLeftFramed_iff_det3 (hab : a < b) : IsLeftFramed G ↔
    ∀ e, ∀ t ∈ G.domain e, framing G e t 2 = 0 ∧
      0 < det3 (slabVector a b (speed G e t)) (slabVector a b (framing G e t)) (1, 0, 0) := by
  simp only [det3_slabVector_viewer hab]
  exact Iff.rfl

private theorem portPoint_mem_Ioo {l : Canon.CouponLabel V (CouponColour V)} (p : l.Port) :
    (l.portPoint p).1 ∈ Ioo (0 : ℝ) 1 := by
  have h {n : ℕ} (j : Fin n) : ((j : ℕ) + 1 : ℝ) / (n + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.succ_lt_succ j.2)⟩
  rcases p with j | j
  exacts [h j, h j]

/-- A vector on the front side of the band at an attached end is on the front side of the coupon. -/
private theorem isLegAt_reading (hab : a < b) {i : Fin G.numEdges} {k : Fin 2}
    {c : Fin G.numCoupons} {p : (G.label c).Port} (hk : G.endpoint (i, k) = Sum.inl ⟨c, p⟩)
    {n : ℝ × ℝ × ℝ}
    (hn : 0 < det3 (slabVector a b (speed G (Sum.inr i) ((k : ℕ) : ℝ)))
      (slabVector a b (framing G (Sum.inr i) ((k : ℕ) : ℝ))) n) :
    RibbonGraphB.IsLegAt ((isReading_slabInv hab.ne G).strand (Sum.inr i)) (fun _ => n)
      ((isReading_slabInv hab.ne G).plaque c) (decide (k = 1)) p.isRight
      ((G.label c).portPoint p).1 := by
  obtain ⟨h1, h2, -⟩ := (isReading_slabInv hab.ne G).isLegAt hk
  refine ⟨h1, h2, ?_⟩
  obtain ⟨-, -, hproj, x, y, -, hxy, hv, hw⟩ := G.attached i k c p hk
  have hq := portPoint_mem_side p
  have hd (u : ℝ × ℝ) : fderiv ℝ ((isReading_slabInv hab.ne G).plaque c)
      (((G.label c).portPoint p).1, level p.isRight) u = slabVector a b
        (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G.coupon c) ((G.label c).portPoint p) u) := by
    rw [← hq.2, Prod.mk.eta, (isReading_slabInv hab.ne G).fderiv_plaque c hq.1]
    exact readVec_slabInv _ _
  have hv' : speed G (Sum.inr i) ((k : ℕ) : ℝ) = x • Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (G.coupon c) ((G.label c).portPoint p) (0, 1) := hv
  have hw' : framing G (Sum.inr i) ((k : ℕ) : ℝ) = y • Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (G.coupon c) ((G.label c).portPoint p) (1, 0) := hw
  rw [hv', hw', map_smul, map_smul, ← hd, ← hd, RibbonSkein.OtherBridge.det3_smul_swap] at hn
  exact pos_of_mul_pos_right hn (neg_nonneg.2 hxy.le)

/-- A vector on the front side of all bands may replace the framing vectors at the legs. -/
private theorem SlabMatch.isLegAt_const (m : SlabMatch a b G D) (hab : a < b) {n : ℝ × ℝ × ℝ}
    (hn : ∀ e, ∀ t ∈ G.domain e, 0 < det3 (slabVector a b (speed G e t))
      (slabVector a b (framing G e t)) n) {r : Fin D.graph.ribbons} {e top : Bool}
    {c : Fin D.graph.coupons} (hl : (r, e) ∈ D.graph.legs c top) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : RibbonGraphB.IsLegAt (D.strand r) (D.framing r) (D.plaque c) e top x) :
    RibbonGraphB.IsLegAt (D.strand r) (fun _ => n) (D.plaque c) e top x := by
  have hr : D.graph.annular r = false := by
    by_contra h'
    exact D.graph.annular_not_leg _ _ _ _ (by simpa using h') hl
  obtain ⟨i, k, hik⟩ := m.exists_base (x := (r, e)) hr
  refine ⟨h.1, h.2.1, ?_⟩
  cases hk : G.endpoint (i, k) with
  | inr j =>
    have h1 := (m.isFree_base_iff hab i k).2 ⟨j, hk⟩
    rw [hik] at h1
    exact absurd hl (h1.2 _ _)
  | inl x' =>
    obtain ⟨c', p⟩ := x'
    set hG := isReading_slabInv hab.ne G
    have h1 := isLegAt_reading hab hk (hn _ _ (Canon.arcEnd_mem_Icc k))
    obtain ⟨ys, -, hys, h2⟩ := RibbonGraphB.exists_legs_reparam (K' := D.plaque (m.coupon c'))
      (γ := fun _ : Unit => hG.strand (Sum.inr i)) (ν := fun _ _ => n)
      (e := fun _ => decide (k = 1)) (bs := [()]) (hG.contDiff_plaque c') (D.plaque_contDiff _)
      (fun q hq q' hq' he => by
        rw [hG.plaque_eq c' hq, hG.plaque_eq c' hq'] at he
        exact (Prod.mk.inj (@G.injOn_coupon (c', q) (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
          (c', q') (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq')
          (hG.injOn (mem_univ _) (mem_univ _) he))).2)
      (fun q hq w w' hw => by
        rw [hG.fderiv_plaque c' hq, hG.fderiv_plaque c' hq] at hw
        exact G.immersed_coupon c' q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
          (hG.injective_mfderiv _ (mem_univ _) hw))
      (D.plaque_immersion _)
      (by
        convert m.isSameCoupon c' using 1
        exact funext fun q => hG.plaque_eq c' q.2)
      (by simp [List.sortedLT_iff_pairwise]) (by simpa using portPoint_mem_Ioo p)
      (List.forall₂_cons.2 ⟨h1, List.Forall₂.nil⟩)
    obtain ⟨y, zs, h3, -, rfl⟩ := List.forall₂_cons_left_iff.1 h2
    have h4 : D.plaque c (x, level top) = D.plaque (m.coupon c') (y, level p.isRight) := by
      rw [← h3.1, ← h.1, RibbonSkein.OtherBridge.level_decide,
        hG.strand_eq _ (Canon.arcEnd_mem_Icc k), ← m.strand_base, hik]
    obtain ⟨rfl, h5⟩ := D.plaque_injective _ _ _ _
      ⟨Ioo_subset_Icc_self hx, RibbonGraphB.level_mem_Icc _⟩
      ⟨Ioo_subset_Icc_self (hys y List.mem_cons_self), RibbonGraphB.level_mem_Icc _⟩ h4
    rw [h5]
    exact h3.2.2

/-- The velocity of a ribbon is that of its strand, up to the direction. -/
theorem SlabMatch.deriv_strand (m : SlabMatch a b G D) {e : G.Strand} {t : ℝ}
    (ht : t ∈ G.domain e) :
    deriv (D.strand (m.ribbon e)) (dirParam (D.graph.dir (m.ribbon e)) t) =
      outward (D.graph.dir (m.ribbon e)) • slabVector a b (speed G e t) := by
  set d := D.graph.dir (m.ribbon e)
  have hD : Differentiable ℝ (D.strand (m.ribbon e)) :=
    (D.strand_contDiff _).differentiable (by simp)
  have h1 := RibbonGraphB.deriv_comp_dirParam hD d t
  have hu := uniqueDiffOn_domain G e t ht
  have hd : DifferentiableAt ℝ (fun t => D.strand (m.ribbon e) (dirParam d t)) t :=
    (hD _).comp t (RibbonGraphB.hasDerivAt_dirParam d t).differentiableAt
  have h2 : deriv (fun t => D.strand (m.ribbon e) (dirParam d t)) t =
      slabVector a b (speed G e t) := by
    rw [← hd.derivWithin hu,
      derivWithin_congr (fun s hs => m.strand_eq e s hs) (m.strand_eq e t ht)]
    exact ((hasFDerivAt_slabInv _).comp_hasDerivWithinAt t
      (hasDerivWithinAt_curve G e ht)).derivWithin hu
  rw [← h2, h1, smul_smul]
  cases d <;> simp [outward]

/-- A tangle framed to the left is a diagram whose framing vectors point to the viewer. -/
private theorem IsSlabGraph.exists_blackboard (hab : a < b) (hG : IsSlabGraph a b G A B)
    (hAB : ∀ p ∈ A.pts ∪ B.pts, p.2.1 = (1, 0))
    (h : ∀ e, ∀ t ∈ G.domain e, 0 < det3 (slabVector a b (speed G e t))
      (slabVector a b (framing G e t)) (1, 0, 0)) :
    ∃ D : RibbonGraphB.Diagram A B, Nonempty (SlabMatch a b G D) ∧
      IsBlackboardFramed (1, 0, 0) D.figure := by
  obtain ⟨D, ⟨m⟩⟩ := hG.exists_diagram hab
  refine ⟨{ D with
      framing := fun _ _ => (1, 0, 0)
      framing_contDiff := fun _ => contDiff_const
      framing_independent := fun r s hs => ?_
      annular_periodic := fun r hr => ⟨(D.annular_periodic r hr).1, fun _ => rfl⟩
      legs_attached := fun c top => ?_
      free_end := fun x hx => ?_ }, ⟨{
      ribbon := m.ribbon
      coupon := m.coupon
      annular_eq := m.annular_eq
      colour_eq := m.colour_eq
      strand_eq := m.strand_eq
      framing_pos := h
      arrow_eq := m.arrow_eq
      isSameCoupon := m.isSameCoupon }⟩, ?_⟩
  · obtain ⟨e, rfl⟩ := m.ribbon.surjective r
    have ht := G.Icc_subset_domain' e (RibbonGraphB.dirParam_mem_Icc
      (d := D.graph.dir (m.ribbon e)) hs)
    have h1 := m.deriv_strand ht
    rw [RibbonGraphB.dirParam_dirParam] at h1
    refine RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero
      (b := slabVector a b (framing G e (dirParam (D.graph.dir (m.ribbon e)) s))) ?_
    refine Eq.trans_ne ?_
      (mul_ne_zero (RibbonGraphB.outward_ne_zero (D.graph.dir (m.ribbon e))) (h e _ ht).ne')
    simp only [h1, det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_iff_get.2 ⟨h3.length_eq, fun i h₁ h₂ => ?_⟩⟩
    exact m.isLegAt_const hab h (List.get_mem _ _) (h2 _ (List.get_mem _ _))
      ((List.forall₂_iff_get.1 h3).2 i h₁ h₂)
  · obtain ⟨top, p, hp, h1, h2, h3, -, h4⟩ := D.free_end x hx
    refine ⟨top, p, hp, h1, h2, h3, ?_, h4.mono fun s hs => ⟨hs.1, hs.2.1, rfl⟩⟩
    rw [hAB p (by cases top; exacts [.inl hp, .inr hp])]
  · rintro _ ⟨r, s, -, x, hx, y, hy, z, rfl⟩
    refine ⟨y, hy, z / (x * outward (D.graph.dir r)), ?_⟩
    simp only [smul_smul]
    rw [div_mul_cancel₀ _ (mul_ne_zero hx.ne' (RibbonGraphB.outward_ne_zero _))]

/-- **Tangles framed to the left have the blackboard framing.**  Let the ribbon tangle `G` run
through a slab from `A` to `B`, where the framing vectors point to the viewer.  It is framed to the
left exactly when its band vectors are parallel to the page and it is a ribbon diagram with the
blackboard framing. -/
theorem isLeftFramed_iff (hab : a < b) (hG : IsSlabGraph a b G A B)
    (hAB : ∀ p ∈ A.pts ∪ B.pts, p.2.1 = (1, 0)) :
    IsLeftFramed G ↔ (∀ e, ∀ t ∈ G.domain e, framing G e t 2 = 0) ∧
      ∃ D : RibbonGraphB.Diagram A B, Nonempty (SlabMatch a b G D) ∧
        IsBlackboardFramed (1, 0, 0) D.figure := by
  rw [isLeftFramed_iff_det3 hab]
  refine ⟨fun h => ⟨fun e t ht => (h e t ht).1, hG.exists_blackboard hab hAB fun e t ht =>
    (h e t ht).2⟩, fun ⟨h, D, ⟨m⟩, hD⟩ e t ht => ⟨h e t ht, ?_⟩⟩
  obtain ⟨t₀, ht₀, hb, -, hv, -⟩ := exists_paramSet G e ht
  have hw : framing G e t₀ = framing G e t :=
    congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space)) hb
  have hd := paramSet_subset G e ht₀
  obtain ⟨x, hx, y, hxy⟩ := hD _ ⟨m.ribbon e, dirParam (D.graph.dir (m.ribbon e)) t₀,
    RibbonGraphB.dirParam_mem_Icc (paramSet_subset_unit G e ht₀), 1, one_pos, 1, one_pos, 0, rfl⟩
  have h1 := m.framing_pos e t₀ hd
  simp only [m.deriv_strand hd, smul_smul, one_mul, one_smul, zero_mul, zero_smul, add_zero] at hxy
  rw [hxy, hv, hw] at h1
  refine pos_of_mul_pos_right (a := x) (h1.trans_eq ?_) hx.le
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end Published2.Links.RibbonGraph
