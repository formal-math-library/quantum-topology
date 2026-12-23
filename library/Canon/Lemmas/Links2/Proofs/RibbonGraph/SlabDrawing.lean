/-
Ribbon diagrams with given curves, normals and squares that draw a graph of the slab.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlabGraph

/-!
# Drawings of a graph of the slab

A ribbon graph of space that runs through a slab is a ribbon diagram over the square
(`Published2.Links.RibbonGraph.IsSlabGraph.exists_diagram`). Its curves, normals and squares may be
prescribed: they are smooth extensions of the strands and coupons of the graph, read in the cube,
with any normals on the front sides of the bands.

## Main definitions

* `Published2.Links.RibbonGraph.IsSlabDrawing`: the maps draw the graph.
* `Published2.Links.RibbonGraph.IsSlabDrawing.diagram`: the ribbon diagram that they make.

## Main results

* `Published2.Links.RibbonGraph.IsSlabDrawing.slabMatch`: this diagram is the graph.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.Skein.RibbonTangle (Tangle Space speed framing IsFreeEnd)
open RibbonGraphB (det3 level unitSquare openCube dirParam IsSameCoupon)
open RibbonSkein.OtherBridge (slabInv)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {a b : ℝ}

/-- A smooth extension of a strand read in the cube has the velocity of the strand. -/
theorem deriv_eq_slabVector (h : a ≠ b) {κ : Type u}
    {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v} {G : Tangle κ Coupon}
    {e : G.Strand} {g : ℝ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (he : ∀ t ∈ G.domain e, g t = slabInv a b (G.curve e t)) {t : ℝ} (ht : t ∈ G.domain e) :
    deriv g t = slabVector a b (speed G e t) := by
  rw [← deriv_strand_slabInv h G e ht, ← (hg.differentiable (by simp) t).derivWithin
      (Canon.Skein.RibbonTangle.uniqueDiffOn_domain G e t ht),
    ← (((isReading_slabInv h G).contDiff_strand e).differentiable (by simp) t).derivWithin
      (Canon.Skein.RibbonTangle.uniqueDiffOn_domain G e t ht)]
  exact derivWithin_congr
    (fun s hs => (he s hs).trans ((isReading_slabInv h G).strand_eq e hs).symm) ((he t ht).trans
      ((isReading_slabInv h G).strand_eq e ht).symm)

/-- The curves `γ`, the normals `ν` and the squares `K` **draw the graph** `G` of the slab between
the heights `a` and `b` in the cube: the curves are smooth extensions of its strands, the normals
are on the front sides of the bands, the squares are its coupons in parametrisations for which the
height grows from the bottom base to the top base, the free ends are vertical ends at the points of
the boundaries `A` and `B`, near which the normals are the framing vectors of these points, and all
else lies in the open cube. -/
structure IsSlabDrawing (a b : ℝ) (G : Tangle V (CouponColour V)) (A B : RibbonGraphB.Boundary V)
    (γ ν : G.Strand → ℝ → ℝ × ℝ × ℝ) (K : Fin G.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff_strand : ∀ e, ContDiff ℝ ∞ (γ e)
  contDiff_normal : ∀ e, ContDiff ℝ ∞ (ν e)
  contDiff_plaque : ∀ c, ContDiff ℝ ∞ (K c)
  periodic : ∀ i, Periodic (γ (Sum.inl i)) 1 ∧ Periodic (ν (Sum.inl i)) 1
  strand_eq : ∀ e, ∀ t ∈ G.domain e, γ e t = slabInv a b (G.curve e t)
  normal_pos : ∀ e, ∀ t ∈ G.domain e,
    0 < det3 (slabVector a b (speed G e t)) (slabVector a b (framing G e t)) (ν e t)
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (K c) q)
  plaque_upward : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (K c) q (0, 1)).2.2
  isSameCoupon : ∀ c, IsSameCoupon (fun q : unitSquare => slabInv a b (G.coupon c q))
    (unitSquare.domRestrict (K c))
  strand_mem : ∀ e, ∀ t ∈ G.domain e,
    (∀ i (k : Fin 2), IsFreeEnd G i k → e = Sum.inr i → t ≠ ((k : ℕ) : ℝ)) → γ e t ∈ openCube
  coupon_mem : ∀ c, ∀ q ∈ unitSquare, slabInv a b (G.coupon c q) ∈ openCube
  free_end : ∀ i k, IsFreeEnd G i k → ∃ top, ∃ p ∈ (if top then B else A).pts,
    IsEndAt a b G i k top p ∧
      ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), ν (Sum.inr i) t = (p.2.1.1, p.2.1.2, 0)
  exists_free_end : ∀ top, ∀ p ∈ (if top then B else A).pts, ∃ i k, IsFreeEnd G i k ∧
    γ (Sum.inr i) ((k : ℕ) : ℝ) = (p.1.1, p.1.2, level top)

namespace IsSlabDrawing

variable {G : Tangle V (CouponColour V)} {γ ν : G.Strand → ℝ → ℝ × ℝ × ℝ}
  {K : Fin G.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hd : IsSlabDrawing a b G A B γ ν K)
include hd

/-- The velocity of a curve is that of its strand. -/
theorem deriv_strand (h : a ≠ b) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    deriv (γ e) t = slabVector a b (speed G e t) :=
  deriv_eq_slabVector h (hd.contDiff_strand e) (hd.strand_eq e) ht

/-- The points of a square are those of its coupon. -/
theorem exists_plaque_eq (c : Fin G.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ q' ∈ unitSquare, K c q = slabInv a b (G.coupon c q') ∧
      ∀ top, q'.2 = level top → q.2 = level top := by
  obtain ⟨σ, hσ, hb, -⟩ := hd.isSameCoupon c
  exact ⟨σ ⟨q, hq⟩, (σ ⟨q, hq⟩).2, hσ ⟨q, hq⟩,
    fun top => (RibbonGraphB.coupon_reparam_snd hb top ⟨q, hq⟩).1⟩

/-- An end of an arc at the place of a coupon is a leg. -/
theorem isLegAt (h : a ≠ b) {i : Fin G.numEdges} {k : Fin 2} {c : Fin G.numCoupons}
    {p : (G.label c).Port} (hp : G.endpoint (i, k) = Sum.inl ⟨c, p⟩) :
    RibbonGraphB.IsLegAt (γ (Sum.inr i)) (ν (Sum.inr i)) ((isReading_slabInv h G).plaque c)
      (decide (k = 1)) p.isRight ((G.label c).portPoint p).1 := by
  set hr := isReading_slabInv h G
  have hlev : level (decide (k = 1)) = ((k : ℕ) : ℝ) := RibbonSkein.OtherBridge.level_decide k
  have hmem : ((k : ℕ) : ℝ) ∈ G.domain (Sum.inr i) := Canon.arcEnd_mem_Icc k
  obtain ⟨hsq, hs⟩ := portPoint_mem_side p
  have hpt : ((((G.label c).portPoint p).1, level p.isRight) : ℝ × ℝ) =
      (G.label c).portPoint p := Prod.ext rfl hs.symm
  obtain ⟨h1, h2, -⟩ := hr.isLegAt hp
  obtain ⟨-, -, hproj, x, y, -, hxy, hv, hf⟩ := G.attached i k c p hp
  have hd1 : ∀ w, slabVector a b (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G.coupon c)
      ((G.label c).portPoint p) w : Space) = fderiv ℝ (hr.plaque c) ((G.label c).portPoint p) w :=
    fun w => by rw [hr.fderiv_plaque c hsq, readVec_slabInv]
  have hpos := hd.normal_pos (Sum.inr i) _ hmem
  rw [show slabVector a b (speed G (Sum.inr i) ((k : ℕ) : ℝ)) =
      x • fderiv ℝ (hr.plaque c) ((G.label c).portPoint p) (0, 1) from
        (congrArg _ hv).trans ((map_smul _ x _).trans (congrArg (x • ·) (hd1 _))),
    show slabVector a b (framing G (Sum.inr i) ((k : ℕ) : ℝ)) =
      y • fderiv ℝ (hr.plaque c) ((G.label c).portPoint p) (1, 0) from
        (congrArg _ hf).trans ((map_smul _ y _).trans (congrArg (y • ·) (hd1 _))),
    RibbonSkein.OtherBridge.det3_smul_swap] at hpos
  simp only [RibbonGraphB.IsLegAt, hlev, hpt] at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hd.strand_eq _ _ hmem, hr.plaque_eq c hsq]
    exact congrArg _ hproj
  · rw [hd.deriv_strand h _ hmem, ← deriv_strand_slabInv h G _ hmem]
    exact h2
  · exact pos_of_mul_pos_right hpos (neg_nonneg.2 hxy.le)

/-- **The maps that draw a graph make a ribbon diagram.** -/
def diagram (h : a < b) : RibbonGraphB.Diagram A B where
  graph := G.openGraph
  colouring := labellingEquivColouring V _ (openLabelling G)
  strand ρ := γ (G.ribbonEquiv.symm ρ)
  framing ρ := ν (G.ribbonEquiv.symm ρ)
  plaque := K
  boundary_covered top p hp := by
    obtain ⟨i, k, ⟨j, hj⟩, hc⟩ := hd.exists_free_end top p hp
    refine ⟨_, G.isFree_openGraph hj, ?_⟩
    simpa only [Equiv.symm_apply_apply, RibbonSkein.OtherBridge.level_decide] using hc
  plaque_upward := hd.plaque_upward
  strand_contDiff ρ := hd.contDiff_strand _
  framing_contDiff ρ := hd.contDiff_normal _
  plaque_contDiff := hd.contDiff_plaque
  framing_independent ρ s hs := by
    have hs' := G.Icc_subset_domain' (G.ribbonEquiv.symm ρ) hs
    have h1 := hd.normal_pos _ s hs'
    rw [← hd.deriv_strand h.ne _ hs'] at h1
    exact RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero h1.ne'
  plaque_immersion := hd.plaque_immersion
  annular_periodic ρ hρ := by
    obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
    rw [G.annular_openGraph] at hρ
    simp only [Equiv.symm_apply_apply]
    rcases e with i | i
    · exact hd.periodic i
    · simp at hρ
  strand_injective ρ ρ' s s' hs hs' he := by
    obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
    obtain ⟨e', rfl⟩ := G.ribbonEquiv.surjective ρ'
    simp only [Equiv.symm_apply_apply] at he
    have h1 := G.Icc_subset_domain' e hs
    have h2 := G.Icc_subset_domain' e' hs'
    rw [hd.strand_eq e _ h1, hd.strand_eq e' _ h2] at he
    obtain ⟨rfl, hk⟩ := Canon.Skein.RibbonTangle.sameParam_of_curve_eq G (a := (e, s))
      (b := (e', s')) h1 h2 (LeftInverse.injective
        (RibbonSkein.OtherBridge.slabChart_slabInv h.ne) he)
    rcases hk with hss | ⟨i, rfl, m, hm⟩
    · exact ⟨rfl, .inl hss⟩
    have hm' : s' = s + m := hm
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
    have h2 : (-1 : ℝ) ≤ m := by linarith [hs.2, hs'.1]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
    · exact ⟨rfl, .inl (by simp [hm'])⟩
    all_goals exact ⟨rfl, .inr ⟨G.annular_openGraph _, by simp [hm']⟩⟩
  plaque_injective c c' q q' hq hq' he := by
    choose σ hσ _ using hd.isSameCoupon
    have hmem : ∀ x : unitSquare, (x : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun x =>
      RibbonSkein.OtherBridge.unitSquare_eq ▸ x.2
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (@G.injOn_coupon (c, σ c ⟨q, hq⟩) (hmem _)
      (c', σ c' ⟨q', hq'⟩) (hmem _) (LeftInverse.injective
        (RibbonSkein.OtherBridge.slabChart_slabInv h.ne)
          ((hσ c ⟨q, hq⟩).symm.trans (he.trans (hσ c' ⟨q', hq'⟩)))))
    exact ⟨rfl, congrArg Subtype.val ((σ c).injective (Subtype.ext h2))⟩
  strand_plaque ρ c s q hs hq he := by
    obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
    obtain ⟨q', hq', hqe, hlev⟩ := hd.exists_plaque_eq c hq
    simp only [Equiv.symm_apply_apply] at he
    rw [hd.strand_eq e _ (G.Icc_subset_domain' e hs), hqe] at he
    obtain ⟨i, k, p, rfl, rfl, hp, rfl⟩ := exists_end_of_curve_eq_coupon G hs hq'
      (LeftInverse.injective (RibbonSkein.OtherBridge.slabChart_slabInv h.ne) he)
    exact ⟨decide (k = 1), p.isRight, G.mem_portBases.2 ⟨p, rfl, G.portBase_of_endpoint hp⟩,
      (RibbonSkein.OtherBridge.level_decide k).symm, hlev _ (portPoint_mem_side p).2⟩
  legs_attached c top := by
    set hr := isReading_slabInv h.ne G
    obtain ⟨xs, h1, h2, h3⟩ := exists_sortedLT_forall₂ G (c := c) (top := top)
      (P := fun x y => RibbonGraphB.IsLegAt (γ (G.ribbonEquiv.symm x.1))
        (ν (G.ribbonEquiv.symm x.1)) (hr.plaque c) x.2 top y) fun p hp => by
      obtain ⟨⟨i, k⟩, hik⟩ := G.endpoint.surjective (Sum.inl ⟨c, p⟩)
      rw [G.portBase_of_endpoint hik]
      simp only [Equiv.symm_apply_apply]
      exact hp ▸ hd.isLegAt h.ne hik
    have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := RibbonSkein.OtherBridge.unitSquare_eq
    refine RibbonGraphB.exists_legs_reparam (hr.contDiff_plaque c) (hd.contDiff_plaque c)
      (fun q hq q' hq' he => ?_) (fun q hq => ?_) (hd.plaque_immersion c) ?_ h1 h2 h3
    · rw [hr.plaque_eq c hq, hr.plaque_eq c hq'] at he
      exact (Prod.mk.inj (@G.injOn_coupon (c, q) (hsq ▸ hq) (c, q') (hsq ▸ hq')
        (LeftInverse.injective (RibbonSkein.OtherBridge.slabChart_slabInv h.ne) he))).2
    · intro w w' hw
      rw [hr.fderiv_plaque c hq, hr.fderiv_plaque c hq] at hw
      exact G.immersed_coupon c q (hsq ▸ hq) (hr.injective_mfderiv _ (mem_univ _) hw)
    · have h4 : unitSquare.domRestrict (hr.plaque c) =
          fun q : unitSquare => slabInv a b (G.coupon c q) := funext fun q => hr.plaque_eq c q.2
      exact h4 ▸ hd.isSameCoupon c
  strand_mem_openCube ρ s hs hfree := by
    obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
    simp only [Equiv.symm_apply_apply]
    refine hd.strand_mem e s (G.Icc_subset_domain' e hs) ?_
    rintro i k ⟨j, hj⟩ rfl
    rw [← RibbonSkein.OtherBridge.level_decide k]
    exact hfree _ (G.isFree_openGraph hj)
  plaque_mem_openCube c q hq := by
    obtain ⟨q', hq', he, -⟩ := hd.exists_plaque_eq c hq
    exact he ▸ hd.coupon_mem c q' hq'
  free_end ρ hρ := by
    obtain ⟨i, k, j, rfl, hj⟩ := G.exists_end_of_isFree hρ
    obtain ⟨top, p, hp, he, hv⟩ := hd.free_end i k ⟨j, hj⟩
    have hk : ((k : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc k
    refine ⟨top, p, hp, ?_, ?_, ?_⟩
    · exact (congrArg G.strandColour (G.ribbonEquiv.symm_apply_apply (Sum.inr i))).trans
        he.colour_eq
    · refine he.upward_eq.trans ?_
      show (decide (k = 1) == top) = ((decide (k = 1) == true) == top)
      cases decide (k = 1) <;> rfl
    · simp only [Equiv.symm_apply_apply, RibbonGraphB.IsVerticalEnd,
        RibbonSkein.OtherBridge.level_decide]
      refine ⟨(hd.strand_eq _ _ hk).trans he.curve_eq, hv.self_of_nhdsWithin hk, ?_⟩
      filter_upwards [he.vertical, hv, self_mem_nhdsWithin] with t h1 h2 ht
      rw [hd.strand_eq (Sum.inr i) t ht]
      exact ⟨h1.1, h1.2, h2.trans (hv.self_of_nhdsWithin hk).symm⟩

/-- **The ribbon diagram made of the maps that draw a graph is the graph.** -/
def slabMatch (h : a < b) : SlabMatch a b G (hd.diagram h) where
  ribbon := G.ribbonEquiv
  coupon := Equiv.refl _
  annular_eq := G.annular_openGraph
  colour_eq e := congrArg G.strandColour (G.ribbonEquiv.symm_apply_apply e)
  strand_eq e t ht := by
    show γ (G.ribbonEquiv.symm (G.ribbonEquiv e)) (dirParam true t) = _
    rw [Equiv.symm_apply_apply]
    exact hd.strand_eq e t ht
  framing_pos e t ht := by
    show 0 < det3 _ _ (ν (G.ribbonEquiv.symm (G.ribbonEquiv e)) (dirParam true t))
    rw [Equiv.symm_apply_apply]
    exact hd.normal_pos e t ht
  arrow_eq c := arrow_labellingEquivColouring (openLabelling G) c
  isSameCoupon := hd.isSameCoupon

end IsSlabDrawing

end Published2.Links.RibbonGraph

end
