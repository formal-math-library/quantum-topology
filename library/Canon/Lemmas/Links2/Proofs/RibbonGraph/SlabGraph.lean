/-
Ribbon graphs with free ends in a slab of space as ribbon diagrams over the square.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.Skein.Ribbon.CubeReading
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace

/-!
# Ribbon graphs with free ends as ribbon diagrams over the square

A ribbon graph of space is given by framed arcs and circles and parametrised squares
(`Canon.Skein.RibbonTangle.Tangle`, that is `Canon.EmbeddedRibbonGraph` for space), a ribbon diagram
over the square by a coloured abstract ribbon graph drawn in the unit cube
(`RibbonGraphB.Diagram`). They are compared for ribbon graphs with free ends: the cube is mapped
affinely onto the slab between two heights, the square onto `[-1, 1] × [-1, 1]`.

## Main definitions

* `Published2.Links.RibbonGraph.SlabMatch a b G D`: the graph `G`, read in the cube, is the
  diagram `D`.
* `Published2.Links.RibbonGraph.IsSlabGraph a b G A B`: the graph `G` runs through the slab from the
  boundary `A` to the boundary `B`.

## Main results

* `Published2.Links.RibbonGraph.IsSlabGraph.exists_diagram`: a graph that runs through the slab is a
  diagram.
* `Published2.Links.RibbonGraph.SlabMatch.isSlabGraph`: only graphs that run through the slab are
  diagrams.

That every diagram is such a graph is shown in `Canon.Lemmas.Links2.Proofs.RibbonGraph.FreeEnds`.
-/

universe v u

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.EmbeddedRibbonGraph (readVec)
open Canon.Skein.RibbonTangle (Tangle Space speed framing IsFreeEnd)
open RibbonGraphB (det3 level unitSquare openCube dirParam IsSameCoupon)
open RibbonSkein.OtherBridge (slabLinear slabInv labelArrow)

/-! ### The slab read in the cube -/

section Slab

variable {a b : ℝ}

variable (a b) in
/-- The inverse of the linear part of the map of the cube onto the slab. -/
def slabVector : Space →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v 2 / 2, v 0 / 2, v 1 / (b - a))
  map_add' u v := by ext <;> simp [add_div]
  map_smul' c v := by ext <;> simp [mul_div_assoc]

/-- The linear part of the map of the cube onto the slab undoes its inverse. -/
theorem slabLinear_slabVector (h : a ≠ b) (v : Space) : slabLinear a b (slabVector a b v) = v := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 h.symm
  ext i
  fin_cases i <;> simp [slabVector] <;> field_simp

/-- The inverse of the linear part of the map of the cube onto the slab undoes it. -/
theorem slabVector_slabLinear (h : a ≠ b) (v : ℝ × ℝ × ℝ) :
    slabVector a b (slabLinear a b v) = v := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 h.symm
  ext <;> simp [slabVector]
  field_simp

/-- The derivative of the reading of the slab in the cube. -/
theorem hasFDerivAt_slabInv (z : Space) :
    HasFDerivAt (slabInv a b) (slabVector a b).toContinuousLinearMap z := by
  have e : slabInv a b = fun z => slabVector a b z + (1 / 2, 1 / 2, -a / (b - a)) := by
    funext z
    ext <;> simp [slabInv, slabVector] <;> ring
  rw [e]
  exact (slabVector a b).toContinuousLinearMap.hasFDerivAt.add_const _

/-- The reading of the slab in the cube is smooth. -/
theorem contDiff_slabInv : ContDiff ℝ ∞ (slabInv a b) := by
  have e : slabInv a b = fun z => slabVector a b z + (1 / 2, 1 / 2, -a / (b - a)) := by
    funext z
    ext <;> simp [slabInv, slabVector] <;> ring
  rw [e]
  exact (slabVector a b).toContinuousLinearMap.contDiff.add contDiff_const

/-- A vector of space read in the cube. -/
theorem readVec_slabInv (z v : Space) : readVec (slabInv a b) (𝓡 3) z v = slabVector a b v := by
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (slabInv a b) z v = _
  rw [mfderiv_eq_fderiv, (hasFDerivAt_slabInv z).fderiv]
  rfl

variable {κ : Type u} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v}

/-- A ribbon graph of space is read in the cube by the inverse of the map onto the slab. -/
theorem isReading_slabInv (h : a ≠ b) (G : Tangle κ Coupon) : G.IsReading (slabInv a b) univ where
  isOpen := isOpen_univ
  image_subset := subset_univ _
  contMDiffOn := contDiff_slabInv.contMDiff.contMDiffOn
  injOn := (LeftInverse.injective (RibbonSkein.OtherBridge.slabChart_slabInv h)).injOn
  injective_mfderiv x _ := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_slabInv x).fderiv]
    exact LeftInverse.injective (slabLinear_slabVector h)

/-- The velocity of a strand read in the cube. -/
theorem deriv_strand_slabInv (h : a ≠ b) (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) :
    deriv ((isReading_slabInv h G).strand e) t = slabVector a b (speed G e t) :=
  ((isReading_slabInv h G).deriv_strand e ht).trans (readVec_slabInv _ _)

/-- The band vector of a strand read in the cube. -/
theorem vectors_slabInv (h : a ≠ b) (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) :
    (isReading_slabInv h G).vectors e t = slabVector a b (framing G e t) :=
  ((isReading_slabInv h G).vectors_eq e ht).trans (readVec_slabInv _ _)

end Slab

/-! ### The two notions -/

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {a b : ℝ}

/-- The ribbon graph `G` of space, read in the cube by the affine map of the slab between the
heights `a` and `b`, **is the ribbon diagram** `D`. The strands of `G` are the ribbons of `D`, run
in their directions, and the coupons of `G` are those of `D` up to their parametrisation, with the
same colours. Velocity and band vector of `G` and framing vector of `D` are a right-handed basis, so
that the framing vectors of `D` are normals of the bands of `G` on their front sides. -/
structure SlabMatch (a b : ℝ) (G : Tangle V (CouponColour V)) (D : RibbonGraphB.Diagram A B) where
  /-- The ribbon of a strand. -/
  ribbon : G.Strand ≃ Fin D.graph.ribbons
  /-- The coupon of the diagram for a coupon of the graph. -/
  coupon : Fin G.numCoupons ≃ Fin D.graph.coupons
  annular_eq : ∀ e, D.graph.annular (ribbon e) = e.isLeft
  colour_eq : ∀ e, D.colouring.ribbon (ribbon e) = G.strandColour e
  strand_eq : ∀ e, ∀ t ∈ G.domain e, D.strand (ribbon e) (dirParam (D.graph.dir (ribbon e)) t) =
    slabInv a b (G.curve e t)
  framing_pos : ∀ e, ∀ t ∈ G.domain e, 0 < det3 (slabVector a b (speed G e t))
    (slabVector a b (framing G e t)) (D.framing (ribbon e) (dirParam (D.graph.dir (ribbon e)) t))
  arrow_eq : ∀ c, Arrow.mk (D.colouring.coupon (coupon c)) = labelArrow (G.label c)
  isSameCoupon : ∀ c, IsSameCoupon (fun q : unitSquare => slabInv a b (G.coupon c q))
    (unitSquare.domRestrict (D.plaque (coupon c)))

/-- The arc `i` of `G` ends vertically, by its end `k`, at the point `p` of a boundary on the bottom
or top face of the slab between the heights `a` and `b`, with the colour, direction and framing of
`p`. -/
structure IsEndAt (a b : ℝ) (G : Tangle V (CouponColour V)) (i : Fin G.numEdges) (k : Fin 2)
    (top : Bool) (p : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) : Prop where
  colour_eq : G.edgeColour i = p.2.2.1
  upward_eq : p.2.2.2 = (decide (k = 1) == top)
  curve_eq : slabInv a b (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) = (p.1.1, p.1.2, level top)
  vertical : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ),
    (slabInv a b (G.curve (Sum.inr i) t)).1 = p.1.1 ∧
      (slabInv a b (G.curve (Sum.inr i) t)).2.1 = p.1.2
  framing_pos : 0 < det3 (slabVector a b (speed G (Sum.inr i) ((k : ℕ) : ℝ)))
    (slabVector a b (framing G (Sum.inr i) ((k : ℕ) : ℝ))) (p.2.1.1, p.2.1.2, 0)

/-- The ribbon graph `G` of space **runs through the slab** between the heights `a` and `b` from the
boundary `A` to the boundary `B`: its free ends are vertical ends at the points of the two
boundaries, all else lies inside the slab over the open square, and every coupon has a
parametrisation for which the height grows from its bottom base to its top base. -/
structure IsSlabGraph (a b : ℝ) (G : Tangle V (CouponColour V)) (A B : RibbonGraphB.Boundary V) :
    Prop where
  curve_mem : ∀ e, ∀ t ∈ G.domain e,
    (∀ i (k : Fin 2), IsFreeEnd G i k → e = Sum.inr i → t ≠ ((k : ℕ) : ℝ)) →
      slabInv a b (G.curve e t) ∈ openCube
  coupon_mem : ∀ c, ∀ q ∈ unitSquare, slabInv a b (G.coupon c q) ∈ openCube
  exists_upward : ∀ c, ∃ K : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
    (∀ q ∈ unitSquare, Function.Injective (fderiv ℝ K q) ∧ 0 < (fderiv ℝ K q (0, 1)).2.2) ∧
      IsSameCoupon (fun q : unitSquare => slabInv a b (G.coupon c q)) (unitSquare.domRestrict K)
  free_end : ∀ i k, IsFreeEnd G i k →
    ∃ top, ∃ p ∈ (if top then B else A).pts, IsEndAt a b G i k top p
  exists_free_end : ∀ top, ∀ p ∈ (if top then B else A).pts, ∃ i k, IsFreeEnd G i k ∧
    slabInv a b (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) = (p.1.1, p.1.2, level top)

/-! ### From graphs to diagrams -/

/-- **Every ribbon graph that runs through the slab is a ribbon diagram.** -/
theorem IsSlabGraph.exists_diagram (h : a < b) {G : Tangle V (CouponColour V)}
    (hG : IsSlabGraph a b G A B) :
    ∃ D : RibbonGraphB.Diagram A B, Nonempty (SlabMatch a b G D) := by
  have hG' : G.IsThroughCube (slabInv a b) A B := {
    curve_mem := fun e t ht hf => hG.curve_mem e t ht fun i k ⟨j, hj⟩ => hf i k j hj
    coupon_mem := hG.coupon_mem
    exists_upward := hG.exists_upward
    free_end := fun i k j hj => by
      obtain ⟨top, p, hp, he⟩ := hG.free_end i k ⟨j, hj⟩
      exact ⟨top, p, hp, he.colour_eq, he.upward_eq, he.curve_eq, he.vertical,
        (congrArg₂ (fun u v => 0 < det3 u v (p.2.1.1, p.2.1.2, 0)) (readVec_slabInv _ _)
          (readVec_slabInv _ _)).mpr he.framing_pos⟩
    exists_free_end := fun top p hp => by
      obtain ⟨i, k, ⟨j, hj⟩, hc⟩ := hG.exists_free_end top p hp
      exact ⟨i, k, j, hj, hc⟩ }
  obtain ⟨D, ⟨m⟩⟩ := hG'.exists_diagram (isReading_slabInv h.ne G)
  exact ⟨D, ⟨{
    ribbon := m.ribbon
    coupon := m.coupon
    annular_eq := m.annular_eq
    colour_eq := m.colour_eq
    strand_eq := fun e t ht => by
      rw [m.dir_eq]
      exact m.strand_eq e t ht
    framing_pos := fun e t ht => by
      rw [m.dir_eq]
      exact (congrArg₂ (fun u v => 0 < det3 u v (D.framing (m.ribbon e) t)) (readVec_slabInv _ _)
        (readVec_slabInv _ _)).mp (m.framing_pos e t ht)
    arrow_eq := m.arrow_eq
    isSameCoupon := m.isSameCoupon }⟩⟩

/-! ### From diagrams to graphs -/

namespace SlabMatch

variable {G : Tangle V (CouponColour V)} {D : RibbonGraphB.Diagram A B} (m : SlabMatch a b G D)

/-- The base of the ribbon of an arc at an end of the arc. -/
def base (i : Fin G.numEdges) (k : Fin 2) : Fin D.graph.ribbons × Bool :=
  (m.ribbon (Sum.inr i), decide (k = 1) == D.graph.dir (m.ribbon (Sum.inr i)))

/-- The parameter of a ribbon at the base of an end of its arc. -/
theorem dirParam_base (i : Fin G.numEdges) (k : Fin 2) :
    dirParam (D.graph.dir (m.ribbon (Sum.inr i))) ((k : ℕ) : ℝ) = level (m.base i k).2 := by
  rw [RibbonGraphB.dirParam_end, base]
  fin_cases k <;> rfl

/-- The point of the ribbon at the base of an end of its arc. -/
theorem strand_base (i : Fin G.numEdges) (k : Fin 2) :
    D.strand (m.base i k).1 (level (m.base i k).2) =
      slabInv a b (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) := by
  rw [← dirParam_base]
  exact m.strand_eq (Sum.inr i) _ (Canon.arcEnd_mem_Icc k)

/-- Every base of a ribbon that is no annulus is the base of an end of an arc. -/
theorem exists_base {x : Fin D.graph.ribbons × Bool} (hx : D.graph.annular x.1 = false) :
    ∃ i k, m.base i k = x := by
  obtain ⟨r, e⟩ := x
  obtain ⟨s, rfl⟩ := m.ribbon.surjective r
  rcases s with i | i
  · simp [m.annular_eq] at hx
  · refine ⟨i, finTwoEquiv.symm (e == D.graph.dir (m.ribbon (Sum.inr i))), Prod.ext rfl ?_⟩
    simp only [base]
    cases e <;> cases D.graph.dir (m.ribbon (Sum.inr i)) <;> rfl

/-- The coupons of the diagram are those of the graph. -/
theorem exists_plaque_eq (c : Fin G.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ q' ∈ unitSquare, D.plaque (m.coupon c) q' = slabInv a b (G.coupon c q) := by
  obtain ⟨σ, hσ, -⟩ := m.isSameCoupon c
  refine ⟨σ.symm ⟨q, hq⟩, (σ.symm ⟨q, hq⟩).2, (hσ _).trans ?_⟩
  simp

/-- The coupons of the graph are those of the diagram. -/
theorem exists_coupon_eq (c : Fin G.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ q' ∈ unitSquare, slabInv a b (G.coupon c q') = D.plaque (m.coupon c) q := by
  obtain ⟨σ, hσ, -⟩ := m.isSameCoupon c
  exact ⟨σ ⟨q, hq⟩, (σ ⟨q, hq⟩).2, (hσ ⟨q, hq⟩).symm⟩

/-- **The free ends are the free bases.** -/
theorem isFree_base_iff (h : a < b) (i : Fin G.numEdges) (k : Fin 2) :
    D.graph.IsFree (m.base i k) ↔ IsFreeEnd G i k := by
  have hinj : Function.Injective (slabInv a b) :=
    LeftInverse.injective (RibbonSkein.OtherBridge.slabChart_slabInv h.ne)
  constructor
  · intro hf
    cases hx : G.endpoint (i, k) with
    | inr j => exact ⟨j, hx⟩
    | inl x =>
      exfalso
      obtain ⟨-, -, hproj, -⟩ := G.attached i k x.1 x.2 hx
      obtain ⟨q, hq, he⟩ := m.exists_plaque_eq x.1 (portPoint_mem_side x.2).1
      obtain ⟨e, top, hl, hlev, -⟩ := D.strand_plaque (m.base i k).1 (m.coupon x.1)
        (level (m.base i k).2) q (RibbonGraphB.level_mem_Icc _) hq
        ((m.strand_base i k).trans ((congrArg _ hproj).trans he.symm))
      have he' : (m.base i k).2 = e := by
        revert hlev
        cases (m.base i k).2 <;> cases e <;> simp [level]
      exact hf.2 _ _ (he' ▸ hl)
  · rintro ⟨j, hj⟩
    refine ⟨m.annular_eq _, fun c top hl => ?_⟩
    obtain ⟨idx, hidx⟩ := D.graph.exists_legEnd_eq hl
    have hs := D.strand_legEnd ⟨c, top, idx⟩
    rw [hidx, m.strand_base] at hs
    obtain ⟨c', rfl⟩ := m.coupon.surjective c
    obtain ⟨q, hq, he⟩ := m.exists_coupon_eq c' (D.legBase_mem_unitSquare ⟨_, top, idx⟩)
    exact G.end_notMem_coupon i k j hj c'
      ⟨q, RibbonSkein.OtherBridge.unitSquare_eq ▸ hq, hinj (he.trans hs.symm)⟩

include m in
/-- **A ribbon graph that is a ribbon diagram runs through the slab.** -/
theorem isSlabGraph (h : a < b) : IsSlabGraph a b G A B where
  curve_mem e t ht hfree := by
    rw [← m.strand_eq e t ht]
    rcases e with i | i
    · have hr : D.graph.annular (m.ribbon (Sum.inl i)) = true := m.annular_eq _
      rw [← D.strand_fract hr]
      exact D.strand_mem_openCube _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ fun e he =>
        absurd he.1 (by simp [hr])
    · refine D.strand_mem_openCube _ _ (RibbonGraphB.dirParam_mem_Icc ht) fun e he hte => ?_
      obtain ⟨j, k, hk⟩ := m.exists_base he.1
      obtain ⟨h1, h2⟩ := Prod.mk.inj hk
      obtain rfl : j = i := Sum.inr_injective (m.ribbon.injective h1)
      refine hfree j k ((m.isFree_base_iff h j k).1 (hk ▸ he)) rfl ?_
      refine RibbonGraphB.dirParam_injective _ (hte.trans ?_)
      rw [m.dirParam_base, hk]
  coupon_mem c q hq := by
    obtain ⟨q', hq', he⟩ := m.exists_plaque_eq c hq
    exact he ▸ D.plaque_mem_openCube _ q' hq'
  exists_upward c := ⟨D.plaque (m.coupon c), D.plaque_contDiff _,
    fun q hq => ⟨D.plaque_immersion _ q hq, D.plaque_upward _ q hq⟩, m.isSameCoupon c⟩
  free_end i k hk := by
    obtain ⟨top, p, hp, hcol, hup, hend⟩ := D.free_end _ ((m.isFree_base_iff h i k).2 hk)
    refine ⟨top, p, hp, (m.colour_eq _).symm.trans hcol, hup.trans ?_,
      (m.strand_base i k).symm.trans hend.1, ?_, ?_⟩
    · simp only [RibbonGraphB.upward, base]
      cases decide (k = 1) <;> cases D.graph.dir (m.ribbon (Sum.inr i)) <;> rfl
    · have hlim : Tendsto (dirParam (D.graph.dir (m.ribbon (Sum.inr i))))
          (𝓝[Icc 0 1] ((k : ℕ) : ℝ)) (𝓝[Icc 0 1] (level (m.base i k).2)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
          RibbonGraphB.dirParam_mem_Icc ht⟩
        rw [← m.dirParam_base]
        exact (RibbonGraphB.contDiff_dirParam _).continuous.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      filter_upwards [hlim.eventually hend.2.2, self_mem_nhdsWithin] with t h1 ht
      rw [← m.strand_eq (Sum.inr i) t ht]
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := m.framing_pos (Sum.inr i) _ (Canon.arcEnd_mem_Icc k)
      rw [m.dirParam_base] at h1
      exact hend.2.1 ▸ h1
  exists_free_end top p hp := by
    obtain ⟨x, hx, he⟩ := D.boundary_covered top p hp
    obtain ⟨i, k, rfl⟩ := m.exists_base hx.1
    exact ⟨i, k, (m.isFree_base_iff h i k).1 hx, (m.strand_base i k).symm.trans he⟩

end SlabMatch

end Published2.Links.RibbonGraph

end
