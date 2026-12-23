/-
Ribbon diagrams over the square with ends in a row as tangles in the cube.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.FaceCollar
import Canon.Lemmas.Links2.Proofs.RibbonGraph.FreeEnds
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SideField
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# Ribbon diagrams as tangles in the cube

A ribbon diagram over the square (`RibbonGraphB.Diagram`) whose ends lie in rows in the middle
plane, framed by the first coordinate direction, is a tangle in the cube `[-1, 1]³`
(`Canon.Skein.RibbonTangle.IsBoxed`): near the faces its bands can be put into the middle plane.

## Main results

* `Published2.Links.RibbonGraph.exists_sideField`: a field of side vectors for the vertical segments
  near the faces.
* `Published2.Links.RibbonGraph.exists_isBoxed`: the tangle of a diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.Skein (RibbonPoint RibbonPicture coord modelBox)
open Canon.Skein.RibbonTangle (Tangle Space IsBoxed speed framing IsFreeEnd ribbonPointAt)
open RibbonGraphB (level outward openCube unitSquare det3 dirParam)
open RibbonGraphB.Diagram (depth)
open RibbonSkein.OtherBridge (slabChart slabLinear slabInv)

/-- The two faces are at distance one. -/
theorem depth_add_depth_not (top : Bool) (p : ℝ × ℝ × ℝ) : depth top p + depth (!top) p = 1 := by
  cases top <;> simp [depth, level, outward]

/-- **Side vectors near the faces.**  There is a smooth field of vectors which on the vertical
segments of length `1 / 3` over the points of two boundaries is half the second coordinate vector,
backwards where the segment points upwards and forwards where it points downwards. -/
theorem exists_sideField {C : Type u} (A B : RibbonGraphB.Boundary C) :
    ∃ w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧
      ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, ∀ p : ℝ × ℝ × ℝ, p.1 = a.1.1 →
        p.2.1 = a.1.2 → depth top p ∈ Icc (0 : ℝ) (1 / 3) → w p = (0, -outward a.2.2.2 / 2, 0) := by
  let seg : Bool → Set (ℝ × ℝ × ℝ) := fun σ => ⋃ top : Bool,
    ⋃ a ∈ {a ∈ (if top then B else A).pts | a.2.2.2 = σ},
      {p | p.1 = a.1.1 ∧ p.2.1 = a.1.2 ∧ depth top p ∈ Icc (0 : ℝ) (1 / 3)}
  have hseg : ∀ σ, IsClosed (seg σ) := fun σ => isClosed_iUnion_of_finite fun top =>
    ((if top then B else A).finite.subset (sep_subset _ _)).isClosed_biUnion fun a _ =>
      (isClosed_eq continuous_fst continuous_const).inter
        ((isClosed_eq continuous_snd.fst continuous_const).inter
          (isClosed_Icc.preimage (RibbonGraphB.Diagram.continuous_depth top)))
  have hdisj : Disjoint (seg false) (seg true) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    simp only [seg, mem_iUnion, exists_prop] at hp hp'
    obtain ⟨top, a, ⟨ha, hσ⟩, h1, h2, h3⟩ := hp
    obtain ⟨top', a', ⟨ha', hσ'⟩, h1', h2', h3'⟩ := hp'
    rcases eq_or_ne top' top with rfl | hne
    · have := (if top' then B else A).position_injective a ha a' ha'
        (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2'))
      rw [this, hσ'] at hσ
      simp at hσ
    · obtain rfl : top' = !top := by cases top <;> cases top' <;> simp at hne ⊢
      linarith [depth_add_depth_not top p, h3.2, h3'.2]
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, ℝ × ℝ × ℝ) (hseg false) (hseg true) hdisj
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun p => (0, -(2 * χ p - 1) / 2, 0), contDiff_const.prodMk
    (((((contDiff_const.mul hχ).sub contDiff_const).neg).div_const 2).prodMk contDiff_const),
    fun top a ha p h1 h2 h3 => ?_⟩
  have hm : p ∈ seg a.2.2.2 := by
    simp only [seg, mem_iUnion, exists_prop]
    exact ⟨top, a, ⟨ha, rfl⟩, h1, h2, h3⟩
  cases hσ : a.2.2.2 <;> rw [hσ] at hm <;> dsimp only
  · rw [hχ0 hm]
    norm_num [outward]
  · rw [hχ1 hm]
    norm_num [outward]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {E : RibbonGraphB.Diagram A B} {η : ℝ} {w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The bands with the vectors `w` along the vertical segments of length `η` over the points of the
boundaries `A` and `B`, as ribbons of a picture in space. -/
def collarRibbons (A B : RibbonGraphB.Boundary V) (w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (η : ℝ) :
    Set (RibbonPoint V (𝓡 3) Space) :=
  {d | ∃ top : Bool, ∃ a ∈ (if top then B else A).pts, ∃ p : ℝ × ℝ × ℝ, ∃ c : ℝ, 0 < c ∧
    p.1 = a.1.1 ∧ p.2.1 = a.1.2 ∧ depth top p ∈ Icc 0 η ∧
      d = (⟨slabChart (-1) 1 p, slabLinear (-1) 1 (w p)⟩,
        ⟨slabChart (-1) 1 p, slabLinear (-1) 1 (0, 0, c * outward a.2.2.2)⟩, a.2.2.1)}

/-- The ribbons of a diagram lie on the right sides of the faces. -/
theorem depth_strand_nonneg (E : RibbonGraphB.Diagram A B) (top : Bool) (r : Fin E.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ depth top (E.strand r s) := by
  have hc : IsClosed {s | 0 ≤ depth top (E.strand r s)} := isClosed_le continuous_const
    ((RibbonGraphB.Diagram.continuous_depth top).comp (E.strand_contDiff r).continuous)
  refine closure_minimal (fun t ht => ?_) hc (by rwa [closure_Ioo zero_ne_one])
  exact (RibbonGraphB.Diagram.depth_pos top (strand_mem_openCube_of_mem_Ioo E r ht)).le

/-- The annuli of a diagram do not reach its collars. -/
theorem IsCollar.lt_depth_of_annular (h : IsCollar E η) {r : Fin E.graph.ribbons}
    (hr : E.graph.annular r = true) (top : Bool) (s : ℝ) : η < depth top (E.strand r s) := by
  have hper := (E.annular_periodic r hr).1
  have hc : Continuous fun s => depth top (E.strand r s) :=
    (RibbonGraphB.Diagram.continuous_depth top).comp (E.strand_contDiff r).continuous
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hc.continuousOn
  have hmin' : ∀ t, depth top (E.strand r m) ≤ depth top (E.strand r t) := fun t => by
    rw [← E.strand_fract hr t]
    exact hmin ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  by_contra! hle
  obtain ⟨a, -, -, -, -, -, k, hk, hpos⟩ := h.vertical top r m hm ((hmin' s).trans hle)
  have hd : HasDerivAt (fun t => depth top (E.strand r t)) (outward top * -k) m := by
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt m
        ((E.strand_contDiff r).differentiable (by simp) m).hasDerivAt
    rw [hk] at h1
    exact (h1.const_sub (level top)).const_mul (outward top)
  have h0 := (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin') hd)
  have : k = 0 := by cases top <;> simpa [outward] using h0
  simp [this] at hpos

/-- At a vertical place the velocity of a ribbon points as the point of the boundary does. -/
theorem exists_dirVel_eq {top : Bool} {r : Fin E.graph.ribbons} {s : ℝ}
    (h : E.IsVerticalAt top r s) :
    ∃ a ∈ (if top then B else A).pts, (E.strand r s).1 = a.1.1 ∧ (E.strand r s).2.1 = a.1.2 ∧
      E.framing r s = (a.2.1.1, a.2.1.2, 0) ∧ E.colouring.ribbon r = a.2.2.1 ∧
        ∃ c : ℝ, 0 < c ∧ E.dirVel r s = (0, 0, c * outward a.2.2.2) := by
  obtain ⟨a, ha, h1, h2, h3, h4, k, hk, hpos⟩ := h
  refine ⟨a, ha, h1, h2, h3, h4, _, hpos, ?_⟩
  rw [RibbonGraphB.Diagram.dirVel, hk]
  cases a.2.2.2 <;> cases E.graph.dir r <;> simp [outward]

/-- **Side vectors in the collars.**  If the points of the boundaries of a diagram are framed by the
first coordinate direction, there are side vectors that are given in the collars by a field as in
`exists_sideField`. -/
theorem exists_realisation_collar (h : IsCollar E η)
    (hfr : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.2.1 = (1, 0)) (hw : ContDiff ℝ ∞ w)
    (hwη : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, ∀ p : ℝ × ℝ × ℝ, p.1 = a.1.1 →
      p.2.1 = a.1.2 → depth top p ∈ Icc (0 : ℝ) η → w p = (0, -outward a.2.2.2 / 2, 0)) :
    ∃ R : E.Realisation, ∀ top r, ∀ s ∈ Icc (0 : ℝ) 1, depth top (E.strand r s) ≤ η →
      R.side r s = w (E.strand r s) := by
  let P : Fin E.graph.ribbons → Set ℝ := fun r => ⋃ top, {s | depth top (E.strand r s) ≤ η}
  let K : Set (ℝ × ℝ × ℝ) := ⋃ r, E.strand r '' (Icc 0 1 ∩ P r)
  have hK : IsCompact K := isCompact_iUnion fun r => (isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun top => isClosed_le
      ((RibbonGraphB.Diagram.continuous_depth top).comp (E.strand_contDiff r).continuous)
      continuous_const)).image (E.strand_contDiff r).continuous
  have hKd : ∀ p ∈ K, ∃ top, depth top p ≤ η := fun p hp => by
    obtain ⟨r, s, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 hp
    simpa [P] using hs
  have hpos : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, E.strand r s ∈ K →
      0 < det3 (E.dirVel r s) (w (E.strand r s)) (E.framing r s) := fun r s hs hp => by
    obtain ⟨top, hd⟩ := hKd _ hp
    obtain ⟨a, ha, h1, h2, h3, -, c, hc, hv⟩ := exists_dirVel_eq (h.vertical top r s hs hd)
    rw [hv, h3, hfr top a ha, hwη top a ha _ h1 h2 ⟨depth_strand_nonneg E top r hs, hd⟩]
    have : c * outward a.2.2.2 * (outward a.2.2.2 / 2) = c / 2 := by
      cases a.2.2.2 <;> simp [outward] <;> ring
    simp only [det3]
    nlinarith
  have hleg : ∀ ℓ : E.graph.Leg, E.strand (E.graph.legEnd ℓ).1 (level (E.graph.legEnd ℓ).2) ∉ K :=
    fun ℓ hp => by
      obtain ⟨top, hd⟩ := hKd _ hp
      rw [E.strand_legEnd] at hd
      exact hd.not_gt (h.plaque top _ _ (E.legBase_mem_unitSquare ℓ))
  obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation E
  obtain ⟨R', -, hR', -⟩ := exists_realisation_side R hK isOpen_univ (subset_univ K) hw.contDiffOn
    hpos hleg
  exact ⟨R', fun top r s hs hd =>
    hR' r s (mem_iUnion.2 ⟨r, s, ⟨hs, mem_iUnion.2 ⟨top, hd⟩⟩, rfl⟩)⟩

/-- The distance from a face in the cube `[-1, 1]³`. -/
theorem depth_slabInv (top : Bool) (z : Space) :
    depth top (slabInv (-1) 1 z) = (1 - outward top * z 1) / 2 := by
  cases top <;> simp [depth, slabInv, level, outward] <;> ring

/-- The collars of the cube `[-1, 1]³`. -/
theorem one_sub_le_abs_iff (z : Space) :
    1 - 2 * η ≤ |z 1| ↔ ∃ top, depth top (slabInv (-1) 1 z) ≤ η := by
  simp only [depth_slabInv, Bool.exists_bool, outward, Bool.false_eq_true, if_false, if_true,
    le_abs]
  constructor
  · rintro (h | h)
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · rintro (h | h)
    · exact .inr (by linarith)
    · exact .inl (by linarith)

/-- The points of the open cube. -/
theorem mem_modelBox_iff (z : Space) : z ∈ modelBox ↔ slabInv (-1) 1 z ∈ openCube := by
  constructor
  · intro h
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := And.intro (abs_lt.1 (h 0))
      (And.intro (abs_lt.1 (h 1)) (abs_lt.1 (h 2)))
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only [slabInv] <;> linarith
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ i
    dsimp only [slabInv] at h1 h2 h3 h4 h5 h6
    have e0 : |z 0| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have e1 : |z 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have e2 : |z 2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    fin_cases i
    exacts [e0, e1, e2]

/-- The framed curves of the pieces of a diagram. -/
theorem band_slabPieces {a b : ℝ} (hab : a < b) (R : E.Realisation)
    (e : (isValid_slabPieces hab R).toGraph.Strand) (t : ℝ) :
    (isValid_slabPieces hab R).toGraph.band e t = ⟨slabChart a b
        (E.strand (pieceRibbon E e) (dirParam (E.graph.dir (pieceRibbon E e)) t)),
      slabLinear a b (R.side (pieceRibbon E e) (dirParam (E.graph.dir (pieceRibbon E e)) t))⟩ := by
  rcases e with i | i <;> exact Bundle.TotalSpace.ext rfl (heq_of_eq (mfderiv_slabChart _ _))

/-- The velocities of the pieces of a diagram. -/
theorem velocity_slabPieces {a b : ℝ} (hab : a < b) (R : E.Realisation)
    {e : (isValid_slabPieces hab R).toGraph.Strand} {t : ℝ}
    (ht : t ∈ (isValid_slabPieces hab R).toGraph.domain e) :
    ((isValid_slabPieces hab R).toGraph.velocity e t : Space) = slabLinear a b
      (E.dirVel (pieceRibbon E e) (dirParam (E.graph.dir (pieceRibbon E e)) t)) := by
  have key : ∀ r, ∀ J : Set ℝ, UniqueMDiffWithinAt 𝓘(ℝ) J t →
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (R.band (𝓡 3) (slabChart a b) r u).proj) J t (1 : ℝ) :
        Space) = slabLinear a b (E.dirVel r (dirParam (E.graph.dir r) t)) := fun r J hJ =>
    (R.velocity_band (isEmbeddingOn_slabChart hab) r (mem_univ _) hJ).trans (mfderiv_slabChart _ _)
  rcases e with i | i
  · exact key _ _ (uniqueMDiffWithinAt_univ 𝓘(ℝ))
  · exact key _ _ ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)

/-- **The ribbons of a diagram in the collars**, with the side vectors given there by a field. -/
theorem mem_ribbons_collar_iff (h : IsCollar E η) {R : E.Realisation}
    (hR : ∀ top r, ∀ s ∈ Icc (0 : ℝ) 1, depth top (E.strand r s) ≤ η →
      R.side r s = w (E.strand r s)) (d : RibbonPoint V (𝓡 3) Space) :
    d ∈ (RibbonPicture.ofGraph
        (isValid_slabPieces (a := -1) (b := 1) (by norm_num) R).toGraph).ribbons ∧
      1 - 2 * η ≤ |d.framed.proj 1| ↔ d ∈ collarRibbons A B w η := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have key : ∀ (e : (isValid_slabPieces hlt R).toGraph.Strand) (t : ℝ),
      t ∈ (isValid_slabPieces hlt R).toGraph.domain e → ∀ top,
      depth top (E.strand (pieceRibbon E e) (dirParam (E.graph.dir (pieceRibbon E e)) t)) ≤ η →
        dirParam (E.graph.dir (pieceRibbon E e)) t ∈ Icc (0 : ℝ) 1 := fun e t ht top hd => by
    rcases e with i | i
    · exact ((h.lt_depth_of_annular (RibbonGraphB.Diagram.Realisation.loopIndex E i).2 top _).not_ge
        hd).elim
    · exact RibbonGraphB.dirParam_mem_Icc ht
  constructor
  · rintro ⟨⟨e, t, ht, x, hx, rfl⟩, hd⟩
    have hd' := (one_sub_le_abs_iff _).1 hd
    rw [band_slabPieces hlt R e t] at hd'
    simp only [RibbonSkein.OtherBridge.slabInv_slabChart hlt.ne] at hd'
    obtain ⟨top, hd'⟩ := hd'
    have hs := key e t ht top hd'
    obtain ⟨a, ha, h1, h2, -, h4, c, hc, hv⟩ := exists_dirVel_eq (h.vertical top _ _ hs hd')
    refine ⟨top, a, ha, _, x * c, mul_pos hx hc, h1, h2, ⟨depth_strand_nonneg E top _ hs, hd'⟩, ?_⟩
    have hv' := velocity_slabPieces hlt R ht
    rw [hv] at hv'
    have hb := band_slabPieces hlt R e t
    rw [hR top _ _ hs hd'] at hb
    have hp : (isValid_slabPieces hlt R).toGraph.curve e t = _ := congrArg Bundle.TotalSpace.proj hb
    have hx : (x • (isValid_slabPieces hlt R).toGraph.velocity e t : Space) =
        slabLinear (-1) 1 (0, 0, x * c * outward a.2.2.2) := by
      rw [hv', ← map_smul]
      simp [mul_assoc]
    exact Prod.ext hb (Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq hx))
      (((slabMatch hlt R).colour_eq e).symm.trans h4))
  · rintro ⟨top, a, ha, p, c, hc, h1, h2, h3, rfl⟩
    obtain ⟨r, s, hs, hp⟩ := h.covered top a ha _ h3
    have hp' : E.strand r s = p := hp.trans (Prod.ext h1.symm (Prod.ext h2.symm (by
      cases top <;> simp [depth, level, outward])))
    subst hp'
    obtain ⟨a', ha', h1', h2', -, h4, c', hc', hv⟩ := exists_dirVel_eq (h.vertical top r s hs h3.2)
    obtain rfl : a' = a := (if top then B else A).position_injective a' ha' a ha
      (Prod.ext (h1'.symm.trans h1) (h2'.symm.trans h2))
    obtain ⟨e, rfl⟩ := (pieceRibbon E).surjective r
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, dirParam (E.graph.dir (pieceRibbon E e)) t = s :=
      ⟨_, RibbonGraphB.dirParam_mem_Icc hs, RibbonGraphB.dirParam_dirParam _ _⟩
    have ht' := (isValid_slabPieces hlt R).toGraph.Icc_subset_domain' e ht
    have hv' := velocity_slabPieces hlt R ht'
    rw [hv] at hv'
    have hb := band_slabPieces hlt R e t
    rw [hR top _ _ hs h3.2] at hb
    have hp : (isValid_slabPieces hlt R).toGraph.curve e t = _ := congrArg Bundle.TotalSpace.proj hb
    have hx : ((c / c') • (isValid_slabPieces hlt R).toGraph.velocity e t : Space) =
        slabLinear (-1) 1 (0, 0, c * outward a'.2.2.2) := by
      rw [hv', ← map_smul]
      simp [← mul_assoc, div_mul_cancel₀ c hc'.ne']
    refine ⟨⟨e, t, ht', c / c', div_pos hc hc', Prod.ext hb.symm (Prod.ext
      (Bundle.TotalSpace.ext hp.symm (heq_of_eq hx.symm))
        (((slabMatch hlt R).colour_eq e).symm.trans h4).symm)⟩, ?_⟩
    refine (one_sub_le_abs_iff _).2 ⟨top, ?_⟩
    simpa only [RibbonSkein.OtherBridge.slabInv_slabChart hlt.ne] using h3.2

/-- **Diagrams as tangles in the cube.**  A diagram whose boundaries lie in the middle plane, framed
by the first coordinate direction, is a tangle in the cube `[-1, 1]³`, with given bands in the
collars. -/
theorem exists_isBoxed (h : IsCollar E η) (hmid : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0)) (hw : ContDiff ℝ ∞ w)
    (hwη : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, ∀ p : ℝ × ℝ × ℝ, p.1 = a.1.1 →
      p.2.1 = a.1.2 → depth top p ∈ Icc (0 : ℝ) η → w p = (0, -outward a.2.2.2 / 2, 0)) :
    ∃ G : Tangle V (CouponColour V), Nonempty (SlabMatch (-1) 1 G E) ∧ IsBoxed G (2 * η) ∧
      ∀ d, d ∈ (RibbonPicture.ofGraph G).ribbons ∧ 1 - 2 * η ≤ |d.framed.proj 1| ↔
        d ∈ collarRibbons A B w η := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨R, hR⟩ := exists_realisation_collar h (fun top a ha => (hmid top a ha).2) hw hwη
  have hG := mem_ribbons_collar_iff h hR
  set m := slabMatch hlt R
  have hs := m.isSlabGraph hlt
  have hlt' : ∀ z : Space, (∀ top, η < depth top (slabInv (-1) 1 z)) → |z 1| < 1 - 2 * η :=
    fun z hz => not_le.1 fun hle => by
      obtain ⟨top, hd⟩ := (one_sub_le_abs_iff z).1 hle
      exact (hz top).not_ge hd
  refine ⟨_, ⟨m⟩, ⟨by linarith [h.pos], fun i t => ⟨?_, hlt' _ fun top => ?_⟩,
    fun c p hp => ⟨?_, hlt' _ fun top => ?_⟩, fun i t ht => ?_, fun i b hb => ?_,
    fun i t ht hd => ?_⟩, hG⟩
  · exact (mem_modelBox_iff _).2 (hs.curve_mem (Sum.inl i) t (mem_univ t) fun _ _ _ he => by
      simp at he)
  · exact (m.strand_eq (Sum.inl i) t (mem_univ t)) ▸ h.lt_depth_of_annular (m.annular_eq _) top _
  · exact (mem_modelBox_iff _).2 (hs.coupon_mem c p (RibbonSkein.OtherBridge.unitSquare_eq ▸ hp))
  · obtain ⟨q, hq, he⟩ := m.exists_plaque_eq c
      (RibbonSkein.OtherBridge.unitSquare_eq ▸ hp : p ∈ unitSquare)
    exact he ▸ h.plaque top _ q hq
  · refine (mem_modelBox_iff _).2 (hs.curve_mem (Sum.inr i) t (Ioo_subset_Icc_self ht)
      fun j k _ _ hk => ?_)
    fin_cases k <;> simp at hk <;> linarith [ht.1, ht.2]
  · obtain ⟨top, p, hp, he⟩ := hs.free_end i b hb
    have key : ∀ z : Space, slabInv (-1) 1 z = (p.1.1, p.1.2, level top) →
        |z 0| < 1 ∧ |z 1| = 1 ∧ z 2 = 0 := fun z hz => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hz
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      have h4 := (if top then B else A).mem_openSquare p hp
      rw [(hmid top p hp).1] at h1
      refine ⟨abs_lt.2 ⟨by linarith [h4.2.1], by linarith [h4.2.2]⟩, ?_, by linarith⟩
      rw [show z 1 = 2 * level top - 1 by linarith]
      cases top <;> norm_num [level]
    exact key _ he.curve_eq
  · obtain ⟨top, a, ha, p, c, hc, h1, h2, h3, he⟩ := (hG (ribbonPointAt _ (Sum.inr i) t)).1
      ⟨⟨Sum.inr i, t, ht, 1, one_pos, by rw [one_smul]; rfl⟩, hd⟩
    have ho : outward a.2.2.2 * outward a.2.2.2 = 1 := by cases a.2.2.2 <;> simp [outward]
    refine ⟨?_, fun h0 => ?_, ?_⟩
    · refine (congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.framed.proj 2) he).trans ?_
      simp [slabChart, h1, (hmid top a ha).1]
    · have h5 := (congrArg (fun d : RibbonPoint V (𝓡 3) Space => coord 1 d.direction) he).symm.trans
        h0
      have h6 : (1 - -1) * (c * outward a.2.2.2) = 0 := h5
      have h7 : c = 0 := by linear_combination outward a.2.2.2 / 2 * h6 - c * ho
      exact hc.ne' h7
    · rw [he, hwη top a ha p h1 h2 h3]
      refine ⟨mul_zero _, ?_⟩
      show 0 < 2 * 0 * ((1 - -1) * 0) -
        (1 - -1) * (c * outward a.2.2.2) * (2 * (-outward a.2.2.2 / 2))
      linarith [mul_pos hc (ho ▸ one_pos)]

end Published2.Links.RibbonGraph
