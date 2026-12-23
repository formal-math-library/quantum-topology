/-
The thickened body of a ribbon graph has a flow that leaves it across its frontier.
-/
import Canon.Lemmas.FurtherProofs.Exterior.BoxChart
import Canon.Lemmas.FurtherProofs.Exterior.TransverseCollar

/-!
# The body of a ribbon graph and a flow across its frontier

The body of a ribbon graph is the union of its thickened coupons and arcs.  At each of its points
some vector increases every side of a piece through the point: in a coupon it points away from
the centre in height, and along the base to the left at left ends of ports and to the right at
right ends, and the ports are carried to arcs by affine maps.  So some field with compact support
in the interior increases all the sides, and its flow crosses the frontier of the body outwards.

## Main results

* `HQFTExterior.exists_graph_flow`: the field and its flow.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace HQFTExterior

open FieldTheoryResults.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The union of the thickened pieces of a ribbon graph. -/
def graphBody (Γ : RibbonGraph W) : Set W.W :=
  (⋃ c, Γ.coupon c '' box) ∪ ⋃ a, Γ.arc a '' box

/-- The body is compact. -/
theorem isCompact_graphBody (Γ : RibbonGraph W) : IsCompact (graphBody Γ) := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h : ∀ e, IsBoxEmbedding W e → IsCompact (e '' box) := fun e ⟨U, _, hU, hs, _⟩ =>
    hb.image_of_continuousOn (hs.continuousOn.mono hU)
  exact (isCompact_iUnion fun c => h _ (Γ.isBoxEmbedding_coupon c)).union
    (isCompact_iUnion fun a => h _ (Γ.isBoxEmbedding_arc a))

/-- The body lies in the interior. -/
theorem graphBody_subset_interior (Γ : RibbonGraph W) {q : W.W} (hq : q ∈ graphBody Γ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint q := by
  rcases hq with hq | hq <;> simp only [mem_iUnion, mem_image] at hq <;>
    obtain ⟨i, y, hy, rfl⟩ := hq
  · obtain ⟨U, -, hU, -, -, hm, -⟩ := Γ.isBoxEmbedding_coupon i
    exact hm (hU hy)
  · obtain ⟨U, -, hU, -, -, hm, -⟩ := Γ.isBoxEmbedding_arc i
    exact hm (hU hy)

/-- The affine map from the coordinates of an arc to those of a coupon at one of its ends. -/
def endMap (n i : ℕ) (k m : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (portPlace n i y.1, k + 3 * (y.2.1 - m), y.2.2)

/-- The linear part of the map at an end. -/
def endLin (n : ℕ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((4 * (n : ℝ) - 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((3 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The components of the linear part. -/
theorem endLin_apply (n : ℕ) (w : ℝ × ℝ × ℝ) :
    endLin n w = (w.1 / (4 * (n : ℝ) - 1), 3 * w.2.1, w.2.2) := by
  simp [endLin, div_eq_inv_mul]

/-- The map at an end has this derivative. -/
theorem hasFDerivAt_endMap (n i : ℕ) (k m : ℝ) (y : ℝ × ℝ × ℝ) :
    HasFDerivAt (endMap n i k m) (endLin n) y := by
  have h : endMap n i k m = fun z => endLin n z + endMap n i k m 0 := by
    funext z
    rw [endLin_apply]
    simp only [endMap, portPlace, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  rw [h]
  exact (endLin n).hasFDerivAt.add_const _

/-- An end of an arc: the arc goes on straight into a port of a coupon. -/
def IsArcEnd (Γ : RibbonGraph W) (a : Γ.Arc) (c : Fin Γ.coupons) (i : Fin (Γ.size c)) (k m : ℝ) :
    Prop :=
  k ∈ Icc (0 : ℝ) 1 ∧ ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    Γ.arc a (s, m + t, z) = Γ.coupon c (portPlace (Γ.size c) i s, k + 3 * t, z)

/-- An arc starts at an end. -/
theorem isArcEnd_start (Γ : RibbonGraph W) (a : Γ.Arc) : IsArcEnd Γ a a.1 a.2 0 1 := by
  obtain ⟨δ, hδ, h⟩ := Γ.arc_start a
  exact ⟨by norm_num, δ, hδ, fun s hs z hz t ht => by rw [zero_add]; exact h s hs z hz t ht⟩

/-- An arc finishes at an end. -/
theorem isArcEnd_end (Γ : RibbonGraph W) (a : Γ.Arc) :
    IsArcEnd Γ a (Γ.perm a).1 (Γ.perm a).2 1 0 := by
  obtain ⟨δ, hδ, h⟩ := Γ.arc_end a
  exact ⟨by norm_num, δ, hδ, fun s hs z hz t ht => by rw [zero_add]; exact h s hs z hz t ht⟩

/-- Where a point of an arc is on a coupon, it is at an end of the arc. -/
theorem exists_arcEnd_of_eq {a : Γ.Arc} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : Γ.arc a p = Γ.coupon c q) :
    ∃ i k m, IsArcEnd Γ a c i k m ∧ p.2.1 = m ∧ q = endMap (Γ.size c) i k m p := by
  obtain ⟨i, k, m, hend, hm⟩ : ∃ i k m, IsArcEnd Γ a c i k m ∧ p.2.1 = m := by
    rcases Γ.arc_coupon a c p hp q hq h with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
    · exact ⟨a.2, 0, 1, isArcEnd_start Γ a, h1⟩
    · exact ⟨(Γ.perm a).2, 1, 0, isArcEnd_end Γ a, h0⟩
  refine ⟨i, k, m, hend, hm, ?_⟩
  obtain ⟨hk, δ, hδ, H⟩ := hend
  obtain ⟨C⟩ := exists_boxChart (Γ.isBoxEmbedding_coupon c)
  refine C.injOn (C.box_subset hq) (C.box_subset
    ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1), by simpa [endMap, hm] using hk, hp.2.2⟩)
    (h.symm.trans ?_)
  have e := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
  rw [add_zero, ← hm] at e
  rw [e]
  simp [endMap, hm]

/-- At an end the differential of the arc is that of the coupon after the linear part. -/
theorem mfderiv_arc_end {a : Γ.Arc} {c : Fin Γ.coupons} {i : Fin (Γ.size c)} {k m : ℝ}
    (hend : IsArcEnd Γ a c i k m) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hpm : p.2.1 = m) (w : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) p w =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) (endMap (Γ.size c) i k m p)
        (endLin (Γ.size c) w) := by
  obtain ⟨hk, δ, hδ, H⟩ := hend
  obtain ⟨C⟩ := exists_boxChart (Γ.isBoxEmbedding_coupon c)
  obtain ⟨D⟩ := exists_boxChart (Γ.isBoxEmbedding_arc a)
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Ioo (m - δ) (m + δ) ×ˢ Icc (-1) 1
  have hpS : p ∈ S := ⟨hp.1, ⟨by linarith, by linarith⟩, hp.2.2⟩
  have heq : EqOn (Γ.arc a) (fun y => Γ.coupon c (endMap (Γ.size c) i k m y)) S := by
    rintro ⟨s, t, z⟩ ⟨hs, ht, hz⟩
    have h := H s hs z hz (t - m) (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rwa [add_sub_cancel] at h
  have hdom : endMap (Γ.size c) i k m p ∈ C.dom := C.box_subset
    ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1), by simpa [endMap, hpm] using hk, hp.2.2⟩
  have h1 := ((D.contMDiffOn.contMDiffAt (D.isOpen_dom.mem_nhds (D.box_subset hp))
    ).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := S)
  have h2 := (((C.contMDiffOn.contMDiffAt (C.isOpen_dom.mem_nhds hdom)
    ).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_endMap (Γ.size c) i k m p))
    ).hasMFDerivWithinAt (s := S)
  have h3 := h2.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin heq) (heq hpS)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) S p := by
    refine UniqueDiffWithinAt.uniqueMDiffWithinAt (uniqueDiffOn_convex
      ((convex_Icc 0 1).prod ((convex_Ioo _ _).prod (convex_Icc (-1) 1))) ?_ p hpS)
    simp only [S, interior_prod_eq, interior_Icc, interior_Ioo]
    exact ⟨(1 / 2, m, 0), by norm_num, ⟨by linarith, by linarith⟩, by norm_num⟩
  exact congrArg (fun L => L w) (hu.eq h1 h3)

/-- At an end the coupon coordinates of a vector are the linear part of its arc coordinates. -/
theorem endLin_mfderiv_inv {a : Γ.Arc} {c : Fin Γ.coupons} {i : Fin (Γ.size c)} {k m : ℝ}
    (hend : IsArcEnd Γ a c i k m) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hpm : p.2.1 = m) (C : BoxChart (Γ.coupon c)) (D : BoxChart (Γ.arc a))
    (v : TangentSpace (𝓡∂ (2 + 1)) (Γ.arc a p)) :
    (C.vel (Γ.arc a p) v) =
      endLin (Γ.size c)
        (D.vel (Γ.arc a p) v) := by
  have hdom : endMap (Γ.size c) i k m p ∈ C.dom := C.box_subset
    ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1), by simpa [endMap, hpm] using hend.1, hp.2.2⟩
  have e : Γ.arc a p = Γ.coupon c (endMap (Γ.size c) i k m p) := by
    obtain ⟨hk, δ, hδ, H⟩ := hend
    have h := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
    rw [add_zero, ← hpm] at h
    rw [h]
    simp [endMap, hpm]
  conv_lhs => rw [← D.mfderiv_apply_inv (D.box_subset hp) v, mfderiv_arc_end hend hp hpm]
  rw [e]
  exact C.vel_apply hdom _

open Classical in
/-- At each point of the body a vector increases all sides of the pieces through the point. -/
theorem exists_sideVector (C : ∀ c, BoxChart (Γ.coupon c)) (D : ∀ a, BoxChart (Γ.arc a))
    {q : W.W} (hq : q ∈ graphBody Γ) :
    ∃ v : TangentSpace (𝓡∂ (2 + 1)) q,
      (∀ c j, q ∈ Γ.coupon c '' {y | y ∈ box ∧ side j y = 0} →
        0 < sideLin j
          ((C c).vel q v)) ∧
      ∀ a j, j ≠ 2 → j ≠ 3 → q ∈ Γ.arc a '' {y | y ∈ box ∧ side j y = 0} →
        0 < sideLin j
          ((D a).vel q v) := by
  by_cases hc : ∃ c, q ∈ Γ.coupon c '' box
  · obtain ⟨c, y, hy, rfl⟩ := hc
    set wx : ℝ := if y.1 = 0 ∨ ∃ i : Fin (Γ.size c), y.1 = portPlace (Γ.size c) i 0 then -1 else 1
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) y
      (show ℝ × ℝ × ℝ from (wx, y.2.1 - 1 / 2, y.2.2)), ?_, ?_⟩
    · rintro c' j ⟨y', ⟨hy', hj⟩, e⟩
      obtain rfl : c' = c := by_contra fun hne => (Γ.coupon_disjoint c' c hne).ne_of_mem
        (mem_image_of_mem _ hy') (mem_image_of_mem _ hy) e
      obtain rfl := (C c').injOn ((C c').box_subset hy') ((C c').box_subset hy) e
      rw [(C c').vel_apply ((C c').box_subset hy)]
      fin_cases j <;> simp [side] at hj <;> simp [sideLin]
      · simp [wx, hj]
      · have h1 : y'.1 = 1 := by linarith
        have hne : ∀ i : Fin (Γ.size c'), (1 : ℝ) ≠ portPlace (Γ.size c') i 0 := fun i =>
          (portPlace_mem_Ioo i ⟨le_rfl, zero_le_one⟩).2.ne'
        simp [wx, h1, hne]
      · rw [hj]; norm_num
      · linarith
      · linarith
      · linarith
    · rintro a j hj2 hj3 ⟨p, ⟨hp, hj⟩, e⟩
      obtain ⟨i, k, m, hend, hpm, hyp⟩ := exists_arcEnd_of_eq hp hy e
      set v : TangentSpace (𝓡∂ (2 + 1)) (Γ.coupon c y) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (Γ.coupon c) y (show ℝ × ℝ × ℝ from (wx, y.2.1 - 1 / 2, y.2.2))
      have key : endLin (Γ.size c) ((D a).vel (Γ.coupon c y) v) =
          (wx, y.2.1 - 1 / 2, y.2.2) := by
        have h := endLin_mfderiv_inv hend hp hpm (C c) (D a)
          (v : TangentSpace (𝓡∂ (2 + 1)) (Γ.arc a p))
        rw [e] at h
        exact h.symm.trans ((C c).vel_apply ((C c).box_subset hy) _)
      rw [endLin_apply, Prod.mk.injEq, Prod.mk.injEq] at key
      obtain ⟨k1, -, k3⟩ := key
      have hd : (0 : ℝ) < 4 * (Γ.size c : ℝ) - 1 := by
        have : (1 : ℝ) ≤ Γ.size c := by exact_mod_cast Γ.size_pos c
        linarith
      rw [div_eq_iff hd.ne'] at k1
      have hx : y.1 = portPlace (Γ.size c) i p.1 := by rw [hyp]; rfl
      have hz : y.2.2 = p.2.2 := by rw [hyp]; rfl
      fin_cases j <;> simp [side] at hj hj2 hj3 <;> simp [sideLin]
      · rw [k1]
        have : wx = -1 := if_pos (Or.inr ⟨i, by rw [hx, hj]⟩)
        rw [this]; linarith
      · rw [k1]
        have h1 : p.1 = 1 := by linarith
        have : wx = 1 := by
          refine if_neg ?_
          rintro (h | ⟨j', h⟩)
          · exact (portPlace_mem_Ioo i hp.1).1.ne' (hx.symm.trans h)
          · exact one_ne_zero (h1.symm.trans (portPlace_inj hp.1 ⟨le_rfl, zero_le_one⟩
              (hx.symm.trans h)).2)
        rw [this]; linarith
      · rw [k3, hz]; linarith
      · rw [k3, hz]; linarith
  · push Not at hc
    obtain ⟨a, p, hp, rfl⟩ : ∃ a, q ∈ Γ.arc a '' box := by
      rcases hq with hq | hq <;> simp only [mem_iUnion] at hq
      · obtain ⟨c, hc'⟩ := hq; exact absurd hc' (hc c)
      · exact hq
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) p
      (show ℝ × ℝ × ℝ from (if p.1 = 0 then -1 else 1, 0, p.2.2)), ?_, ?_⟩
    · rintro c j ⟨y, ⟨hy, -⟩, e⟩
      exact absurd ⟨y, hy, e⟩ (hc c)
    · rintro a' j hj2 hj3 ⟨p', ⟨hp', hj⟩, e⟩
      obtain rfl : a' = a := by_contra fun hne => (Γ.arc_disjoint a' a hne).ne_of_mem
        (mem_image_of_mem _ hp') (mem_image_of_mem _ hp) e
      obtain rfl := (D a').injOn ((D a').box_subset hp') ((D a').box_subset hp) e
      rw [(D a').vel_apply ((D a').box_subset hp)]
      fin_cases j <;> simp [side] at hj hj2 hj3 <;> simp [sideLin]
      · simp [hj]
      · simp [show p'.1 = 1 by linarith]
      · linarith
      · linarith

/-- The closed ray below or above the port of a coupon. -/
def portRay (n i : ℕ) (up : Bool) : Set (ℝ × ℝ × ℝ) :=
  Icc (portPlace n i 0) (portPlace n i 1) ×ˢ (if up then Ici 1 else Iic 0) ×ˢ Icc (-1) 1

/-- The rays are closed. -/
theorem isClosed_portRay (n i : ℕ) (up : Bool) : IsClosed (portRay n i up) := by
  cases up
  · exact isClosed_Icc.prod (isClosed_Iic.prod isClosed_Icc)
  · exact isClosed_Icc.prod (isClosed_Ici.prod isClosed_Icc)

/-- The places of the points across a port fill the interval between its ends. -/
theorem mem_port_iff {n : ℕ} (i : Fin n) {x : ℝ} :
    x ∈ Icc (portPlace n i 0) (portPlace n i 1) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, portPlace n i s = x := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) < 4 * (n : ℝ) - 1 := by linarith
  constructor
  · rintro ⟨h1, h2⟩
    unfold portPlace at h1 h2
    rw [div_le_iff₀ hd] at h1
    rw [le_div_iff₀ hd] at h2
    refine ⟨x * (4 * (n : ℝ) - 1) - (4 * ((i : ℕ) : ℝ) + 1), ⟨by linarith, by linarith⟩, ?_⟩
    rw [portPlace, div_eq_iff hd.ne']
    ring
  · rintro ⟨s, hs, rfl⟩
    unfold portPlace
    constructor <;> gcongr <;> linarith [hs.1, hs.2]

variable {θ : ℝ → W.W → W.W} {V : ∀ q : W.W, TangentSpace (𝓡∂ (2 + 1)) q}

/-- A side shifted by a constant crosses where its linear part increases along the field. -/
theorem crosses_side {e : ℝ × ℝ × ℝ → W.W} (C : BoxChart e)
    (hV : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hθ : Continuous fun r : ℝ × W.W => θ r.1 r.2) (h0 : ∀ x, θ 0 x = x)
    (hint : ∀ x, IsMIntegralCurve (fun t => θ t x) V) (j : Fin 6) (r : ℝ) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ C.dom) (hpos : side j y + r = 0 → 0 < sideLin j
      (C.vel (e y) (V (e y)))) :
    Crosses θ (fun q => side j (C.inv q) + r) (e y) := by
  refine crosses_of_deriv_pos hV hθ h0 hint C.isOpen_image
    (((contDiff_side j).add contDiff_const).contMDiff.comp_contMDiffOn C.contMDiffOn_inv)
    (mem_image_of_mem e hy) fun hz => ?_
  have hz' : side j y + r = 0 := by simpa [C.inv_apply y hy] using hz
  have hg := (C.contMDiffOn_inv.contMDiffAt (C.isOpen_image.mem_nhds
    (mem_image_of_mem e hy))).mdifferentiableAt (by simp)
  have h := (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_side j (C.inv (e y))).add_const r)).comp
    (e y) hg.hasMFDerivAt
  rw [h.mfderiv]
  exact hpos hz'

/-- The flow crosses the frontier of the body at the points of the coupons. -/
theorem exists_crossing_coupon (C : ∀ c, BoxChart (Γ.coupon c)) (D : ∀ a, BoxChart (Γ.arc a))
    (hV : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hθ : Continuous fun r : ℝ × W.W => θ r.1 r.2) (h0 : ∀ x, θ 0 x = x)
    (hint : ∀ x, IsMIntegralCurve (fun t => θ t x) V)
    (hC : ∀ c j, ∀ y ∈ box, side j y = 0 → 0 < sideLin j
      ((C c).vel (Γ.coupon c y) (V (Γ.coupon c y))))
    (hD : ∀ a j, j ≠ 2 → j ≠ 3 → ∀ y ∈ box, side j y = 0 → 0 < sideLin j
      ((D a).vel (Γ.arc a y) (V (Γ.arc a y))))
    (c : Fin Γ.coupons) {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box) :
    ∃ U ∈ 𝓝 (Γ.coupon c y₀), ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
      θ t q ∈ graphBody Γ → θ s q ∈ interior (graphBody Γ) := by
  classical
  -- a width of the stubs
  obtain ⟨δ, ⟨hδ0, hδ6, hdom⟩, hstubs⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1 / 6 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-(3 * δ)) (1 + 3 * δ), ∀ z ∈ Icc (-1 : ℝ) 1,
        (x, u, z) ∈ (C c).dom) ∧
      ∀ a i k m, IsArcEnd Γ a c i k m → (k, m) = (0, 1) ∨ (k, m) = (1, 0) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < 2 * δ →
          Γ.arc a (s, m + t, z) = Γ.coupon c (portPlace (Γ.size c) i s, k + 3 * t, z) := by
    obtain ⟨r, hr, hsub⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact box).exists_thickening_subset_open (C c).isOpen_dom (C c).box_subset
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 6 ∧ 3 * δ < r := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)), mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < r / 3 by positivity))] with δ h1 h2 h3
      exact ⟨h1, h2, by linarith [mem_Iio.1 h3]⟩
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a (i : Fin (Γ.size c)) (b : Bool),
        IsArcEnd Γ a c i (if b then 1 else 0) (if b then 0 else 1) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < 2 * δ →
          Γ.arc a (s, (if b then 0 else 1) + t, z) =
            Γ.coupon c (portPlace (Γ.size c) i s, (if b then 1 else 0) + 3 * t, z) := by
      simp only [eventually_all]
      intro a i b hend
      obtain ⟨-, η, hη, H⟩ := hend
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with δ h1 s hs z hz t ht
      exact H s hs z hz t (by linarith [mem_Iio.1 h1])
    obtain ⟨δ, ⟨h1, h2, h3⟩, h4⟩ := (e1.and e2).exists
    refine ⟨δ, ⟨h1, h2, fun x hx u hu z hz => ?_⟩, fun a i k m hend hkm => ?_⟩
    · refine hsub (Metric.mem_thickening_iff.2 ⟨(x, max 0 (min 1 u), z),
        ⟨hx, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hz⟩, ?_⟩)
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
      refine max_lt hr (max_lt (abs_lt.2 ⟨?_, ?_⟩) hr) <;>
        rcases max_cases (0 : ℝ) (min 1 u) with h | h <;>
        rcases min_cases (1 : ℝ) u with h' | h' <;> linarith [hu.1, hu.2]
    · rcases hkm with hkm | hkm <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hkm
      · exact h4 a i false hend
      · exact h4 a i true hend
  -- the part of the body away from the point
  set R := (⋃ c', ⋃ _ : c' ≠ c, Γ.coupon c' '' box) ∪ ⋃ a, Γ.arc a '' {p | p ∈ box ∧
    (a.1 = c → p.2.1 ≤ 1 - δ) ∧ ((Γ.perm a).1 = c → δ ≤ p.2.1)}
  have hR : IsClosed R := by
    refine (isClosed_iUnion_of_finite fun c' => isClosed_iUnion_of_finite fun _ =>
      (C c').isClosed_image (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) subset_rfl).union
      (isClosed_iUnion_of_finite fun a => (D a).isClosed_image ?_ fun p hp => hp.1)
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter
      ((isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)))
  have hpR : Γ.coupon c y₀ ∉ R := by
    rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c', hne, y, hy, e⟩ := h
      exact (Γ.coupon_disjoint c' c hne).ne_of_mem (mem_image_of_mem _ hy)
        (mem_image_of_mem _ hy₀) e
    · obtain ⟨a, p, ⟨hp, h1, h2⟩, e⟩ := h
      rcases Γ.arc_coupon a c p hp y₀ hy₀ e with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
      · linarith [h1 rfl]
      · linarith [h2 rfl]
  -- the neighbourhood in the coordinates of the coupon
  set O' := (C c).dom ∩ {y | |y.2.1 - y₀.2.1| < δ} ∩
    {y | ∀ (i : Fin (Γ.size c)) (up : Bool),
      y ∈ portRay (Γ.size c) i up → y₀ ∈ portRay (Γ.size c) i up}
  have hO' : IsOpen O' := by
    refine ((C c).isOpen_dom.inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun up => by
      by_cases h : y₀ ∈ portRay (Γ.size c) i up
      · simp [h]
      · simp only [h, imp_false]
        exact (isClosed_portRay (Γ.size c) i up).isOpen_compl
  have hyO' : y₀ ∈ O' :=
    ⟨⟨(C c).box_subset hy₀, by simpa using hδ0⟩, fun _ _ h => h⟩
  set O := Γ.coupon c '' O' \ R
  have hO : IsOpen O := ((C c).isOpen_image_of_subset hO' fun y hy => hy.1.1).sdiff hR
  have hpO : Γ.coupon c y₀ ∈ O := ⟨mem_image_of_mem _ hyO', hpR⟩
  -- the body in this neighbourhood
  have hbody : ∀ y ∈ O', Γ.coupon c y ∉ R → (Γ.coupon c y ∈ graphBody Γ ↔
      y ∈ box ∨ ∃ (i : Fin (Γ.size c)) (up : Bool), y ∈ portRay (Γ.size c) i up) := by
    intro y hy hyR
    constructor
    · rintro (h | h) <;> simp only [mem_iUnion] at h
      · obtain ⟨c', y', hy', e⟩ := h
        obtain rfl : c' = c := by_contra fun hne =>
          hyR (Or.inl (mem_iUnion₂.2 ⟨c', hne, y', hy', e⟩))
        exact Or.inl ((C c').injOn ((C c').box_subset hy') hy.1.1 e ▸ hy')
      · obtain ⟨a, p, hp, e⟩ := h
        have key : ∀ i k m, IsArcEnd Γ a c i k m → (k, m) = (0, 1) ∨ (k, m) = (1, 0) →
            |p.2.1 - m| < δ → y = (portPlace (Γ.size c) i p.1, k + 3 * (p.2.1 - m), p.2.2) := by
          intro i k m hend hkm hlt
          have h := hstubs a i k m hend hkm p.1 hp.1 p.2.2 hp.2.2 (p.2.1 - m) (by linarith)
          rw [add_sub_cancel] at h
          refine (C c).injOn hy.1.1 (hdom _ (Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1)) _
            ?_ _ hp.2.2) (e.symm.trans h)
          have := abs_lt.1 hlt
          rcases hkm with hkm | hkm <;> simp only [Prod.mk.injEq] at hkm <;>
            obtain ⟨rfl, rfl⟩ := hkm <;> constructor <;> linarith
        by_cases h1 : a.1 = c ∧ 1 - δ < p.2.1
        · obtain ⟨rfl, h1⟩ := h1
          have := key a.2 0 1 (isArcEnd_start Γ a) (Or.inl rfl)
            (abs_lt.2 ⟨by linarith, by linarith [hp.2.1.2]⟩)
          refine Or.inr ⟨a.2, false, ?_⟩
          rw [this]
          exact ⟨(mem_port_iff _).2 ⟨_, hp.1, rfl⟩, show (_ : ℝ) ≤ 0 by linarith [hp.2.1.2],
            hp.2.2⟩
        by_cases h2 : (Γ.perm a).1 = c ∧ p.2.1 < δ
        · obtain ⟨rfl, h2⟩ := h2
          have := key (Γ.perm a).2 1 0 (isArcEnd_end Γ a) (Or.inr rfl)
            (abs_lt.2 ⟨by linarith [hp.2.1.1], by linarith⟩)
          refine Or.inr ⟨(Γ.perm a).2, true, ?_⟩
          rw [this]
          exact ⟨(mem_port_iff _).2 ⟨_, hp.1, rfl⟩, show (1 : ℝ) ≤ _ by linarith [hp.2.1.1],
            hp.2.2⟩
        have hin : Γ.coupon c y ∈ R := Or.inr (mem_iUnion.2 ⟨a, p, ⟨hp,
          fun h => not_lt.1 fun h' => h1 ⟨h, h'⟩, fun h => not_lt.1 fun h' => h2 ⟨h, h'⟩⟩, e⟩)
        exact absurd hin hyR
    · rintro (h | ⟨i, up, hx, hu, hz⟩)
      · exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ h⟩)
      · obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 hx
        have hd := abs_lt.1 (show |y.2.1 - y₀.2.1| < δ from hy.1.2)
        cases up
        · have hu' : y.2.1 ≤ 0 := hu
          refine Or.inr (mem_iUnion.2 ⟨⟨c, i⟩, (s, 1 + y.2.1 / 3, y.2.2),
            ⟨hs, ⟨by linarith [hy₀.2.1.1], by linarith⟩, hz⟩, ?_⟩)
          rw [hstubs ⟨c, i⟩ i 0 1 (isArcEnd_start Γ ⟨c, i⟩) (Or.inl rfl) s hs _ hz (y.2.1 / 3)
            (abs_lt.2 ⟨by linarith [hy₀.2.1.1], by linarith⟩), hs', zero_add,
            mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
        · have hu' : 1 ≤ y.2.1 := hu
          obtain ⟨a, ha⟩ := Γ.perm.surjective ⟨c, i⟩
          refine Or.inr (mem_iUnion.2 ⟨a, (s, (y.2.1 - 1) / 3, y.2.2),
            ⟨hs, ⟨by linarith, by linarith [hy₀.2.1.2]⟩, hz⟩, ?_⟩)
          have hend : IsArcEnd Γ a c i 1 0 := by
            have h := isArcEnd_end Γ a
            rw [ha] at h
            exact h
          have h := hstubs a i 1 0 hend (Or.inr rfl) s hs _ hz ((y.2.1 - 1) / 3)
            (abs_lt.2 ⟨by linarith, by linarith [hy₀.2.1.2]⟩)
          rw [zero_add] at h
          rw [h, hs', mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
  -- the function that cuts out the body
  set g := (C c).inv
  have hgc : ContinuousOn g O := (C c).contMDiffOn_inv.continuousOn.mono fun q hq =>
    (image_mono fun y hy => hy.1.1) hq.1
  have hcr : ∀ j (r : ℝ), (side j y₀ + r = 0 → 0 < sideLin j
      ((C c).vel (Γ.coupon c y₀) (V (Γ.coupon c y₀)))) →
      Crosses θ (fun q => side j (g q) + r) (Γ.coupon c y₀) := fun j r h =>
    crosses_side (C c) hV hθ h0 hint j r ((C c).box_subset hy₀) h
  have hbox : ∀ j, Crosses θ (fun q => side j (g q) + 0) (Γ.coupon c y₀) := fun j =>
    hcr j 0 fun h => hC c j y₀ hy₀ (by simpa using h)
  have hfour : Crosses θ (fun q => max (max (side 0 (g q) + 0) (side 1 (g q) + 0))
      (max (side 4 (g q) + 0) (side 5 (g q) + 0))) (Γ.coupon c y₀) :=
    ((hbox 0).max (hbox 1)).max ((hbox 4).max (hbox 5))
  have hside : ∀ j, Continuous (side j) := fun j => (contDiff_side j).continuous
  by_cases hray : ∃ (i : Fin (Γ.size c)) (up : Bool), y₀ ∈ portRay (Γ.size c) i up
  · obtain ⟨i, up, hi⟩ := hray
    have huniq : ∀ (i' : Fin (Γ.size c)) (up' : Bool),
        y₀ ∈ portRay (Γ.size c) i' up' → i' = i ∧ up' = up := by
      intro i' up' h
      obtain ⟨s, hs, hs1⟩ := (mem_port_iff i).1 hi.1
      obtain ⟨s', hs', hs1'⟩ := (mem_port_iff i').1 h.1
      refine ⟨(portPlace_inj hs' hs (hs1'.trans hs1.symm)).1, ?_⟩
      have h1 := hi.2.1
      have h2 := h.2.1
      cases up <;> cases up' <;> simp at h1 h2 ⊢ <;> linarith
    -- the two ends of the port increase along the field
    obtain ⟨a, m, hend, hkm, hk0⟩ : ∃ a m, IsArcEnd Γ a c i (if up then 1 else 0) m ∧
        (((if up then (1 : ℝ) else 0), m) = (0, 1) ∨ ((if up then (1 : ℝ) else 0), m) = (1, 0)) ∧
        y₀.2.1 = (if up then 1 else 0) := by
      have h1 := hi.2.1
      cases up
      · exact ⟨⟨c, i⟩, 1, isArcEnd_start Γ ⟨c, i⟩, Or.inl rfl,
          le_antisymm (by simpa using h1) hy₀.2.1.1⟩
      · obtain ⟨a, ha⟩ := Γ.perm.surjective ⟨c, i⟩
        have h := isArcEnd_end Γ a
        rw [ha] at h
        exact ⟨a, 0, h, Or.inr rfl, le_antisymm hy₀.2.1.2 (by simpa using h1)⟩
    have hm : m ∈ Icc (0 : ℝ) 1 := by
      rcases hkm with h | h <;> simp only [Prod.mk.injEq] at h <;> rw [h.2] <;> norm_num
    have hd : (0 : ℝ) < 4 * (Γ.size c : ℝ) - 1 := by
      have : (1 : ℝ) ≤ Γ.size c := by exact_mod_cast Γ.size_pos c
      linarith
    have hedge : ∀ (s : ℝ) (j : Fin 6), j = 0 ∨ j = 1 → s ∈ Icc (0 : ℝ) 1 →
        y₀.1 = portPlace (Γ.size c) i s → side j (s, m, y₀.2.2) = 0 →
        0 < sideLin j
      ((C c).vel (Γ.coupon c y₀) (V (Γ.coupon c y₀))) := by
      intro s j hj hs hx hsj
      have hp : (s, m, y₀.2.2) ∈ box := ⟨hs, hm, hy₀.2.2⟩
      have e : Γ.arc a (s, m, y₀.2.2) = Γ.coupon c y₀ := by
        have h := hstubs a i _ m hend hkm s hs y₀.2.2 hy₀.2.2 0 (by simpa using by linarith)
        rw [add_zero, mul_zero, add_zero] at h
        rw [h, ← hx, ← hk0]
      have hpos := hD a j (by rcases hj with rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl <;> decide) _ hp hsj
      have hlin := endLin_mfderiv_inv hend hp rfl (C c) (D a) (V (Γ.arc a (s, m, y₀.2.2)))
      rw [← e]
      rw [hlin, endLin_apply]
      rcases hj with rfl | rfl <;>
      · simp [sideLin] at hpos ⊢
        first | exact div_neg_of_neg_of_pos hpos hd | exact div_pos hpos hd
    have hport : Crosses θ (fun q => max (side 0 (g q) + portPlace (Γ.size c) i 0)
        (side 1 (g q) + (1 - portPlace (Γ.size c) i 1))) (Γ.coupon c y₀) := by
      refine (hcr 0 _ fun h => ?_).max (hcr 1 _ fun h => ?_)
      · exact hedge 0 0 (Or.inl rfl) ⟨le_rfl, zero_le_one⟩ (by simp [side] at h; linarith)
          (by simp [side])
      · exact hedge 1 1 (Or.inr rfl) ⟨zero_le_one, le_rfl⟩ (by simp [side] at h; linarith)
          (by simp [side])
    refine exists_crossing_of_sublevel hθ h0 hO hpO ?_ (fun q hq => ?_)
      (hfour.max (by cases up
                     · simpa using (hbox 3).max ((hbox 2).min hport)
                     · simpa using (hbox 2).max ((hbox 3).min hport) :
          Crosses θ (fun q => if up then
          max (side 2 (g q) + 0) (min (side 3 (g q) + 0)
            (max (side 0 (g q) + portPlace (Γ.size c) i 0)
              (side 1 (g q) + (1 - portPlace (Γ.size c) i 1)))) else
          max (side 3 (g q) + 0) (min (side 2 (g q) + 0)
            (max (side 0 (g q) + portPlace (Γ.size c) i 0)
              (side 1 (g q) + (1 - portPlace (Γ.size c) i 1))))) (Γ.coupon c y₀)))
    · cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop (disch := assumption)
    · obtain ⟨⟨y, hy, rfl⟩, hyR⟩ := hq
      have hray' : (∃ (i' : Fin (Γ.size c)) (up' : Bool), y ∈ portRay (Γ.size c) i' up') ↔
          y ∈ portRay (Γ.size c) i up :=
        ⟨fun ⟨i', up', h⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq i' up' (hy.2 i' up' h)
          exact h, fun h => ⟨i, up, h⟩⟩
      rw [hbody y hy hyR, hray']
      simp only [show g (Γ.coupon c y) = y from (C c).inv_apply y hy.1.1]
      have hl := portPlace_mem_Ioo i (s := 0) ⟨le_rfl, zero_le_one⟩
      have hr := portPlace_mem_Ioo i (s := 1) ⟨zero_le_one, le_rfl⟩
      cases up <;>
        simp only [portRay, box, mem_prod, mem_Icc, side, Bool.false_eq_true, ↓reduceIte, mem_Iic,
          mem_Ici, max_le_iff, min_le_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;>
        constructor
      all_goals first
        | rintro (⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ | ⟨⟨a1, a2⟩, a3, a5, a6⟩)
        | rintro ⟨⟨⟨a1, a2⟩, a5, a6⟩, a4, a3 | ⟨b1, b2⟩⟩
      all_goals first
        | (refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, Or.inl ?_⟩ <;> linarith [hl.1, hr.2])
        | (refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> linarith [hl.1, hr.2])
        | (refine Or.inl ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
        | skip
      · rcases le_or_gt 0 y.2.1 with h | h
        · left; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · right; refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
      · rcases le_or_gt y.2.1 1 with h | h
        · left; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · right; refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · refine exists_crossing_of_sublevel hθ h0 hO hpO ?_ (fun q hq => ?_)
      (hfour.max ((hbox 2).max (hbox 3)))
    · fun_prop (disch := assumption)
    · obtain ⟨⟨y, hy, rfl⟩, hyR⟩ := hq
      have hno : ¬∃ (i' : Fin (Γ.size c)) (up' : Bool), y ∈ portRay (Γ.size c) i' up' :=
        fun ⟨i', up', h⟩ => hray ⟨i', up', hy.2 i' up' h⟩
      rw [hbody y hy hyR, or_iff_left hno]
      simp only [show g (Γ.coupon c y) = y from (C c).inv_apply y hy.1.1]
      simp only [mem_box_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, max_le_iff,
        add_zero]
      exact ⟨fun ⟨h0, h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h0, h1⟩, h4, h5⟩, h2, h3⟩,
        fun ⟨⟨⟨h0, h1⟩, h4, h5⟩, h2, h3⟩ => ⟨h0, h1, h2, h3, h4, h5⟩⟩

/-- The flow crosses the frontier of the body at the points of the arcs off the coupons. -/
theorem exists_crossing_arc (C : ∀ c, BoxChart (Γ.coupon c)) (D : ∀ a, BoxChart (Γ.arc a))
    (hV : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hθ : Continuous fun r : ℝ × W.W => θ r.1 r.2) (h0 : ∀ x, θ 0 x = x)
    (hint : ∀ x, IsMIntegralCurve (fun t => θ t x) V)
    (hD : ∀ a j, j ≠ 2 → j ≠ 3 → ∀ y ∈ box, side j y = 0 → 0 < sideLin j
      ((D a).vel (Γ.arc a y) (V (Γ.arc a y))))
    (a : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hc : ∀ c, Γ.arc a p ∉ Γ.coupon c '' box) :
    ∃ U ∈ 𝓝 (Γ.arc a p), ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
      θ t q ∈ graphBody Γ → θ s q ∈ interior (graphBody Γ) := by
  have hmid : p.2.1 ∈ Ioo (0 : ℝ) 1 := by
    have key : ∀ c i k m, IsArcEnd Γ a c i k m → p.2.1 ≠ m := by
      rintro c i k m ⟨hk, δ, hδ, H⟩ rfl
      refine hc c ⟨(portPlace (Γ.size c) i p.1, k, p.2.2),
        ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i hp.1), hk, hp.2.2⟩, ?_⟩
      have h := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
      simpa using h.symm
    exact ⟨lt_of_le_of_ne hp.2.1.1 (key _ _ _ _ (isArcEnd_end Γ a)).symm,
      lt_of_le_of_ne hp.2.1.2 (key _ _ _ _ (isArcEnd_start Γ a))⟩
  set R := (⋃ c, Γ.coupon c '' box) ∪ ⋃ b, ⋃ _ : b ≠ a, Γ.arc b '' box
  have hbox : IsClosed box := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have hR : IsClosed R := (isClosed_iUnion_of_finite fun c =>
    (C c).isClosed_image hbox subset_rfl).union (isClosed_iUnion_of_finite fun b =>
      isClosed_iUnion_of_finite fun _ => (D b).isClosed_image hbox subset_rfl)
  have hpR : Γ.arc a p ∉ R := by
    rintro (h | h) <;> simp only [mem_iUnion] at h
    · obtain ⟨c, h⟩ := h; exact hc c h
    · obtain ⟨b, hne, h⟩ := h
      exact (Γ.arc_disjoint b a hne).ne_of_mem h (mem_image_of_mem _ hp) rfl
  set O' := (D a).dom ∩ {y | y.2.1 ∈ Ioo (0 : ℝ) 1}
  set O := Γ.arc a '' O' \ R
  have hO : IsOpen O := ((D a).isOpen_image_of_subset ((D a).isOpen_dom.inter
    (isOpen_Ioo.preimage (by fun_prop))) inter_subset_left).sdiff hR
  set g := (D a).inv
  have hgc : ContinuousOn g O := (D a).contMDiffOn_inv.continuousOn.mono fun q hq =>
    (image_mono fun y hy => hy.1) hq.1
  have hside : ∀ j, Continuous (side j) := fun j => (contDiff_side j).continuous
  have hcr : ∀ j, j ≠ 2 → j ≠ 3 → Crosses θ (fun q => side j (g q) + 0) (Γ.arc a p) :=
    fun j h2 h3 => crosses_side (D a) hV hθ h0 hint j 0 ((D a).box_subset hp) fun h =>
      hD a j h2 h3 p hp (by simpa using h)
  refine exists_crossing_of_sublevel hθ h0 hO ⟨⟨p, ⟨(D a).box_subset hp, hmid⟩, rfl⟩, hpR⟩ ?_
    (fun q hq => ?_) (((hcr 0 (by decide) (by decide)).max (hcr 1 (by decide) (by decide))).max
      ((hcr 4 (by decide) (by decide)).max (hcr 5 (by decide) (by decide))))
  · fun_prop (disch := assumption)
  · obtain ⟨⟨y, hy, rfl⟩, hyR⟩ := hq
    simp only [show g (Γ.arc a y) = y from (D a).inv_apply y hy.1, max_le_iff, add_zero]
    constructor
    · rintro (h | h)
      · exact absurd (Or.inl h) hyR
      · simp only [mem_iUnion] at h
        obtain ⟨b, y', hy', e⟩ := h
        obtain rfl : b = a := by_contra fun hne =>
          hyR (Or.inr (mem_iUnion₂.2 ⟨b, hne, y', hy', e⟩))
        obtain rfl := (D b).injOn ((D b).box_subset hy') hy.1 e
        exact ⟨⟨mem_box_iff.1 hy' 0, mem_box_iff.1 hy' 1⟩, mem_box_iff.1 hy' 4,
          mem_box_iff.1 hy' 5⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ (mem_box_iff.2 fun j => ?_)⟩)
      have hy2 := hy.2
      fin_cases j <;> first | assumption | (simp [side]; linarith [hy2.1, hy2.2])

/-- Some smooth field with compact support in the interior increases all the sides of the pieces
of a ribbon graph, and its flow crosses the frontier of the body outwards. -/
theorem exists_graph_flow (Γ : RibbonGraph W) :
    ∃ (V : ∀ q : W.W, TangentSpace (𝓡∂ (2 + 1)) q) (θ : ℝ → W.W → W.W) (K : Set W.W),
      (ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W)) ∧
      IsCompact K ∧ graphBody Γ ⊆ K ∧
      (∀ q ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint q) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × W.W => θ p.1 p.2) ∧
      (∀ q, θ 0 q = q) ∧ (∀ s t q, θ (s + t) q = θ s (θ t q)) ∧
      (∀ q, IsMIntegralCurve (fun t => θ t q) V) ∧ (∀ t q, q ∉ K → θ t q = q) ∧
      (∀ t q, q ∈ K → θ t q ∈ K) ∧
      (∀ p ∈ frontier (graphBody Γ), ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t,
        -ε < s → s < t → t < ε → θ t q ∈ graphBody Γ → θ s q ∈ interior (graphBody Γ)) ∧
      (∀ c j, ∀ y ∈ box, side j y = 0 → ∀ w : ℝ × ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) y w = V (Γ.coupon c y) →
          0 < sideLin j w) ∧
      ∀ a j, j ≠ 2 → j ≠ 3 → ∀ y ∈ box, side j y = 0 → ∀ w : ℝ × ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) y w = V (Γ.arc a y) →
          0 < sideLin j w := by
  have C := fun c => Classical.choice (exists_boxChart (Γ.isBoxEmbedding_coupon c))
  have D := fun a => Classical.choice (exists_boxChart (Γ.isBoxEmbedding_arc a))
  let ι := (Fin Γ.coupons × Fin 6) ⊕ (Γ.Arc × {j : Fin 6 // j ≠ 2 ∧ j ≠ 3})
  let O : ι → Set W.W := Sum.elim (fun i => Γ.coupon i.1 '' (C i.1).dom)
    (fun i => Γ.arc i.1 '' (D i.1).dom)
  let F : ι → Set W.W := Sum.elim (fun i => Γ.coupon i.1 '' {y | y ∈ box ∧ side i.2 y = 0})
    (fun i => Γ.arc i.1 '' {y | y ∈ box ∧ side i.2 y = 0})
  let f : ι → W.W → ℝ := Sum.elim (fun i => side i.2 ∘ (C i.1).inv)
    (fun i => side i.2 ∘ (D i.1).inv)
  have hcl : ∀ j, IsClosed {y | y ∈ box ∧ side j y = 0} := fun j =>
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter
      (isClosed_eq (contDiff_side j).continuous continuous_const)
  obtain ⟨V, K, hV, hK, hAK, hKint, hsupp, hpos⟩ := exists_field_pos (I := 𝓡∂ (2 + 1))
    (isCompact_graphBody Γ) (fun x hx => graphBody_subset_interior Γ hx) (O := O) (F := F)
    (f := f) (by rintro (i | i) <;> exact BoxChart.isOpen_image _)
    (by rintro (i | i) <;> exact image_mono fun y hy => BoxChart.box_subset _ hy.1)
    (by
      rintro (i | i) _ ⟨y, hy, rfl⟩
      · exact Or.inl (mem_iUnion.2 ⟨i.1, mem_image_of_mem _ hy.1⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i.1, mem_image_of_mem _ hy.1⟩))
    (by
      rintro (i | i)
      · exact (C i.1).isClosed_image (hcl i.2) fun y hy => hy.1
      · exact (D i.1).isClosed_image (hcl i.2) fun y hy => hy.1)
    (by rintro (i | i) <;>
      exact (contDiff_side _).contMDiff.comp_contMDiffOn (BoxChart.contMDiffOn_inv _))
    (fun q hq => by
      obtain ⟨v, hv1, hv2⟩ := exists_sideVector C D hq
      refine ⟨v, ?_⟩
      rintro (i | i) ⟨y, hy, rfl⟩
      · exact (mfderiv_side_comp (C i.1) ((C i.1).box_subset hy.1) i.2 v).symm ▸
          hv1 i.1 i.2 ⟨y, hy, rfl⟩
      · exact (mfderiv_side_comp (D i.1) ((D i.1).box_subset hy.1) i.2 v).symm ▸
          hv2 i.1 i.2 i.2.2.1 i.2.2.2 ⟨y, hy, rfl⟩)
  obtain ⟨θ, hθ, h0, hint, hadd, hfix, hmaps, -⟩ :=
    Manifold.exists_contMDiff_flow hV hK hKint hsupp
  have hC : ∀ c j, ∀ y ∈ box, side j y = 0 → 0 < sideLin j
      ((C c).vel (Γ.coupon c y) (V (Γ.coupon c y))) :=
    fun c j y hy hj => (mfderiv_side_comp (C c) ((C c).box_subset hy) j _) ▸
      hpos (Sum.inl (c, j)) _ ⟨y, ⟨hy, hj⟩, rfl⟩
  have hD : ∀ a j, j ≠ 2 → j ≠ 3 → ∀ y ∈ box, side j y = 0 → 0 < sideLin j
      ((D a).vel (Γ.arc a y) (V (Γ.arc a y))) :=
    fun a j h2 h3 y hy hj => (mfderiv_side_comp (D a) ((D a).box_subset hy) j _) ▸
      hpos (Sum.inr (a, ⟨j, h2, h3⟩)) _ ⟨y, ⟨hy, hj⟩, rfl⟩
  refine ⟨V, θ, K, hV, hK, hAK.trans interior_subset, hKint, hθ, h0, hadd, hint, hfix, hmaps,
    fun p hp => ?_, fun c j y hy hj w hw => ?_, fun a j h2 h3 y hy hj w hw => ?_⟩
  · by_cases hpc : ∃ c, p ∈ Γ.coupon c '' box
    · obtain ⟨c, y, hy, rfl⟩ := hpc
      exact exists_crossing_coupon C D hV hθ.continuous h0 hint hC hD c hy
    · push Not at hpc
      rcases (isCompact_graphBody Γ).isClosed.frontier_subset hp with h | h <;>
        simp only [mem_iUnion] at h
      · obtain ⟨c, h⟩ := h; exact absurd h (hpc c)
      · obtain ⟨a, y, hy, rfl⟩ := h
        exact exists_crossing_arc C D hV hθ.continuous h0 hint hD a hy hpc
  · have h := hC c j y hy hj
    rwa [← hw, (C c).vel_apply ((C c).box_subset hy)] at h
  · have h := hD a j h2 h3 y hy hj
    rwa [← hw, (D a).vel_apply ((D a).box_subset hy)] at h

end HQFTExterior
