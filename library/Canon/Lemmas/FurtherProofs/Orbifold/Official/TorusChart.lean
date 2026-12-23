/-
A marked bifold bundle near a singular circle from which the curve of the marking starts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddFrames
import Mathlib.Analysis.Complex.Convex

/-!
# Singular circles from which the curve of a marking starts

If the curve of a marking starts at one point of a circle of the singular set, as in a Hopf link
with an arc, then the marked bundle has no unit section near the circle.  Odd frames along such a
section have lifts to determinant one near all other points of the circle, or their products with
one more turn have, and the curve would separate these two kinds.

## Main definition

* `IsTorusChart S w Φ δ`: a solid torus round a singular circle, with one half line of `w`.

## Main results

* `IsTorusChart.exists_isLiftedFrame_or`: over an arc of the circle a frame or its product with a
  turn has a lift.
* `IsTorusChart.false_of_isLiftedFrame`: not both.
* `IsTorusChart.not_isUnitField`: the obstruction.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Metric InstantonWeb
open GaugeAnalysis (isRotation_mul)
open GaugeAnalysis.SphereMarking
open Real (pi_pos two_pi_pos)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-! ### Slit discs and square roots -/

/-- The disc less one half of the real diameter. -/
private def slitDisc (b : Bool) (ε : ℝ) : Set ℂ :=
  (if b then Complex.slitPlane else -Complex.slitPlane) ∩ ball 0 ε

private theorem slitDisc_subset {b : Bool} {ε δ : ℝ} (h : ε ≤ δ) : slitDisc b ε ⊆ ball 0 δ :=
  inter_subset_right.trans (ball_subset_ball h)

private theorem isOpen_slitDisc (b : Bool) (ε : ℝ) : IsOpen (slitDisc b ε) := by
  refine IsOpen.inter ?_ isOpen_ball
  cases b
  · exact Complex.isOpen_slitPlane.neg
  · exact Complex.isOpen_slitPlane

private theorem exists_starConvex_slitDisc (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ slitDisc b ε, StarConvex ℝ z (slitDisc b ε) := by
  have h1 : StarConvex ℝ ((ε / 2 : ℝ) : ℂ) Complex.slitPlane :=
    Complex.starConvex_ofReal_slitPlane (half_pos hε)
  have h2 : ((ε / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 (half_pos hε)
  have h3 : ((ε / 2 : ℝ) : ℂ) ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  cases b
  · have h4 : -((ε / 2 : ℝ) : ℂ) ∈ ball 0 ε := by simpa using h3
    exact ⟨_, ⟨by simpa using h2, h4⟩, h1.neg.inter ((convex_ball _ _).starConvex h4)⟩
  · exact ⟨_, ⟨h2, h3⟩, h1.inter ((convex_ball _ _).starConvex h3)⟩

private theorem isPreconnected_slitDisc (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (slitDisc b ε) := by
  obtain ⟨z, hz, hz'⟩ := exists_starConvex_slitDisc b hε
  exact (hz'.isPathConnected hz).isConnected.isPreconnected

private theorem phase_mem_slitCircle {b : Bool} {ε : ℝ} {z : ℂ} (hz : z ∈ slitDisc b ε) :
    z ≠ 0 ∧ phase z ∈ slitCircle b := by
  have h0 : z ≠ 0 := by
    rintro rfl
    cases b <;> simpa [slitDisc] using hz.1
  have h1 {u : ℂ} (hu : u ∈ Complex.slitPlane) : u / (‖z‖ : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hu ⊢
    rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact hu.imp (fun h => div_pos h (norm_pos_iff.2 h0)) fun h => div_ne_zero h (by simpa using h0)
  refine ⟨h0, ?_⟩
  show (if b then (phase z : ℂ) else -(phase z : ℂ)) ∈ Complex.slitPlane
  rw [coe_phase h0]
  cases b
  · simpa [neg_div] using h1 hz.1
  · exact h1 hz.1

private theorem mem_slitDisc_or {ε : ℝ} {z : ℂ} (hz : z ≠ 0) (hε : ‖z‖ < ε) :
    z ∈ slitDisc true ε ∨ z ∈ slitDisc false ε := by
  have h1 : z ∈ Complex.slitPlane ∨ -z ∈ Complex.slitPlane := by
    simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
    by_cases h2 : z.im = 0
    · exact (lt_or_gt_of_ne fun h3 => hz (Complex.ext h3 h2)).symm.imp .inl
        fun h3 => .inl (neg_pos.2 h3)
    · exact .inl (.inr h2)
  exact h1.imp (fun h => ⟨h, mem_ball_zero_iff.2 hε⟩) fun h => ⟨h, mem_ball_zero_iff.2 hε⟩

/-- The upper and the lower half of the disc. -/
private def halfDisc (b : Bool) (ε : ℝ) : Set ℂ :=
  {z | 0 < (if b then z.im else -z.im)} ∩ ball 0 ε

private theorem halfDisc_subset_ball {b : Bool} {ε δ : ℝ} (h : ε ≤ δ) : halfDisc b ε ⊆ ball 0 δ :=
  inter_subset_right.trans (ball_subset_ball h)

private theorem isOpen_halfDisc (b : Bool) (ε : ℝ) : IsOpen (halfDisc b ε) := by
  refine IsOpen.inter ?_ isOpen_ball
  cases b
  · exact isOpen_lt continuous_const Complex.continuous_im.neg
  · exact isOpen_lt continuous_const Complex.continuous_im

private theorem isPreconnected_halfDisc (b : Bool) (ε : ℝ) : IsPreconnected (halfDisc b ε) := by
  refine (Convex.inter ?_ (convex_ball _ _)).isPreconnected
  cases b
  · exact convex_halfSpace_gt (f := fun z : ℂ => -z.im) (by constructor <;> simp [add_comm]) 0
  · exact convex_halfSpace_gt (f := fun z : ℂ => z.im) (by constructor <;> simp) 0

private theorem halfDisc_subset (b b' : Bool) (ε : ℝ) : halfDisc b ε ⊆ slitDisc b' ε :=
  fun z hz => by
    have h1 : z.im ≠ 0 := fun h1 => by
      have h2 := hz.1
      cases b <;> simp [h1] at h2
    refine ⟨?_, hz.2⟩
    cases b'
    · exact Complex.mem_slitPlane_iff.2 (.inr (neg_ne_zero.2 h1))
    · exact Complex.mem_slitPlane_iff.2 (.inr h1)

private theorem mem_halfDisc_or {ε : ℝ} {z : ℂ} (h : z ∈ slitDisc true ε)
    (h' : z ∈ slitDisc false ε) : z ∈ halfDisc true ε ∨ z ∈ halfDisc false ε := by
  have h1 : z ∈ Complex.slitPlane := h.1
  have h2 : -z ∈ Complex.slitPlane := h'.1
  simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im] at h1 h2
  have h3 : z.im ≠ 0 := fun h3 => by
    simp only [h3, neg_zero, ne_eq, not_true_eq_false, or_false] at h1 h2
    linarith
  exact (lt_or_gt_of_ne h3).symm.imp (fun h4 => ⟨h4, h.2⟩) fun h4 => ⟨neg_pos.2 h4, h.2⟩

/-- The quaternion of a square root of the phase, on one of the slit discs. -/
private def phaseSpin (b : Bool) (z : ℂ) : ℍ[ℝ] := axisSpin (root b (phase z))

private theorem continuousOn_phaseSpin (b : Bool) (ε : ℝ) :
    ContinuousOn (phaseSpin b) (slitDisc b ε) := fun z hz => by
  obtain ⟨h1, h2⟩ := phase_mem_slitCircle hz
  exact (continuous_axisSpin.continuousAt.comp (((continuousOn_root b).continuousAt
    ((isOpen_slitCircle b).mem_nhds h2)).comp (continuousAt_phase h1))).continuousWithinAt

private theorem liftsRotation_phaseSpin (b : Bool) (z : ℂ) :
    LiftsRotation (phaseSpin b z) (turn (phase z)) := by
  have h1 := liftsRotation_axisSpin (root b (phase z))
  rwa [root_mul_self] at h1

/-- On the upper half of the disc both square roots agree. -/
private theorem phaseSpin_of_mem_upper {ε : ℝ} {z : ℂ} (hz : z ∈ halfDisc true ε) :
    phaseSpin false z = phaseSpin true z := by
  have h0 := (phase_mem_slitCircle (halfDisc_subset true true ε hz)).1
  have h1 : 0 < (phase z : ℂ).im := by
    rw [coe_phase h0, Complex.div_ofReal_im]
    exact div_pos hz.1 (norm_pos_iff.2 h0)
  refine congrArg axisSpin ?_
  simp only [root, Bool.false_eq_true, if_false, if_true]
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1, ← Circle.exp_add]
  congr 1
  ring

/-- On the lower half of the disc they are opposite. -/
private theorem phaseSpin_of_mem_lower {ε : ℝ} {z : ℂ} (hz : z ∈ halfDisc false ε) :
    phaseSpin false z = -phaseSpin true z := by
  have h0 := (phase_mem_slitCircle (halfDisc_subset false true ε hz)).1
  have h1 : (phase z : ℂ).im < 0 := by
    rw [coe_phase h0, Complex.div_ofReal_im]
    exact div_neg_of_neg_of_pos (neg_pos.1 hz.1) (norm_pos_iff.2 h0)
  have h2 : axisSpin (Circle.exp π) = -1 := by
    ext <;> simp [axisSpin]
  simp only [phaseSpin, root, Bool.false_eq_true, if_false, if_true]
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, ← Circle.exp_add,
    show π / 2 + ((phase z : ℂ).arg + π) / 2 = (phase z : ℂ).arg / 2 + π by ring, Circle.exp_add,
    axisSpin_mul, h2, mul_neg_one]

/-! ### Parts of the solid torus -/

section Box

variable {M : Type*} [TopologicalSpace M] {Φ : OpenPartialHomeomorph M (Circle × ℂ)} {α β δ : ℝ}
  {D : Set ℂ}

/-- The points of the solid torus over an arc with the second coordinate in `D`. -/
private def box (Φ : OpenPartialHomeomorph M (Circle × ℂ)) (α β : ℝ) (D : Set ℂ) : Set M :=
  {m ∈ Φ.source | (Φ m).1 ∈ Circle.exp '' Ioo α β ∧ (Φ m).2 ∈ D}

private theorem box_mono {α' β' : ℝ} {D' : Set ℂ}
    (h : Circle.exp '' Ioo α β ⊆ Circle.exp '' Ioo α' β') (hD : D ⊆ D') :
    box Φ α β D ⊆ box Φ α' β' D' :=
  fun _ hm => ⟨hm.1, h hm.2.1, hD hm.2.2⟩

private theorem isOpen_box (hD : IsOpen D) : IsOpen (box Φ α β D) :=
  Φ.isOpen_inter_preimage ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).prod hD)

variable (hΦ : Φ.target = univ ×ˢ ball 0 δ) (hD : D ⊆ ball 0 δ)
include hΦ hD

private theorem box_eq_image :
    box Φ α β D = (fun p : ℝ × ℂ => Φ.symm (Circle.exp p.1, p.2)) '' (Ioo α β ×ˢ D) := by
  ext m
  constructor
  · rintro ⟨hm, ⟨t, ht, e⟩, hz⟩
    exact ⟨(t, (Φ m).2), ⟨ht, hz⟩, by simp [e, Φ.left_inv hm]⟩
  · rintro ⟨p, ⟨hp, hz⟩, rfl⟩
    have h1 : (Circle.exp p.1, p.2) ∈ Φ.target := hΦ ▸ ⟨mem_univ _, hD hz⟩
    exact ⟨Φ.map_target h1, by rw [Φ.right_inv h1]; exact ⟨⟨_, hp, rfl⟩, hz⟩⟩

private theorem isPreconnected_box (hD' : IsPreconnected D) : IsPreconnected (box Φ α β D) :=
  box_eq_image hΦ hD ▸ (isPreconnected_Ioo.prod hD').image _
    (Φ.continuousOn_symm.comp (by fun_prop) fun _ hp => hΦ ▸ ⟨mem_univ _, hD hp.2⟩)

private theorem simplyConnectedSpace_box (hαβ : α < β) (hβ : β ≤ α + 2 * π) {z : ℂ} (hz : z ∈ D)
    (hD' : StarConvex ℝ z D) : SimplyConnectedSpace (box Φ α β D) := by
  have h1 : InjOn Circle.exp (Ioo α β) :=
    (Circle.exp_injOn_Ico (by linarith)).mono Ioo_subset_Ico_self
  let e := ((OpenPartialHomeomorph.ofContinuousOpen (h1.toPartialEquiv _ _)
    Circle.exp.continuous.continuousOn isLocalHomeomorph_circleExp.isOpenMap isOpen_Ioo).prod
      (.refl ℂ)).trans Φ.symm
  have h2 : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have h3 : ContractibleSpace (Ioo α β ×ˢ D : Set (ℝ × ℂ)) :=
    (((convex_Ioo α β).starConvex h2).prod hD').contractibleSpace ⟨(_, z), h2, hz⟩
  have h4 : Ioo α β ×ˢ D ⊆ e.source := fun p hp =>
    ⟨⟨hp.1, mem_univ _⟩, show (Circle.exp p.1, p.2) ∈ Φ.target from hΦ ▸ ⟨mem_univ _, hD hp.2⟩⟩
  have := (e.homeomorphOfImageSubsetSource h4 (box_eq_image hΦ hD).symm).symm.contractibleSpace
  infer_instance

end Box

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {U w R V W N : Set M} {Φ : OpenPartialHomeomorph M (Circle × ℂ)} {δ ε α β : ℝ} {L : SpinLift P R}
  {G : FrameZeroForm A} {s s' : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}
  {c : A.Index → Coord n → EuclideanSpace ℝ (Fin 3)}

/-- Odd frames restrict to smaller sets. -/
theorem IsOddFrame.mono {ψ : M → ℂ} (h : IsOddFrame P ψ c V G) (hW : W ⊆ V) :
    IsOddFrame P ψ c W G where
  isFrameOver := h.isFrameOver.mono (sdiff_subset_sdiff_left hW)
  apply_single hx hm := h.apply_single hx (hW hm)
  exists_eq hx hm := h.exists_eq hx ⟨hW hm.1, hm.2⟩

/-- Lifts only depend on the values of the frame at the regular points. -/
theorem IsLiftedFrame.congr {G' : FrameZeroForm A} (h : IsLiftedFrame L V G s)
    (hG : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ V → G' i x = G i x) :
    IsLiftedFrame L V G' s where
  liftsRotation {p x} hp hx hm :=
    hG p.1 x ((L.isOpen_piece p hp).2 x hx).1 hm ▸ h.liftsRotation hp hx hm
  mul_eq := h.mul_eq
  continuousOn := h.continuousOn

/-- Lifts over two open sets with connected intersection can be glued, up to a sign. -/
theorem IsLiftedFrame.exists_union (h : IsLiftedFrame L V G s) (h' : IsLiftedFrame L W G s')
    (hV : IsOpen V) (hW : IsOpen W) (hVW : IsPreconnected (V ∩ W)) (hR : V ∩ W ⊆ R) :
    ∃ s, IsLiftedFrame L (V ∪ W) G s := by
  rcases (h.mono inter_subset_left).eq_or_eq_neg (h'.mono inter_subset_right) (hV.inter hW) hVW hR
    with h1 | h1
  · exact h.union h' hV hW h1
  · exact h.union h'.neg hV hW fun p hp x hx hm => neg_eq_iff_eq_neg.2 (h1 p hp x hx hm)

/-- Over a slit disc a lift of a frame gives one of its product with a turn. -/
private theorem mul_phaseSpin (b : Bool) (h : IsLiftedFrame L (box Φ α β (slitDisc b ε)) G s) :
    IsLiftedFrame L (box Φ α β (slitDisc b ε))
      (fun i x => G i x * turn (phase (Φ (A.chart i x)).2))
        fun p x => s p x * phaseSpin b (Φ (A.chart p.1 x)).2 :=
  h.mul (q := fun m => phaseSpin b (Φ m).2) (t := fun m => turn (phase (Φ m).2))
    ((continuousOn_phaseSpin b ε).comp (continuous_snd.comp_continuousOn
      (Φ.continuousOn.mono fun _ hm => hm.1)) fun _ hm => hm.2.2)
        fun m _ => liftsRotation_phaseSpin b (Φ m).2

/-- The chart `Φ` maps an open set to a solid torus, the part of `S` in it to the core and the part
of `w` to one half line across the core. -/
structure IsTorusChart (S w : Set M) (Φ : OpenPartialHomeomorph M (Circle × ℂ)) (δ : ℝ) : Prop where
  pos : 0 < δ
  target_eq : Φ.target = univ ×ˢ ball 0 δ
  mem_iff {m} : m ∈ Φ.source → (m ∈ S ↔ (Φ m).2 = 0)
  mem_curve_iff {m} : m ∈ Φ.source → m ∉ S →
    (m ∈ w ↔ (Φ m).1 = 1 ∧ -(Φ m).2 ∉ Complex.slitPlane)

namespace IsTorusChart

variable (h : IsTorusChart S w Φ δ)
include h

section Slit

variable (hαβ : α < β) (hε : 0 < ε) (hεδ : ε ≤ δ)
include hαβ hε hεδ

private theorem exists_isLiftedFrame_slitDisc [LocallyPathConnectedSpace M]
    (hβ : β ≤ α + 2 * π) (b : Bool) (hR : box Φ α β (slitDisc b ε) ⊆ R)
    (hG : IsFrameOver P (box Φ α β (slitDisc b ε)) G) :
    ∃ s, IsLiftedFrame L (box Φ α β (slitDisc b ε)) G s := by
  obtain ⟨z, hz, hz'⟩ := exists_starConvex_slitDisc b hε
  have := simplyConnectedSpace_box h.target_eq (slitDisc_subset hεδ) hαβ hβ hz hz'
  exact exists_isLiftedFrame (isOpen_box (isOpen_slitDisc b ε)) hR hG

/-- **Over an arc of the circle** a frame has a lift, or its product with a turn round the
circle. -/
theorem exists_isLiftedFrame_or [LocallyPathConnectedSpace M] (hβ : β ≤ α + 2 * π)
    (hW : W = {m ∈ Φ.source | (Φ m).1 ∈ Circle.exp '' Ioo α β ∧ (Φ m).2 ≠ 0 ∧ ‖(Φ m).2‖ < ε})
    (hWR : W ⊆ R) (hG : IsFrameOver P W G) : (∃ s, IsLiftedFrame L W G s) ∨
      ∃ s, IsLiftedFrame L W (fun i x => G i x * turn (phase (Φ (A.chart i x)).2)) s := by
  have h1 : W = box Φ α β (slitDisc true ε) ∪ box Φ α β (slitDisc false ε) := by
    rw [hW]
    ext m
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact (mem_slitDisc_or h3 h4).imp (fun h => ⟨h1, h2, h⟩) fun h => ⟨h1, h2, h⟩
    · rintro (h | h) <;>
        exact ⟨h.1, h.2.1, (phase_mem_slitCircle h.2.2).1, mem_ball_zero_iff.1 h.2.2.2⟩
  have h2 (b : Bool) : box Φ α β (slitDisc b ε) ⊆ W := by
    rw [h1]
    cases b
    exacts [subset_union_right, subset_union_left]
  have h3 (b : Bool) := isOpen_box (Φ := Φ) (α := α) (β := β) (isOpen_slitDisc b ε)
  have h4 (b b' : Bool) : box Φ α β (halfDisc b ε) ⊆ box Φ α β (slitDisc b' ε) :=
    box_mono Subset.rfl (halfDisc_subset b b' ε)
  -- the two lifts differ by a sign on both halves
  have h5 (b : Bool) {s s'} (hs : IsLiftedFrame L (box Φ α β (slitDisc true ε)) G s)
      (hs' : IsLiftedFrame L (box Φ α β (slitDisc false ε)) G s') :=
    (hs.mono (h4 b true)).eq_or_eq_neg (hs'.mono (h4 b false)) (isOpen_box (isOpen_halfDisc b ε))
      (isPreconnected_box h.target_eq (halfDisc_subset_ball hεδ) (isPreconnected_halfDisc b ε))
        (((h4 b true).trans (h2 true)).trans hWR)
  obtain ⟨s, hs⟩ := h.exists_isLiftedFrame_slitDisc (L := L) hαβ hε hεδ hβ true
    ((h2 true).trans hWR) (hG.mono (h2 true))
  obtain ⟨s', hs', h6⟩ : ∃ s', IsLiftedFrame L (box Φ α β (slitDisc false ε)) G s' ∧
      ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ box Φ α β (halfDisc true ε) → s' p x = s p x := by
    obtain ⟨s', hs'⟩ := h.exists_isLiftedFrame_slitDisc (L := L) hαβ hε hεδ hβ false
      ((h2 false).trans hWR) (hG.mono (h2 false))
    rcases h5 true hs hs' with h6 | h6
    · exact ⟨s', hs', h6⟩
    · exact ⟨-s', hs'.neg, fun p hp x hx hm => neg_eq_iff_eq_neg.2 (h6 p hp x hx hm)⟩
  have h7 {m : M} (hm : m ∈ box Φ α β (slitDisc true ε) ∩ box Φ α β (slitDisc false ε)) :
      m ∈ box Φ α β (halfDisc true ε) ∨ m ∈ box Φ α β (halfDisc false ε) :=
    (mem_halfDisc_or hm.1.2.2 hm.2.2.2).imp (fun h => ⟨hm.1.1, hm.1.2.1, h⟩)
      fun h => ⟨hm.1.1, hm.1.2.1, h⟩
  rw [h1]
  rcases h5 false hs hs' with h8 | h8
  · exact .inl (hs.union hs' (h3 true) (h3 false) fun p hp x hx hm =>
      (h7 hm).elim (h6 p hp x hx) (h8 p hp x hx))
  · refine .inr ((mul_phaseSpin true hs).union (mul_phaseSpin false hs') (h3 true) (h3 false)
      fun p hp x hx hm => ?_)
    rcases h7 hm with h9 | h9
    · rw [h6 p hp x hx h9, phaseSpin_of_mem_upper h9.2.2]
    · rw [h8 p hp x hx h9, phaseSpin_of_mem_lower h9.2.2, neg_mul_neg]

private theorem false_of_isLiftedFrame_box (hR : box Φ α β ({0}ᶜ ∩ ball 0 ε) ⊆ R)
    (hs : IsLiftedFrame L (box Φ α β ({0}ᶜ ∩ ball 0 ε)) G s)
    (hs' : IsLiftedFrame L (box Φ α β ({0}ᶜ ∩ ball 0 ε))
      (fun i x => G i x * turn (phase (Φ (A.chart i x)).2)) s') : False := by
  have h1 (b : Bool) : box Φ α β (slitDisc b ε) ⊆ box Φ α β ({0}ᶜ ∩ ball 0 ε) :=
    box_mono Subset.rfl fun z hz => ⟨(phase_mem_slitCircle hz).1, hz.2⟩
  have h2 (b : Bool) := mul_phaseSpin b (hs.mono (h1 b))
  have h3 (b : Bool) := (h2 b).eq_or_eq_neg (hs'.mono (h1 b)) (isOpen_box (isOpen_slitDisc b ε))
    (isPreconnected_box h.target_eq (slitDisc_subset hεδ) (isPreconnected_slitDisc b hε))
      ((h1 b).trans hR)
  -- points over both halves
  have h4 (b : Bool) : ∃ p ∈ L.pieces, ∃ x ∈ p.2, A.chart p.1 x ∈ box Φ α β (halfDisc b ε) := by
    obtain ⟨m, hm⟩ : (box Φ α β (halfDisc b ε)).Nonempty := by
      rw [box_eq_image h.target_eq (halfDisc_subset_ball hεδ)]
      refine ((nonempty_Ioo.2 hαβ).prod ?_).image _
      have h5 : ‖((ε / 2 : ℝ) : ℂ) * Complex.I‖ < ε := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
      cases b
      · exact ⟨-(((ε / 2 : ℝ) : ℂ) * Complex.I), by simpa using hε, by simpa using h5⟩
      · exact ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, by simpa using hε, by simpa using h5⟩
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m
      (hR (h1 true (box_mono Subset.rfl (halfDisc_subset b true ε) hm)))
    exact ⟨p, hp, x, hx, hm⟩
  have h5 {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) {b : Bool}
      (hm : A.chart p.1 x ∈ box Φ α β (halfDisc b ε)) (b' : Bool) :
      A.chart p.1 x ∈ box Φ α β (slitDisc b' ε) ∧ s p x * phaseSpin b' (Φ (A.chart p.1 x)).2 ≠
        -(s p x * phaseSpin b' (Φ (A.chart p.1 x)).2) := by
    have h6 := box_mono Subset.rfl (halfDisc_subset b b' ε) hm
    refine ⟨h6, fun h7 => ?_⟩
    have h8 := ((h2 b').liftsRotation hp hx h6).1
    have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
    rw [self_eq_neg.1 h7, norm_zero] at h8
    exact zero_ne_one h8
  obtain ⟨p, hp, x, hx, hm⟩ := h4 true
  obtain ⟨q, hq, y, hy, hm'⟩ := h4 false
  obtain ⟨h6, h7⟩ := h5 hp hx hm true
  obtain ⟨h8, h9⟩ := h5 hq hy hm' true
  have e1 := phaseSpin_of_mem_upper hm.2.2
  have e2 := phaseSpin_of_mem_lower hm'.2.2
  rcases h3 true with h | h <;> rcases h3 false with h' | h'
  · refine h9 ((h q hq y hy h8).symm.trans ((h' q hq y hy (h5 hq hy hm' false).1).trans ?_))
    rw [e2, mul_neg]
  · refine h7 ((h p hp x hx h6).symm.trans ((h' p hp x hx (h5 hp hx hm false).1).trans ?_))
    rw [e1]
  · refine h7 (.symm ((h p hp x hx h6).symm.trans
      ((h' p hp x hx (h5 hp hx hm false).1).trans ?_)))
    rw [e1]
  · refine h9 (.symm ((h q hq y hy h8).symm.trans
      ((h' q hq y hy (h5 hq hy hm' false).1).trans ?_)))
    rw [e2, mul_neg, neg_neg]

end Slit

/-- Small neighbourhoods of a point of the core. -/
private theorem exists_box_subset {t ρ : ℝ} (hρ : 0 < ρ)
    (hN : N ∈ 𝓝 (Φ.symm (Circle.exp t, 0))) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ η ≤ ρ ∧ box Φ (t - η) (t + η) (ball 0 η) ⊆ N := by
  have h1 : (Circle.exp t, 0) ∈ Φ.target := h.target_eq ▸ ⟨mem_univ _, mem_ball_self h.pos⟩
  have h2 : ContinuousAt (fun p : ℝ × ℂ => Φ.symm (Circle.exp p.1, p.2)) (t, 0) :=
    (Φ.symm.continuousAt h1).comp (f := fun p : ℝ × ℂ => (Circle.exp p.1, p.2)) (by fun_prop)
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (h2 hN)
  refine ⟨min η (min δ ρ), lt_min hη (lt_min h.pos hρ), by simp, by simp, ?_⟩
  rw [box_eq_image h.target_eq (ball_subset_ball (by simp))]
  rintro _ ⟨p, hp, rfl⟩
  refine hηN ?_
  rw [← ball_prod_same, Real.ball_eq_Ioo]
  have h3 := min_le_left η (min δ ρ)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ball_subset_ball h3 hp.2⟩

/-- Off one point of the circle the curve does not meet the solid torus. -/
private theorem box_sdiff (hα : 0 ≤ α) (hβ : β ≤ 2 * π) :
    box Φ α β ({0}ᶜ ∩ ball 0 ε) = box Φ α β (ball 0 ε) \ (S ∪ w) := by
  ext m
  refine ⟨fun hm => ⟨⟨hm.1, hm.2.1, hm.2.2.2⟩, ?_⟩, fun hm => ⟨hm.1.1, hm.1.2.1, fun h1 =>
    hm.2 (.inl ((h.mem_iff hm.1.1).2 h1)), hm.1.2.2⟩⟩
  have h1 : m ∉ S := fun h1 => hm.2.2.1 ((h.mem_iff hm.1).1 h1)
  rintro (h2 | h2)
  · exact h1 h2
  · obtain ⟨t, ht, e⟩ := hm.2.1
    have h3 : 0 < t := hα.trans_lt ht.1
    exact h3.ne' (Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
      ⟨h3.le, ht.2.trans_le hβ⟩ ⟨le_rfl, two_pi_pos⟩
        ((e.trans ((h.mem_curve_iff hm.1 h1).1 h2).1).trans Circle.exp_zero.symm))

/-- **A frame and its product** with a turn round the circle do not both have a lift. -/
theorem false_of_isLiftedFrame {m : M} (hm : m ∈ Φ.source ∩ S) (hN : N ∈ 𝓝 m)
    (hR : N \ (S ∪ w) ⊆ R) (hs : IsLiftedFrame L (N \ (S ∪ w)) G s)
    (hs' : IsLiftedFrame L (N \ (S ∪ w))
      (fun i x => G i x * turn (phase (Φ (A.chart i x)).2)) s') : False := by
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Ico 0 (2 * π), Circle.exp t = (Φ m).1 :=
    ⟨toIcoMod two_pi_pos 0 ((Φ m).1 : ℂ).arg, by simpa using toIcoMod_mem_Ico two_pi_pos 0 _,
      by rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]⟩
  have h1 : Φ.symm (Circle.exp t, 0) = m := by
    rw [e, ← (h.mem_iff hm.1).1 hm.2]
    exact Φ.left_inv hm.1
  obtain ⟨η, hη, hηδ, -, hηN⟩ := h.exists_box_subset one_pos (h1.symm ▸ hN)
  have h2 : box Φ t (min (t + η) (2 * π)) ({0}ᶜ ∩ ball 0 η) ⊆ N \ (S ∪ w) := by
    rw [h.box_sdiff ht.1 (min_le_right _ _)]
    exact sdiff_subset_sdiff_left ((box_mono (image_mono (Ioo_subset_Ioo (by linarith)
      (min_le_left _ _))) Subset.rfl).trans hηN)
  exact h.false_of_isLiftedFrame_box (lt_min (by linarith) ht.2) hη hηδ (h2.trans hR)
    (hs.mono h2) (hs'.mono h2)

/-! ### The obstruction -/

/-- The frame, or its product with the turn by the phase of the second coordinate. -/
private def twist (Φ : OpenPartialHomeomorph M (Circle × ℂ)) (κ : Bool) (G : FrameZeroForm A) :
    FrameZeroForm A :=
  if κ then fun i x => G i x * turn (phase (Φ (A.chart i x)).2) else G

omit h in
private theorem isFrameOver_twist (hG : IsFrameOver P V G)
    (hV : V ⊆ {m ∈ Φ.source | (Φ m).2 ≠ 0}) (κ : Bool) : IsFrameOver P V (twist Φ κ G) := by
  cases κ
  · exact hG
  · refine ⟨fun hx hm => isRotation_mul (hG.isRotation hx hm) (isRotation_turn _),
      fun {i j x y} hx hy e hm => ?_, fun i x hx => ?_⟩
    · show P.transition i j x y * (G i x * _) = G j y * _
      rw [← mul_assoc, hG.mul_eq hx hy e hm, e]
    · have h1 : ContinuousAt (fun x => (Φ (A.chart i x)).2) x :=
        (continuous_snd.continuousAt.comp (Φ.continuousAt (hV hx.2).1)).comp
          (A.continuousOn_chart i |>.continuousAt ((A.isOpen_domain i).mem_nhds hx.1.1))
      have h2 : Continuous turn := by
        unfold turn
        fun_prop
      exact (hG.continuousOn i x hx).mul (h2.continuousAt.comp ((continuousAt_phase
        (hV hx.2).2).comp (f := fun x => (Φ (A.chart i x)).2) h1)).continuousWithinAt

/-- Near the point of the core with the angle `t` an odd frame, or its product with a turn, has a
lift. -/
private def HasType (L : SpinLift P R) (S w : Set M) (Φ : OpenPartialHomeomorph M (Circle × ℂ))
    (c : A.Index → Coord n → EuclideanSpace ℝ (Fin 3)) (κ : Bool) (t : ℝ) : Prop :=
  ∃ V G s, IsOpen V ∧ Φ.symm (Circle.exp t, 0) ∈ V ∧ V ⊆ Φ.source ∧
    IsOddFrame P (fun m => (Φ m).2) c V G ∧ IsLiftedFrame L (V \ (S ∪ w)) (twist Φ κ G) s

private theorem symm_mem (t : ℝ) : Φ.symm (Circle.exp t, 0) ∈ Φ.source ∩ S := by
  have h1 : (Circle.exp t, 0) ∈ Φ.target := h.target_eq ▸ ⟨mem_univ _, mem_ball_self h.pos⟩
  exact ⟨Φ.map_target h1, (h.mem_iff (Φ.map_target h1)).2 (by rw [Φ.right_inv h1])⟩

private theorem isOpen_hasType (κ : Bool) : IsOpen {t | HasType L S w Φ c κ t} := by
  refine isOpen_iff_mem_nhds.2 fun t ⟨V, G, s, hV, hm, hVs, hG, hs⟩ => ?_
  have h1 : (Circle.exp t, 0) ∈ Φ.target := h.target_eq ▸ ⟨mem_univ _, mem_ball_self h.pos⟩
  have h2 : ContinuousAt (fun t => Φ.symm (Circle.exp t, 0)) t :=
    (Φ.symm.continuousAt h1).comp (f := fun t : ℝ => (Circle.exp t, (0 : ℂ))) (by fun_prop)
  filter_upwards [h2.eventually (hV.mem_nhds hm)] with u hu using ⟨V, G, s, hV, hu, hVs, hG, hs⟩

variable (hR : Φ.source \ (S ∪ w) ⊆ R)
include hR

/-- The odd frames near one point are all of the same type. -/
private theorem not_hasType {t : ℝ} (h0 : HasType L S w Φ c false t)
    (h1 : HasType L S w Φ c true t) : False := by
  obtain ⟨V, G, s, hV, hm, hVs, hG, hs⟩ := h0
  obtain ⟨V', G', s', hV', hm', -, hG', hs'⟩ := h1
  obtain ⟨N, hN, hmN, hNV, z, hz, hz'⟩ := (hG.mono inter_subset_left).exists_root
    (hG'.mono inter_subset_right) (hV.inter hV') (fun m hm h0 => (h.mem_iff (hVs hm.1)).2 h0)
      ⟨⟨hm, hm'⟩, (h.symm_mem t).2⟩
  have h2 : IsLiftedFrame L (N \ (S ∪ w)) G' fun p x => s p x * axisSpin (z (A.chart p.1 x)) :=
    ((hs.mono (sdiff_subset_sdiff_left (hNV.trans inter_subset_left))).mul
      (continuous_axisSpin.comp_continuousOn (hz.mono (sdiff_subset_sdiff_right
        subset_union_left))) fun m _ => liftsRotation_axisSpin (z m)).congr
          fun i x hx hm => hz' i x hx hm.1
  exact h.false_of_isLiftedFrame (h.symm_mem t) (hN.mem_nhds hmN) ((sdiff_subset_sdiff_left
    ((hNV.trans inter_subset_left).trans hVs)).trans hR) h2
      (hs'.mono (sdiff_subset_sdiff_left (hNV.trans inter_subset_right)))

/-- Over an arc without the point of the curve odd frames have a type. -/
private theorem exists_hasType [LocallyPathConnectedSpace M] (hα : 0 ≤ α) (hαβ : α < β)
    (hβ : β ≤ 2 * π) (hε : 0 < ε) (hεδ : ε ≤ δ) (hV : box Φ α β (ball 0 ε) ⊆ V)
    (hG : IsOddFrame P (fun m => (Φ m).2) c V G) :
    ∃ κ, (∃ s, IsLiftedFrame L (box Φ α β ({0}ᶜ ∩ ball 0 ε)) (twist Φ κ G) s) ∧
      ∀ t ∈ Ioo α β, HasType L S w Φ c κ t := by
  have h1 := h.box_sdiff (ε := ε) hα hβ
  have h2 : box Φ α β (ball 0 ε) ⊆ Φ.source := fun m hm => hm.1
  obtain ⟨κ, s, hs⟩ : ∃ κ, ∃ s,
      IsLiftedFrame L (box Φ α β ({0}ᶜ ∩ ball 0 ε)) (twist Φ κ G) s := by
    refine (h.exists_isLiftedFrame_or hαβ hε hεδ (by linarith) ?_ (h1 ▸
      (sdiff_subset_sdiff_left h2).trans hR) (hG.isFrameOver.mono (h1 ▸ sdiff_subset_sdiff hV
        subset_union_left))).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    ext m
    simp [box]
  refine ⟨κ, ⟨s, hs⟩, fun t ht => ⟨_, G, s, isOpen_box isOpen_ball, ?_, h2, hG.mono hV, h1 ▸ hs⟩⟩
  have h3 : (Circle.exp t, 0) ∈ Φ.target := h.target_eq ▸ ⟨mem_univ _, mem_ball_self h.pos⟩
  exact ⟨Φ.map_target h3, by rw [Φ.right_inv h3]; exact ⟨⟨t, ht, rfl⟩, mem_ball_self hε⟩⟩

omit hR in
/-- **The obstruction**: a marked bundle has no unit section near a singular circle from which the
curve of the marking starts at one point. -/
theorem not_isUnitField [LocallyPathConnectedSpace M] (hU : Φ.source ⊆ U) (hL : L.IsMarking U w)
    (hr : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ Φ.source ∩ S →
      ∃ s r, IsOddRoot A (fun m => (Φ m).2) i x s r) : ¬ IsUnitField P Φ.source c := by
  intro hc
  have hR : Φ.source \ (S ∪ w) ⊆ R := hL.1 ▸ sdiff_subset_sdiff_left hU
  have h1 (t : ℝ) : ∃ V G, V ∈ 𝓝 (Φ.symm (Circle.exp t, 0)) ∧
      IsOddFrame P (fun m => (Φ m).2) c V G := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart (Φ.symm (Circle.exp t, 0))
    obtain ⟨s, r, hs⟩ := hr i x hx (e ▸ h.symm_mem t)
    obtain ⟨V, hV, hxV, -, G, hG⟩ := exists_isOddFrame hc Φ.open_source
      (fun m hm h0 => (h.mem_iff hm).2 h0) hx (e ▸ (h.symm_mem t).1) hs
    exact ⟨V, G, e ▸ hV.mem_nhds hxV, hG⟩
  -- all points of the circle but one have the same type
  obtain ⟨k, hk⟩ : ∃ k, ∀ t ∈ Ioo 0 (2 * π), HasType L S w Φ c k t := by
    have h2 : Ioo 0 (2 * π) ⊆ {t | HasType L S w Φ c false t} ∪ {t | HasType L S w Φ c true t} := by
      intro t ht
      obtain ⟨V, G, hV, hG⟩ := h1 t
      obtain ⟨η, hη, hηδ, hηt, hηV⟩ := h.exists_box_subset (lt_min ht.1 (sub_pos.2 ht.2)) hV
      obtain ⟨κ, -, hκ⟩ := h.exists_hasType hR (sub_nonneg.2 (hηt.trans (min_le_left _ _)))
        (by linarith) (by linarith [hηt.trans (min_le_right _ _)]) hη hηδ hηV hG
      have h3 := hκ t ⟨by linarith, by linarith⟩
      cases κ
      exacts [.inl h3, .inr h3]
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_Ioo _ _ (h.isOpen_hasType false)
      (h.isOpen_hasType true) h2 (eq_empty_of_forall_notMem fun t ht =>
        h.not_hasType hR ht.2.1 ht.2.2) with h3 | h3
    exacts [⟨false, h3⟩, ⟨true, h3⟩]
  -- an odd frame near the last point has lifts on both sides, of the same type
  obtain ⟨V, G, hV, hG⟩ := h1 0
  obtain ⟨η, hη, hηδ, hηπ, hηV⟩ := h.exists_box_subset pi_pos hV
  rw [zero_sub, zero_add] at hηV
  have key {α β} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 2 * π)
      (he : Circle.exp '' Ioo α β ⊆ Circle.exp '' Ioo (-η) η) :
      ∃ s, IsLiftedFrame L (box Φ α β ({0}ᶜ ∩ ball 0 η)) (twist Φ k G) s := by
    obtain ⟨κ, hs, hκ⟩ := h.exists_hasType hR hα hαβ hβ hη hηδ
      ((box_mono he Subset.rfl).trans hηV) hG
    have h2 : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    have h3 := hκ _ h2
    have h4 := hk _ ⟨hα.trans_lt h2.1, h2.2.trans_le hβ⟩
    cases κ <;> cases k
    exacts [hs, (h.not_hasType hR h3 h4).elim, (h.not_hasType hR h4 h3).elim, hs]
  have e1 : Circle.exp '' Ioo 0 η ⊆ Circle.exp '' Ioo (-η) η :=
    image_mono (Ioo_subset_Ioo_left (neg_nonpos.2 hη.le))
  have e2 : Circle.exp '' Ioo (2 * π - η) (2 * π) ⊆ Circle.exp '' Ioo (-η) η := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t - 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, Circle.exp_sub_two_pi t⟩
  obtain ⟨s₁, hs₁⟩ := key le_rfl hη (by linarith) e1
  obtain ⟨s₂, hs₂⟩ := key (by linarith) (sub_lt_self _ hη) le_rfl e2
  -- off the half plane of the curve it has a lift as well
  have h2 : slitDisc false η ⊆ {0}ᶜ ∩ ball 0 η := fun z hz => ⟨(phase_mem_slitCircle hz).1, hz.2⟩
  have h3 {m} (hm : m ∈ box Φ (-η) η ({0}ᶜ ∩ ball 0 η)) : m ∉ S :=
    fun h1 => hm.2.2.1 ((h.mem_iff hm.1).1 h1)
  have h4 : IsFrameOver P (box Φ (-η) η ({0}ᶜ ∩ ball 0 η)) (twist Φ k G) :=
    isFrameOver_twist (hG.isFrameOver.mono fun m hm => ⟨hηV ⟨hm.1, hm.2.1, hm.2.2.2⟩, h3 hm⟩)
      (fun m hm => ⟨hm.1, hm.2.2.1⟩) k
  have h5 : box Φ (-η) η (slitDisc false η) ⊆ R := fun m hm => hR ⟨hm.1, fun h1 => by
    have h6 := h3 (box_mono Subset.rfl h2 hm)
    exact ((h.mem_curve_iff hm.1 h6).1 (h1.resolve_left h6)).2 hm.2.2.1⟩
  obtain ⟨s₀, hs₀⟩ := h.exists_isLiftedFrame_slitDisc (L := L) (neg_lt_self hη) hη hηδ
    (by linarith) false h5 (h4.mono (box_mono Subset.rfl h2))
  -- the three lifts can be glued
  have h6 (α β) : IsPreconnected (box Φ α β (slitDisc false η)) :=
    isPreconnected_box h.target_eq (slitDisc_subset hηδ) (isPreconnected_slitDisc false hη)
  have h7 (α β) : IsOpen (box Φ α β ({0}ᶜ ∩ ball 0 η)) :=
    isOpen_box (isOpen_compl_singleton.inter isOpen_ball)
  have h8 : IsOpen (box Φ (-η) η (slitDisc false η)) := isOpen_box (isOpen_slitDisc false η)
  have h9 : box Φ (-η) η (slitDisc false η) ∩ box Φ 0 η ({0}ᶜ ∩ ball 0 η) =
      box Φ 0 η (slitDisc false η) :=
    Subset.antisymm (fun m hm => ⟨hm.1.1, hm.2.2.1, hm.1.2.2⟩)
      (subset_inter (box_mono e1 Subset.rfl) (box_mono Subset.rfl h2))
  have h10 : (box Φ (-η) η (slitDisc false η) ∪ box Φ 0 η ({0}ᶜ ∩ ball 0 η)) ∩
      box Φ (2 * π - η) (2 * π) ({0}ᶜ ∩ ball 0 η) =
        box Φ (2 * π - η) (2 * π) (slitDisc false η) := by
    refine Subset.antisymm ?_ (subset_inter ((box_mono e2 Subset.rfl).trans subset_union_left)
      (box_mono Subset.rfl h2))
    rintro m ⟨hm | hm, hm'⟩
    · exact ⟨hm.1, hm'.2.1, hm.2.2⟩
    · obtain ⟨t, ht, e⟩ := hm.2.1
      obtain ⟨t', ht', e'⟩ := hm'.2.1
      have h11 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
        ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by linarith [ht'.1], ht'.2⟩ (e.trans e'.symm)
      linarith [ht.2, ht'.1]
  obtain ⟨s₃, hs₃⟩ := hs₀.exists_union hs₁ h8 (h7 _ _) (h9 ▸ h6 _ _) (inter_subset_left.trans h5)
  obtain ⟨s₄, hs₄⟩ := hs₃.exists_union hs₂ (h8.union (h7 _ _)) (h7 _ _) (h10 ▸ h6 _ _)
    (h10 ▸ (box_mono e2 Subset.rfl).trans h5)
  -- but the curve meets the set
  have h11 : ‖((η / 2 : ℝ) : ℂ)‖ < η := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hη).le]
    exact half_lt_self hη
  have h12 : (Circle.exp 0, ((η / 2 : ℝ) : ℂ)) ∈ Φ.target :=
    h.target_eq ▸ ⟨mem_univ _, mem_ball_zero_iff.2 (h11.trans_le hηδ)⟩
  have h13 : Φ.symm (Circle.exp 0, ((η / 2 : ℝ) : ℂ)) ∈ box Φ (-η) η ({0}ᶜ ∩ ball 0 η) := by
    refine ⟨Φ.map_target h12, ?_⟩
    rw [Φ.right_inv h12]
    exact ⟨⟨0, by simpa using hη, rfl⟩, by simpa using hη.ne', mem_ball_zero_iff.2 h11⟩
  refine IsFrameOver.not_isLiftedFrame hL ⟨⟨?_, hU h13.1⟩, h3 h13⟩ (h7 _ _) h13
    (fun m hm => ⟨hU hm.1, h3 hm⟩) h4 (hs₄.mono ?_)
  · rw [h.mem_curve_iff h13.1 (h3 h13), Φ.right_inv h12]
    exact ⟨Circle.exp_zero, by simpa [Complex.mem_slitPlane_iff] using (half_pos hη).le⟩
  · rintro m ⟨hm, hmw⟩
    obtain ⟨t, ht, e⟩ := hm.2.1
    rcases lt_trichotomy t 0 with h0 | rfl | h0
    · exact .inr ⟨hm.1, ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith⟩,
        (Circle.exp_add_two_pi t).trans e⟩, hm.2.2⟩
    · rw [h.mem_curve_iff hm.1 (h3 hm), ← e, not_and_not_right] at hmw
      exact .inl (.inl ⟨hm.1, hm.2.1, hmw Circle.exp_zero, hm.2.2.2⟩)
    · exact .inl (.inr ⟨hm.1, ⟨t, ⟨h0, ht.2⟩, e⟩, hm.2.2⟩)

end IsTorusChart

end FurtherProofs.Orbifold.Official
