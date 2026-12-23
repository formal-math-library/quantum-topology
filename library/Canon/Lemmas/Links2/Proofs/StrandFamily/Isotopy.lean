/-
Families of framed curves that are ribbon graphs at all times, as isotopies of ribbon graphs.
-/
import Canon.Lemmas.Links2.Proofs.StrandFamily.Diagram
import Canon.Published2.RibbonIsotopy
import Canon.Lemmas.RibbonGraph.Deformation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Families of framed curves and isotopies of ribbon graphs

The proofs about ribbon graphs deform a ribbon graph by a family of framed circles and arcs between
points that depends on the time and is a ribbon graph at every time.  In the official theory an
isotopy is a smooth motion of the ribbons and of the squares of the coupons of a ribbon graph in the
cube.  The two agree, if the family is smooth in the time and in standard form near the ends of its
arcs.

## Main definition

* `Published2.Links.StrandFamily.IsTameFamily F δ`: the family `F` is smooth in the time, and tame
  at every time between `0` and `1`.

## Main result

* `Published2.Links.StrandFamily.forall_isRibbon_iff`: a tame family is a ribbon graph at all these
  times if and only if it draws an official isotopy.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.StrandFamily

open Canon (TangleEnd CouponColour)
open Canon.Skein.RibbonLevel
open Published2.Links.RibbonGraph (slabVector)
open Published3.Links.StrandGraph (side sidePort stopBase strandColour)
open RibbonGraphB (det3 cross3 level outward openCube openSquare unitSquare Boundary Diagram Shape)
open RibbonSkein.OtherBridge (slabInv)

/-- Along a moving arc with velocity `τ` and band vector `β` there are normals that depend smoothly
on the time and take given values near the two ends. -/
theorem exists_normal_family {τ β : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hτ : ContinuousOn τ (Icc 0 1 ×ˢ Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1 ×ˢ Icc 0 1))
    (hi : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, LinearIndependent ℝ ![τ p, β p])
    (w : Bool → ℝ × ℝ × ℝ)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 0 < det3 (τ (s, level k)) (β (s, level k)) (w k)) :
    ∃ n : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ n ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < det3 (τ p) (β p) (n p)) ∧
      ∀ k s, ∀ᶠ t in 𝓝 (level k), n (s, t) = w k := by
  have hc : ∀ v, ContinuousOn (fun p => det3 (τ p) (β p) v) (Icc 0 1 ×ˢ Icc 0 1) := fun v => by
    have h1 := hτ
    have h2 := hβ
    unfold det3
    fun_prop
  have hQ : IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isClosed_Icc.prod isClosed_Icc
  -- near its ends the arc has the given vectors on its front side
  have hδ : ∀ k, ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |p.2 - level k| < 2 * δ → 0 < det3 (τ p) (β p) (w k) := fun k => by
    have hZ : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        (fun p => det3 (τ p) (β p) (w k)) ⁻¹' Iic 0) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((hc (w k)).preimage_isClosed_of_isClosed hQ isClosed_Iic) inter_subset_left
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hZ.image continuous_snd).isClosed.isOpen_compl (level k) (by
        rintro ⟨p, ⟨hp, hp'⟩, h⟩
        have h1 := hw p.1 hp.1 k
        rw [← h] at h1
        exact not_lt.2 hp' h1)
    refine ⟨min (ε / 2) (1 / 4), by positivity, min_le_right _ _, fun p hp h => ?_⟩
    by_contra hn
    exact hball (show p.2 ∈ Metric.ball (level k) ε from by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [min_le_left (ε / 2) (1 / 4)]) ⟨p, ⟨hp, not_lt.1 hn⟩, rfl⟩
  choose δ hδ0 hδ1 hδ using hδ
  let S : ℝ × ℝ → Set (ℝ × ℝ × ℝ) := fun p =>
    {v | (p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → 0 < det3 (τ p) (β p) v) ∧
      ∀ k, |p.2 - level k| ≤ δ k → v = w k}
  have hconv : ∀ p, Convex ℝ (S p) := fun p v hv v' hv' a b ha hb hab => by
    refine ⟨fun hp => ?_, fun k hk => ?_⟩
    · rw [RibbonGraphB.det3_add_right, RibbonGraphB.det3_smul_right, RibbonGraphB.det3_smul_right]
      have h1 := hv.1 hp
      have h2 := hv'.1 hp
      rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        simpa [this] using h2
      · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)
    · rw [hv.2 k hk, hv'.2 k hk, ← add_smul, hab, one_smul]
  obtain ⟨n, hn⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    𝓘(ℝ, ℝ × ℝ) hconv fun p => by
      have hcont : ∀ k, Continuous fun q : ℝ × ℝ => |q.2 - level k| := fun k => by fun_prop
      by_cases hp : ∃ k, |p.2 - level k| < 2 * δ k
      · obtain ⟨k, hk⟩ := hp
        refine ⟨w k, ((hcont k).continuousAt.eventually (gt_mem_nhds hk)).mono fun q hq =>
          ⟨fun hq' => hδ k q hq' hq, fun l hl => ?_⟩⟩
        have h1 := hδ1 k
        have h2 := hδ1 l
        rw [abs_lt] at hq
        rw [abs_le] at hl
        cases k <;> cases l <;>
          simp only [level, if_true, if_false, Bool.false_eq_true] at hq hl ⊢ <;>
          linarith [hq.1, hq.2, hl.1, hl.2]
      · push Not at hp
        have hfar : ∀ᶠ q in 𝓝 p, ∀ k, δ k < |q.2 - level k| := eventually_all.2 fun k =>
          (hcont k).continuousAt.eventually (lt_mem_nhds (by linarith [hp k, hδ0 k]))
        by_cases hpQ : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
        · have h1 := (hc (cross3 (τ p) (β p)) p hpQ).eventually
            (lt_mem_nhds (RibbonGraphB.det3_cross3_pos (hi p hpQ)))
          refine ⟨cross3 (τ p) (β p), ?_⟩
          filter_upwards [eventually_nhdsWithin_iff.1 h1, hfar] with q h2 h3
          exact ⟨h2, fun k hk => absurd hk (not_le.2 (h3 k))⟩
        · refine ⟨0, ?_⟩
          filter_upwards [hQ.isOpen_compl.mem_nhds hpQ, hfar] with q h2 h3
          exact ⟨fun h => absurd h h2, fun k hk => absurd hk (not_le.2 (h3 k))⟩
  refine ⟨n, n.contMDiff.contDiff, fun p hp => (hn p).1 hp, fun k s => ?_⟩
  have h : ∀ᶠ t in 𝓝 (level k), |t - level k| < δ k :=
    (show Continuous fun t : ℝ => |t - level k| by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ0 k))
  exact h.mono fun t ht => (hn (s, t)).2 k ht.le

/-- The velocities of a smooth family of curves depend smoothly on the time. -/
theorem contDiffOn_deriv {g : ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g (Icc 0 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => deriv (fun t => g (p.1, t)) p.2) (Icc 0 1 ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc one_pos).prod uniqueDiffOn_univ
  obtain ⟨h1, h2⟩ := (contDiffOn_infty_iff_fderivWithin hU).1 hg
  refine (h2.clm_apply (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr fun p hp => ?_
  have h3 : HasDerivWithinAt (fun t => (p.1, t)) ((0, 1) : ℝ × ℝ) univ p.2 :=
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)).hasDerivWithinAt
  have h4 := (h1 p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2 h3
    (show MapsTo (fun t => (p.1, t)) univ (Icc 0 1 ×ˢ univ) from fun t _ => ⟨hp.1, mem_univ t⟩)
  exact (hasDerivWithinAt_univ.1 h4).deriv

/-- The vector product of two smooth families of vectors is smooth. -/
theorem contDiffOn_cross3 {f g : ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (fun p => cross3 (f p) (g p)) S :=
  (RibbonGraphB.ContDiff.cross3 contDiff_fst contDiff_snd).comp_contDiffOn (hf.prodMk hg)

section Family

variable {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}
  {K : Strands V Coupon} {F : K.Family} {δ r : ℝ}

variable (F) in
/-- The curves and the points of the coupons depend smoothly on the time in `[0, 1]`, and at every
such time the curves run like those of a ribbon graph in the cube, except that they may meet. -/
structure IsTameFamily (δ : ℝ) : Prop where
  contDiffOn : ∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F.curve e p.1 p.2) (Icc 0 1 ×ˢ univ)
  contDiffOn_coupon : ∀ c, ContDiffOn ℝ ∞ (F.coupon c) (Icc 0 1)
  isTame : ∀ s ∈ Icc (0 : ℝ) 1, IsTame F δ s

/-- The curves of a tame family, read in the cube, are smooth in the time. -/
theorem IsTameFamily.contDiffOn_place (h : IsTameFamily F δ)
    (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => place F p.1 e p.2) (Icc 0 1 ×ˢ univ) :=
  RibbonGraph.contDiff_slabInv.comp_contDiffOn (h.contDiffOn e).fst

/-- The framing vectors of a tame family, read in the cube, are smooth in the time. -/
theorem IsTameFamily.contDiffOn_band (h : IsTameFamily F δ)
    (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => band F p.1 e p.2) (Icc 0 1 ×ˢ univ) :=
  (slabVector (-1) 1).toContinuousLinearMap.contDiff.comp_contDiffOn (h.contDiffOn e).snd

/-- The velocities at the ends of the arcs of a tame family are smooth in the time. -/
theorem IsTameFamily.contDiffOn_outward (h : IsTameFamily F δ)
    (x : Stop K.label K.numBottom K.numTop) :
    ContDiffOn ℝ ∞ (fun s => F.outward s x 1) (Icc (0 : ℝ) 1) := by
  obtain ⟨i, k, rfl⟩ := exists_stop_eq x
  have h1 : ContDiffOn ℝ ∞ (fun s => (deriv (fun t => place F s (.inr i) t) (level k)).2.2)
      (Icc (0 : ℝ) 1) :=
    ((contDiffOn_deriv (h.contDiffOn_place (.inr i))).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ _⟩).snd.snd
  refine ((contDiffOn_const (c := -(2 * outward k))).mul h1).congr fun s hs => ?_
  rw [outward_stop, ((h.isTame s hs).hasDerivAt_place (.inr i) (level_mem k)).deriv]
  simp [speed, slabVector]
  ring

/-- The times that the arcs of a tame family spend in the squares are smooth. -/
theorem IsTameFamily.contDiffOn_cut (h : IsTameFamily F δ)
    (R : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s) (i : Fin K.numEdges) (k : Bool) :
    ContDiffOn ℝ ∞ (fun s => cut F r s i k) (Icc (0 : ℝ) 1) := by
  cases hx : stop K i k with
  | inr x =>
    simp only [cut_eq_zero hx]
    exact contDiffOn_const
  | inl x =>
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, |F.outward s (.inl x) 1| =
        outward x.2.isRight * F.outward s (.inl x) 1 := fun s hs => by
      have h2 := outward_coupon_pos (R s hs) x
      rw [← abs_of_pos h2, abs_mul]
      cases x.2.isRight <;> simp [outward]
    refine ((contDiffOn_const (c := r ^ 2)).div
      (contDiffOn_const.mul (h.contDiffOn_outward (.inl x)))
        fun s hs => (outward_coupon_pos (R s hs) x).ne').congr fun s hs => ?_
    rw [cut_eq hx, h1 s hs]
    rfl

/-- The parameters outside of the squares are smooth in the time. -/
theorem IsTameFamily.contDiffOn_param (h : IsTameFamily F δ)
    (R : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s) (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, param F r p.1 e p.2)) (Icc 0 1 ×ˢ univ) := by
  refine contDiffOn_fst.prodMk ?_
  rcases e with i | i
  · exact contDiffOn_snd
  · have h1 : ∀ k, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => cut F r p.1 i k)
        (Icc (0 : ℝ) 1 ×ˢ univ) := fun k =>
      (h.contDiffOn_cut R i k).comp contDiffOn_fst fun p hp => hp.1
    exact (h1 false).add (((contDiffOn_const.sub (h1 true)).sub (h1 false)).mul contDiffOn_snd)

/-- Along the curves of a family of ribbon graphs there are normals that are smooth in the time. -/
theorem exists_isNormal_family (h : IsTameFamily F δ) (R : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i k, cut F r s i k < min δ (1 / 2)) :
    ∃ n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ e, ContDiffOn ℝ ∞ (n e) (Icc 0 1 ×ˢ univ)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, IsNormal F r s fun e t => n e (s, t) := by
  have hc' := fun s hs i k => (hc s hs i k).trans_le (min_le_right δ (1 / 2))
  have hd := fun e => contDiffOn_deriv (h.contDiffOn_place e)
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have he : ∀ e, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, deriv (fun t => place F p.1 e t)
      (param F r p.1 e p.2) = speed F p.1 e (param F r p.1 e p.2) := fun e p hp =>
    ((h.isTame p.1 hp.1).hasDerivAt_place e (param_mem_Icc (hc' p.1 hp.1) e hp.2)).deriv
  have hm : ∀ e : Fin K.numLoops ⊕ Fin K.numEdges, MapsTo (fun p : ℝ × ℝ =>
      (p.1, param F r p.1 e p.2)) (Icc 0 1 ×ˢ univ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun e p hp => ⟨hp.1, mem_univ _⟩
  choose n hn using fun i => exists_normal_family
    (τ := fun p => deriv (fun t => place F p.1 (.inr i) t) (param F r p.1 (.inr i) p.2))
    (β := fun p => band F p.1 (.inr i) (param F r p.1 (.inr i) p.2))
    (((hd (.inr i)).comp (h.contDiffOn_param R (.inr i)) (hm _)).continuousOn.mono hsub)
    (((h.contDiffOn_band (.inr i)).comp (h.contDiffOn_param R (.inr i)) (hm _)).continuousOn.mono
      hsub)
    (fun p hp => (he _ p hp).symm ▸
      independent (R p.1 hp.1) _ (param_mem_Icc (hc' p.1 hp.1) _ hp.2)) (endNormal F i)
    fun s hs k => (he (.inr i) (s, level k) ⟨hs, level_mem k⟩).symm ▸
      det3_endNormal_pos (h.isTame s hs) (R s hs) (hc s hs) i k
  refine ⟨Sum.elim (fun i p => cross3 (deriv (fun t => place F p.1 (.inl i) t) p.2)
    (band F p.1 (.inl i) p.2)) n, ?_, fun s hs => ⟨?_, fun i t => ?_, ?_, fun i k => ?_⟩⟩
  · rintro (i | i)
    exacts [contDiffOn_cross3 (hd _) (h.contDiffOn_band _), (hn i).1.contDiffOn]
  · rintro (i | i)
    exacts [RibbonGraphB.ContDiff.cross3 (contDiff_infty_iff_deriv.1
      ((h.isTame s hs).contDiff_place _)).2 ((h.isTame s hs).contDiff_band _),
      (hn i).1.comp (contDiff_const.prodMk contDiff_id)]
  · have h1 : deriv (place F s (.inl i)) (t + 1) = deriv (place F s (.inl i)) t := by
      rw [← deriv_comp_add_const (place F s (.inl i)) 1 t]
      exact congrArg (deriv · t) (funext (periodic_place i))
    exact congrArg₂ cross3 h1 (periodic_band i t)
  · rintro (i | i) t ht
    · have h1 := RibbonGraphB.det3_cross3_pos (independent (R s hs) (.inl i) ht)
      have h2 := ((h.isTame s hs).hasDerivAt_place (.inl i) ht).deriv
      rw [← h2] at h1
      show 0 < det3 (speed F s (.inl i) t) _ _
      rw [← h2]
      exact h1
    · exact he (.inr i) (s, t) ⟨hs, ht⟩ ▸ (hn i).2.1 (s, t) ⟨hs, ht⟩
  · exact (hn i).2.2 k s

end Family

section Isotopy

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {K : Strands V (CouponColour V)} {F : K.Family} {δ r : ℝ}

/-- The family of ribbon graphs in the cube that is drawn by a family of curves. -/
def ribbonFamily (hr : ∀ s ∈ Icc (0 : ℝ) 1, IsFine F δ r s) (h : IsTameFamily F δ)
    (R : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s)
    {n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hn : ∀ e, ContDiffOn ℝ ∞ (n e) (Icc 0 1 ×ˢ univ))
    (hn' : ∀ s ∈ Icc (0 : ℝ) 1, IsNormal F r s fun e t => n e (s, t)) :
    Diagram.Family (lower (h.isTame 0 (level_mem false)) (R 0 (level_mem false)).isLevel_bottom)
      (upper (h.isTame 0 (level_mem false)) (R 0 (level_mem false)).isLevel_top) (Icc 0 1) where
  graph := strandGraph K
  colouring := strandColouring K
  strand ρ p := place F p.1 (finSumFinEquiv.symm ρ) (param F r p.1 (finSumFinEquiv.symm ρ) p.2)
  framing ρ := n (finSumFinEquiv.symm ρ)
  plaque c p := square F r p.1 c p.2
  strand_contDiffOn ρ := (h.contDiffOn_place _).comp (h.contDiffOn_param R _)
    fun p hp => ⟨hp.1, mem_univ _⟩
  framing_contDiffOn _ := hn _
  plaque_contDiffOn c := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => slabInv (-1) 1 (F.coupon c p.1))
        (Icc 0 1 ×ˢ univ) :=
      RibbonGraph.contDiff_slabInv.comp_contDiffOn
        ((h.contDiffOn_coupon c).comp contDiffOn_fst fun p hp => hp.1)
    exact h1.add (ContDiff.contDiffOn (by fun_prop))
  exists_diagram s hs := ⟨diagram (hr s hs) (h.isTame s hs) (R s hs) (hn' s hs), rfl⟩

/-- **Families of framed curves and isotopies of ribbon graphs.**  Let a family be tame: its curves
and the points of its coupons are smooth in the time, and at all times between `0` and `1` the
curves stay over the open square, run vertically near the two levels, and near the coupons run
straight in the plane that faces the viewer, with constant framings.  For the proofs the family is a
ribbon graph at all these times if and only if it draws an official isotopy of ribbon graphs in the
cube, whose coupons are small squares in place of points. -/
theorem forall_isRibbon_iff (hδ : 0 < δ) (h : IsTameFamily F δ) :
    (∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s) ↔
      ∃ (r : ℝ) (n : Fin K.numLoops ⊕ Fin K.numEdges → ℝ × ℝ → ℝ × ℝ × ℝ) (A B : Boundary V)
        (E : Diagram.Family A B (Icc (0 : ℝ) 1)),
        RibbonIsotopy.IsSmoothIsotopy (E.diagram 0 (left_mem_Icc.2 zero_le_one))
          (E.diagram 1 (right_mem_Icc.2 zero_le_one)) ∧
        ∀ s hs, IsDrawn F δ r s (fun e t => n e (s, t)) (E.diagram s hs) := by
  refine ⟨fun R => ?_, fun ⟨r, n, A, B, E, _, hE⟩ s hs => (hE s hs).isRibbon (h.isTame s hs)⟩
  obtain ⟨r, hr⟩ := (eventually_isFine isCompact_Icc hδ h.isTame R).exists
  obtain ⟨n, hn, hn'⟩ := exists_isNormal_family h R fun s hs => (hr s hs).cut_lt
  exact ⟨r, n, _, _, ribbonFamily hr h R hn hn',
    RibbonGraphB.Diagram.isDeformationStep_iff_exists_family.2 ⟨_, rfl, rfl⟩, fun s hs =>
      ⟨(hr s hs).pos, (hr s hs).cut_lt, (hn' s hs).det_pos, rfl⟩⟩

end Isotopy

end Published2.Links.StrandFamily
