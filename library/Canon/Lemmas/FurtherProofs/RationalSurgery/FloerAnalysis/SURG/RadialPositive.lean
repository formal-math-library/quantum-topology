/-
Non-negative triangle domains of a middle family on the radii of the cores, seen from outside the
half bands.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRadius

/-!
# Radial domains

Let the first corner of a triangle domain of the lower circles, a middle family and the cores lie
point by point on the radii of a generator of the knot's diagram, at heights of at most a half.
An extension of the domain over the middle family outside the half bands is then, at the far
points, a domain of the knot's diagram from that generator to the last corner.  By admissibility
those that vanish at a far point form no cycle, and those from a generator to itself vanish at all
far points.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsOutsideExtension`: the extensions.
* `FloerAnalysis.Surgery.WindingFrame.IsRadialDomain`: the domains considered.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsRadialDomain.exists_outside`: the domain outside.
* `FloerAnalysis.Surgery.WindingFrame.IsRadialDomain.eq_zero`: none to itself.
* `FloerAnalysis.Surgery.WindingFrame.not_transGen_self_of_radialDomains`: no cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {d : ℕ}

/-- An extension over `ξ` of a function `f` on the regions: outside the half bands, off the lower
circles and the cores, it is continuous and non-negative and is the value of `f` nearby. -/
def IsOutsideExtension (F : WindingFrame S d) (ξ : Fin d → Circle → S) (f g : S → ℤ) : Prop :=
  ContinuousOn g ((univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands) ∧
    ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      0 ≤ g u ∧ ∀ᶠ y in 𝓝 u,
        y ∈ (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core → f y = g u

variable [RiemannSurface S]

/-- *A radial domain*: a triangle domain of the lower circles, `ξ` and the cores to `v` whose
first corner lies point by point on the radii of the tuple `σ` of the cores, within the half
bands. -/
structure IsRadialDomain (F : WindingFrame S d) (ξ : Fin d → Circle → S) (σ : Fin d → Circle)
    (v : SymmetricProductSpace S d) (f : S → ℤ) : Prop where
  /-- The middle curves form a family. -/
  isCurveFamily : CurveFamily.IsCurveFamily ξ
  /-- They cross the lower circles. -/
  crosses : CurveFamily.Crosses F.lower ξ
  /-- The first corner is on the radii. -/
  domain : ∃ (τ : Fin d → Circle) (y : SymmetricProductSpace S d),
    (∀ j, ∃ r h : ℝ, |h| ≤ 1 / 2 ∧ F.core j (σ j) = F.band j (r, 0) ∧
      ξ j (τ j) = F.band j (r, h)) ∧
    HS.IsTriangleDomain F.lower ξ F.core (SymmetricProductSpace.mk fun j => ξ j (τ j)) y v f

variable {F : WindingFrame S d} {ξ : Fin d → Circle → S} {σ : Fin d → Circle}
  {v : SymmetricProductSpace S d} {f g : S → ℤ}
  {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (hfar : HS.IsFarData F.lower F.core Q K circ lo hi ch q) (hHK : Disjoint F.halfBands K)

include hfar hHK

omit [RiemannSurface S] in
/-- The far points are off the lower circles, the cores and the half bands. -/
theorem far_mem_outside {u : S} (hu : u ∈ Q) :
    u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands :=
  ⟨hfar.off hu, fun h' => disjoint_left.1 hHK h' (hfar.subset hu)⟩

namespace IsRadialDomain

variable (h : IsRadialDomain F ξ σ v f) (hg : IsOutsideExtension F ξ f g)

include h hg

/-- **The domain seen from the far points.**  The extension is constant on the regions outside,
and at the ends of the windows it passes as from `σ` to the last corner. -/
theorem exists_outside {ρ : Fin d → Circle}
    (hv : v = SymmetricProductSpace.mk fun j => F.core j (ρ j)) {par par' : Fin d → ℝ}
    (hpar : SymmetricProductSpace.mk (fun i => F.lower i (Circle.exp (par i))) =
      SymmetricProductSpace.mk fun j => F.core j (σ j))
    (hpar' : SymmetricProductSpace.mk (fun i => F.lower i (Circle.exp (par' i))) = v) :
    (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      ∀ u' ∈ connectedComponentIn
        ((univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands) u, g u' = g u) ∧
      ∀ p ∈ circleSet F.lower ∩ circleSet F.core,
        ∑ j : ZMod 4, (-1) ^ j.val * g (q p j) =
          HS.windowCount (lo p) (hi p) (par (circ p)) -
            HS.windowCount (lo p) (hi p) (par' (circ p)) := by
  obtain ⟨hgc, hg⟩ := hg
  obtain ⟨τ, y, hradial, hdom⟩ := h.domain
  have : T2Space S := F.isOfType.t2Space
  have hA : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_lower.isClosed_range i
  have hC : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_core.isClosed_range i
  have hB : IsClosed (circleSet ξ) :=
    isClosed_iUnion_of_finite fun i => h.isCurveFamily.isClosed_range i
  have hH := F.isClosed_halfBands
  set U := (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands with hU
  set T := (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core with hT
  have hUo : IsOpen U := (isOpen_univ.sdiff (hA.union hC)).sdiff hH
  have hgconst : ∀ u ∈ U, ∀ u' ∈ connectedComponentIn U u, g u' = g u := fun u hu u' hu' =>
    isPreconnected_connectedComponentIn.constant (hgc.mono (connectedComponentIn_subset _ _)) hu'
      (mem_connectedComponentIn hu)
  refine ⟨hgconst, fun p hp => ?_⟩
  obtain ⟨A, A', hA₁, hA₂, hjump⟩ := hdom.lower
  have hlow := F.isCurveFamily_lower
  set i := circ p
  have hend : ∀ θ, F.lower i (Circle.exp θ) ∈ K →
      F.lower i (Circle.exp θ) ∉ F.halfBands ∧ F.lower i (Circle.exp θ) ∉ circleSet F.core :=
    fun θ hθ => ⟨fun h' => disjoint_left.1 hHK h' hθ, fun h' => disjoint_left.1 hfar.disjoint hθ h'⟩
  -- the point of the first corner on this circle
  obtain ⟨j, hjA⟩ : ∃ j, F.lower i (Circle.exp (A i)) = ξ j (τ j) := by
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 hA₁.symm
    exact ⟨e i, congrFun he i⟩
  obtain ⟨r, ht, hht, hcore, hxi⟩ := hradial j
  rw [hxi] at hjA
  have hAH : F.lower i (Circle.exp (A i)) ∈ F.halfBands := by
    rw [hjA, F.band_mem_halfBands_iff (hht.trans_lt (by norm_num))]
    exact hht
  -- the jumps of the extension at the ends of the window
  have hedge : ∀ θ, F.lower i (Circle.exp θ) ∈ K →
      HasJump g (F.lower i) θ (crossCount θ (A i) (A' i)) := by
    intro θ hθ
    obtain ⟨hθH, hθC⟩ := hend θ hθ
    have hs : Circle.exp (A i) ≠ Circle.exp θ := fun e => hθH (e ▸ hAH)
    have hA'core : F.lower i (Circle.exp (A' i)) ∈ circleSet F.core := by
      obtain ⟨e, he⟩ := (mk_fibres _ _).1 (hA₂.trans hv).symm
      exact mem_iUnion.2 ⟨e i, ρ (e i), (congrFun he i).symm⟩
    have ht' : Circle.exp (A' i) ≠ Circle.exp θ := fun e => hθC (e ▸ hA'core)
    obtain ⟨V, hVo, hpV, hVc⟩ := exists_isOpen_arc hlow i θ (A := univ) univ_mem
    set W := V \ (circleSet F.core ∪ F.halfBands) with hW
    have hWo : IsOpen W := hVo.sdiff (hC.union hH)
    have hpW : F.lower i (Circle.exp θ) ∈ W := ⟨hpV, not_or.2 ⟨hθC, hθH⟩⟩
    have hWU : ∀ y ∈ W, y ∉ range (F.lower i) → y ∈ U := by
      rintro y ⟨hyV, hy⟩ hyr
      refine ⟨⟨mem_univ _, not_or.2 ⟨fun hyA => ?_, fun h' => hy (Or.inl h')⟩⟩,
        fun h' => hy (Or.inr h')⟩
      obtain ⟨i', u, rfl⟩ := mem_iUnion.1 hyA
      exact hyr ⟨u, by rw [(hVc i' u hyV).1]⟩
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hlow.injective i) (hlow.contMDiff i)
      (hlow.velocity_ne_zero i) (mem_chart_source ℂ (F.lower i (Circle.exp θ))) (f := g) (by
        filter_upwards [hWo.mem_nhds hpW] with y hy hyr
        have := hgc.continuousAt (hUo.mem_nhds (hWU y hy hyr))
        rwa [ContinuousAt, nhds_discrete ℤ, tendsto_pure] at this)
    -- a neighbouring angle off the middle family
    have hfin := finite_curves_inter hlow h.isCurveFamily
      h.crosses
    have hbad : ∀ᶠ φ in 𝓝[≠] θ, F.lower i (Circle.exp φ) ∉ circleSet ξ := by
      set Z := {u : Circle | F.lower i u ∈ circleSet ξ} \ {Circle.exp θ}
      have hZ : Z.Finite := ((hfin.preimage (hlow.injective i).injOn).subset fun u hu =>
        ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hu⟩).sdiff
      have hball : Metric.ball θ π ∈ 𝓝 θ := Metric.ball_mem_nhds θ Real.pi_pos
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball,
        mem_nhdsWithin_of_mem_nhds ((hZ.isClosed.isOpen_compl.preimage Circle.exp.continuous)
          |>.mem_nhds (show Circle.exp θ ∈ Zᶜ from fun hθZ => hθZ.2 rfl))] with φ hne hφ hφZ hmem
      refine hφZ ⟨hmem, fun e => hne ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (e : Circle.exp φ = Circle.exp θ)
      rw [Metric.mem_ball, Real.dist_eq, hm, add_sub_cancel_left, abs_mul,
        abs_of_pos Real.two_pi_pos] at hφ
      have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (m : ℝ)]
      have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      simpa [this] using hm
    have hcW : Continuous fun φ : ℝ => F.lower i (Circle.exp φ) :=
      (hlow.continuous i).comp Circle.exp.continuous
    obtain ⟨φ, hφB, ⟨hφn, -⟩, hφc, hφW⟩ := (hbad.and
      ((hn.filter_mono nhdsWithin_le_nhds).and
        (((eventually_crossCount_eq hs ht').filter_mono nhdsWithin_le_nhds).and
          (mem_nhdsWithin_of_mem_nhds (hcW.continuousAt.preimage_mem_nhds
            (hWo.mem_nhds hpW)))))).exists
    -- there the two functions agree off the circle
    have hW' : IsOpen (W \ circleSet ξ) := hWo.sdiff hB
    have heq : ∀ y ∈ W \ circleSet ξ, y ∉ range (F.lower i) → (f - g) y = 0 := by
      rintro y ⟨hy, hyB⟩ hyr
      have hyU := hWU y hy hyr
      have hyT : y ∈ T := ⟨⟨mem_univ _, not_or.2 ⟨fun h' => hyU.1.2 (Or.inl h'), hyB⟩⟩,
        fun h' => hyU.1.2 (Or.inr h')⟩
      simp [(hg y hyU).2.self_of_nhds hyT]
    have hφW' : F.lower i (Circle.exp φ) ∈ W \ circleSet ξ := ⟨hφW, hφB⟩
    obtain ⟨m, hm0, hm⟩ := exists_eventually_hasJump (hlow.injective i) (hlow.contMDiff i)
      (hlow.velocity_ne_zero i) (mem_chart_source ℂ (F.lower i (Circle.exp φ))) (f := f - g) (by
        filter_upwards [hW'.mem_nhds hφW'] with y hy hyr
        filter_upwards [(hW'.sdiff (hlow.isClosed_range i)).mem_nhds ⟨hy, hyr⟩] with z hz
        rw [heq y hy hyr, heq z hz.1 hz.2])
    obtain rfl := hm0 ((hW'.eventually_mem hφW').mono heq)
    have := ((hjump i φ (not_or.2 ⟨hφB, fun h' => hφW.2 (Or.inl h')⟩)).sub hφn).unique
      hm.self_of_nhds.1
    rw [← hφc, sub_eq_zero.1 this]
    exact hn.self_of_nhds.1
  have hpass : g (q p 0) - g (q p 3) = crossCount (hi p) (A i) (A' i) ∧
      g (q p 1) - g (q p 2) = crossCount (lo p) (A i) (A' i) :=
    hfar.passage _ hH hHK g hgconst p hp _ _ (hedge _ (hfar.ends p hp).2)
      (hedge _ (hfar.ends p hp).1)
  -- the first corner is in the windows of the point of the core on its radius
  have ht1 : |ht| < 1 := hht.trans_lt (by norm_num)
  have hlevel : r ∈ F.level j i :=
    ((F.isRadial j).mem_iff i (r, ht) ht1).1 (hjA ▸ mem_range_self _)
  have hpi : F.lower i (Circle.exp (par i)) = F.band j (r, 0) := by
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 hpar
    have e1 : F.core j (σ j) = F.lower (e j) (Circle.exp (par (e j))) := congrFun he j
    rw [hcore] at e1
    have : e j = i := by
      by_contra hne
      exact disjoint_left.1 (hlow.disjoint hne) ⟨_, rfl⟩
        (e1 ▸ ((F.isRadial j).mem_iff i (r, 0) (by simp)).2 hlevel)
    rw [← this, ← e1]
  set seg := (fun x => F.band j (r, x)) '' uIcc 0 ht with hseg
  have hsegr : seg ⊆ range (F.lower i) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ((F.isRadial j).mem_iff i (r, x) ?_).2 hlevel
    have := abs_sub_left_of_mem_uIcc hx
    simp only [sub_zero] at this
    exact this.trans_lt ht1
  have hsegH : seg ⊆ F.halfBands := by
    rintro _ ⟨x, hx, rfl⟩
    have := abs_sub_left_of_mem_uIcc hx
    simp only [sub_zero] at this
    exact (F.band_mem_halfBands_iff (this.trans_lt ht1)).2 (this.trans hht)
  have hP : IsPreconnected (F.lower i ⁻¹' seg) := by
    rw [
      ← ((hlow.continuous i).isClosedEmbedding (hlow.injective i)).isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hsegr]
    exact isPreconnected_uIcc.image _
      ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hwin : HS.windowCount (lo p) (hi p) (A i) = HS.windowCount (lo p) (hi p) (par i) := by
    refine windowCount_eq_of_isPreconnected hP
      (fun h' => (hend _ (hfar.ends p hp).1).1 (hsegH h'))
      (fun h' => (hend _ (hfar.ends p hp).2).1 (hsegH h')) ?_ ?_
    · exact ⟨ht, right_mem_uIcc, hjA.symm⟩
    · exact ⟨0, left_mem_uIcc, hpi.symm⟩
  rw [sum_neg_one_pow_val_mul fun j => g (q p j), ← hwin,
    HS.windowCount_eq_of_exp_eq (HS.exp_eq_of_mk_eq hlow (hpar'.trans hA₂.symm) i),
    ← HS.crossCount_sub_crossCount]
  omega

/-- **No domain outside.**  Back to its own generator, vanishing at a far point, in a diagram
admissible there, the extension vanishes at all far points. -/
theorem eq_zero (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hv : v = SymmetricProductSpace.mk fun j => F.core j (σ j)) {b : S} (hbQ : b ∈ Q)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {b}) (hb : g b = 0) {u : S} (hu : u ∈ Q) :
    g u = 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hA : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_lower.isClosed_range i
  have hC : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_core.isClosed_range i
  obtain ⟨par, hpar⟩ := F.exists_lowerAngles hσ
  obtain ⟨hgc, hsum⟩ := h.exists_outside hfar hHK hg hv hpar (hpar.trans hv.symm)
  obtain ⟨χ, hχ, hχnn, hχQ⟩ := HS.exists_isDomainBetween (G := Unit) (D := F.halfBands)
    (corner := fun _ _ => 0) (x := ()) (y := ()) (singleton_subset_iff.2 hbQ) hfar.off hfar.meets
    (hfar.join _ hHK) hfar.chart hfar.quarter hgc (by simpa using hb)
    (fun u hu => (hg.2 u (far_mem_outside hfar hHK hu)).1)
    fun p hp => by rw [hsum p hp, sub_self, sub_self]
  rw [← hχQ hu]
  exact hadm χ (hχ.isPeriodicDomain hA hC hfar.chart) hχnn u (hfar.off hu)

end IsRadialDomain

/-- **No cycle.**  In a diagram of the knot admissible at a far point, the pairs of different
generators joined by a radial domain with an extension that vanishes there form no cycle. -/
theorem not_transGen_self_of_radialDomains {b : S} (hbQ : b ∈ Q)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {b}) {G : Type*} {e : G → Fin d → Circle}
    (he : Injective e) (hcross : ∀ x, IsCrossingTuple (range ∘ F.lower) F.core (e x))
    {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ (ξ : Fin d → Circle → S) (f g : S → ℤ),
      IsRadialDomain F ξ (e x) (SymmetricProductSpace.mk fun j => F.core j (e y j)) f ∧
        IsOutsideExtension F ξ f g ∧ g b = 0)
    (x : G) : ¬ Relation.TransGen r x x := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hA : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_lower.isClosed_range i
  have hC : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_core.isClosed_range i
  choose par hpar using fun x => F.exists_lowerAngles (hcross x)
  refine HS.not_transGen_self_of_outside (D := F.halfBands) ⟨hA, hC⟩ hadm
    (singleton_subset_iff.2 hbQ) hfar.off hfar.meets (hfar.join _ hHK) hfar.chart
    (corner := fun x p => HS.windowCount (lo p) (hi p) (par x (circ p))) ?_ hfar.quarter
    (fun y z hyz => ?_) x
  · intro y z hyz
    have hmem : ∀ x i, F.lower i (Circle.exp (par x i)) ∈ circleSet F.core := fun x i => by
      obtain ⟨p, hp⟩ := (mk_fibres _ _).1 (hpar x).symm
      exact mem_iUnion.2 ⟨p i, e x (p i), (congrFun hp i).symm⟩
    have := congrArg (fun u : Fin d → Circle => SymmetricProductSpace.mk fun i => F.lower i (u i))
      (funext (HS.eq_of_windowCount_eq hfar F.isCurveFamily_lower (hmem y) (hmem z) hyz))
    rw [hpar, hpar] at this
    refine he ((isClosedEmbedding_mk_curves F.isCurveFamily_core).injective (a₁ := e y) (a₂ := e z)
      this)
  · obtain ⟨hne, ξ, f, g, hf, hg, hb⟩ := hr y z hyz
    obtain ⟨hgc, hsum⟩ := hf.exists_outside hfar hHK hg rfl (hpar y) (hpar z)
    exact ⟨hne, g, hgc, by simpa using hb,
      fun u hu => (hg.2 u (far_mem_outside hfar hHK hu)).1, hsum⟩

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
