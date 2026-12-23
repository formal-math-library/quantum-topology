/-
Lemmas only: the triangles from the falling longitude have no cycle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.RadialPositive
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Admissible
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Ladder

/-!
# The order of the generators

The domain of a triangle from the falling longitude by the distinguished point that vanishes before
the last turn of the returning longitude does not jump across the longitude after its falling part.
So outside the half bands it is the domain of a disc of the lower circles and the cores, from the
generator below its first vertex to the last one.  If that diagram is admissible there, the
different generators joined in this way form no cycle.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsEdgeDomain.hasJump_zero`: no jump.
* `FloerAnalysis.Surgery.WindingFrame.exists_isOutsideExtension`: the domain outside.
* `FloerAnalysis.Surgery.WindingFrame.not_transGen_self_of_fall`: no cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {n k : ℕ}

variable (F) in
/-- Between the turns of the returning part the wound longitude passes the radius of the longitude
off the lower circles and the cores. -/
theorem wound_returnHeight_notMem (hk : k + 1 < n) :
    F.wound (bumpShift n) F.μ (Circle.exp (returnHeight n (k + 1))) ∉
      circleSet F.lower ∪ circleSet F.core := by
  have hkn : (k : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hk
  obtain ⟨ht, hv⟩ := returnHeight_spec (n := n) (v := k + 1) ⟨by positivity, by linarith⟩
  have ht1 : |returnHeight n (k + 1)| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [F.wound_self_exp _ ht1, bumpShift, hv, show F.s₀ + -(2 * π * ((k : ℝ) + 1)) =
    F.s₀ + ((-(k + 1) : ℤ) : ℝ) * (2 * π) by push_cast; ring, (F.isBand _).periodic_int]
  exact fun h => h.elim (F.notMem_lower ht1) (F.notMem_core ht1 (by linarith [ht.1]))

/-- Above the core admissibility does not depend on the height on the radius of the longitude. -/
theorem isAdmissibleDiagram_radius {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, t)}) :
    IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, t')} := by
  refine fun φ hφ => h φ ⟨hφ.1, ?_, hφ.2.2⟩
  rintro _ rfl
  rw [← hφ.2.1 _ rfl]
  have hU : F.band F.μ ∘ Prod.mk F.s₀ '' Ioo 0 1 ⊆
      univ \ (circleSet F.lower ∪ circleSet F.core) := by
    rintro _ ⟨r, hr, rfl⟩
    have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    exact ⟨mem_univ _, fun h => h.elim (F.notMem_lower hr1) (F.notMem_core hr1 hr.1.ne')⟩
  exact hφ.1 _ (hU ⟨t', ht', rfl⟩) _ ((isPreconnected_Ioo.image _
    ((F.isBand F.μ).contMDiff.continuous.comp (Continuous.prodMk_right _)).continuousOn
      ).subset_connectedComponentIn ⟨t', ht', rfl⟩ hU ⟨t, ht, rfl⟩)

variable [RiemannSurface S] {σ : Fin d → Circle} {g : S → ℤ}

/-- **No jump beyond the falling part.**  A non-negative function with the jumps of an edge from the
falling longitude to the distinguished point that vanishes before the last turn of the returning
longitude does not jump across the longitude after its falling part. -/
theorem IsEdgeDomain.hasJump_zero (hn : 3 ≤ n) (hk : k < n)
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hg : F.IsEdgeDomain n (F.fallTuple n σ k) (fun j => Circle.exp (F.thetaAngle j)) g)
    (h0 : g (F.bumpPoint n 1) = 0) {θ : ℝ} (hθ : θ ∈ Ico (1 / 2) (2 * π))
    (hoff : F.wound (bumpShift n) F.μ (Circle.exp θ) ∉ circleSet F.lower ∪ circleSet F.core) :
    HasJump g (F.wound (bumpShift n) F.μ) θ 0 := by
  obtain ⟨p, hp⟩ := hσ
  obtain ⟨ht, -⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  set t := fallHeight n (F.turnsAt (σ F.μ) k) with htd
  have hπ := Real.pi_gt_three
  obtain ⟨s, s', hs, hs', hjump⟩ := hg.edge
  have hemb := isClosedEmbedding_mk_curves (F.isCurveFamily_wound (isShift_bumpShift n))
  have e : Circle.exp (s F.μ) = Circle.exp 0 := by
    have := congrFun (hemb.injective (a₁ := fun j => Circle.exp (s j)) hs) F.μ
    simpa [thetaAngle] using this
  have e' : Circle.exp (s' F.μ) = Circle.exp t := by
    have := congrFun (hemb.injective (a₁ := fun j => Circle.exp (s' j)) hs') F.μ
    simpa [fallTuple] using this
  obtain ⟨N, hN⟩ := exists_crossCount_eq e e' ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, by linarith [ht.2]⟩
  have hN' : ∀ θ ∈ Ico (1 / 2) (2 * π), F.wound (bumpShift n) F.μ (Circle.exp θ) ∉
      circleSet F.lower ∪ circleSet F.core → HasJump g (F.wound (bumpShift n) F.μ) θ N := by
    intro θ hθ hoff
    have h := hjump F.μ θ hoff
    rwa [hN θ ⟨by linarith [hθ.1], hθ.2⟩, if_neg (by linarith [hθ.1, ht.2]),
      if_neg (by linarith [hθ.1]), add_zero, sub_zero] at h
  have hstep : ∀ k, k + 1 < n → g (F.bumpPoint n k) - g (F.bumpPoint n (k + 1)) = N := by
    intro k hk
    have hkn : (k : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hk
    obtain ⟨ht, -⟩ := returnHeight_spec (n := n) (v := k + 1) ⟨by positivity, by linarith⟩
    exact F.sub_eq_of_bumpPoint hk hg.continuousOn (hN' _ ⟨ht.1.le, by linarith [ht.2]⟩
      (F.wound_returnHeight_notMem hk))
  have h1 := hstep 0 (by omega)
  have h2 := hstep 1 (by omega)
  have p0 := hg.nonneg _ (F.bumpPoint_notMem (n := n) (j := 0) (by omega))
  have p2 := hg.nonneg _ (F.bumpPoint_notMem (n := n) (j := 2) (by omega))
  obtain rfl : N = 0 := by
    norm_num at h1 h2
    omega
  exact hN' θ hθ hoff

omit [RiemannSurface S] in
/-- A point of the wound family outside the half bands is on the longitude after its falling
part. -/
theorem exists_angle_of_mem_wound {x : S} (hx : x ∈ circleSet (F.wound (bumpShift n)))
    (hH : x ∉ F.halfBands) :
    ∃ θ ∈ Ico (1 / 2) (2 * π), x = F.wound (bumpShift n) F.μ (Circle.exp θ) := by
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  have hj : j = F.μ := by
    by_contra hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hs := translateHeight_spec.2.2 s
    rw [F.wound_exp _ hj, F.band_mem_halfBands_iff (hs.trans_lt (by norm_num))] at hH
    exact hH (hs.trans (by norm_num))
  subst hj
  obtain ⟨r, rfl⟩ := Circle.exp_surjective u
  obtain ⟨θ, hθ, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos r
  rw [he] at hH ⊢
  refine ⟨θ, ⟨?_, hθ.2⟩, rfl⟩
  by_contra! hlt
  rw [F.wound_self_exp _ (abs_lt.2 ⟨by linarith [hθ.1], by linarith⟩), F.band_mem_halfBands_iff
    (p := (_, θ)) (abs_lt.2 ⟨by linarith [hθ.1], by linarith⟩)] at hH
  exact hH (abs_le.2 ⟨by linarith [hθ.1], hlt.le⟩)

section Triangles

variable {v : SymmetricProductSpace S d} (hn : 3 ≤ n) (hk : k + 1 < n)
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
  (hg : HS.IsTriangleDomain F.lower (F.wound (bumpShift n)) F.core
    (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
    (F.woundTheta (bumpShift n)) v g)
  (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core, 0 ≤ g p)
  (h0 : g (F.bumpPoint n 1) = 0)
include hn hk hσ hg hpos h0

/-- **The domain outside the half bands.**  It extends over the longitude and vanishes above the
core of the meridian. -/
theorem exists_isOutsideExtension : IsRadialDomain F (F.wound (bumpShift n)) σ v g ∧
    ∃ g' : S → ℤ, IsOutsideExtension F (F.wound (bumpShift n)) g g' ∧
      g' (F.band F.μ (F.s₀, 3 / 4)) = 0 := by
  have hE : F.IsEdgeDomain n (F.fallTuple n σ k) (fun j => Circle.exp (F.thetaAngle j)) g :=
    isEdgeDomain_of_isTriangleDomain rfl rfl hg hpos
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  obtain ⟨g', hg'⟩ := F.exists_extension_of_noJump hw hg
    (fun u hu => hpos u (by rwa [regions_eq_compl] at hu)) fun u hu hub => by
      obtain ⟨θ, hθ, rfl⟩ := exists_angle_of_mem_wound hub hu.2
      exact ⟨_, θ, rfl, hE.hasJump_zero hn (by omega) hσ h0 hθ hu.1.2⟩
  refine ⟨⟨hw, (F.isWoundProfile_bumpShift n).crosses_lower, _, _, fun j => ?_, hg⟩, g', hg', ?_⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨p, hp⟩ := hσ
      obtain ⟨ht, hv⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) (by omega : k < n))
      refine ⟨coreLevel F.s₀ (σ F.μ), fallHeight n (F.turnsAt (σ F.μ) k),
        abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩, ?_, ?_⟩
      · rw [← F.core_exp, exp_coreLevel]
      · rw [fallTuple, update_self, F.wound_self_exp _ (abs_lt.2 ⟨by linarith [ht.1],
          by linarith [ht.2]⟩), bumpShift, hv, ← sub_eq_add_neg, F.sub_turnsAt,
          show coreLevel F.s₀ (σ F.μ) - k * (2 * π) =
            coreLevel F.s₀ (σ F.μ) + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          (F.isBand _).periodic_int]
    · obtain ⟨s, hs⟩ := Circle.exp_surjective (σ j)
      refine ⟨s, translateHeight s, (translateHeight_spec.2.2 s).trans (by norm_num), ?_, ?_⟩
      · rw [← hs, F.core_exp]
      · rw [fallTuple, update_of_ne hj, ← hs, F.wound_exp _ hj]
  · obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
    have hU : ∀ t ∈ uIcc (returnHeight n ((1 : ℕ) + 1 / 2)) (3 / 4), F.band F.μ (F.s₀, t) ∈
        (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands := by
      intro t h
      have h1 : t ∈ Ioo (1 / 2 : ℝ) (7 / 8) :=
        ordConnected_Ioo.uIcc_subset ht ⟨by norm_num, by norm_num⟩ h
      have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      refine ⟨⟨mem_univ _, fun h => h.elim (F.notMem_lower ht1)
        (F.notMem_core ht1 (by linarith [h1.1]))⟩, fun h => ?_⟩
      rw [F.band_mem_halfBands_iff (p := (_, t)) ht1, abs_of_pos (by linarith [h1.1])] at h
      exact h1.1.not_ge h
    have e := eq_of_continuousOn_of_isPreconnected hg'.1 (isPreconnected_uIcc.image _
      (((F.isBand F.μ).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn))
      (by rintro _ ⟨x, hx, rfl⟩; exact hU x hx) ⟨_, left_mem_uIcc, rfl⟩ ⟨_, right_mem_uIcc, rfl⟩
    refine e.symm.trans (Eq.trans (Eq.symm ((hg'.2 _ (hU _ left_mem_uIcc)).2.self_of_nhds ?_)) h0)
    rw [regions_eq_compl]
    exact F.bumpPoint_notMem (by omega)

end Triangles

/-- **No cycle.**  Let the lower circles and the cores be admissible above the core of the meridian,
with far data beside the half bands.  The pairs of different generators joined by a triangle from
the falling longitude by the distinguished point, with a non-negative domain that vanishes before
the last turn of the returning longitude, form no cycle. -/
theorem not_transGen_self_of_fall {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K circ lo hi ch q) (hHK : Disjoint F.halfBands K)
    (hQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hn : 3 ≤ n) (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1})
    {G : Type*} {e : G → Fin d → Circle} (he : Injective e)
    (hcross : ∀ x, IsCrossingTuple (range ∘ F.lower) F.core (e x)) {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ (k : ℕ) (g : S → ℤ), k + 1 < n ∧
      HS.IsTriangleDomain F.lower (F.wound (bumpShift n)) F.core
        (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n (e x) k j))
        (F.woundTheta (bumpShift n)) (SymmetricProductSpace.mk fun j => F.core j (e y j)) g ∧
      (∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core, 0 ≤ g p) ∧
      g (F.bumpPoint n 1) = 0) (x : G) : ¬ Relation.TransGen r x x := by
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  refine not_transGen_self_of_radialDomains hfar hHK hQ (isAdmissibleDiagram_radius
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num) hadm) he hcross (fun x y h => ?_) x
  obtain ⟨hne, k, g, hk, hg, hpos, h0⟩ := hr x y h
  obtain ⟨hrad, g', hg', hb⟩ := exists_isOutsideExtension hn hk (hcross x) hg hpos h0
  exact ⟨hne, _, g, g', hrad, hg', hb⟩

end FloerAnalysis.Surgery.WindingFrame

end
