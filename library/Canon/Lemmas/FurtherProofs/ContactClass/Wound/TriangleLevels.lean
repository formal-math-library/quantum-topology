/-
Lemmas only: the triangles of the wound family of a winding frame do not lower the level.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.SURG.WindingIdentity
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Labels
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Ladder

/-!
# The levels of the triangles

The labels of the three vertices of a triangle of the lower circles, the wound family and the cores
give the change of its domain across the core of the meridian.  The ladder gives the value above
the core.  So the value below it is the level of the last vertex less that of the first one, and
the level does not fall along triangles with a non-negative domain.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsGap.triangle_identity`: the change across the core.
* `FloerAnalysis.Surgery.WindingFrame.neg_baseTurns_le_coreGrading`: the levels.
* `FloerAnalysis.Surgery.WindingFrame.coreGrading_le_of_disc`: the same for discs of the lower
  circles and the cores.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {ε : ℝ}

omit [RiemannSurface S] in
/-- Near the core the radius of a gap is off the lower circles and the wound family. -/
theorem IsGap.notMem_near (hε : F.IsGap ε) (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc (-fallHeight n (rung ε 0)) (fallHeight n (rung ε 0))) :
    F.band F.μ (F.s₀ - 2 * π * ε, t) ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) := by
  obtain ⟨hτ, hv⟩ := fallHeight_spec (rung_mem_Ioo hε.1 hn hn.le)
  have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.2]⟩
  rintro (h | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hε.2 i _ ⟨le_rfl, by nlinarith [hε.1.1, Real.pi_pos]⟩
      (((F.isRadial F.μ).mem_iff i (_, t) ht1).1 hi)
  · obtain ⟨k, hk⟩ := exists_turns_of_mem_wound ht1 h
    have h0 := (bumpTurns_mem n t).1
    have h1 : bumpTurns n t ≤ ε / 2 := by
      rcases le_total t 0 with h | h
      · rw [bumpTurns_of_nonpos n h]
        linarith [hε.1.1]
      · exact ((strictMonoOn_bumpTurns hn).monotoneOn ⟨h, by linarith [ht.2, hτ.2]⟩
          (Ioo_subset_Icc_self hτ) ht.2).trans_eq hv
    rw [hk] at h0 h1
    have h2 : (-1 : ℝ) < k := by linarith [hε.1.2]
    have h3 : (k : ℝ) < 0 := by linarith [hε.1.1]
    have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
    have h3' : k < 0 := by exact_mod_cast h3
    omega

/-- **Across the core of the meridian.**  On the radius of a gap a function on the regions changes
there by its jump. -/
theorem IsGap.sub_eq_of_core (hε : F.IsGap ε) (hn : 0 < n) {g : S → ℤ} (hg : ContinuousOn g
      (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ) {N : ℤ}
    (hN : HasJump g (F.core F.μ) (F.s₀ - 2 * π * ε) N) :
    g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε 0))) -
      g (F.band F.μ (F.s₀ - 2 * π * ε, -fallHeight n (rung ε 0))) = N := by
  set C := circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core
  set q := F.s₀ - 2 * π * ε
  set τ := fallHeight n (rung ε 0)
  obtain ⟨hτ, hv⟩ : τ ∈ Ioo 0 (1 / 2) ∧ bumpTurns n τ = rung ε 0 :=
    fallHeight_spec (rung_mem_Ioo hε.1 hn hn.le)
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hBc : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite F.isCurveFamily_core.isClosed_range
  have hWc : IsClosed (circleSet (F.wound (bumpShift n))) :=
    isClosed_iUnion_of_finite hw.isClosed_range
  have hseg := fun t ht => hε.notMem_near hn (t := t) ht
  set p := F.band F.μ (q, 0)
  have hpt : F.core F.μ (Circle.exp q) = p := F.core_exp _ _
  have hd : HasDerivAt (fun t : ℝ => chartAt ℂ p (F.band F.μ (q, t)))
      (Isotopy.bandDeriv (F.band F.μ) (q, 0) (0, 1)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (q, 0)).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) q).prodMk (hasDerivAt_id (0 : ℝ)))
  have hsgn : 0 < (conj (coordVelocity (F.core F.μ) p (Circle.exp q)) *
      Isotopy.bandDeriv (F.band F.μ) (q, 0) (0, 1)).im := by
    have hv : coordVelocity (F.core F.μ) p (Circle.exp q) =
        Isotopy.bandDeriv (F.band F.μ) (q, 0) (1, 0) := by
      have h := F.velocity_graph F.μ (h := 0) contDiff_const (fun _ => rfl)
        (fun _ => abs_zero.trans_lt one_pos) q
      rw [← hpt, show coordVelocity (F.core F.μ) (F.core F.μ (Circle.exp q)) (Circle.exp q) =
        velocity (F.core F.μ) (Circle.exp q) from tangentCoordChange_self (mem_extChartAt_source _)]
      simpa [core] using h
    have h := F.band_pos F.μ (q, 0) (by simp)
    rw [hv, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [signedArea] at h
    calc (0 : ℝ) < _ := h
      _ = _ := by rw [neg_mul, ← sub_eq_add_neg]; rfl
  have hoth : p ∉ ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (F.core j) := by
    intro h
    obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    exact hj (F.band_disjoint j F.μ (s, 0) (q, 0) (by simp) (by simp) (hs.symm.trans hu))
  refine (HS.sub_eq_of_crossing_path ((hAc.union hWc).union hBc)
    (fun u hu v hv => eq_of_continuousOn_of_isPreconnected hg isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hv (mem_connectedComponentIn hu))
    (F.isCurveFamily_core.injective F.μ) (F.isCurveFamily_core.contMDiff F.μ)
    (F.isCurveFamily_core.velocity_ne_zero F.μ) hN ?_ (x₀ := p) (hpt ▸ mem_chart_source ℂ _)
    (τ := τ) (σ := fun t => F.band F.μ (q, t)) hτ.1
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn hpt.symm
    (fun t ht h0 h => ?_) hd).1 hsgn
  · rw [hpt]
    filter_upwards [((hAc.union hWc).union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      F.isCurveFamily_core.isClosed_range j)).isOpen_compl.mem_nhds
        (fun h => h.elim (hseg 0 ⟨by linarith [hτ.1], hτ.1.le⟩) hoth)] with y hy hyC
    rcases hyC with h | h
    · exact absurd (Or.inl h) hy
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)) hy
  · exact h.elim (hseg t ht) (F.band_notMem_core (p := (q, t))
      (abs_lt.2 ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.2]⟩) h0)

variable [Nonempty S] {Hb H : Fin d → ℝ → ℝ} {σ : Fin d → Circle} {k : ℕ}
  {x v : SymmetricProductSpace S d}

/-- **The triangle identity.**  A triangle from a generator over `σ` after `k` full turns by the
distinguished point to `v` changes across the core of the meridian, on the radius of a gap, by
`k + 1` and the level of `σ` less that of `v`. -/
theorem IsGap.triangle_identity (hε : F.IsGap ε) (hn : 0 < n)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {t : ℝ}
    (ht : |t| < 1) (hk : bumpTurns n t = F.turnsAt (σ F.μ) k)
    (hx : x = SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (update σ F.μ (Circle.exp t) j))
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
      (torus (range ∘ F.core)) x (F.woundTheta (bumpShift n)) v} {g : S → ℤ}
    (hg : HS.IsTriangleDomain F.lower (F.wound (bumpShift n)) F.core x
      (F.woundTheta (bumpShift n)) v g)
    (hg' : HS.IsTriangleMultiplicities F.lower (F.wound (bumpShift n)) F.core ψ g) :
    g (F.band F.μ (F.s₀ - 2 * π * ε, fallHeight n (rung ε 0))) -
      g (F.band F.μ (F.s₀ - 2 * π * ε, -fallHeight n (rung ε 0))) =
        k + 1 - baseTurns F.s₀ F.μ Hb σ - F.coreGrading Hb v := by
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨u, hu⟩ := u
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hl := F.isCurveFamily_lower
  have hγ := F.isCurveFamily_wound (isShift_bumpShift n)
  have hβ := F.isCurveFamily_core
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := exists_woundLifts hM n
  obtain ⟨hτ, -⟩ := fallHeight_spec (rung_mem_Ioo hε.1 hn hn.le)
  have hcore : F.core F.μ (Circle.exp (F.s₀ - 2 * π * ε)) ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) := by
    rw [F.core_exp]
    exact hε.notMem_near hn ⟨by linarith [hτ.1], hτ.1.le⟩
  obtain ⟨r, r', -, -, hr⟩ := hg.third
  have hj := hr F.μ _ hcore
  have hc := hg.const
  rw [regions_eq_compl] at hc
  rw [hε.sub_eq_of_core hn (continuousOn_of_forall_connectedComponentIn
    (((isClosed_iUnion_of_finite hl.isClosed_range).union (isClosed_iUnion_of_finite
      hγ.isClosed_range)).union (isClosed_iUnion_of_finite hβ.isClosed_range)).isOpen_compl hc) hj]
  have key := triangle_label_identity hl hγ hβ hu (fun w h1 h2 h3 => hg'.hasWindingAt w
      (fun i h => h1 (mem_iUnion.2 ⟨i, h⟩)) (fun i h => h2 (mem_iUnion.2 ⟨i, h⟩))
      fun i h => h3 (mem_iUnion.2 ⟨i, h⟩)) F.map_lower hHw.isLift hM.isLift
    (nb := 0) (fun j θ => by simp [hHw.periodic j θ]) (fun j s => hM.add_two_pi j s 0) 0
    (fun _ => F.s₀ - 2 * π * ε) 0 (fun _ => crossCount (F.s₀ - 2 * π * ε) (r F.μ) (r' F.μ))
    (fun _ h => absurd rfl h)
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact ⟨fun h => hcore (Or.inl (mem_iUnion.2 ⟨l, h⟩)),
          fun h => hcore (Or.inr (mem_iUnion.2 ⟨l, h⟩))⟩
      · exact absurd (if_neg hne) hj')
    (fun _ h => absurd rfl h)
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (if_neg hne) hj')
  have e0 : (fun j => cutLift (Hw j) ((0 : Fin d → ℤ) j) ((0 : Fin d → ℝ) j)) = Hw :=
    funext fun j => funext fun θ => cutLift_zero _ _ _
  rw [e0, hHw.pointSum_theta hM hε, hε.pointSum_core hM hv, hx, hHw.pointSum_eq hM hσ ht hk] at key
  simp only [coreDegree, ite_mul, one_mul, zero_mul, Int.cast_ite, Int.cast_zero, Pi.zero_apply,
    add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have hR : ((crossCount (F.s₀ - 2 * π * ε) (r F.μ) (r' F.μ) : ℤ) : ℝ) =
      ((k + 1 - baseTurns F.s₀ F.μ Hb σ - F.coreGrading Hb v : ℤ) : ℝ) := by
    push_cast at key ⊢
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  exact_mod_cast hR

/-- **Triangles do not lower the level.**  Let a triangle with a non-negative domain lead from the
generator over `σ` on the falling longitude by the distinguished point to `v`.  If its domain
vanishes before the last turn of the returning longitude, the level of `v` is at least that of
`σ`. -/
theorem neg_baseTurns_le_coreGrading (hn : 3 ≤ n) (hk : k + 1 < n)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hx : x = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
      (torus (range ∘ F.core)) x (F.woundTheta (bumpShift n)) v} {g : S → ℤ}
    (hg : HS.IsTriangleDomain F.lower (F.wound (bumpShift n)) F.core x
      (F.woundTheta (bumpShift n)) v g)
    (hg' : HS.IsTriangleMultiplicities F.lower (F.wound (bumpShift n)) F.core ψ g)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core,
      0 ≤ g p) (h0 : g (F.bumpPoint n 1) = 0) :
    -baseTurns F.s₀ F.μ Hb σ ≤ F.coreGrading Hb v := by
  obtain ⟨ε, hε⟩ := F.exists_isGap
  obtain ⟨p, hp⟩ := id hσ
  obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) (by omega : k < n))
  obtain ⟨hτ, -⟩ := fallHeight_spec (rung_mem_Ioo hε.1 (by omega : 0 < n) (Nat.zero_le n))
  have hE : F.IsEdgeDomain n (F.fallTuple n σ k) (fun j => Circle.exp (F.thetaAngle j)) g :=
    isEdgeDomain_of_isTriangleDomain hx rfl hg hpos
  obtain ⟨N, a, a', ha, l1, l2, l3, l4⟩ := hE.exists_ladder (by omega) hε
    (hε.isPassed_fallTuple hσ (by omega)) (r' := 0) (s' := n) (by
      simpa [thetaAngle] using isPassed_one hε.1 n)
  have p0 := l2 0 (by omega)
  have p3 := l2 3 (by omega)
  rw [l4 1 (by omega)] at h0
  obtain rfl : N = 0 := by omega
  rw [mul_zero] at l3
  have key := hε.triangle_identity (by omega) hW hσ (abs_lt.2 ⟨by linarith [h1.1],
    by linarith [h1.2]⟩) h2 hx hv hg hg'
  have hlow := hpos (F.band F.μ (F.s₀ - 2 * π * ε, -fallHeight n (rung ε 0))) (by
    rintro (h | h)
    · exact hε.notMem_near (by omega) ⟨le_rfl, by linarith [hτ.1]⟩ h
    · exact F.band_notMem_core (p := (_, -fallHeight n (rung ε 0)))
        (abs_lt.2 ⟨by dsimp only; linarith [hτ.2], by dsimp only; linarith [hτ.1]⟩)
        (neg_ne_zero.2 hτ.1.ne') h)
  omega

/-- **Discs do not lower the level.**  Let a disc of the lower circles and the cores have a
non-negative domain that vanishes above the core of the meridian on the radius of the longitude.
The level of its end is at least that of its start. -/
theorem coreGrading_le_of_disc
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x v} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.core) ψ g)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet F.core, 0 ≤ g p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h0 : g (F.band F.μ (F.s₀, t)) = 0) : F.coreGrading Hb x ≤ F.coreGrading Hb v := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have key := F.sub_eq_of_core_disc hW hx hv hg
  have hU : F.band F.μ ∘ Prod.mk F.s₀ '' Ioo 0 1 ⊆ (circleSet F.lower ∪ circleSet F.core)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    exact fun h => h.elim (F.notMem_lower hr1) (F.notMem_core hr1 hr.1.ne')
  have hz : g F.zPoint = 0 := by
    rw [← h0]
    exact hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
      F.isCurveFamily_core.isClosed_range (hU ⟨t, ht, rfl⟩) ((isPreconnected_Ioo.image _
        ((F.isBand F.μ).contMDiff.continuous.comp (Continuous.prodMk_right _)).continuousOn
          ).subset_connectedComponentIn ⟨t, ht, rfl⟩ hU ⟨1 / 4, by norm_num, rfl⟩)
  have hw := hpos F.wPoint fun h => h.elim (F.notMem_lower (by norm_num))
    (F.notMem_core (by norm_num) (by norm_num))
  omega

end FloerAnalysis.Surgery.WindingFrame

end
