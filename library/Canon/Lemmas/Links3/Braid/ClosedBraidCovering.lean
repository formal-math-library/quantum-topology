/-
Closed braids are the curves in the solid torus that cover the circle.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Published3.Braid.ClosedBraid
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Closed braids as coverings of the circle

The points of a closed braid on `n` strands form a smooth curve in the solid torus `S¹ × ℂ`, and the
projection to the circle makes this curve a covering of the circle with `n` sheets.  Conversely, the
sheets of such a curve over the line of angles are the strands of a closed braid.

## Main results

* `Published3.ClosedBraid.isCoveringMap_fst`, `Published3.ClosedBraid.exists_isEmbeddedSubmanifold`:
  the points of a closed braid are a smooth curve that covers the circle.
* `Published3.ClosedBraid.exists_range_point_eq`: a smooth curve that covers the circle consists of
  the points of a closed braid.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.ClosedBraid

variable {n : ℕ}

/-- The place in the solid torus `S¹ × ℂ` of the `k`-th point of a closed braid at the angle `s`. -/
def point (B : ClosedBraid n) (p : Fin n × ℝ) : Circle × ℂ :=
  (Circle.exp p.2, B.strand p.1 p.2)

theorem continuous_point (B : ClosedBraid n) : Continuous B.point :=
  continuous_prod_of_discrete_left.2 fun k =>
    Circle.exp.continuous.prodMk (B.contDiff_strand k).continuous

/-- The points of a closed braid over the angle `s` are those of its strands at this angle. -/
theorem mem_range_point_iff (B : ClosedBraid n) {s : ℝ} {w : ℂ} :
    (Circle.exp s, w) ∈ range B.point ↔ ∃ k, B.strand k s = w := by
  constructor
  · rintro ⟨⟨k, t⟩, h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h1
    have hp : Periodic (fun s => range fun k => B.strand k s) (2 * Real.pi) := fun s => by
      simp only [B.strand_add_two_pi]
      exact B.perm.surjective.range_comp fun k => B.strand k s
    exact (hp.int_mul m s).subset ⟨k, h2⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k, s), rfl⟩

/-- A closed braid on `n` strands has `n` points over every point of the circle. -/
theorem encard_range_point (B : ClosedBraid n) (z : Circle) :
    {w | (z, w) ∈ range B.point}.encard = n := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have h : {w | (Circle.exp s, w) ∈ range B.point} = range fun k => B.strand k s :=
    Set.ext fun w => B.mem_range_point_iff
  rw [h, ← image_univ, (B.injective_strand s).encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

/-- The projection of a closed braid to the circle is a local homeomorphism. -/
theorem isLocalHomeomorph_fst (B : ClosedBraid n) :
    IsLocalHomeomorph fun p : range B.point => p.1.1 := by
  have hc : Continuous fun p : range B.point => p.1.1 := by fun_prop
  have ho : IsOpenMap fun p : range B.point => p.1.1 := fun V hV => by
    have h1 := Circle.isCoveringMap_exp.isOpenMap _
      (isOpenMap_snd _ (hV.preimage (B.continuous_point.codRestrict mem_range_self)))
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨⟨_, ⟨k, s⟩, rfl⟩, hp, rfl⟩
      exact ⟨s, ⟨(k, s), hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨k, s⟩, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, rfl⟩
  -- near a point of one strand there are no points of the other strands
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 ?_
  rintro ⟨_, ⟨k₀, s₀⟩, rfl⟩
  have h1 : ∀ᶠ q : ℝ × ℂ in 𝓝 (s₀, B.strand k₀ s₀), ∀ k, k ≠ k₀ → B.strand k q.1 ≠ q.2 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = k₀
    · exact .of_forall fun _ h => absurd hk h
    · have h2 : Continuous fun q : ℝ × ℂ => B.strand k q.1 :=
        (B.contDiff_strand k).continuous.comp continuous_fst
      filter_upwards [(isOpen_ne_fun h2 continuous_snd).mem_nhds fun h =>
        hk (B.injective_strand s₀ h)] with q hq _ using hq
  obtain ⟨I, hI, O, hO, hIO⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨I', hI', hIo, hsI⟩ := mem_nhds_iff.1 hI
  obtain ⟨O', hO', hOo, hwO⟩ := mem_nhds_iff.1 hO
  have hU : IsOpen {p : range B.point | p.1.1 ∈ Circle.exp '' I' ∧ p.1.2 ∈ O'} :=
    ((Circle.isCoveringMap_exp.isOpenMap _ hIo).preimage hc).inter (hOo.preimage (by fun_prop))
  refine ⟨_, hU.mem_nhds ⟨⟨s₀, hsI, rfl⟩, hwO⟩, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.domRestrict hU)⟩
  rintro ⟨⟨⟨z, w⟩, hp⟩, ⟨s, hs, hsz⟩, hw⟩ ⟨⟨⟨z', w'⟩, hp'⟩, _, hw'⟩ h
  have hz : z = z' := h
  have hsz : Circle.exp s = z := hsz
  subst hz hsz
  obtain ⟨k, rfl⟩ := B.mem_range_point_iff.1 hp
  obtain ⟨k', rfl⟩ := B.mem_range_point_iff.1 hp'
  have hk : ∀ j, B.strand j s ∈ O' → j = k₀ := fun j hj => by_contra fun hne =>
    hIO (Set.mk_mem_prod (hI' hs) (hO' hj)) j hne rfl
  obtain rfl := (hk k hw).trans (hk k' hw').symm
  rfl

/-- The points of a closed braid form a compact curve. -/
theorem isCompact_range_point (B : ClosedBraid n) : IsCompact (range B.point) := by
  have h : range B.point = B.point '' (univ ×ˢ Icc 0 (0 + 2 * Real.pi)) := by
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨⟨k, s⟩, rfl⟩
    obtain ⟨t, ht, hst⟩ := Circle.periodic_exp.exists_mem_Ico (by positivity) s 0
    obtain ⟨j, hj⟩ := B.mem_range_point_iff.1 (show (Circle.exp t, B.strand k s) ∈ range B.point from
      ⟨(k, s), Prod.ext hst rfl⟩)
    exact ⟨(j, t), ⟨trivial, Ico_subset_Icc_self ht⟩, Prod.ext hst.symm hj⟩
  rw [h]
  exact (isCompact_univ.prod isCompact_Icc).image B.continuous_point

/-- The projection of a closed braid to the circle is a covering. -/
theorem isCoveringMap_fst (B : ClosedBraid n) : IsCoveringMap fun p : range B.point => p.1.1 :=
  have := isCompact_iff_compactSpace.1 B.isCompact_range_point
  isLocalHomeomorph_iff_isCoveringMap.1 B.isLocalHomeomorph_fst

/-- The points of a closed braid form a smooth curve in the solid torus, on which the projection to
the circle is a local diffeomorphism. -/
theorem exists_isEmbeddedSubmanifold (B : ClosedBraid n) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (range B.point))
      (_ : IsManifold (𝓡 1) ∞ (range B.point)),
      Manifold.IsEmbeddedSubmanifold (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (Subtype.val : range B.point → Circle × ℂ) ∧
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun p : range B.point => p.1.1 := by
  have hp := B.isLocalHomeomorph_fst
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (range B.point) := hp.pullbackChartedSpace
  have hm : IsManifold (𝓡 1) ∞ (range B.point) := hp.isManifold_pullbackChartedSpace (𝓡 1) ∞
  have hd : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun p : range B.point => p.1.1 :=
    hp.isLocalDiffeomorph_pullbackChartedSpace (𝓡 1) ∞
  have hs : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (Subtype.val : range B.point → Circle × ℂ) := by
    rintro ⟨_, ⟨k, s⟩, rfl⟩
    let F : ℝ → range B.point := fun t => ⟨B.point (k, t), mem_range_self _⟩
    have hF : Continuous F :=
      (B.continuous_point.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    have hFd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ F s :=
      .of_comp_left hF.continuousAt (hd _) (Manifold.isLocalDiffeomorph_circleExp s)
    refine hFd.contMDiffAt_comp_iff.1 ?_
    exact contMDiff_circleExp.contMDiffAt.prodMk (B.contDiff_strand k).contMDiff.contMDiffAt
  refine ⟨_, hm, ⟨.subtypeVal, hs, fun x => ?_⟩, hd⟩
  have h1 := mfderiv_comp x (contMDiff_fst.mdifferentiable one_ne_zero (x : Circle × ℂ))
    (hs.mdifferentiable (by simp) x)
  refine Injective.of_comp (f := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) Prod.fst (x : Circle × ℂ)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h1]
  exact (hd.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- **A curve in the solid torus that covers the circle** `n` times is a closed braid: a smooth
curve `K` on which the projection to the circle is a local diffeomorphism and a covering with `n`
sheets consists of the points of a closed braid on `n` strands. -/
theorem exists_range_point_eq {K : Set (Circle × ℂ)} [ChartedSpace (EuclideanSpace ℝ (Fin 1)) K]
    (hK : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (Subtype.val : K → Circle × ℂ))
    (hd : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun p : K => p.1.1)
    (hc : IsCoveringMap fun p : K => p.1.1) (hn : ∀ z, {w | (z, w) ∈ K}.encard = n) :
    ∃ B : ClosedBraid n, range B.point = K := by
  -- the points over `1`, numbered
  have hfin : {w | ((1 : Circle), w) ∈ K}.Finite := finite_of_encard_eq_coe (hn 1)
  have hcard : Nat.card {w | ((1 : Circle), w) ∈ K} = n := by
    rw [Nat.card_coe_set_eq, ncard, hn 1, ENat.toNat_natCast]
  have : Finite {w | ((1 : Circle), w) ∈ K} := hfin
  let e : Fin n ≃ {w | ((1 : Circle), w) ∈ K} := (finCongr hcard.symm).trans (Finite.equivFin _).symm
  -- the strands are the lifts of the line of angles
  have hl (x : K) (s : ℝ) (hx : x.1.1 = Circle.exp s) :=
    (hc.existsUnique_continuousMap_lifts Circle.exp s x hx).exists
  choose Γ hΓ0 hΓ using fun k => hl ⟨(1, e k), (e k).2⟩ 0 (by simp)
  have hexp (k s) : (Γ k s).1.1 = Circle.exp s := congrFun (hΓ k) s
  have hu {f g : ℝ → K} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ s, (f s).1.1 = (g s).1.1) (s) (hs : f s = g s) : f = g :=
    hc.eq_of_comp_eq hf hg (funext h) s hs
  have hinj (s) : Injective fun k => (Γ k s).1.2 := fun j k h => by
    have h1 : Γ j s = Γ k s := Subtype.ext (Prod.ext ((hexp j s).trans (hexp k s).symm) h)
    have h2 := congrFun (hu (Γ j).continuous (Γ k).continuous
      (fun s => (hexp j s).trans (hexp k s).symm) s h1) 0
    rw [hΓ0, hΓ0] at h2
    exact e.injective (Subtype.ext (congrArg (fun p : K => p.1.2) h2))
  -- after one turn a lift goes on as another one
  have hnext (k) : ∃ j, ∀ s, Γ k (s + 2 * Real.pi) = Γ j s := by
    have h1 : (Γ k (2 * Real.pi)).1.1 = 1 := (hexp k _).trans Circle.exp_two_pi
    refine ⟨e.symm ⟨(Γ k (2 * Real.pi)).1.2, ?_⟩, congrFun (hu (by fun_prop) (Γ _).continuous
      (fun s => ?_) 0 ?_)⟩
    · show (1, (Γ k (2 * Real.pi)).1.2) ∈ K
      rw [← h1]
      exact (Γ k (2 * Real.pi)).2
    · rw [hexp, hexp, Circle.exp_add_two_pi]
    · rw [hΓ0, zero_add]
      exact Subtype.ext (Prod.ext h1 (by rw [e.apply_symm_apply]))
  choose τ hτ using hnext
  have hτi : Injective τ := fun j k h => hinj (2 * Real.pi) (by
    have h1 := hτ j 0
    rw [h, ← hτ k 0, zero_add] at h1
    exact congrArg (fun p : K => p.1.2) h1)
  refine ⟨{ perm := .ofBijective τ (Finite.injective_iff_bijective.1 hτi)
            strand := fun k s => (Γ k s).1.2
            contDiff_strand := fun k => ?_
            injective_strand := hinj
            strand_add_two_pi := fun k s => congrArg (fun p : K => p.1.2) (hτ k s) }, ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (Γ k) :=
      (hd.contMDiff_comp_iff_left (Γ k).continuous).1 (by rw [hΓ]; exact contMDiff_circleExp)
    exact (contMDiff_snd.comp (hK.comp h1)).contDiff
  · refine (range_subset_iff.2 fun p => ?_).antisymm ?_
    · have h := (Γ p.1 p.2).2
      rwa [show (Γ p.1 p.2).1 = (Circle.exp p.2, (Γ p.1 p.2).1.2) from
        Prod.ext (hexp p.1 p.2) rfl] at h
    · rintro ⟨z, w⟩ hp
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨Δ, hΔs, hΔ⟩ := hl ⟨_, hp⟩ s rfl
      have h1 : (Δ 0).1.1 = 1 := (congrFun hΔ 0).trans Circle.exp_zero
      have h2 : (1, (Δ 0).1.2) ∈ K := by
        rw [← h1]
        exact (Δ 0).2
      refine ⟨(e.symm ⟨_, h2⟩, s), Prod.ext rfl ?_⟩
      have h3 : ⇑(Γ (e.symm ⟨_, h2⟩)) = Δ := hu (Γ _).continuous Δ.continuous
        (fun s => (hexp _ s).trans (congrFun hΔ s).symm) 0 (by
          rw [hΓ0]
          exact Subtype.ext (Prod.ext h1.symm (by rw [e.apply_symm_apply])))
      show (Γ (e.symm ⟨_, h2⟩) s).1.2 = w
      rw [h3, hΔs]

end Published3.ClosedBraid
