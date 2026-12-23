/-
The exterior of a tight link with meridians as sutures is taut.
-/
import Canon.Bridge.Proofs.CassonGordon.Sides
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.IrreducibleInterior
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.LinkSide
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.MeridianAnnuli
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.MeridianPower
import Canon.Lemmas.FurtherProofs.TightWeb.Transport
import Canon.Lemmas.Topology.AnnulusCore

/-!
# The exterior of a tight link is taut

Let every smooth sphere off a link in a closed 3-manifold bound a ball off the link, and no smooth
sphere cross the link once.  Then the exterior is irreducible and the annuli between the meridians
are incompressible, so with two meridians of every component as sutures the exterior is taut.

## Main results

* `FurtherProofs.TightWeb.isIrreducible_of_isSideCopy`
* `FurtherProofs.TightWeb.isPi1Injective_surfaceR`
* `FurtherProofs.TightWeb.exists_isTaut`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}

section

variable {T : Knot.Tube L}

/-- The exterior is off the link. -/
theorem notMem_carrier_of_level {y : N} (hy : 0 ≤ level T y) : y ∉ L.carrier := by
  rintro h
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  rw [← T.core', level_apply, norm_zero, GaugeAnalysis.KnotExterior.profile_of_le (by norm_num)] at hy
  norm_num at hy

variable [T2Space N]

/-- In the open exterior of a tight link smooth spheres bound balls. -/
theorem ballsIn_univ_of_level (ht : IsTight L.carrier ∅) {O : TopologicalSpace.Opens N}
    (hO : ∀ y, y ∈ O ↔ 0 < level T y) : CassonGordon.BallsIn (univ : Set O) := by
  rintro Z ⟨⟨h0⟩, hf⟩ -
  let e := O.openPartialHomeomorphSubtypeCoe ⟨(h0.symm ⟨EuclideanSpace.single 0 1, by simp⟩).1⟩
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source := contMDiff_subtype_val.contMDiffOn
  have he' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := fun y hy => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact contMDiffAt_id.congr_of_eventuallyEq
      ((e.open_target.eventually_mem hy).mono fun z hz => e.right_inv hz)
  have hs (A : Set O) : A ⊆ e.source := fun x _ => mem_univ x
  have hZO : ∀ y ∈ e '' Z, 0 < level T y := by
    rintro _ ⟨x, -, rfl⟩
    exact (hO _).1 x.2
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := ht.boundsSmoothBallIn (e '' Z)
    (isLevelSphere_image he he' ⟨⟨h0⟩, hf⟩ (hs Z)) (disjoint_left.2 fun y hy =>
      notMem_carrier_of_level (T := T) (hZO y hy).le)
  have h6 : Φ.symm '' closedBall 0 1 ⊆ e.target := fun y hy => by
    by_contra hyO
    replace hyO : ¬ 0 < level T y := fun h => hyO (by simpa [e] using (hO y).2 h)
    -- the ball meets a solid torus
    obtain ⟨i, hy'⟩ : ∃ i, y ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rcases T.exterior_union_closedTube.superset (mem_univ y) with h | h
      · obtain ⟨i, t, w, hw, rfl⟩ := (level_eq_zero_iff T y).1
          (le_antisymm (not_lt.1 hyO) ((mem_exterior_iff T y).1 h))
        exact ⟨i, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 hw.le⟩, rfl⟩
      · exact mem_iUnion.1 h
    -- the sphere does not, so the solid torus lies in the ball, with its core
    have h6 : IsPreconnected (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
      (isPreconnected_univ.prod (convex_closedBall _ _).isPreconnected).image _
        (T.continuous i).continuousOn
    have h7 : IsOpen (Φ.symm '' ball 0 1) :=
      Φ.symm.isOpen_image_of_subset_source isOpen_ball (by simp [h3])
    have h8 : IsClosed (Φ.symm '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (Φ.continuousOn_symm.mono (by simp [h3]))).isClosed
    have h9 : ∀ x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) 1), x ∈ Φ.symm '' closedBall 0 1 →
        x ∈ Φ.symm '' ball 0 1 := by
      rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ ⟨v, hv, hvx⟩
      refine ⟨v, mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hv) fun h' => ?_), hvx⟩
      have h10 : 0 < level T (T i (t, w)) := hZO _ (h4.superset ⟨v, h', hvx⟩)
      rw [level_apply, GaugeAnalysis.KnotExterior.profile_pos_iff] at h10
      nlinarith [norm_nonneg w, mem_closedBall_zero_iff.1 hw]
    obtain ⟨x, -, hx, hx'⟩ := h6 _ _ h7 h8.isOpen_compl
      (fun x hx => (em (x ∈ Φ.symm '' closedBall 0 1)).imp_left (h9 x hx)) ⟨y, hy', h9 y hy' hy⟩
        ⟨T i (0, 0), ⟨_, ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, rfl⟩,
          fun h => h5 h (mem_iUnion.2 ⟨i, 0, (T.core' i 0).symm⟩)⟩
    exact hx' (image_mono ball_subset_closedBall hx)
  obtain ⟨Ψ, k1, k2, k3, k4, -⟩ := boundsSmoothBallIn_image (e := e.symm) he' he subset_rfl
    ⟨Φ, h1, h2, h3, h4, h6⟩
  exact ⟨Ψ, k1, k2, k3, (e.symm_image_image_of_subset_source (hs Z)).symm.trans k4, subset_univ _⟩

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 3) N} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o}
  {e : M → N} (hc : γ.IsSideCopy oN (level T) (meridianSign T) e) (ht : IsTight L.carrier ∅)
include hc ht

/-- The exterior of a tight link is irreducible. -/
theorem isIrreducible_of_isSideCopy : Manifold3.IsIrreducible M := by
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact Space N
  let O : TopologicalSpace.Opens N :=
    ⟨{y | 0 < level T y}, isOpen_lt continuous_const (contMDiff_level T).continuous⟩
  have h1 : e '' (TopManifold.boundary 3 M)ᶜ = O := by
    rw [TopManifold.boundary_eq_modelBoundary, image_compl_eq_range_sdiff_image
      hc.isEmbedding.injective, hc.range_eq, hc.image_boundary]
    ext y
    simp [O, lt_iff_le_and_ne, eq_comm]
  exact Manifold3.isIrreducible_of_compl_boundary (CassonGordon.isIrreducible_of_ballsIn_univ
    (oN.restrictOpens O) (ballsIn_univ_of_level ht fun _ => Iff.rfl)
      ((hc.isEmbedding.homeomorphImage _).trans (.setCongr h1)))

/-- The annuli between the meridians are injective on fundamental groups. -/
theorem isPi1Injective_surfaceR : Manifold3.IsPi1Injective γ.surfaceR := by
  obtain ⟨θ, hθ, Φ, hΦ⟩ := exists_homeomorph_surfaceR hc
  refine Manifold3.isPi1Injective_of_forall_exists_extension fun d hd hdS => ?_
  -- the coordinates of the boundary of the disc
  let β : C(Circle, γ.surfaceR) := ⟨fun z => ⟨d (Circle.toClosedBall z), hdS _ (Circle.norm_coe z)⟩,
    (hd.comp Circle.toClosedBall.continuous).subtype_mk _⟩
  let β' : C(Circle, (Fin 2 × Fin n) × Circle × Icc (-θ) θ) := (Φ.symm : C(_, _)).comp β
  let r : C(Circle, Circle) := ⟨fun z => (β' z).2.1, by fun_prop⟩
  let τ : C(Circle, Icc (-θ) θ) := ⟨fun z => (β' z).2.2, by fun_prop⟩
  obtain ⟨⟨s, i⟩, hsi⟩ : ∃ c, ∀ z, (β' z).1 = c := ⟨(β' 1).1, fun z =>
    PreconnectedSpace.constant inferInstance (continuous_fst.comp β'.continuous)⟩
  have hβ' (z : Circle) : β z = Φ ((s, i), r z, τ z) := by
    rw [← hsi z]
    exact (Φ.apply_symm_apply _).symm
  -- a power of a meridian spans a disc off the link
  let X := {y : N // y ∉ L.carrier}
  let G : C(ℝ × Circle, X) := ⟨fun p => ⟨T i (p.1, p.2), notMem_carrier_of_level (T := T)
    ((level_eq_zero_iff T _).2 ⟨_, _, _, Circle.norm_coe _, rfl⟩).ge⟩,
      ((T.continuous i).comp (by fun_prop)).subtype_mk _⟩
  let τ' : C(Circle, ℝ) := ⟨fun z => τ z + (s + 1 / 2) * Real.pi, by fun_prop⟩
  have h1 : (G.comp (τ'.prodMk r)).Nullhomotopic := by
    refine (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨⟨fun z => ⟨e (d z),
      notMem_carrier_of_level (hc.range_eq.subset (mem_range_self _))⟩,
        (hc.contMDiff.continuous.comp hd).subtype_mk _⟩, fun z => Subtype.ext ?_⟩
    exact (congrArg (fun x : γ.surfaceR => e x) (hβ' z)).trans (hΦ s i _ _)
  have h2 : (G.comp ((ContinuousMap.const Circle 0).prodMk
      ⟨fun z : Circle => z ^ Circle.degree r, continuous_zpow _⟩)).Nullhomotopic := by
    obtain ⟨x, hx⟩ := h1
    refine ⟨x, ((ContinuousMap.Homotopic.refl G).comp (.prodMk ⟨⟨⟨fun p => p.1 * τ' p.2, ?_⟩,
      fun z => ?_, fun z => ?_⟩⟩ (Circle.homotopic_of_degree_eq (Circle.degree_zpow _)))).trans hx⟩
    · fun_prop
    · simp
    · simp
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic h2
  have h3 : Circle.degree r = 0 := by
    classical
    let F (z : ℂ) : N := if h : z ∈ closedBall (0 : ℂ) 1 then g ⟨z, h⟩ else T i (0, 0)
    have hF (z : closedBall (0 : ℂ) 1) : F z = g z := dif_pos z.2
    refine ht.eq_zero_of_disc T i (F := F) ?_ ?_ fun z hz => ?_
    · exact continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp g.continuous).congr fun z => (hF z).symm)
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact hF ⟨z, hz⟩ ▸ (g ⟨z, hz⟩).2
    · exact (hF ⟨z, sphere_subset_closedBall hz⟩).trans
        (congrArg Subtype.val (hg (Circle.ofNormOne z (mem_sphere_zero_iff_norm.1 hz))))
  -- so the boundary is null-homotopic in the annulus
  have h4 : β.Nullhomotopic := by
    have : ContractibleSpace (Icc (-θ) θ) :=
      (convex_Icc _ _).contractibleSpace ⟨0, by linarith [hθ.1], hθ.1.le⟩
    obtain ⟨a, ha⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h3
    obtain ⟨b, hb⟩ := (id_nullhomotopic (Icc (-θ) θ)).comp_left τ
    have h5 : β = (Φ : C(_, _)).comp ((ContinuousMap.const Circle (s, i)).prodMk (r.prodMk τ)) :=
      ContinuousMap.ext hβ'
    rw [h5]
    exact ⟨Φ ((s, i), a, b), (ContinuousMap.Homotopic.refl _).comp (.prodMk (.refl _)
      (.prodMk ha hb))⟩
  obtain ⟨f, hf⟩ := Circle.exists_extension_closedBall_of_nullhomotopic h4
  refine ⟨fun z => f z, continuous_subtype_val.comp f.continuous, ?_, fun z hz =>
    congrArg Subtype.val (hf (Circle.ofNormOne z hz))⟩
  rintro _ ⟨z, rfl⟩
  exact (f z).2

end

/-- **The exterior of a tight link is taut**, with two meridians of every component as sutures. -/
theorem exists_isTaut [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (oN : Manifold.Orientation (𝓡 3) N) (hn : 0 < n) (T : Knot.Tube L) (ht : IsTight L.carrier ∅) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : Sutured.SuturedManifold o) (e : M → N),
      γ.IsSideCopy oN (level T) (meridianSign T) e ∧ γ.IsBalanced ∧ γ.IsTaut := by
  obtain ⟨M, i1, i2, i3, i4, i5, o, γ, e, he⟩ := Sutured.exists_sideCopy oN (isCompactSide_level T)
    (contMDiff_meridianSign T) fun y hy hs => surjective_mfderiv_level T hy hs
  obtain ⟨hm, h0, hS⟩ := hasChiMinus_surfaceR he
  exact ⟨M, i1, i2, i3, i4, i5, o, γ, e, he, isBalanced_of_isSideCopy hn he,
    isIrreducible_of_isSideCopy he ht, hS,
    Manifold3.isLoopIncompressible_of_isPi1Injective hm (isPi1Injective_surfaceR he ht), 0, h0,
    fun _ _ _ _ => Nat.zero_le _⟩

end FurtherProofs.TightWeb
