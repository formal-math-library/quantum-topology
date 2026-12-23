/-
Three circles of a surface that bound a pair of pants.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodySystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CappedSlide
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SmallHandle

/-!
# Three circles that bound a pair of pants

Over every based surface there is one with two further handles and with three disjoint circles that
bound a pair of pants off the basepoint, no two of which separate the surface together.

Route: the pair of pants is a round one in a plane of the surface; the two handles lead from its
holes to points outside.

## Main results

* `FurtherProofs.FloerNaturality.exists_cut_of_points`: a handle with given feet;
* `FurtherProofs.FloerNaturality.exists_threeCircles`: the three circles.
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- One handle more raises the genus by one. -/
theorem Cut.isSurfaceOfType (K : Cut F) {g : ℕ} (h : IsSurfaceOfType g 0 K.base) :
    IsSurfaceOfType (g + 1) 0 F := by
  obtain ⟨n, hn⟩ := F.exists_isSurfaceOfType
  obtain ⟨h1, h2⟩ := K.cap.isSurfaceOfType_surface hn K.isConnected
  obtain rfl : n = g + 1 := by have := (h2.unique h).1; omega
  exact hn

/-- **A handle with given feet.** -/
theorem exists_cut_of_points (F : BasedSurface) {x y : F} (hxy : x ≠ y) (hx : x ≠ F.point)
    (hy : y ≠ F.point) : ∃ (F₂ : BasedSurface) (K : Cut F₂) (h : K.base.Diffeo F),
      h (K.disc true 0) = x ∧ h (K.disc false 0) = y := by
  obtain ⟨F₂, K, -, h, -⟩ := exists_smallHandle F isOpen_univ ⟨F.point, mem_univ _⟩
  have hpt : ∀ b, h (K.disc b 0) ≠ F.point := fun b hb => by
    have h1 : K.disc b 0 = K.base.point := h.toDiffeomorph.injective (hb.trans h.map_point.symm)
    have h2 : K.base.point ∈ K.cap.centres := h1 ▸ K.range_disc_zero.subset (mem_range_self b)
    exact K.cap.mapsTo_toFun K.notMem h2
  have move : ∀ {x y : F} (U : Set F), IsOpen U → IsPreconnected U → F.point ∉ U → x ∈ U → y ∈ U →
      ∃ k : F.Diffeo F, k x = y ∧ ∀ z ∉ U, k z = z := fun U hU hUc hw hx hy => by
    obtain ⟨f, hf, hfx⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU hUc hx hy
    obtain ⟨k, rfl, -⟩ := exists_diffeo_of_isIsotopicToIdIn hf hw
    exact ⟨k, hfx, fun z hz => hf.apply_of_notMem hz⟩
  have hW : IsPreconnected ({F.point}ᶜ : Set F) := by
    have h1 := F.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ F.point
    rwa [← compl_eq_univ_sdiff] at h1
  obtain ⟨k, hk, hkw⟩ := move {F.point}ᶜ isOpen_compl_singleton hW (fun h => h rfl) (hpt true) hx
  have hne : k (h (K.disc false 0)) ≠ x := fun h1 => by
    have h2 := h.toDiffeomorph.injective (k.toDiffeomorph.injective (h1.trans hk.symm))
    exact disjoint_iff_forall_ne.1 K.cap.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩ h2.symm
  have hnw : k (h (K.disc false 0)) ≠ F.point := fun h1 =>
    hpt false (k.toDiffeomorph.injective (h1.trans k.map_point.symm))
  obtain ⟨k', hk', hkx⟩ := move ({F.point}ᶜ \ {x}) (isOpen_compl_singleton.sdiff isClosed_singleton)
    (F.isPreconnected_sdiff_singleton isOpen_compl_singleton hW x) (fun h => h.1 rfl) ⟨hnw, hne⟩
    ⟨hy, hxy.symm⟩
  exact ⟨F₂, K, h.trans (k.trans k'), (congrArg k' hk).trans (hkx x fun h => h.2 rfl), hk'⟩

/-- A connected open set about a new point and the circle of the cut. -/
private theorem Cut.isPreconnected_invFun_union (K : Cut F) {U : Set K.base} (hU : IsOpen U)
    (hUc : IsPreconnected U) {b : Bool} (hb : K.disc b 0 ∈ U) :
    IsPreconnected (K.cap.invFun '' (U \ K.cap.centres) ∪ K.curve.range) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h1 := (Manifold.isPreconnected_diff_finite (I := 𝓡 2) hrank hU hUc
    (fun _ _ => BoundarylessManifold.isInteriorPoint) CutAndCap.finite_centres).image K.cap.invFun
      (K.cap.contMDiffOn_invFun.continuousOn.mono fun y hy => hy.2)
  refine h1.subset_closure subset_union_left (union_subset subset_closure ?_)
  rintro _ ⟨t, rfl⟩
  set σ : ℝ := bif b then 1 else -1
  have hσ : ∀ s : ℝ, 0 < s → σ * s ≠ 0 ∧ decide (0 < σ * s) = b ∧ |σ * s| = s := fun s hs => by
    cases b <;> simp [σ, hs, hs.ne', hs.le, abs_of_pos]
  have ht : Tendsto (fun s : ℝ => K.cap.band (t, σ * s)) (𝓝[>] 0) (𝓝 (K.curve t)) := by
    have h2 : Continuous fun s : ℝ => K.cap.band (t, σ * s) :=
      K.cap.isAnnularBand_band.contMDiff.continuous.comp (by fun_prop)
    have h3 := h2.tendsto 0
    rw [mul_zero, K.cap.band_core] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hd : ∀ᶠ s : ℝ in 𝓝[>] 0, K.disc b (turnPolar (t, s)) ∈ U := by
    have h2 : ContinuousAt (fun s : ℝ => K.disc b (turnPolar (t, s))) 0 :=
      ((K.isLocalDiffeomorph_disc b).contMDiff.continuous.comp (by
        unfold turnPolar
        fun_prop)).continuousAt
    refine nhdsWithin_le_nhds (h2.preimage_mem_nhds (hU.mem_nhds ?_))
    rwa [norm_eq_zero.1 ((norm_turnPolar (t, 0)).trans abs_zero)]
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [hd, self_mem_nhdsWithin] with s hs hs0
  obtain ⟨h0, hdec, habs⟩ := hσ s hs0
  have h2 := K.band_notMem (q := (t, σ * s)) h0
  have h3 := K.toFun_band (q := (t, σ * s)) h0
  simp only [hdec, habs] at h3
  exact ⟨_, ⟨h3 ▸ hs, K.cap.mapsTo_toFun h2⟩, K.cap.leftInvOn h2⟩

/-- **A set that separates the feet of a handle** and leaves two pieces does not separate the
surface with the handle. -/
theorem Cut.isConnected_compl_image_invFun (K : Cut F) {B U V : Set K.base} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hU0 : K.disc true 0 ∈ U)
    (hV0 : K.disc false 0 ∈ V) (hB : Bᶜ = U ∪ V) : IsConnected (K.cap.invFun '' B)ᶜ := by
  have hBc : ∀ y ∈ B, y ∉ K.cap.centres := by
    rintro y hy (rfl | rfl)
    · exact hB.symm.subset (.inl hU0) hy
    · exact hB.symm.subset (.inr hV0) hy
  have h1 : (K.cap.invFun '' B)ᶜ = (K.cap.invFun '' (U \ K.cap.centres) ∪ K.curve.range) ∪
      (K.cap.invFun '' (V \ K.cap.centres) ∪ K.curve.range) := by
    ext x
    by_cases hx : x ∈ K.curve.range
    · refine iff_of_true ?_ (.inl (.inr hx))
      rintro ⟨y, hy, rfl⟩
      exact K.cap.mapsTo_invFun (hBc y hy) hx
    · have h2 : ∀ A : Set K.base, (∀ y ∈ A, y ∉ K.cap.centres) →
          (x ∈ K.cap.invFun '' A ↔ K.cap.toFun x ∈ A) := fun A hA =>
        ⟨fun ⟨y, hy, h⟩ => h ▸ (K.cap.rightInvOn (hA y hy)).symm ▸ hy,
          fun h => ⟨_, h, K.cap.leftInvOn hx⟩⟩
      have h3 : ∀ W : Set K.base, K.cap.toFun x ∈ W ↔
          x ∈ K.cap.invFun '' (W \ K.cap.centres) ∪ K.curve.range := fun W =>
        ((or_iff_left hx).trans ((h2 _ fun y hy => hy.2).trans
          (and_iff_left (K.cap.mapsTo_toFun hx)))).symm
      exact (not_congr (h2 B hBc)).trans ((Set.ext_iff.1 hB (K.cap.toFun x)).trans
        (or_congr (h3 U) (h3 V)))
  rw [h1]
  exact ⟨⟨K.curve 0, .inl (.inr ⟨0, rfl⟩)⟩, (K.isPreconnected_invFun_union hU hUc hU0).union
    (K.curve 0) (.inr ⟨0, rfl⟩) (.inr ⟨0, rfl⟩) (K.isPreconnected_invFun_union hV hVc hV0)⟩

/-- A round circle about a foot of a handle does not separate the surface with the handle, together
with a set that does not separate the surface before. -/
private theorem Cut.isConnected_compl_sphere (K : Cut F) {Q : ℂ → K.base} {O : Set ℂ}
    {S B : Set K.base} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hQ : ContinuousOn Q O)
    (hQi : InjOn Q O) (hQo : ∀ A ⊆ O, IsOpen A → IsOpen (Q '' A)) (hR : ball c R ⊆ O)
    (hS : IsClosed S) (hSc : IsPreconnected Sᶜ) (hQS : Q '' ball c R ⊆ Sᶜ)
    (h1 : K.disc true 0 = Q c) (h2 : K.disc false 0 ∉ S ∪ Q '' closedBall c r)
    (hB : B = S ∪ Q '' sphere c r) : IsConnected (K.cap.invFun '' B)ᶜ := by
  subst hB
  have hbR : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hb : ball c r ⊆ ball c R := ball_subset_closedBall.trans hbR
  have hcl : IsClosed (Q '' closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (hQ.mono (hbR.trans hR))).isClosed
  refine K.isConnected_compl_image_invFun (U := Q '' ball c r) (V := Sᶜ \ Q '' closedBall c r)
    (hQo _ (hb.trans hR) isOpen_ball) (hS.isOpen_compl.sdiff hcl)
    ((convex_ball c r).isPreconnected.image Q (hQ.mono (hb.trans hR))) ?_
    (h1 ▸ mem_image_of_mem Q (mem_ball_self hr)) ⟨fun h => h2 (.inl h), fun h => h2 (.inr h)⟩ ?_
  · refine FloerAnalysis.BP.isPreconnected_diff_of_neighbourhood hSc hcl
      (hQo _ hR isOpen_ball) (image_mono hbR) hQS ?_
    rw [← (hQi.mono hR).image_sdiff_subset hbR]
    exact (FloerAnalysis.BP.isPreconnected_ball_diff_closedBall c hr.le).image _
      (hQ.mono (sdiff_subset.trans hR))
  · ext y
    constructor
    · intro hy
      by_cases h : y ∈ Q '' closedBall c r
      · obtain ⟨z, hz, rfl⟩ := h
        exact .inl (mem_image_of_mem Q
          ((mem_closedBall.1 hz).lt_of_ne fun h => hy (.inr ⟨z, h, rfl⟩)))
      · exact .inr ⟨fun h' => hy (.inl h'), h⟩
    · rintro (⟨z, hz, rfl⟩ | h) (h' | ⟨z', hz', h'⟩)
      · exact hQS (mem_image_of_mem Q (hb hz)) h'
      · have h3 := hQi (hR (hbR (sphere_subset_closedBall hz'))) (hR (hb hz)) h'
        exact (mem_ball.1 hz).ne (h3 ▸ mem_sphere.1 hz')
      · exact h.1 h'
      · exact h.2 ⟨z', sphere_subset_closedBall hz', h'⟩

/-- Two disjoint circles that do not separate the surface together are a system. -/
theorem BasedSurface.isCircleSystem_pair {a b : SimpleClosedCurve (𝓡 2) F}
    (hd : Disjoint a.range b.range) (ha : F.point ∉ a.range) (hb : F.point ∉ b.range)
    (hc : IsConnected (a.range ∪ b.range)ᶜ) : F.IsCircleSystem {a.range, b.range} where
  finite := toFinite _
  exists_curve := by
    rintro _ (rfl | rfl)
    exacts [⟨a, rfl⟩, ⟨b, rfl⟩]
  disjoint := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    exacts [(h rfl).elim, hd, hd.symm, (h rfl).elim]
  notMem := by
    rintro _ (rfl | rfl)
    exacts [ha, hb]
  isConnected := by rwa [sUnion_pair]

/-- If one boundary circle of a pair of pants does not separate the surface together with a second
one, it does not separate it together with the third one. -/
private theorem isConnected_compl_rims {P : ℂ → F}
    (hP : ContinuousOn P (Manifold3.discWithHoles 2)) (hi : InjOn P (Manifold3.discWithHoles 2))
    {a b c : SimpleClosedCurve (𝓡 2) F}
    (hrims : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set F)) =
      {c.range, a.range, b.range}) (hw : F.point ∉ P '' Manifold3.discWithHoles 2)
    (h : F.IsCircleSystem {c.range, a.range}) (hne : Disjoint c.range a.range)
    (hb : F.point ∉ b.range) (hd : Disjoint b.range c.range) :
    IsConnected (c.range ∪ b.range)ᶜ := by
  obtain ⟨K, hK⟩ := h.exists_cut (.inl rfl)
  have hac : IsConnected (K.curve.range ∪ a.range)ᶜ := hK ▸ h.isConnected_pair (.inl rfl) (.inr rfl)
  have hoff : Disjoint a.range K.curve.range := hK ▸ hne.symm
  have hoff' : Disjoint b.range K.curve.range := hK ▸ hd
  obtain ⟨k, -, hk, -⟩ := K.exists_isTrivial_of_pants hP hi (hK ▸ hrims) hac.isPreconnected
    (W := {F.point}) isClosed_singleton rfl (disjoint_singleton_right.2 hw)
  have h1 := K.isPreconnected_compl_image a.isCompact_range hoff hac.isPreconnected
  have h2 : IsPreconnected (K.cap.toFun '' b.range)ᶜ :=
    ((image_compl_eq k.toDiffeomorph.bijective).trans (congrArg compl hk)) ▸
      h1.image k k.toDiffeomorph.continuous.continuousOn
  have h3 : IsClosed (K.cap.toFun '' b.range) := (b.isCompact_range.image_of_continuousOn
    (K.cap.contMDiffOn_toFun.continuousOn.mono (disjoint_left.1 hoff'))).isClosed
  rw [← hK]
  refine K.isConnected_compl_union h3 hoff' ⟨⟨K.base.point, ?_⟩, h2⟩
  rintro ⟨x, hx, hxw⟩
  exact hb (K.cap.leftInvOn.injOn (disjoint_left.1 hoff' hx) K.notMem hxw ▸ hx)

/-- The points of a round circle of the plane. -/
private theorem range_roundCircle (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (roundCircle c r hr.ne').range = sphere c r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext z
  rw [mem_sphere_iff_norm]
  constructor
  · rintro ⟨t, rfl⟩
    show ‖c + r * unitCircle t - c‖ = r
    rw [add_sub_cancel_left, norm_mul, norm_unitCircle, mul_one, Complex.norm_of_nonneg hr.le]
  · intro hz
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨(z - c) / r, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hz, Complex.norm_of_nonneg hr.le, div_self hr.ne'])⟩
    have hs' : Complex.exp (s * Complex.I) = (z - c) / r := congrArg Subtype.val hs
    refine ⟨s / (2 * Real.pi), ?_⟩
    show c + r * Complex.exp (2 * Real.pi * (s / (2 * Real.pi) : ℝ) * Complex.I) = z
    rw [show (2 * Real.pi * (s / (2 * Real.pi) : ℝ) : ℂ) = (s : ℂ) by push_cast; field_simp, hs',
      mul_div_cancel₀ _ hr', add_sub_cancel]

/-- The map back to the surface is open off the new points. -/
private theorem Cut.isOpen_image_invFun (K : Cut F) {A : Set K.base} (hA : IsOpen A)
    (hAc : A ⊆ K.cap.centresᶜ) : IsOpen (K.cap.invFun '' A) := by
  have h1 : K.cap.invFun '' A = K.curve.rangeᶜ ∩ K.cap.toFun ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨K.cap.mapsTo_invFun (hAc hy), mem_preimage.2 ((K.cap.rightInvOn (hAc hy)).symm ▸ hy)⟩
    · rintro ⟨hx, hxA⟩
      exact ⟨_, hxA, K.cap.leftInvOn hx⟩
  rw [h1]
  exact K.cap.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    K.curve.isCompact_range.isClosed.isOpen_compl hA

/-- A circle of the capped surface off the new points is one of the surface. -/
private theorem Cut.exists_range_eq (K : Cut F) (δ : SimpleClosedCurve (𝓡 2) K.base)
    (h : Disjoint K.cap.centres δ.range) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = K.cap.invFun '' δ.range := by
  obtain ⟨γ, hγ, hγδ⟩ := exists_curve_invFun K.cap δ h
  exact ⟨γ, (congrArg range (funext fun t => ((congrArg K.cap.invFun (hγδ t)).trans
    (K.cap.leftInvOn (disjoint_left.1 hγ ⟨t, rfl⟩))).symm)).trans (range_comp K.cap.invFun δ.toFun)⟩

/-- Three different indices are all indices. -/
private theorem triple_eq_range {X : Type*} (A : Fin 3 → X) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : ({A k, A i, A j} : Set X) = range A := by
  have h1 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = k ∨ l = i ∨ l = j := by decide
  ext x
  constructor
  · rintro (rfl | rfl | rfl) <;> exact mem_range_self _
  · rintro ⟨l, rfl⟩
    rcases h1 hij hik hjk l with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

/-- **Three circles that bound a pair of pants.** Over every based surface there is one with two
further handles and with three disjoint circles, no two of which separate it together. After surgery
on one of them the other two are isotopic off the basepoint. -/
theorem exists_threeCircles (F₀ : BasedSurface) :
    ∃ (F : BasedSurface) (m : Fin 3 → SimpleClosedCurve (𝓡 2) F),
      (∀ g, IsSurfaceOfType g 0 F₀ → IsSurfaceOfType (g + 2) 0 F) ∧
      (Pairwise fun i j => Disjoint (m i).range (m j).range ∧
        F.IsCircleSystem {(m i).range, (m j).range}) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ K : Cut F, K.curve.range = (m k).range →
        ∃ h : K.base.Diffeo K.base, h.IsTrivial ∧
          h '' (K.cap.toFun '' (m i).range) = K.cap.toFun '' (m j).range := by
  obtain ⟨F₁, L, -, h₀, -⟩ := exists_smallHandle F₀ isOpen_univ ⟨F₀.point, mem_univ _⟩
  -- the plane
  obtain ⟨E, hE⟩ : ∃ E : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ z, ‖z‖ ≤ 8 → L.disc true (E z) ≠ L.base.point := by
    have h1 : L.disc true 0 ≠ L.base.point := fun h => by
      have h2 : L.base.point ∈ L.cap.centres :=
        h ▸ L.range_disc_zero.subset (mem_range_self true)
      exact L.cap.mapsTo_toFun L.notMem h2
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1
      ((L.isLocalDiffeomorph_disc true).contMDiff.continuous.continuousAt.eventually_ne h1)
    have hl : ε / 9 ≠ 0 := by positivity
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℂ (ε / 9) hl).toContinuousLinearEquiv.trans
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv, fun z hz => h2 ?_⟩
    rw [dist_zero_right]
    show ‖Complex.orthonormalBasisOneI.repr ((ε / 9) • z)‖ < ε
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  set D : ℂ → L.base := fun z => L.disc true (E z)
  have hDi : Injective D := L.cap.injective_disc₁.comp E.injective
  have hDc : Continuous D := (L.isLocalDiffeomorph_disc true).contMDiff.continuous.comp E.continuous
  have hDo : IsOpenMap D := (L.isLocalDiffeomorph_disc true).isLocalHomeomorph.isOpenMap.comp
    E.toHomeomorph.isOpenMap
  have hD0 : ∀ z, z ≠ 0 → D z ∉ L.cap.centres := by
    rintro z hz (h | h)
    · exact hz (hDi (h.trans (congrArg L.cap.disc₁ (map_zero E).symm)))
    · exact disjoint_iff_forall_ne.1 L.cap.disjoint_discs ⟨E z, rfl⟩ ⟨0, rfl⟩ h
  -- the first handle
  set P₀ : ℂ → F₁ := fun z => L.cap.invFun (D z)
  have hP₀ : ∀ z, z ≠ 0 → L.cap.toFun (P₀ z) = D z := fun z hz => L.cap.rightInvOn (hD0 z hz)
  have hP₀i : ∀ z z', z ≠ 0 → z' ≠ 0 → P₀ z = P₀ z' → z = z' := fun z z' hz hz' h =>
    hDi ((hP₀ z hz).symm.trans ((congrArg L.cap.toFun h).trans (hP₀ z' hz')))
  have hP₀w : ∀ z, z ≠ 0 → ‖z‖ ≤ 8 → P₀ z ≠ F₁.point := fun z hz hz' h =>
    hE z hz' ((hP₀ z hz).symm.trans (congrArg L.cap.toFun h))
  have hconn := L.isConnected_compl_sphere (Q := D) (O := univ) (S := ∅) (c := 0) (r := 1 / 4)
    (R := 1) (by norm_num) (by norm_num) hDc.continuousOn hDi.injOn (fun A _ hA => hDo A hA)
    (subset_univ _) isClosed_empty (by rw [compl_empty]; exact isPreconnected_univ) (by simp)
    (congrArg L.cap.disc₁ (map_zero E).symm) (by
      rintro (h | ⟨z, -, h⟩)
      · exact h
      · exact disjoint_iff_forall_ne.1 L.cap.disjoint_discs ⟨E z, rfl⟩ ⟨0, rfl⟩ h)
    (empty_union _).symm
  -- the second handle
  obtain ⟨F, K, h, hx, hy⟩ := exists_cut_of_points F₁ (x := P₀ 1) (y := P₀ 7)
    (fun h => by simpa using hP₀i 1 7 one_ne_zero (by norm_num) h)
    (hP₀w 1 one_ne_zero (by norm_num)) (hP₀w 7 (by norm_num) (by norm_num))
  set Q : ℂ → K.base := fun z => h.symm (P₀ z)
  have hQ1 : K.disc true 0 = Q 1 :=
    (h.toDiffeomorph.symm_apply_apply _).symm.trans (congrArg h.symm hx)
  have hQ7 : K.disc false 0 = Q 7 :=
    (h.toDiffeomorph.symm_apply_apply _).symm.trans (congrArg h.symm hy)
  have hQi : ∀ z z', z ≠ 0 → z' ≠ 0 → Q z = Q z' → z = z' := fun z z' hz hz' he =>
    hP₀i z z' hz hz' (h.symm.toDiffeomorph.injective he)
  have hQc : ContinuousOn Q {0}ᶜ := h.symm.toDiffeomorph.continuous.comp_continuousOn
    (L.cap.contMDiffOn_invFun.continuousOn.comp hDc.continuousOn fun z hz => hD0 z hz)
  have hQA : ∀ A : Set ℂ, h.symm '' (L.cap.invFun '' (D '' A)) = Q '' A := fun A =>
    (congrArg (h.symm '' ·) (image_image L.cap.invFun D A)).trans (image_image h.symm P₀ A)
  have hQo : ∀ A ⊆ {0}ᶜ, IsOpen A → IsOpen (Q '' A) := fun A hA hAo => hQA A ▸
    h.symm.toDiffeomorph.toHomeomorph.isOpenMap _
      (L.isOpen_image_invFun (hDo A hAo) (image_subset_iff.2 fun z hz => hD0 z (hA hz)))
  have hS : IsPreconnected (Q '' sphere 0 (1 / 4))ᶜ :=
    ((image_compl_eq h.symm.toDiffeomorph.bijective).trans (congrArg compl (hQA _))) ▸
      hconn.isPreconnected.image h.symm h.symm.toDiffeomorph.continuous.continuousOn
  have hS0 : IsClosed (Q '' sphere 0 (1 / 4)) := ((isCompact_sphere 0 (1 / 4)).image_of_continuousOn
    (hQc.mono fun z hz h0 => by simp [mem_singleton_iff.1 h0] at hz)).isClosed
  have hdist : ∀ z : ℂ, 1 ≤ ‖z‖ + ‖z - 1‖ := fun z => by
    have h1 := norm_sub_le z (z - 1)
    rwa [sub_sub_cancel, norm_one] at h1
  have hs0 : ∀ {c : ℂ} {r : ℝ}, r < ‖c‖ → ∀ z ∈ closedBall c r, z ≠ 0 := by
    rintro c r hr _ hz rfl
    rw [mem_closedBall, dist_zero_left] at hz
    exact hr.not_ge hz
  have hconn' := K.isConnected_compl_sphere (Q := Q) (O := {0}ᶜ) (S := Q '' sphere 0 (1 / 4))
    (c := 1) (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num) hQc
    (fun z hz z' hz' => hQi z z' hz hz') hQo
    (fun z hz => hs0 (by norm_num) z (ball_subset_closedBall hz)) hS0 hS (by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      have h0 : ‖z'‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hz'
      obtain rfl := hQi z' z (fun h => by norm_num [h] at h0)
        (hs0 (by norm_num) z (ball_subset_closedBall hz)) he
      have h1 := mem_ball_iff_norm.1 hz
      linarith [hdist z']) hQ1 (by
      rw [hQ7]
      rintro (⟨z, hz, he⟩ | ⟨z, hz, he⟩)
      · have h0 : ‖z‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hz
        obtain rfl := hQi z 7 (fun h => by norm_num [h] at h0) (by norm_num) he
        norm_num at h0
      · obtain rfl := hQi z 7 (hs0 (by norm_num) z hz) (by norm_num) he
        rw [mem_closedBall_iff_norm] at hz
        norm_num at hz) rfl
  -- the pair of pants
  set P : ℂ → F := fun z => K.cap.invFun (Q z)
  have hp : ∀ z ∈ Manifold3.discWithHoles 2, z ≠ 0 ∧ Q z ∉ K.cap.centres := fun z hz => by
    obtain ⟨h3, h0, h1⟩ := FloerAnalysis.mem_discWithHoles_two.1 hz
    have hz0 : z ≠ 0 := fun h => by norm_num [h] at h0
    refine ⟨hz0, ?_⟩
    rintro (h | h)
    · obtain rfl := hQi z 1 hz0 one_ne_zero (h.trans hQ1)
      norm_num at h1
    · obtain rfl := hQi z 7 hz0 (by norm_num) (h.trans hQ7)
      norm_num at h3
  have hP : ContinuousOn P (Manifold3.discWithHoles 2) :=
    K.cap.contMDiffOn_invFun.continuousOn.comp (hQc.mono fun z hz => (hp z hz).1)
      fun z hz => (hp z hz).2
  have hPi : InjOn P (Manifold3.discWithHoles 2) := fun z hz z' hz' he =>
    hQi z z' (hp z hz).1 (hp z' hz').1 (K.cap.rightInvOn.injOn (hp z hz).2 (hp z' hz').2 he)
  have hPw : F.point ∉ P '' Manifold3.discWithHoles 2 := by
    rintro ⟨z, hz, hzw⟩
    have h1 : Q z = K.base.point :=
      (K.cap.rightInvOn (hp z hz).2).symm.trans (congrArg K.cap.toFun hzw)
    have h2 : P₀ z = F₁.point := h.symm.toDiffeomorph.injective (h1.trans h.symm.map_point.symm)
    have h3 := (FloerAnalysis.mem_discWithHoles_two.1 hz).1
    exact hP₀w z (hp z hz).1 (h3.trans (by norm_num)) h2
  -- its boundary circles
  have hcurve : ∀ (c : ℂ) (r : ℝ), 0 < r → sphere c r ⊆ Manifold3.discWithHoles 2 →
      ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = P '' sphere c r := fun c r hr hs => by
    let δ : SimpleClosedCurve (𝓡 2) L.base := ((roundCircle c r hr.ne').mapDiffeomorph
      E.toDiffeomorph).map (L.isLocalDiffeomorph_disc true).contMDiff L.cap.injective_disc₁
        fun x => ((L.isLocalDiffeomorph_disc true x).mfderivToContinuousLinearEquiv
          (by simp)).injective
    have hδ : δ.range = D '' sphere c r :=
      (range_comp (L.disc true) fun t => E (roundCircle c r hr.ne' t)).trans
        ((congrArg (L.disc true '' ·) ((range_comp E (roundCircle c r hr.ne').toFun).trans
          (congrArg (E '' ·) (range_roundCircle c hr)))).trans (image_image _ _ _))
    obtain ⟨δ', hδ'⟩ := L.exists_range_eq δ (disjoint_right.2 (by
      rw [hδ]
      rintro _ ⟨z, hz, rfl⟩
      exact hD0 z (hp z (hs hz)).1))
    have hδQ : (δ'.mapDiffeomorph h.symm.toDiffeomorph).range = Q '' sphere c r :=
      (δ'.range_mapDiffeomorph h.symm.toDiffeomorph).trans ((congrArg (h.symm '' ·)
        (hδ'.trans (congrArg (L.cap.invFun '' ·) hδ))).trans (hQA _))
    obtain ⟨γ, hγ⟩ := K.exists_range_eq (δ'.mapDiffeomorph h.symm.toDiffeomorph)
      (disjoint_right.2 (by
        rw [hδQ]
        rintro _ ⟨z, hz, rfl⟩
        exact (hp z (hs hz)).2))
    exact ⟨γ, hγ.trans ((congrArg (K.cap.invFun '' ·) hδQ).trans (image_image _ _ _))⟩
  have hs3 : sphere (0 : ℂ) 3 ⊆ Manifold3.discWithHoles 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := norm_sub_norm_le z 1
    rw [norm_one] at h1
    exact FloerAnalysis.mem_discWithHoles_two.2 ⟨hz.le, by linarith, by linarith⟩
  have hs0' : sphere (0 : ℂ) (1 / 4) ⊆ Manifold3.discWithHoles 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := hdist z
    exact FloerAnalysis.mem_discWithHoles_two.2 ⟨by linarith, hz.ge, by linarith⟩
  have hs1 : sphere (1 : ℂ) (1 / 4) ⊆ Manifold3.discWithHoles 2 := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    have h1 := hdist z
    have h2 := norm_sub_norm_le z 1
    rw [norm_one] at h2
    exact FloerAnalysis.mem_discWithHoles_two.2 ⟨by linarith, by linarith, hz.ge⟩
  set c : Fin 3 → ℂ := ![0, 0, 1]
  set r : Fin 3 → ℝ := ![3, 1 / 4, 1 / 4]
  have hs : ∀ i, sphere (c i) (r i) ⊆ Manifold3.discWithHoles 2 := fun i => by
    fin_cases i
    exacts [hs3, hs0', hs1]
  have hsd : Pairwise fun i j => Disjoint (sphere (c i) (r i)) (sphere (c j) (r j)) := by
    intro i j hij
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 := hdist z
    have h2 := norm_sub_norm_le z 1
    rw [norm_one] at h2
    rw [mem_sphere_iff_norm] at hz hz'
    fin_cases i <;> fin_cases j <;> simp [c, r] at hij hz hz' <;> linarith
  choose m hm using fun i => hcurve (c i) (r i) (by fin_cases i <;> norm_num [r]) (hs i)
  have hrims : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set F)) =
      range fun i => (m i).range := by
    rw [funext hm]
    exact triple_eq_range (fun i => P '' sphere (c i) (r i)) (i := 1) (j := 2) (k := 0) (by decide)
      (by decide) (by decide)
  have hmw : ∀ i, F.point ∉ (m i).range := fun i hi => hPw (image_mono (hs i) (hm i ▸ hi))
  have hd : Pairwise fun i j => Disjoint (m i).range (m j).range := fun i j hij => by
    show Disjoint (m i).range (m j).range
    rw [hm, hm]
    exact (hsd hij).image hPi (hs i) (hs j)
  have h12 : F.IsCircleSystem {(m 1).range, (m 2).range} := by
    refine isCircleSystem_pair (hd (by decide)) (hmw 1) (hmw 2) ?_
    have h1 : (m 1).range ∪ (m 2).range =
        K.cap.invFun '' (Q '' sphere 0 (1 / 4) ∪ Q '' sphere 1 (1 / 4)) := by
      rw [hm, hm]
      exact ((image_union _ _ _).trans (congrArg₂ _ (image_image _ _ _) (image_image _ _ _))).symm
    rwa [h1]
  have hrims' : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k →
      ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set F)) =
        {(m k).range, (m i).range, (m j).range} := fun hij hik hjk =>
    hrims.trans (triple_eq_range (fun i => (m i).range) hij hik hjk).symm
  have h0 : ∀ {i j}, i ≠ j → i ≠ 0 → j ≠ 0 → F.IsCircleSystem {(m i).range, (m j).range} →
      F.IsCircleSystem {(m i).range, (m 0).range} := fun {i j} hij hi hj h =>
    isCircleSystem_pair (hd hi) (hmw i) (hmw 0) (isConnected_compl_rims hP hPi
      (hrims' (i := j) (j := 0) (k := i) hj hij.symm hi.symm) hPw h (hd hij) (hmw 0) (hd hi.symm))
  have hpair : ∀ i j, i ≠ j → F.IsCircleSystem {(m i).range, (m j).range} := by
    have h21 : F.IsCircleSystem {(m 2).range, (m 1).range} := pair_comm (m 1).range _ ▸ h12
    have h10 := h0 (i := 1) (j := 2) (by decide) (by decide) (by decide) h12
    have h20 := h0 (i := 2) (j := 1) (by decide) (by decide) (by decide) h21
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, pair_comm (m 1).range _ ▸ h10, pair_comm (m 2).range _ ▸ h20, h10,
      (hij rfl).elim, h12, h20, h21, (hij rfl).elim]
  refine ⟨F, m, fun g hg => ?_, fun i j hij => ⟨hd hij, hpair i j hij⟩,
    fun i j k hij hik hjk K' hK' => ?_⟩
  · have h1 := L.isSurfaceOfType (hg.of_homeomorph h₀.symm.toDiffeomorph.toHomeomorph)
    exact K.isSurfaceOfType (h1.of_homeomorph h.symm.toDiffeomorph.toHomeomorph)
  · obtain ⟨f, hf, hfm, -⟩ := K'.exists_isTrivial_of_pants hP hPi (a := m i) (b := m j)
      (hK' ▸ hrims' hij hik hjk)
      (hK' ▸ ((hpair k i hik.symm).isConnected_pair (.inl rfl) (.inr rfl)).isPreconnected)
      (W := {F.point}) isClosed_singleton rfl (disjoint_singleton_right.2 hPw)
    exact ⟨f, hf, hfm⟩

end FurtherProofs.FloerNaturality

end
