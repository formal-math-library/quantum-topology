/-
Two crossings of opposite signs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.CrossingWinding
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Holes

/-!
# Signs of crossings

At a crossing along a fibre there are two signs: that of the normal derivative along the first
sphere and that of the derivative along the fibre.  A map to the circle off the spheres of a pair
makes both sums vanish, so some two crossings differ in both.

## Main definitions

* `HandleCalculus.Wall.IsCrossingAt`: a crossing with its two derivatives.

## Main results

* `HandleCalculus.Wall.sum_planeSign_eq_zero`: the signs along a sphere sum to zero.
* `HandleCalculus.Wall.IsSpherePair.exists_opposite`: two crossings differ in both signs.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z Z' M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The core in coordinates. -/
theorem chartTube_zero (F : SphereModel → M.carrier) (o : S2) (z : ℂ) :
    chartTube F o (z, 0) = F (planeChart o z, 0) :=
  congrArg (fun w => F (planeChart o z, w)) (map_zero Complex.orthonormalBasisOneI.repr)

/-- At `z` the first sphere crosses the second at its point `u`, the second being there the fibre
of the first; `D` is the normal derivative along the first and `C` the one along the fibre. -/
structure IsCrossingAt (F F' : SphereModel → M.carrier) (o o' : S2) (z u : ℂ)
    (C D : ℂ →L[ℝ] ℂ) : Prop where
  apply_eq : chartTube F o (z, 0) = chartTube F' o' (u, 0)
  fibre : ∀ᶠ x in 𝓝 ((z, 0) : ℂ × ℂ), (chartTube F o x ∈ sphereCore F' ↔ x.1 = z)
  hasFDerivAt_fibre :
    HasFDerivAt (fun v => (tubeCoords F' o' (chartTube F o (z, v))).1) C 0
  hasFDerivAt_normal : HasFDerivAt (fun w => crossingNormal F F' o o' (w, 0)) D z
  det_ne : D.det ≠ 0
  det_fibre_ne : C.det ≠ 0

/-- **The signs of the crossings along a sphere sum to zero.** -/
theorem sum_planeSign_eq_zero (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ) {ε : ℤ}
    (hε : ε ≠ 0)
    (hw' : ∀ (x : S2) (r : ℝ), 0 < r → (∀ w : R2, ‖w‖ ≤ r → F' (x, w) ∉ sphereCore F) →
      Circle.winding (fun z => f (F' (x, planeVector z))) 0 r = ε)
    {o o' : S2} (hN : F (-o, 0) ∉ sphereCore F') {P : Finset ℂ}
    (hP : ∀ z, chartTube F o (z, 0) ∈ sphereCore F' ↔ z ∈ P)
    (hr : ∀ z ∈ P, chartTube F o (z, 0) ∈ range (chartTube F' o')) {D : ℂ → ℂ →L[ℝ] ℂ}
    (hD : ∀ z ∈ P, HasFDerivAt (fun w => crossingNormal F F' o o' (w, 0)) (D z) z)
    (hdet : ∀ z ∈ P, (D z).det ≠ 0) :
    ∑ z ∈ P, planeSign (D z) = 0 := by
  classical
  have hFc := hF.isOpenEmbedding.continuous
  choose! r₀ hr₀ hwin using fun z hz =>
    exists_winding_crossing hF hF' hf hw' ((hP z).2 hz) (hr z hz) (hD z hz) (hdet z hz)
  -- one radius
  obtain ⟨r, ⟨hrd, hr1⟩, hr0⟩ := (((eventually_all_finset P).2 fun z hz =>
      (eventually_all_finset (P.erase z)).2 fun z' hz' =>
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
          (half_pos (dist_pos.2 (Finset.ne_of_mem_erase hz').symm))) :
          ∀ᶠ r in 𝓝[>] (0 : ℝ), r < dist z z' / 2)).and
    ((eventually_all_finset P).2 fun z hz =>
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hr₀ z hz)) :
        ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ r₀ z))).and self_mem_nhdsWithin |>.exists
  have hr0' : 0 < r := hr0
  -- the sphere outside the balls
  have hch := (isLocalDiffeomorph_planeChart o).contMDiff.continuous
  have hballs : IsOpen (⋃ z ∈ P, planeChart o '' ball z r) :=
    isOpen_biUnion fun z _ => (isLocalDiffeomorph_planeChart o).isOpenMap _ isOpen_ball
  let K : Set S2 := (⋃ z ∈ P, planeChart o '' ball z r)ᶜ
  have hK : IsCompact K := hballs.isClosed_compl.isCompact
  have hKout : ∀ x ∈ K, F (x, 0) ∉ sphereCore F' := fun x hx h => by
    by_cases hxo : x = -o
    · exact hN (hxo ▸ h)
    · have hz : planeCoord o x ∈ P := (hP _).1 (by
        rwa [chartTube_zero, planeChart_planeCoord hxo])
      exact hx (mem_iUnion₂.2 ⟨_, hz, _, mem_ball_self hr0', planeChart_planeCoord hxo⟩)
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : R2))) (hF'.isClosed_core.isOpen_compl.preimage hFc) (by
      rintro ⟨x, w⟩ ⟨hx, hw⟩
      obtain rfl : w = 0 := hw
      exact hKout x hx)
  -- the disc about the missing point
  let ζ₀ := planeCoord (-o) (-o)
  have hoo : -o ≠ -(-o) := by rw [neg_neg]; exact (ne_neg_of_mem_unit_sphere ℝ o).symm
  have hζ₀ : planeChart (-o) ζ₀ = -o := planeChart_planeCoord hoo
  have hcl : IsClosed (⋃ z ∈ P, planeChart o '' closedBall z r) :=
    (P.finite_toSet.isClosed_biUnion fun z _ =>
      ((isCompact_closedBall z r).image hch).isClosed)
  have hch' := (isLocalDiffeomorph_planeChart (-o)).contMDiff.continuous
  obtain ⟨R', hR', hR'sub⟩ := nhds_basis_closedBall.mem_iff.1
    ((hcl.isOpen_compl.preimage hch').mem_nhds (x := ζ₀) (show planeChart (-o) ζ₀ ∈
        (⋃ z ∈ P, planeChart o '' closedBall z r)ᶜ by
      rw [hζ₀]
      intro h
      obtain ⟨z, -, w, -, hw⟩ := mem_iUnion₂.1 h
      exact planeChart_ne o w hw))
  let C : Set S2 := (planeChart (-o) '' ball ζ₀ R')ᶜ
  have hCo : C ⊆ {-o}ᶜ := fun x hx h => hx ⟨ζ₀, mem_ball_self hR', hζ₀.trans h.symm⟩
  have hC : IsCompact (planeCoord o '' C) :=
    (((isLocalDiffeomorph_planeChart (-o)).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
      ).image_of_continuousOn fun x hx =>
        (contMDiffAt_planeCoord (hCo hx)).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := (hC.isBounded.union (P.finite_toSet.isCompact_biUnion fun z _ =>
    isCompact_closedBall z r).isBounded).subset_closedBall 0
  let R := max R₁ 0 + 1
  have hR : 0 < R := by positivity
  have hlt : ∀ z : ℂ, z ∈ planeCoord o '' C ∪ ⋃ z ∈ P, closedBall z r → ‖z‖ < R := fun z hz =>
    ((mem_closedBall_zero_iff.1 (hR₁ hz)).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  -- a parallel
  obtain ⟨v, ⟨hvwin, hvV⟩, hv0⟩ := (((eventually_all_finset P).2 fun z hz =>
      hwin z hz r hr0' (hr1 z hz)).and
    ((eventually_nhdsWithin_of_eventually_nhds ((hV.preimage
      planeVector.continuous).eventually_mem (show planeVector (0 : ℂ) ∈ V by
        rw [map_zero]; exact hV0 rfl))) : ∀ᶠ v in 𝓝[≠] (0 : ℂ), planeVector v ∈ V)).and
    self_mem_nhdsWithin |>.exists
  have hvne : v ≠ 0 := hv0
  have hoff : ∀ x ∈ K, F (x, planeVector v) ∈ (sphereCore F ∪ sphereCore F')ᶜ := fun x hx h =>
    h.elim (fun h => hvne (planeVector.map_eq_zero_iff.1 (hF.mem_core_iff.1 h)))
      fun h => hUV (mk_mem_prod (hU hx) hvV) h
  let g : ℂ → Circle := fun z => f (chartTube F o (z, v))
  have hg : ∀ z, planeChart o z ∈ K → chartTube F o (z, v) ∈ (sphereCore F ∪ sphereCore F')ᶜ :=
    fun z hz => hoff _ hz
  have hgc : ContinuousOn g (closedBall 0 R \ ⋃ z ∈ P, ball z r) := by
    refine hf.comp ((hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn fun z hz => hg z fun h => ?_
    obtain ⟨z', hz', w, hw, hwe⟩ := mem_iUnion₂.1 h
    exact hz.2 (mem_iUnion₂.2 ⟨z', hz', injective_planeChart o hwe ▸ hw⟩)
  have hsum := Circle.winding_eq_sum_holes (g := g) (q := 0) (R := R) P (ρ := fun _ => r) hR.le
    (fun _ _ => hr0') (fun z hz w hw => mem_ball_zero_iff.2
      (hlt w (Or.inr (mem_iUnion₂.2 ⟨z, hz, hw⟩))))
    (fun z hz z' hz' hne => closedBall_disjoint_closedBall (by
      have := hrd z hz z' (Finset.mem_erase.2 ⟨Ne.symm hne, hz'⟩)
      linarith)) hgc
  have hin : ∀ u : Circle, ∃ w ∈ ball ζ₀ R', planeChart (-o) w = planeChart o (0 + (R : ℂ) * u) :=
    fun u => by
      by_contra h
      have hmem : planeChart o (0 + (R : ℂ) * u) ∈ C := fun ⟨w, hw, he⟩ => h ⟨w, hw, he⟩
      have := hlt _ (Or.inl ⟨_, hmem, rfl⟩)
      rw [planeCoord_planeChart, zero_add, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hR.le] at this
      exact lt_irrefl _ this
  have hKdisc : ∀ w ∈ closedBall ζ₀ R', planeChart (-o) w ∈ K := fun w hw h => by
    obtain ⟨z, hz, w', hw', he⟩ := mem_iUnion₂.1 h
    exact hR'sub hw (mem_iUnion₂.2 ⟨z, hz, w', ball_subset_closedBall hw', he⟩)
  have hbig : Circle.winding g 0 R = 0 := by
    let ζ : Circle → ℂ := fun u => planeCoord (-o) (planeChart o (0 + (R : ℂ) * u))
    have hζ : ∀ u, ζ u ∈ ball ζ₀ R' ∧ planeChart (-o) (ζ u) = planeChart o (0 + (R : ℂ) * u) :=
      fun u => by
        obtain ⟨w, hw, he⟩ := hin u
        simp only [ζ, ← he, planeCoord_planeChart]
        exact ⟨hw, trivial⟩
    have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u : Circle => planeChart o (0 + (R : ℂ) * u))
        (contMDiffAt_planeCoord ((hζ u).2 ▸ planeChart_ne (-o) (ζ u))).continuousAt
        (hch.comp (by fun_prop)).continuousAt
    have hgs : ContinuousOn g (sphere 0 R) := hgc.mono fun z hz => ⟨sphere_subset_closedBall hz,
      fun h => by
        obtain ⟨z', hz', hb⟩ := mem_iUnion₂.1 h
        exact (hlt z (Or.inr (mem_iUnion₂.2 ⟨z', hz', ball_subset_closedBall hb⟩))).ne
          (mem_sphere_zero_iff_norm.1 hz)⟩
    rw [Circle.winding_eq_degree hR.le hgs,
      ← Circle.degree_const (f (F (planeChart (-o) ζ₀, planeVector v)))]
    refine Circle.degree_eq_of_homotopic ⟨{
      toFun := fun q => f (F (planeChart (-o)
        (AffineMap.lineMap (ζ q.2) ζ₀ (q.1 : ℝ)), planeVector v))
      continuous_toFun := hf.comp_continuous (hFc.comp ((hch'.comp
        (by simp only [AffineMap.lineMap_apply_module]; fun_prop)).prodMk continuous_const))
          fun q => hoff _ (hKdisc _ (ball_subset_closedBall ((convex_ball ζ₀ R').lineMap_mem
            (hζ q.2).1 (mem_ball_self hR') q.1.2)))
      map_zero_left := fun u => by
        simp only [Set.Icc.coe_zero, AffineMap.lineMap_apply_zero, (hζ u).2]
        rfl
      map_one_left := fun u => by
        simp only [Set.Icc.coe_one, AffineMap.lineMap_apply_one]
        rfl }⟩
  rw [hbig, Finset.sum_congr rfl fun z hz => hvwin z hz, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.1 hsum.symm).resolve_left hε

/-- The data of a crossing along a fibre, and the normal derivative along the second sphere. -/
theorem exists_isCrossingAt (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {o o' : S2}
    {z u : ℂ} (he : chartTube F o (z, 0) = chartTube F' o' (u, 0))
    (hfib : ∀ᶠ x in 𝓝 ((z, 0) : ℂ × ℂ), (chartTube F o x ∈ sphereCore F' ↔ x.1 = z)) :
    ∃ C D E : ℂ →L[ℝ] ℂ, IsCrossingAt F F' o o' z u C D ∧
      HasFDerivAt (fun w => crossingNormal F' F o' o (w, 0)) E u ∧ E.det * C.det = 1 := by
  let τ := tubeCoords F' o' ∘ chartTube F o
  let τ' := tubeCoords F o ∘ chartTube F' o'
  have hr : chartTube F o (z, 0) ∈ range (chartTube F' o') := he ▸ mem_range_self _
  have hr' : chartTube F' o' (u, 0) ∈ range (chartTube F o) := he ▸ mem_range_self _
  have h1 : τ (z, 0) = (u, 0) := by simp only [τ, comp_apply, he, hF'.tubeCoords_chartTube]
  have h2 : τ' (u, 0) = (z, 0) := by simp only [τ', comp_apply, ← he, hF.tubeCoords_chartTube]
  have hd : HasFDerivAt τ (fderiv ℝ τ (z, 0)) (z, 0) :=
    ((contDiffAt_tubeCoords_chartTube hF hF' hr).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt τ' (fderiv ℝ τ' (u, 0)) (u, 0) :=
    ((contDiffAt_tubeCoords_chartTube hF' hF hr').differentiableAt (by simp)).hasFDerivAt
  let T := fderiv ℝ τ (z, 0)
  let T' := fderiv ℝ τ' (u, 0)
  have hinv : ∀ x, T' (T x) = x := by
    have hc : HasFDerivAt (τ' ∘ τ) (T'.comp T) (z, 0) := HasFDerivAt.comp _ (h1.symm ▸ hd') hd
    have hid : τ' ∘ τ =ᶠ[𝓝 (z, 0)] id := by
      filter_upwards [((hF'.isOpen_range_chartTube o').preimage
        (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hr] with x hx
      simp only [τ, τ', comp_apply, hF'.chartTube_tubeCoords hx, hF.tubeCoords_chartTube, id]
    have := (hc.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
    exact fun x => congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L x) this
  have hinv' : ∀ x, T (T' x) = x := fun x => by
    have hinj : Injective T := LeftInverse.injective hinv
    obtain ⟨y, rfl⟩ := (LinearMap.injective_iff_surjective (f := (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj x
    exact congrArg T (hinv y)
  let il : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ
  let ir : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inr ℝ ℂ ℂ
  let C := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (T.comp ir)
  let D := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (T.comp il)
  let E := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (T'.comp il)
  have hil : ∀ w : ℂ, HasFDerivAt (fun w : ℂ => (w, (0 : ℂ))) il w := fun w =>
    ((hasFDerivAt_id w).prodMk (hasFDerivAt_const (0 : ℂ) w)).congr_fderiv rfl
  have hir : HasFDerivAt (fun v : ℂ => (z, v)) ir 0 :=
    ((hasFDerivAt_const z (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).congr_fderiv rfl
  have hDd : HasFDerivAt (fun w => crossingNormal F F' o o' (w, 0)) D z :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (f := fun w : ℂ => (w, (0 : ℂ))) z
      (hil z)
  have hEd : HasFDerivAt (fun w => crossingNormal F' F o' o (w, 0)) E u :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd').comp
      (f := fun w : ℂ => (w, (0 : ℂ))) u (hil u)
  have hCd : HasFDerivAt (fun v => (tubeCoords F' o' (chartTube F o (z, v))).1) C 0 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (f := fun v : ℂ => (z, v)) 0 hir
  -- the normal coordinate vanishes along the fibre
  have hN : HasFDerivAt (fun v => crossingNormal F F' o o' (z, v))
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (T.comp ir)) 0 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (f := fun v : ℂ => (z, v)) 0 hir
  have hN0 : (fun v => crossingNormal F F' o o' (z, v)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : ContinuousAt (fun v : ℂ => (z, v)) 0 := by fun_prop
    filter_upwards [hc.eventually hfib, hc.eventually
      (((hF'.isOpen_range_chartTube o').preimage
        (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hr)] with v hv hv'
    exact (hF'.chartTube_mem_core_iff o').1
      ((hF'.chartTube_tubeCoords hv').symm ▸ hv.2 rfl)
  have hzero : ∀ v, (T (0, v)).2 = 0 := fun v =>
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ((hN.congr_of_eventuallyEq hN0.symm).unique
      (hasFDerivAt_const 0 0))
  have hEC : ∀ v, E (C v) = v := fun v => by
    show (T' ((T (0, v)).1, 0)).2 = v
    rw [show ((T (0, v)).1, (0 : ℂ)) = T (0, v) from Prod.ext rfl (hzero v).symm]
    exact congrArg Prod.snd (hinv (0, v))
  have hCdet : E.det * C.det = 1 := by
    show LinearMap.det (E : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (C : ℂ →ₗ[ℝ] ℂ) = 1
    rw [← LinearMap.det_comp, show (E : ℂ →ₗ[ℝ] ℂ).comp (C : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from
      LinearMap.ext hEC, LinearMap.det_id]
  have hDsurj : Surjective D := fun w => ⟨(T' (0, w)).1, by
    show (T ((T' (0, w)).1, 0)).2 = w
    have h := congrArg Prod.snd (hinv' (0, w))
    rw [show T' (0, w) = ((T' (0, w)).1, 0) + (0, (T' (0, w)).2) by simp, map_add] at h
    simpa [hzero] using h⟩
  have hDdet : D.det ≠ 0 := fun h0 => by
    have hbij : Bijective (D : ℂ →ₗ[ℝ] ℂ) :=
      ⟨LinearMap.injective_iff_surjective.2 hDsurj, hDsurj⟩
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (D : ℂ →ₗ[ℝ] ℂ) hbij)).ne_zero h0
  exact ⟨C, D, E, ⟨he, hfib, hCd, hDd, hDdet, right_ne_zero_of_mul_eq_one hCdet⟩, hEd, hCdet⟩

/-- Two families of signs with vanishing sums differ together at some two members. -/
private theorem exists_opposite_of_sum {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {a b : ι → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) (ha0 : ∑ i ∈ S, a i = 0)
    (hb0 : ∑ i ∈ S, b i = 0) : ∃ p ∈ S, ∃ q ∈ S, a p ≠ a q ∧ b p ≠ b q := by
  have hdiff : ∀ c : ι → ℤ, (∀ i, c i = 1 ∨ c i = -1) → ∑ i ∈ S, c i = 0 → ∀ p ∈ S,
      ∃ q ∈ S, c q ≠ c p := fun c hc h0 p hp => by
    by_contra! h
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hS.card_pos.ne' (by exact_mod_cast h0)
    · rcases hc p with h1 | h1 <;> omega
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq, hqp⟩ := hdiff a ha ha0 p hp
  obtain ⟨r, hr, hrp⟩ := hdiff b hb hb0 p hp
  by_cases hbq : b q = b p
  · by_cases har : a r = a p
    · exact ⟨q, hq, r, hr, fun h => hqp (h.trans har), fun h => hrp (h.symm.trans hbq)⟩
    · exact ⟨r, hr, p, hp, har, hrp⟩
  · exact ⟨q, hq, p, hp, hqp, hbq⟩

/-- Different signs of nonzero determinants. -/
private theorem det_mul_neg_of_planeSign_ne {A B : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : planeSign A ≠ planeSign B) : A.det * B.det < 0 := by
  unfold planeSign at h
  rcases lt_or_gt_of_ne hA with ha | ha <;> rcases lt_or_gt_of_ne hB with hb | hb
  · simp [ha.not_gt, hb.not_gt] at h
  · exact mul_neg_of_neg_of_pos ha hb
  · exact mul_neg_of_pos_of_neg ha hb
  · simp [ha, hb] at h

/-- **Two crossings of a pair differ in both signs.** -/
theorem IsSpherePair.exists_opposite (h : IsSpherePair Z Z' M F F') {s : Finset S2}
    (hs : IsCrossed F F' s) (hne : s.Nonempty) :
    ∃ (o o' : S2) (z₁ z₂ u₁ u₂ : ℂ) (C₁ C₂ D₁ D₂ : ℂ →L[ℝ] ℂ),
      planeChart o z₁ ∈ s ∧ planeChart o z₂ ∈ s ∧ z₁ ≠ z₂ ∧
      IsCrossingAt F F' o o' z₁ u₁ C₁ D₁ ∧ IsCrossingAt F F' o o' z₂ u₂ C₂ D₂ ∧
      C₁.det * C₂.det < 0 ∧ D₁.det * D₂.det < 0 := by
  classical
  have hF := h.sphereTube
  have hF' := h.sphereTube'
  have hfin : (sphereCore F ∩ sphereCore F').Finite := by
    rw [hs.1]; exact s.finite_toSet.image _
  obtain ⟨x₀, r, hr, hd⟩ := hF.exists_meridian_avoiding hF'.isClosed_core hfin
  obtain ⟨x₀', r', hr', hd'⟩ := hF'.exists_meridian_avoiding hF.isClosed_core
    (inter_comm _ _ ▸ hfin)
  obtain ⟨f, ε, hf, hw, hw'⟩ := h.exists_circleMap hfin
  let o := -x₀
  let o' := -x₀'
  have hN : F (-o, 0) ∉ sphereCore F' := by simpa [o] using hd 0 (by simpa using hr.le)
  have hN' : F' (-o', 0) ∉ sphereCore F := by simpa [o'] using hd' 0 (by simpa using hr'.le)
  have hso : ∀ x ∈ s, x ≠ -o := fun x hx he =>
    hN (he ▸ (hs.1.symm.subset ⟨x, hx, rfl⟩).2)
  let P := s.image (planeCoord o)
  have hP : ∀ z, chartTube F o (z, 0) ∈ sphereCore F' ↔ z ∈ P := fun z => by
    rw [chartTube_zero]
    constructor
    · intro hz
      obtain ⟨x, hx, hxe⟩ := hs.1.subset ⟨⟨(planeChart o z, 0), rfl, rfl⟩, hz⟩
      obtain rfl : x = planeChart o z := congrArg Prod.fst (hF.injective hxe)
      exact Finset.mem_image.2 ⟨_, hx, planeCoord_planeChart o z⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [planeChart_planeCoord (hso x hx)]
      exact (hs.1.symm.subset ⟨x, hx, rfl⟩).2
  have hr0 : ∀ z ∈ P, chartTube F o (z, 0) ∈ range (chartTube F' o') := fun z hz => by
    obtain ⟨⟨x, w⟩, hw0, hx⟩ := (hP z).2 hz
    obtain rfl : w = 0 := hw0
    rw [range_chartTube]
    refine ⟨(x, 0), ⟨fun he : x = -o' => hN' ?_, trivial⟩, hx⟩
    rw [← he, hx, chartTube_zero]
    exact ⟨_, rfl, rfl⟩
  let g : ℂ → ℂ := fun z => (tubeCoords F' o' (chartTube F o (z, 0))).1
  have hgz : ∀ z ∈ P, chartTube F o (z, 0) = chartTube F' o' (g z, 0) := fun z hz => by
    conv_lhs => rw [← hF'.chartTube_tubeCoords (hr0 z hz)]
    refine congrArg _ (Prod.ext rfl ?_)
    exact (hF'.chartTube_mem_core_iff o').1
      ((hF'.chartTube_tubeCoords (hr0 z hz)).symm ▸ (hP z).2 hz)
  have hfib : ∀ z ∈ P, ∀ᶠ x in 𝓝 ((z, 0) : ℂ × ℂ),
      (chartTube F o x ∈ sphereCore F' ↔ x.1 = z) := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨U, hU, hpU, hUe⟩ := hs.2 p hp
    have hA := (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous
    have hmem : chartTube F o (planeCoord o p, 0) ∈ U := by
      rwa [chartTube_zero, planeChart_planeCoord (hso p hp)]
    filter_upwards [(hU.preimage hA).mem_nhds hmem] with x hx
    constructor
    · intro hc
      obtain ⟨q, hq, hqe⟩ := (hUe.subset ⟨hc, hx⟩).1
      have hq1 : q.1 = planeChart o x.1 := congrArg Prod.fst (hF.injective hqe)
      rw [← show q.1 = p from hq.1, hq1, planeCoord_planeChart]
    · intro h1
      refine (hUe.symm.subset ⟨⟨_, ⟨?_, trivial⟩, rfl⟩, hx⟩).1
      rw [h1, planeChart_planeCoord (hso p hp)]
      rfl
  choose! C D E hcr hE hEC using fun z hz => exists_isCrossingAt hF hF' (hgz z hz) (hfib z hz)
  -- along the first sphere
  have hsumD : ∑ z ∈ P, planeSign (D z) = 0 :=
    sum_planeSign_eq_zero hF hF' hf ε.ne_zero hw' hN hP hr0
      (fun z hz => (hcr z hz).hasFDerivAt_normal) fun z hz => (hcr z hz).det_ne
  -- along the second
  have hgi : InjOn g P := fun a ha b hb hab => by
    have h2 := (hgz a ha).trans ((congrArg (fun w => chartTube F' o' (w, 0)) hab).trans
      (hgz b hb).symm)
    exact congrArg Prod.fst (hF.injective_chartTube o h2)
  have hP' : ∀ u, chartTube F' o' (u, 0) ∈ sphereCore F ↔ u ∈ P.image g := fun u => by
    constructor
    · intro hu
      obtain ⟨x, hx, hxe⟩ := hs.1.subset
        ⟨hu, (hF'.chartTube_mem_core_iff o').2 rfl⟩
      have hz : planeCoord o x ∈ P := Finset.mem_image.2 ⟨x, hx, rfl⟩
      refine Finset.mem_image.2 ⟨_, hz, ?_⟩
      have h2 := hgz _ hz
      rw [chartTube_zero, planeChart_planeCoord (hso x hx), show F (x, 0) = _ from hxe] at h2
      exact (congrArg Prod.fst (hF'.injective_chartTube o' h2)).symm
    · intro hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
      rw [← hgz z hz]
      exact (hF.chartTube_mem_core_iff o).2 rfl
  let E' : ℂ → ℂ →L[ℝ] ℂ := fun u => fderiv ℝ (fun w => crossingNormal F' F o' o (w, 0)) u
  have hE' : ∀ z ∈ P, E' (g z) = E z := fun z hz => (hE z hz).fderiv
  have hEdet : ∀ z ∈ P, (E z).det ≠ 0 := fun z hz => left_ne_zero_of_mul_eq_one (hEC z hz)
  have hsumC : ∑ z ∈ P, planeSign (C z) = 0 := by
    have hsum := sum_planeSign_eq_zero hF' hF (union_comm (sphereCore F) _ ▸ hf) one_ne_zero hw
      (o := o') (o' := o) (P := P.image g) (D := E') hN' hP' ?_ ?_ ?_
    · rw [Finset.sum_image hgi] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have h1 := hEC z hz
      have h2 : 0 < (E z).det ↔ 0 < (C z).det :=
        ⟨fun h => pos_of_mul_pos_right (h1.symm ▸ one_pos) h.le,
          fun h => pos_of_mul_pos_left (h1.symm ▸ one_pos) h.le⟩
      rw [hE' z hz, planeSign, planeSign, if_congr h2 rfl rfl]
    all_goals
      intro u hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    · exact hgz z hz ▸ mem_range_self _
    · rw [hE' z hz]; exact hE z hz
    · rw [hE' z hz]; exact hEdet z hz
  obtain ⟨z₁, hz₁, z₂, hz₂, hD12, hC12⟩ := exists_opposite_of_sum (hne.image (planeCoord o))
    (a := fun z => planeSign (D z)) (b := fun z => planeSign (C z))
    (fun z => by unfold planeSign; split_ifs <;> simp)
    (fun z => by unfold planeSign; split_ifs <;> simp) hsumD hsumC
  have hmem : ∀ z ∈ P, planeChart o z ∈ s := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rwa [planeChart_planeCoord (hso x hx)]
  exact ⟨o, o', z₁, z₂, g z₁, g z₂, C z₁, C z₂, D z₁, D z₂, hmem z₁ hz₁, hmem z₂ hz₂,
    fun he => hD12 (by simp only [he]), hcr z₁ hz₁, hcr z₂ hz₂,
    det_mul_neg_of_planeSign_ne (hcr z₁ hz₁).det_fibre_ne (hcr z₂ hz₂).det_fibre_ne hC12,
    det_mul_neg_of_planeSign_ne (hcr z₁ hz₁).det_ne (hcr z₂ hz₂).det_ne hD12⟩

end HandleCalculus.Wall
