/-
A handlebody of genus three round three loops whose sticks meet in a vertex.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SphereHandlebody
import Canon.Lemmas.Skein.LollipopThreeGraph

/-!
# Three loops and a trivalent vertex in a handlebody

The graph `Skein.LollipopThreeGraph.graph` lies in an open disc with three holes.  The product of
the four quadratic functions that cut out this region is positive in it and has no critical point
on its boundary, so the part of the region where the product is not small is a disc with three
holes, and it contains the graph.

## Main results

* `FurtherTheorems.GraphLikeBasis.ThreeLoops.exists_isPlanarHandlebody`: the product of this disc and
  an interval, as a piece of the three-sphere.
-/

open scoped Manifold ContDiff Topology
open Set BordismB WRT Skein.LollipopThreeGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.ThreeLoops

/-- The function which is positive outside the disc of radius `5 / 2` round a middle. -/
def outer (k : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - mid k) ^ 2 + x 1 ^ 2 - 25 / 4

/-- The product of the four functions which cut out the region. -/
def margin (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1600 - x 0 ^ 2 - x 1 ^ 2) * ∏ k, outer k x

/-- The product is smooth. -/
theorem contDiff_margin : ContDiff ℝ ∞ margin := by
  unfold margin outer
  fun_prop

/-- The closed disc of radius `40` without the three open discs of radius `5 / 2`. -/
def closedRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ 1600 - x 0 ^ 2 - x 1 ^ 2 ∧ ∀ k, 0 ≤ outer k x}

/-- It is compact. -/
theorem isCompact_closedRegion : IsCompact closedRegion := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 40).of_isClosed_subset ?_ ?_
  · refine (isClosed_le continuous_const (by fun_prop)).and ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by unfold outer; fun_prop)
  · rintro x ⟨h, -⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- There the product is not negative. -/
theorem margin_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedRegion) : 0 ≤ margin x :=
  mul_nonneg hx.1 (Finset.prod_nonneg fun k _ => hx.2 k)

/-- The region is where the product is positive. -/
theorem mem_region_iff_margin {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ region ↔ x ∈ closedRegion ∧ 0 < margin x := by
  constructor
  · rintro ⟨h, h'⟩
    have h1 : 0 < 1600 - x 0 ^ 2 - x 1 ^ 2 := by linarith
    have h2 : ∀ k, 0 < outer k x := fun k => sub_pos.2 (h' k)
    exact ⟨⟨h1.le, fun k => (h2 k).le⟩, mul_pos h1 (Finset.prod_pos fun k _ => h2 k)⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    have h3 := h1.lt_of_ne' (left_ne_zero_of_mul h.ne')
    have h4 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h.ne')
    exact mem_region_iff.2 ⟨by linarith, fun k =>
      sub_pos.1 ((h2 k).lt_of_ne' (h4 k (Finset.mem_univ k)))⟩

/-- The product has no critical point on the boundary of the region. -/
theorem fderiv_margin_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (h : margin x = 0) :
    fderiv ℝ margin x ≠ 0 := by
  have hi : ∀ i, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  -- where only one factor vanishes, only its derivative counts
  have key : ∀ f g : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ y, margin y = f y * g y) →
      ∀ f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt f f' x → DifferentiableAt ℝ g x →
        f x = 0 → g x ≠ 0 → f' ≠ 0 → fderiv ℝ margin x ≠ 0 := by
    intro f g hm f' hf hg h0 hgx hf' hc
    have h1 := (hf.mul hg.hasFDerivAt).fderiv
    rw [show f * g = margin from funext fun y => (hm y).symm, hc, h0, zero_smul, zero_add] at h1
    exact (smul_ne_zero hgx hf') h1.symm
  have habs : ∀ k, outer k x = 0 → |x 0 - mid k| < 5 := fun k hk =>
    abs_lt_of_sq_lt_sq (by unfold outer at hk; nlinarith [sq_nonneg (x 1)]) (by norm_num)
  have hne : 1600 - x 0 ^ 2 - x 1 ^ 2 = 0 → ∀ k, outer k x ≠ 0 := fun h0 k hk => by
    have h1 := abs_lt.1 (habs k hk)
    unfold outer at hk
    fin_cases k <;> norm_num [mid] at h1 hk <;> nlinarith
  rcases mul_eq_zero.1 h with h1 | h1
  · refine key _ (fun y => ∏ k, outer k y) (fun y => rfl) _
      ((((hi 0).pow 2).const_sub 1600).sub ((hi 1).pow 2)) (by unfold outer; fun_prop) h1
      (Finset.prod_ne_zero_iff.2 fun k _ => hne h1 k) fun hc => ?_
    have h2 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f !₂[1, 0]) hc
    have h3 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f !₂[0, 1]) hc
    simp at h2 h3
    norm_num [h2, h3] at h1
  · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h1
    refine key (outer k)
      (fun y => (1600 - y 0 ^ 2 - y 1 ^ 2) * ∏ j ∈ Finset.univ.erase k, outer j y)
      (fun y => by
        rw [mul_left_comm, Finset.mul_prod_erase _ (outer · y) (Finset.mem_univ k), margin]) _
      (((((hi 0).sub_const (mid k)).pow 2).add ((hi 1).pow 2)).sub_const (25 / 4))
      (by unfold outer; fun_prop) hk (mul_ne_zero (fun h0 => hne h0 k hk)
        (Finset.prod_ne_zero_iff.2 fun j hj hj0 => Finset.ne_of_mem_erase hj
          (eq_of_abs_sub_lt (habs j hj0) (habs k hk)))) fun hc => ?_
    have h2 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f !₂[1, 0]) hc
    have h3 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f !₂[0, 1]) hc
    simp at h2 h3
    norm_num [outer, h2, h3] at hk

/-- The comb is closed. -/
theorem isClosed_comb : IsClosed comb := by
  have hb : Continuous bottom := by unfold bottom; fun_prop
  have h1 : IsClosed outline := (isClosed_Icc.preimage (by fun_prop)).and
    ((isClosed_le (by fun_prop) (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))
  have h2 : ∀ k, IsOpen (hole k) := fun k => (isOpen_lt continuous_const (by fun_prop)).and
    (isOpen_lt (by fun_prop) continuous_const)
  have h3 : comb = outline ∩ ⋂ k, (hole k)ᶜ := by
    ext x
    simp [comb]
  rw [h3]
  exact h1.inter (isClosed_iInter fun k => (h2 k).isClosed_compl)

/-- The product has no small critical values in the region, and it is not small on the comb. -/
theorem exists_le_margin :
    ∃ m > 0, ∀ x ∈ region, fderiv ℝ margin x = 0 ∨ x ∈ comb → m ≤ margin x := by
  have h1 : IsClosed {x | fderiv ℝ margin x = 0 ∨ x ∈ comb} :=
    (isClosed_eq (contDiff_margin.continuous_fderiv (by simp)) continuous_const).union isClosed_comb
  have h2 : ∀ x ∈ closedRegion ∩ {x | fderiv ℝ margin x = 0 ∨ x ∈ comb}, 0 < margin x := by
    rintro x ⟨hx, h | h⟩
    · exact (margin_nonneg hx).lt_of_ne' fun h0 => fderiv_margin_ne_zero h0 h
    · exact (mem_region_iff_margin.1 (comb_subset_region h)).2
  obtain ⟨m, hm, h⟩ := (isCompact_closedRegion.inter_right h1).exists_forall_le'
    contDiff_margin.continuous.continuousOn h2
  exact ⟨m, hm, fun x hx hx' => h x ⟨(mem_region_iff_margin.1 hx).1, hx'⟩⟩

/-- A function which shows the part of the region where the product is not small as a compact
surface with an open collar. -/
theorem exists_rounding : ∃ ρ : region → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧
    (∀ c, IsCompact {x | c ≤ ρ x}) ∧ (∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) ∧
      ∀ x ∈ Skein.LollipopThreeGraph.graph.support, 0 < ρ x := by
  obtain ⟨m, hm, h⟩ := exists_le_margin
  have hpos : ∀ x : region, 0 < margin x := fun x => (mem_region_iff_margin.1 x.2).2
  have hle : ∀ x : region, m ≤ margin x → 0 < 2 * m⁻¹ - (margin x)⁻¹ := fun x hx => by
    have := inv_anti₀ hm hx
    linarith [inv_pos.2 hm]
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x : region => 2 * m⁻¹ - (margin x)⁻¹ := fun x =>
    (contDiffAt_const.sub (contDiff_margin.contDiffAt.inv (hpos x).ne')).contMDiffAt.comp x
      (contMDiff_subtype_val x)
  refine ⟨_, hs, fun c => ?_, fun x hx hc => ?_, fun x hx => hle x (h x x.2 (Or.inr ?_))⟩
  · have h1 : IsCompact {x | x ∈ closedRegion ∧ 1 ≤ (2 * m⁻¹ - c) * margin x} :=
      isCompact_closedRegion.inter_right
        (isClosed_le continuous_const (continuous_const.mul contDiff_margin.continuous))
    have h2 : ∀ x : region, c ≤ 2 * m⁻¹ - (margin x)⁻¹ ↔ 1 ≤ (2 * m⁻¹ - c) * margin x := fun x => by
      rw [le_sub_comm, inv_le_iff_one_le_mul₀ (hpos x)]
    convert Topology.IsInducing.subtypeVal.isCompact_preimage' h1 (f := ((↑) : region → _))
      fun x hx => ⟨⟨x, mem_region_iff_margin.2 ⟨hx.1, ?_⟩⟩, rfl⟩ using 1
    · ext x
      exact (h2 x).trans (and_iff_right (mem_region_iff_margin.1 x.2).1).symm
    · refine (margin_nonneg hx.1).lt_of_ne' fun h0 => ?_
      have h3 : 1 ≤ (2 * m⁻¹ - c) * margin x := hx.2
      rw [show margin x = 0 from h0] at h3
      norm_num at h3
  · have hd : HasFDerivAt (fun y => 2 * m⁻¹ - (margin y)⁻¹)
        ((margin x ^ 2)⁻¹ • fderiv ℝ margin x) x.1 := by
      have h1 := (contDiff_margin.differentiable (by simp) x.1).hasFDerivAt
      refine (((hasDerivAt_inv (hpos x).ne').comp_hasFDerivAt x.1 h1).const_sub _).congr_fderiv ?_
      module
    have h1 : fderiv ℝ (fun y => 2 * m⁻¹ - (margin y)⁻¹) x.1 = 0 := by
      have h2 := ((Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
        (Manifold.isLocalDiffeomorph_subtype_val region x)
          hd.differentiableAt.mdifferentiableAt).1 ⟨(hs x).mdifferentiableAt (by simp), hc⟩).2
      rw [mfderiv_eq_fderiv] at h2
      exact h2
    rw [hd.fderiv, smul_eq_zero] at h1
    exact hx.not_gt (hle x (h x x.2
      (Or.inl (h1.resolve_left (inv_ne_zero (pow_ne_zero 2 (hpos x).ne'))))))
  · rwa [support_graph] at hx

/-- The region is not empty. -/
instance : Nonempty region := ⟨base⟩

/-- **A handlebody of genus three** with three loops, whose sticks meet in a vertex, at level zero.
It lies in the three-sphere. -/
theorem exists_isPlanarHandlebody :
    ∃ (o : Manifold.Orientation (𝓡 2) region) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S) (N : ExtendedBordismB S ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (κ : H.toBordismB.carrier → region × ℝ),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ ∀ point,
        IsPlanarHandlebody Skein.LollipopThreeGraph.graph o point (BandedPoints.empty S) H κ := by
  obtain ⟨ρ, hρ, hc, h0, hpos⟩ := exists_rounding
  refine GraphLikeBasis.exists_isPlanarHandlebody _ ?_ nonempty_homeomorph_region
    isDeformationRetract_support hρ hc h0 hpos
  simp only [Skein.StripGraph.pointEnds, Skein.StripGraph.halfEdges,
    Skein.LollipopThreeGraph.graph]
  decide

end FurtherTheorems.GraphLikeBasis.ThreeLoops
