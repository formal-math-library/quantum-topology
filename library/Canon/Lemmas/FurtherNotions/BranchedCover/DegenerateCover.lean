/-
Maps onto the 3-sphere that fail to be branched coverings over a great circle in one respect.
-/
import Canon.Lemmas.BranchedCover.ComponentBasis
import Canon.Lemmas.BranchedCover.PolarCover
import Mathlib.Topology.LocalAtTarget

/-!
# Degenerate branched coverings of the 3-sphere

The great circle `Sphere3.greatCircle` is `{x | x 2 = x 3 = 0}`.  Each of the following maps onto
the 3-sphere is a covering off this circle and lacks one property of a branched covering over it.

* `DegenerateCover.Glued`: two copies of the sphere, glued along the circle.  The neighbourhoods of
  the glued points fall apart off the circle.
* `DegenerateCover.blownProj`: the solid torus `D² × S¹`, whose boundary lies over the circle.  The
  components of the preimages of small neighbourhoods are not small.
* `DegenerateCover.Doubled`: the sphere with a point of the circle counted twice.  It is not a
  Hausdorff space.
* The projection of infinitely many copies of the sphere.  Their union is not compact.
* `DegenerateCover.unevenProj`: one copy of the sphere with the identity and one with the map
  `Sphere3.polarCover`, which doubles the angle around the circle.  No deck transformation exchanges
  the two copies.
-/

open Set Topology Metric Sphere3

noncomputable section

namespace FurtherNotions.DegenerateCover

/-- The 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A closed continuous map that is one-to-one over an open set is a covering there. -/
theorem isCoveringMapOn_of_existsUnique {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {p : M → X} (hp : Continuous p) (hcl : IsClosedMap p) {U : Set X} (hU : IsOpen U)
    (h : ∀ y ∈ U, ∃! x, p x = y) : IsCoveringMapOn p U := by
  have hh : IsHomeomorph (U.restrictPreimage p) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hp.restrictPreimage, hcl.restrictPreimage U, fun a b hab => ?_, fun y => ?_⟩
    · obtain ⟨x, -, hx⟩ := h _ b.2
      exact Subtype.ext ((hx _ (congrArg Subtype.val hab)).trans (hx _ rfl).symm)
    · obtain ⟨x, hx, -⟩ := h y y.2
      exact ⟨⟨x, by rw [mem_preimage, hx]; exact y.2⟩, Subtype.ext hx⟩
  exact .of_isCoveringMap_restrictPreimage _ hU (hU.preimage hp)
    (IsCoveringMap.comp_homeomorph (f := id) isEvenlyCovered_id hh.homeomorph)

/-- The great circle is closed. -/
theorem isClosed_greatCircle : IsClosed greatCircle :=
  (isClosed_eq (f := fun x : S3 => x.1 2) (by fun_prop) continuous_const).inter
    (isClosed_eq (f := fun x : S3 => x.1 3) (by fun_prop) continuous_const)

/-! ### Two copies of the sphere glued along the circle -/

/-- The distance from the great circle, up to a homeomorphism of the line. -/
def radius (x : S3) : ℝ := √(x.1 2 ^ 2 + x.1 3 ^ 2)

/-- The function `radius` is continuous. -/
theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- The function `radius` vanishes exactly on the great circle. -/
theorem radius_eq_zero_iff {x : S3} : radius x = 0 ↔ x ∈ greatCircle := by
  rw [radius, Real.sqrt_eq_zero (by positivity)]
  constructor
  · exact fun h => ⟨by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)],
      by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]⟩
  · rintro ⟨h2, h3⟩
    rw [h2, h3]
    norm_num

/-- Two copies of the 3-sphere glued along the great circle. -/
abbrev Glued : Type := {q : S3 × ℝ // |q.2| = radius q.1}

/-- The projection of the two glued copies to the sphere. -/
def Glued.proj (q : Glued) : S3 := q.1.1

/-- The two copies of the sphere. -/
def Glued.sheet (q : S3 × Bool) : Glued :=
  ⟨(q.1, bif q.2 then radius q.1 else -radius q.1), by
    have h : 0 ≤ radius q.1 := Real.sqrt_nonneg _
    cases q.2 <;> simp [abs_of_nonneg h]⟩

namespace Glued

theorem proj_sheet (q : S3 × Bool) : proj (sheet q) = q.1 := rfl

theorem continuous_proj : Continuous proj := continuous_fst.comp continuous_subtype_val

theorem continuous_sheet : Continuous sheet := by
  refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
  refine continuous_prod_of_discrete_right.2 fun b => ?_
  cases b
  · exact continuous_radius.neg
  · exact continuous_radius

theorem surjective_sheet : Function.Surjective sheet := by
  rintro ⟨⟨x, s⟩, hs⟩
  have hs : |s| = radius x := hs
  rcases le_total 0 s with h | h
  · exact ⟨(x, true), Subtype.ext (Prod.ext rfl (by simpa [sheet, abs_of_nonneg h] using hs.symm))⟩
  · refine ⟨(x, false), Subtype.ext (Prod.ext rfl ?_)⟩
    show -radius x = s
    rw [← hs, abs_of_nonpos h, neg_neg]

theorem surjective_proj : Function.Surjective proj := fun x => ⟨sheet (x, true), rfl⟩

instance : CompactSpace Glued := by
  rw [← isCompact_univ_iff, ← surjective_sheet.range_eq]
  exact isCompact_range continuous_sheet

instance : LocallyConnectedSpace Glued :=
  have := locallyConnectedSpace_sphere
  (continuous_sheet.isClosedMap.isQuotientMap continuous_sheet
    surjective_sheet).isCoinducing.locallyConnectedSpace

/-- The involution that exchanges the two copies. -/
def flip (q : Glued) : Glued := ⟨(q.1.1, -q.1.2), (abs_neg q.1.2).trans q.2⟩

theorem continuous_flip : Continuous flip :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _

theorem flip_flip (q : Glued) : flip (flip q) = q :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

theorem proj_eq_iff (q q' : Glued) : proj q = proj q' ↔ q' = q ∨ q' = flip q := by
  constructor
  · intro h
    have h1 : |q'.1.2| = |q.1.2| := by rw [q.2, q'.2]; exact congrArg radius h.symm
    exact (abs_eq_abs.1 h1).imp (fun h2 => Subtype.ext (Prod.ext h.symm h2))
      fun h2 => Subtype.ext (Prod.ext h.symm h2)
  · rintro (rfl | rfl) <;> rfl

theorem flip_eq_self_iff (q : Glued) : flip q = q ↔ proj q ∈ greatCircle := by
  rw [← radius_eq_zero_iff, show radius (proj q) = |q.1.2| from q.2.symm, abs_eq_zero]
  constructor
  · intro h
    have h1 : -q.1.2 = q.1.2 := congrArg (fun a : Glued => a.1.2) h
    linarith
  · intro h
    exact Subtype.ext (Prod.ext rfl (by show -q.1.2 = q.1.2; rw [h, neg_zero]))

theorem finite_preimage (y : S3) : (proj ⁻¹' {y}).Finite :=
  (toFinite {sheet (y, true), flip (sheet (y, true))}).subset fun _ hq =>
    (proj_eq_iff (sheet (y, true)) _).1 (Eq.symm hq)

/-- Off the circle the projection is a covering with two sheets. -/
theorem isCoveringMapOn_proj : IsCoveringMapOn proj greatCircleᶜ := fun y hy => by
  have hq : IsQuotientMap proj :=
    continuous_proj.isClosedMap.isQuotientMap continuous_proj surjective_proj
  exact (isEvenlyCovered_fin_two_of_involution hq continuous_flip flip_flip proj_eq_iff
    (x := sheet (y, true)) fun h => hy ((flip_eq_self_iff _).1 h)).to_isEvenlyCovered_preimage

theorem dense_preimage_compl : Dense (proj ⁻¹' greatCircleᶜ) := by
  have h := surjective_sheet.denseRange.dense_image continuous_sheet
    (dense_compl_greatCircle.prod (dense_univ (X := Bool)))
  refine h.mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hq.1

/-- The components of the preimages of small neighbourhoods are small. -/
theorem spread (q : Glued) : (𝓝 q).HasBasis (fun U : Set S3 => IsOpen U ∧ proj q ∈ U)
    fun U => connectedComponentIn (proj ⁻¹' U) q :=
  BranchedCover.hasBasis_connectedComponentIn_preimage continuous_proj continuous_proj.isClosedMap q
    (finite_preimage _)

/-- The neighbourhoods of a glued point fall apart off the circle. -/
theorem not_isConnected {q : Glued} (hq : proj q ∈ greatCircle) {V : Set Glued} (hV : V ∈ 𝓝 q) :
    ¬ IsConnected (V ∩ proj ⁻¹' greatCircleᶜ) := fun h => by
  have hc : Continuous fun a : Glued => a.1.2 := continuous_snd.comp continuous_subtype_val
  -- near `q` there are points of both copies off the circle
  have key : ∀ b, ∃ x ∉ greatCircle, sheet (x, b) ∈ V := fun b => by
    have hb : sheet (proj q, b) = q := by
      have h0 := radius_eq_zero_iff.2 hq
      refine Subtype.ext (Prod.ext rfl ?_)
      have h1 : q.1.2 = 0 := abs_eq_zero.1 (q.2.trans h0)
      show (bif b then radius (proj q) else -radius (proj q)) = q.1.2
      cases b <;> simp [h0, h1]
    have hs : ContinuousAt (fun x => sheet (x, b)) (proj q) :=
      (continuous_sheet.comp (by fun_prop : Continuous fun x : S3 => (x, b))).continuousAt
    obtain ⟨x, hxV, hx⟩ := mem_closure_iff_nhds.1 (dense_compl_greatCircle (proj q)) _
      (hs.preimage_mem_nhds (hb.symm ▸ hV))
    exact ⟨x, hx, hxV⟩
  obtain ⟨x, hx, hxV⟩ := key true
  obtain ⟨y, hy, hyV⟩ := key false
  have hpos : ∀ {z}, z ∉ greatCircle → 0 < radius z := fun hz =>
    (Real.sqrt_nonneg _).lt_of_ne fun h0 => hz (radius_eq_zero_iff.1 h0.symm)
  obtain ⟨a, ⟨-, ha⟩, ha0⟩ := h.isPreconnected.intermediate_value ⟨hyV, hy⟩ ⟨hxV, hx⟩
    hc.continuousOn (show (0 : ℝ) ∈ Icc (-radius y) (radius x) from
      ⟨by linarith [hpos hy], (hpos hx).le⟩)
  exact ha (radius_eq_zero_iff.1 (a.2.symm.trans (abs_eq_zero.2 ha0)))

end Glued

/-! ### A torus over the circle -/

/-- The map `(z, u) ↦ (z, √(1 - |z|²) u)` of the solid torus onto the 3-sphere.  It is one-to-one
off the boundary torus, which goes to the great circle. -/
def blownProj (q : closedBall (0 : ℂ) 1 × Circle) : S3 :=
  ⟨!₂[q.1.1.re, q.1.1.im, √(1 - ‖q.1.1‖ ^ 2) * (q.2 : ℂ).re, √(1 - ‖q.1.1‖ ^ 2) * (q.2 : ℂ).im],
    mem_sphere_of_sum_sq (by
      have h1 : ‖q.1.1‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 q.1.2)
      have h2 := Real.sq_sqrt (sub_nonneg.2 h1)
      have h3 : (q.2 : ℂ).re ^ 2 + (q.2 : ℂ).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
      have h4 : ‖q.1.1‖ ^ 2 = q.1.1.re ^ 2 + q.1.1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      simp only [Matrix.cons_val]
      rw [mul_pow, mul_pow, h2, ← h4]
      linear_combination (1 - ‖q.1.1‖ ^ 2) * h3)⟩

theorem continuous_blownProj : Continuous blownProj := by
  unfold blownProj
  fun_prop

theorem sqrt_eq_zero_iff (z : closedBall (0 : ℂ) 1) : √(1 - ‖z.1‖ ^ 2) = 0 ↔ ‖z.1‖ = 1 := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  rw [Real.sqrt_eq_zero (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1)), sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem blownProj_mem_iff (q : closedBall (0 : ℂ) 1 × Circle) :
    blownProj q ∈ greatCircle ↔ ‖q.1.1‖ = 1 := by
  rw [← sqrt_eq_zero_iff]
  constructor
  · rintro ⟨h2, h3⟩
    by_contra h
    exact q.2.coe_ne_zero (Complex.ext ((mul_eq_zero.1 h2).resolve_left h)
      ((mul_eq_zero.1 h3).resolve_left h))
  · intro h
    exact ⟨mul_eq_zero_of_left h _, mul_eq_zero_of_left h _⟩

/-- Off the circle the projection is one-to-one. -/
theorem existsUnique_blownProj {y : S3} (hy : y ∉ greatCircle) : ∃! q, blownProj q = y := by
  have hy1 := sum_sq_eq_one y
  have hw : (⟨y.1 2, y.1 3⟩ : ℂ) ≠ 0 := fun h => hy ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hz : ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ ^ 2 = y.1 0 ^ 2 + y.1 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hr : √(1 - ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ ^ 2) = ‖(⟨y.1 2, y.1 3⟩ : ℂ)‖ := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (norm_pos_iff.2 hw), ← sq, Complex.sq_norm,
      Complex.normSq_apply, hz]
    linarith
  have hz1 : ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [hz]
    nlinarith [sq_nonneg (y.1 2), sq_nonneg (y.1 3)]
  have hu : (‖(⟨y.1 2, y.1 3⟩ : ℂ)‖ : ℂ) * Circle.exp (Complex.arg ⟨y.1 2, y.1 3⟩) =
      ⟨y.1 2, y.1 3⟩ := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨(⟨⟨y.1 0, y.1 1⟩, mem_closedBall_zero_iff.2 hz1⟩,
    Circle.exp (Complex.arg ⟨y.1 2, y.1 3⟩)), ?_, ?_⟩
  · refine ext_coord rfl rfl ?_ ?_
    · refine Eq.trans ?_ (congrArg Complex.re hu)
      rw [Complex.re_ofReal_mul, ← hr]
      rfl
    · refine Eq.trans ?_ (congrArg Complex.im hu)
      rw [Complex.im_ofReal_mul, ← hr]
      rfl
  · rintro ⟨z, u⟩ rfl
    refine Prod.ext (Subtype.ext rfl) (Circle.ext ?_)
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) (Eq.trans ?_ hu.symm)
    rw [← hr]
    exact Complex.ext (Complex.re_ofReal_mul _ _) (Complex.im_ofReal_mul _ _)

theorem surjective_blownProj : Function.Surjective blownProj := fun y => by
  by_cases hy : y ∈ greatCircle
  · have hy1 := sum_sq_eq_one y
    have hz : ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply]
      rw [hy.1, hy.2] at hy1
      linarith
    refine ⟨(⟨⟨y.1 0, y.1 1⟩, mem_closedBall_zero_iff.2 hz.le⟩, 1), ext_coord rfl rfl ?_ ?_⟩
    · exact (mul_eq_zero_of_left ((sqrt_eq_zero_iff _).2 hz) _).trans hy.1.symm
    · exact (mul_eq_zero_of_left ((sqrt_eq_zero_iff _).2 hz) _).trans hy.2.symm
  · exact (existsUnique_blownProj hy).exists

/-- Off the circle the projection is a covering with one sheet. -/
theorem isCoveringMapOn_blownProj : IsCoveringMapOn blownProj greatCircleᶜ :=
  isCoveringMapOn_of_existsUnique continuous_blownProj continuous_blownProj.isClosedMap
    isClosed_greatCircle.isOpen_compl fun _ => existsUnique_blownProj

/-- Small neighbourhoods of the points over the circle stay connected off the circle. -/
theorem hasBasis_nhds_blownProj {q : closedBall (0 : ℂ) 1 × Circle}
    (hq : q ∈ blownProj ⁻¹' greatCircle) :
    (𝓝 q).HasBasis (fun V : Set (closedBall (0 : ℂ) 1 × Circle) =>
      IsOpen V ∧ q ∈ V ∧ IsConnected (V ∩ blownProj ⁻¹' greatCircleᶜ)) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hqV, _⟩, hVN⟩ =>
    Filter.mem_of_superset (hV.mem_nhds hqV) hVN⟩⟩
  obtain ⟨z, u⟩ := q
  have hz : ‖z.1‖ = 1 := (blownProj_mem_iff _).1 hq
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨B', hB'B, hB'o, huB', hB'c⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    this u B hB
  refine ⟨ball z ε ×ˢ B', ⟨isOpen_ball.prod hB'o, ⟨mem_ball_self hε, huB'⟩, ?_⟩,
    (prod_mono hεA hB'B).trans hAB⟩
  have h1 : ball z ε ×ˢ B' ∩ blownProj ⁻¹' greatCircleᶜ =
      {w : closedBall (0 : ℂ) 1 | w.1 ∈ ball z.1 ε ∩ ball 0 1} ×ˢ B' := by
    ext ⟨w, v⟩
    have h2 := mem_closedBall_zero_iff.1 w.2
    simp only [mem_inter_iff, mem_prod, mem_preimage, mem_compl_iff, blownProj_mem_iff, mem_ball,
      mem_ofPred_eq, dist_zero_right, Subtype.dist_eq]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨h3, h2.lt_of_ne h5⟩, h4⟩
    · rintro ⟨⟨h3, h5⟩, h4⟩
      exact ⟨⟨h3, h4⟩, h5.ne⟩
  rw [h1]
  refine IsConnected.prod ?_ hB'c
  have h3 : Subtype.val '' {w : closedBall (0 : ℂ) 1 | w.1 ∈ ball z.1 ε ∩ ball 0 1} =
      ball z.1 ε ∩ ball 0 1 := by
    rw [show {w : closedBall (0 : ℂ) 1 | w.1 ∈ ball z.1 ε ∩ ball 0 1} =
      Subtype.val ⁻¹' (ball z.1 ε ∩ ball 0 1) from rfl, Subtype.image_preimage_coe,
      inter_eq_right.2 (inter_subset_right.trans ball_subset_closedBall)]
  have h4 : (ball z.1 ε ∩ ball 0 1).Nonempty :=
    mem_closure_iff_nhds.1 (by
      rw [closure_ball _ one_ne_zero]
      exact z.2) _ (ball_mem_nhds _ hε)
  refine ⟨(h3.symm ▸ h4).of_image, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
  rw [h3]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

/-- The components of the preimages of small neighbourhoods are not small: each holds a whole circle
of the boundary torus. -/
theorem not_hasBasis_blownProj {q : closedBall (0 : ℂ) 1 × Circle}
    (hq : blownProj q ∈ greatCircle) :
    ¬ (𝓝 q).HasBasis (fun U : Set S3 => IsOpen U ∧ blownProj q ∈ U)
      fun U => connectedComponentIn (blownProj ⁻¹' U) q := fun h => by
  obtain ⟨z, u⟩ := q
  have hz : ‖z.1‖ = 1 := (blownProj_mem_iff _).1 hq
  have hfib : ∀ v, blownProj (z, v) = blownProj (z, u) := fun v => by
    have h0 := (sqrt_eq_zero_iff z).2 hz
    exact ext_coord rfl rfl ((mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm)
      ((mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm)
  have hu : u ≠ -u := fun h => u.coe_ne_zero (self_eq_neg.1 (congrArg Subtype.val h))
  obtain ⟨U, ⟨hU, hqU⟩, hUN⟩ := h.mem_iff.1
    ((isOpen_ne.preimage continuous_snd).mem_nhds (show (z, u).2 ≠ -u from hu))
  have hsub : {z} ×ˢ (univ : Set Circle) ⊆ blownProj ⁻¹' U := by
    rintro ⟨a, v⟩ ⟨ha, -⟩
    rw [mem_preimage, show a = z from ha, hfib]
    exact hqU
  exact hUN ((isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponentIn
    ⟨rfl, trivial⟩ hsub (show (z, -u) ∈ {z} ×ˢ univ from ⟨rfl, trivial⟩)) rfl

/-! ### A doubled point -/

/-- The 3-sphere with a point of the great circle counted twice.  The two copies of the point are
topologically indistinguishable. -/
def Doubled : Type := Option S3

/-- The point that is doubled. -/
def pole : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem pole_mem : pole ∈ greatCircle := ⟨by simp [pole], by simp [pole]⟩

namespace Doubled

/-- The projection to the sphere. -/
def proj (q : Doubled) : S3 := Option.elim q pole id

/-- The topology is induced by the projection. -/
instance : TopologicalSpace Doubled := .induced proj inferInstance

theorem isInducing_proj : IsInducing proj := ⟨rfl⟩

theorem surjective_proj : Function.Surjective proj := fun x => ⟨some x, rfl⟩

theorem not_t2Space : ¬ T2Space Doubled := fun _ => by
  have h : (none : Option S3) = some pole := isInducing_proj.injective rfl
  exact Option.some_ne_none _ h.symm

instance : CompactSpace Doubled :=
  ⟨isInducing_proj.isCompact_iff.2 (by
    rw [image_univ, surjective_proj.range_eq]
    exact isCompact_univ)⟩

/-- The preimage of a preconnected set is preconnected. -/
theorem isPreconnected_preimage {A : Set S3} (hA : IsPreconnected A) :
    IsPreconnected (proj ⁻¹' A) :=
  isInducing_proj.isPreconnected_image.1 (by rwa [image_preimage_eq A surjective_proj])

theorem isClosedMap_proj : IsClosedMap proj := fun F hF => by
  obtain ⟨G, hG, rfl⟩ := isInducing_proj.isClosed_iff.1 hF
  rwa [image_preimage_eq G surjective_proj]

/-- Off the circle the projection is a covering with one sheet. -/
theorem isCoveringMapOn_proj : IsCoveringMapOn proj greatCircleᶜ :=
  isCoveringMapOn_of_existsUnique isInducing_proj.continuous isClosedMap_proj
    isClosed_greatCircle.isOpen_compl fun y hy => ⟨some y, rfl, by
      rintro (_ | x) rfl
      · exact absurd pole_mem hy
      · rfl⟩

/-- Small neighbourhoods of the points over the circle stay connected off the circle. -/
theorem hasBasis_nhds {q : Doubled} (hq : q ∈ proj ⁻¹' greatCircle) :
    (𝓝 q).HasBasis (fun V : Set Doubled =>
      IsOpen V ∧ q ∈ V ∧ IsConnected (V ∩ proj ⁻¹' greatCircleᶜ)) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hqV, _⟩, hVN⟩ =>
    Filter.mem_of_superset (hV.mem_nhds hqV) hVN⟩⟩
  rw [isInducing_proj.nhds_eq_comap, Filter.mem_comap] at hN
  obtain ⟨W, hW, hWN⟩ := hN
  obtain ⟨V, ⟨hV, hqV, hVc⟩, hVW⟩ := (hasBasis_nhds_of_mem_greatCircle hq).mem_iff.1 hW
  refine ⟨proj ⁻¹' V, ⟨hV.preimage isInducing_proj.continuous, hqV, ?_⟩,
    (preimage_mono hVW).trans hWN⟩
  rw [← preimage_inter]
  exact ⟨hVc.nonempty.preimage surjective_proj, isPreconnected_preimage hVc.isPreconnected⟩

/-- The components of the preimages of small neighbourhoods are small. -/
theorem spread (q : Doubled) : (𝓝 q).HasBasis (fun U : Set S3 => IsOpen U ∧ proj q ∈ U)
    fun U => connectedComponentIn (proj ⁻¹' U) q := by
  have := locallyConnectedSpace_sphere
  refine ⟨fun N => ?_⟩
  rw [isInducing_proj.nhds_eq_comap, Filter.mem_comap]
  constructor
  · rintro ⟨W, hW, hWN⟩
    obtain ⟨U, hUW, hU, hqU⟩ := _root_.mem_nhds_iff.1 hW
    exact ⟨U, ⟨hU, hqU⟩, (connectedComponentIn_subset _ _).trans ((preimage_mono hUW).trans hWN)⟩
  · rintro ⟨U, ⟨hU, hqU⟩, hUN⟩
    refine ⟨connectedComponentIn U (proj q), hU.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hqU), Subset.trans ?_ hUN⟩
    exact (isPreconnected_preimage isPreconnected_connectedComponentIn).subset_connectedComponentIn
      (mem_connectedComponentIn hqU) (preimage_mono (connectedComponentIn_subset _ _))

end Doubled

/-! ### Infinitely many copies -/

/-- The projection of infinitely many copies of the sphere is a covering. -/
theorem isCoveringMap_fst : IsCoveringMap (Prod.fst : S3 × ℕ → S3) :=
  fun _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℕ) ⟨inferInstance, univ, trivial,
    isOpen_univ, isOpen_univ,
    (Homeomorph.Set.univ _).trans ((Homeomorph.Set.univ _).symm.prodCongr (.refl _)), fun _ => rfl⟩

/-- The neighbourhoods of a point of one of the copies. -/
theorem mem_nhds_iff_fst {q : S3 × ℕ} {N : Set (S3 × ℕ)} :
    N ∈ 𝓝 q ↔ ∃ V ∈ 𝓝 q.1, V ×ˢ {q.2} ⊆ N := by
  constructor
  · intro hN
    obtain ⟨V, hV, W, hW, h⟩ := mem_nhds_prod_iff.1 hN
    exact ⟨V, hV, (prod_mono_right (singleton_subset_iff.2 (mem_of_mem_nhds hW))).trans h⟩
  · rintro ⟨V, hV, h⟩
    exact Filter.mem_of_superset
      (prod_mem_nhds hV ((isOpen_discrete _).mem_nhds (mem_singleton q.2))) h

/-- Small neighbourhoods of the points over the circle stay connected off the circle. -/
theorem hasBasis_nhds_fst {q : S3 × ℕ} (hq : q ∈ Prod.fst ⁻¹' greatCircle) :
    (𝓝 q).HasBasis (fun V : Set (S3 × ℕ) =>
      IsOpen V ∧ q ∈ V ∧ IsConnected (V ∩ Prod.fst ⁻¹' greatCircleᶜ)) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hqV, _⟩, hVN⟩ =>
    Filter.mem_of_superset (hV.mem_nhds hqV) hVN⟩⟩
  obtain ⟨W, hW, hWN⟩ := mem_nhds_iff_fst.1 hN
  obtain ⟨V, ⟨hV, hqV, hVc⟩, hVW⟩ := (hasBasis_nhds_of_mem_greatCircle hq).mem_iff.1 hW
  refine ⟨V ×ˢ {q.2}, ⟨hV.prod (isOpen_discrete _), ⟨hqV, rfl⟩, ?_⟩,
    (prod_mono_left hVW).trans hWN⟩
  rw [show V ×ˢ {q.2} ∩ Prod.fst ⁻¹' greatCircleᶜ = (V ∩ greatCircleᶜ) ×ˢ {q.2} by
    ext; simp only [mem_inter_iff, mem_prod, mem_preimage]; tauto]
  exact hVc.prod isConnected_singleton

/-- The components of the preimages of small neighbourhoods are small. -/
theorem spread_fst (q : S3 × ℕ) : (𝓝 q).HasBasis (fun U : Set S3 => IsOpen U ∧ q.1 ∈ U)
    fun U => connectedComponentIn (Prod.fst ⁻¹' U) q := by
  have := locallyConnectedSpace_sphere
  refine ⟨fun N => mem_nhds_iff_fst.trans ⟨?_, ?_⟩⟩
  · rintro ⟨V, hV, hVN⟩
    obtain ⟨U, hUV, hU, hqU⟩ := _root_.mem_nhds_iff.1 hV
    refine ⟨U, ⟨hU, hqU⟩, fun x hx =>
      hVN ⟨hUV (connectedComponentIn_subset (Prod.fst ⁻¹' U) _ hx), ?_⟩⟩
    exact (isPreconnected_connectedComponentIn.image Prod.snd
      continuous_snd.continuousOn).subsingleton ⟨x, hx, rfl⟩
        ⟨q, mem_connectedComponentIn hqU, rfl⟩
  · rintro ⟨U, ⟨hU, hqU⟩, hUN⟩
    refine ⟨connectedComponentIn U q.1, hU.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hqU), Subset.trans ?_ hUN⟩
    exact (isPreconnected_connectedComponentIn.prod isPreconnected_singleton
      ).subset_connectedComponentIn ⟨mem_connectedComponentIn hqU, rfl⟩
        fun x hx => connectedComponentIn_subset U _ hx.1

/-! ### Two unequal parts -/

/-- The identity of one copy of the 3-sphere, and the map `polarCover`, with two sheets, of
another. -/
def unevenProj : S3 ⊕ S3 → S3 := Sum.elim id polarCover

theorem continuous_unevenProj : Continuous unevenProj := continuous_id.sumElim continuous_polarCover

theorem surjective_unevenProj : Function.Surjective unevenProj := fun x => ⟨.inl x, rfl⟩

theorem finite_preimage_unevenProj (y : S3) : (unevenProj ⁻¹' {y}).Finite := by
  rw [show unevenProj ⁻¹' {y} = Sum.inl '' {y} ∪ Sum.inr '' (polarCover ⁻¹' {y}) by
    ext (x | x) <;> simp [unevenProj]]
  exact ((finite_singleton y).image _).union ((finite_preimage_polarCover y).image _)

/-- Off the circle the projection is a covering with three sheets. -/
theorem isCoveringMapOn_unevenProj : IsCoveringMapOn unevenProj greatCircleᶜ := by
  refine continuous_unevenProj.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_preimage_unevenProj y) ?_
  rintro (x | x) hx
  · exact IsLocalHomeomorphOn.of_comp_right (g := unevenProj) (f := Sum.inl) (s := univ)
      (Homeomorph.refl S3).isLocalHomeomorph.isLocalHomeomorphOn
      IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn _ ⟨x, trivial, rfl⟩
  · exact IsLocalHomeomorphOn.of_comp_right (g := unevenProj) (f := Sum.inr)
      isCoveringMapOn_polarCover.isLocalHomeomorphOn
      (IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn.mono (subset_univ _)) _
      ⟨x, hx, rfl⟩

/-- Small neighbourhoods of the points over the circle stay connected off the circle. -/
theorem hasBasis_nhds_unevenProj {q : S3 ⊕ S3} (hq : q ∈ unevenProj ⁻¹' greatCircle) :
    (𝓝 q).HasBasis (fun V : Set (S3 ⊕ S3) =>
      IsOpen V ∧ q ∈ V ∧ IsConnected (V ∩ unevenProj ⁻¹' greatCircleᶜ)) id := by
  have key : ∀ {i : S3 → S3 ⊕ S3}, IsOpenEmbedding i →
      i ⁻¹' (unevenProj ⁻¹' greatCircleᶜ) = greatCircleᶜ → ∀ x ∈ greatCircle,
      (𝓝 (i x)).HasBasis (fun V : Set (S3 ⊕ S3) =>
        IsOpen V ∧ i x ∈ V ∧ IsConnected (V ∩ unevenProj ⁻¹' greatCircleᶜ)) id :=
    fun {i} hi hC x hx => ⟨fun N => ⟨fun hN => by
      obtain ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩ := (hasBasis_nhds_of_mem_greatCircle hx).mem_iff.1
        (hi.continuous.continuousAt hN)
      refine ⟨i '' V, ⟨hi.isOpenMap _ hV, ⟨x, hxV, rfl⟩, ?_⟩, image_subset_iff.2 hVN⟩
      rw [← image_inter_preimage, hC]
      exact hVc.image _ hi.continuous.continuousOn,
      fun ⟨V, ⟨hV, hqV, _⟩, hVN⟩ => Filter.mem_of_superset (hV.mem_nhds hqV) hVN⟩⟩
  rcases q with x | x
  · exact key .inl rfl x hq
  · exact key .inr preimage_polarCover_compl_greatCircle x ((polarCover_mem_greatCircle_iff x).1 hq)

/-- No homeomorphism over the sphere takes a point of the first copy to a point of the second. -/
theorem not_exists_deck (x y : S3) :
    ¬ ∃ h : S3 ⊕ S3 ≃ₜ S3 ⊕ S3, unevenProj ∘ h = unevenProj ∧ h (.inl x) = .inr y := by
  rintro ⟨h, hp, hxy⟩
  -- the inverse takes the whole second copy into the first
  have key : ∀ z, ∃ w, h (.inl w) = .inr z := fun z => by
    obtain ⟨w, hw⟩ := (isConnected_univ_sphere.isPreconnected.image (fun z => h.symm (.inr z))
      (by fun_prop)).subset_isClopen isClopen_range_inl
        ⟨.inl x, ⟨y, trivial, h.symm_apply_eq.2 hxy.symm⟩, x, rfl⟩ ⟨z, trivial, rfl⟩
    exact ⟨w, (congrArg h hw).trans (h.apply_symm_apply _)⟩
  have hinj : Function.Injective polarCover := fun z z' hz => by
    obtain ⟨w, hw⟩ := key z
    obtain ⟨w', hw'⟩ := key z'
    have h1 : polarCover z = w := (congrArg unevenProj hw).symm.trans (congrFun hp _)
    have h2 : polarCover z' = w' := (congrArg unevenProj hw').symm.trans (congrFun hp _)
    exact Sum.inr_injective (hw.symm.trans ((by rw [← h1, ← h2, hz] : h (.inl w) = _).trans hw'))
  obtain ⟨z, hz⟩ := dense_compl_greatCircle.nonempty_iff.2 ⟨x⟩
  exact hz ((halfTurn_eq_self_iff z).1
    (hinj ((polarCover_eq_iff _ _).2 (.inr (halfTurn_halfTurn z).symm))))

end FurtherNotions.DegenerateCover
