/-
The charts of the cusps of a lattice of the upper half-space and the tubes about short geodesics.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Thick

/-!
# Charts of the cusps and short geodesics

In a chart at the fixed point of a parabolic element the stabiliser of that point acts by
isometries of `ℝⁿ`, coboundedly, and only points high up are moved little by it: below such a
point lies a thick point, and the thick part is near the orbit. About the axis of a loxodromic
element the short elements with that axis move little only points near the axis.

## Main results

* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_cusp_bound`: coboundedness and the points
  below a horoball.
* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_cusp_chart`: a chart whose enlarged
  horoball consists of short points.
* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_tube_bound`: the tubes are near the orbit.
-/

open OnePoint Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The horizontal distance of two points is at most their Euclidean distance. -/
theorem norm_horiz_sub_le_norm_sub (x y : HalfSpaceModel n) :
    ‖horiz x - horiz y‖ ≤ ‖x.1 - y.1‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_sub_sq_eq]
  nlinarith [sq_nonneg (x.height - y.height)]

/-- A bound of the distance from the hyperbolic cosine. -/
theorem dist_le_of_cosh_le {x y : HalfSpaceModel n} {B : ℝ} (h : cosh (dist x y) ≤ B) :
    dist x y ≤ B := by
  refine le_trans ?_ h
  have h1 := quadratic_le_exp_of_nonneg (dist_nonneg (x := x) (y := y))
  rw [cosh_eq]
  nlinarith [exp_pos (-dist x y), sq_nonneg (dist x y - 1)]

/-- The distance of two points from bounds of their horizontal distance and heights. -/
theorem dist_le_of_bounds {x y : HalfSpaceModel n} (hy : y.height = 1) {c C D : ℝ} (hc : 0 < c)
    (h1 : c ≤ x.height) (h2 : x.height ≤ C) (h3 : ‖horiz x - horiz y‖ ≤ D) :
    dist x y ≤ 1 + (D ^ 2 + C ^ 2 + 1) / (2 * c) := by
  refine dist_le_of_cosh_le ?_
  rw [cosh_dist_horiz, hy]
  have hx := height_pos' x
  have hD := (norm_nonneg _).trans h3
  have h5 : ‖horiz x - horiz y‖ ^ 2 + (x.height - 1) ^ 2 ≤ D ^ 2 + C ^ 2 + 1 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2]
  have h6 : 2 * c ≤ 2 * x.height * 1 := by linarith
  gcongr

/-- High up a similarity of ratio one moves the points over a bounded horizontal displacement
little. -/
theorem exists_height_dist_lt (M : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b v : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t), ‖L v + b - v‖ ≤ M → H ≤ t →
      dist (similarity 1 one_pos L b (mk' v t ht)) (mk' v t ht) < e := by
  have hce : 0 < cosh e - 1 := sub_pos.2 (one_lt_cosh.2 he.ne')
  refine ⟨max 1 ((|M| + 1) / √(cosh e - 1)), le_max_left _ _, fun L b v t ht hM hH => ?_⟩
  refine (cosh_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 he.le)).1 ?_
  rw [cosh_dist_similarity, one_smul]
  have h1 : (|M| + 1) ≤ t * √(cosh e - 1) :=
    (div_le_iff₀ (sqrt_pos.2 hce)).1 (le_of_max_le_right hH)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, sq_sqrt hce.le] at h2
  have h3 : ‖L v + b - v‖ ^ 2 ≤ |M| ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hM.trans (le_abs_self M)) 2
  have h4 : ‖L v + b - v‖ ^ 2 / t ^ 2 < cosh e - 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg M]
  norm_num
  linarith

variable {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- An element fixing only the cusp point of a chart is an isometry of `ℝⁿ` in that chart. -/
theorem exists_eq_similarity_one_of_subsingleton {a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (h : cuspPoint a ∈ fixedBoundary g) (hs : (fixedBoundary g).Subsingleton) :
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)), a * g * a⁻¹ = similarity 1 one_pos L b := by
  have hinf : ∞ ∈ fixedBoundary (a * g * a⁻¹) := by
    have := boundaryMap_mem_fixedBoundary_conj (a := a) h
    rwa [boundaryMap_cuspPoint] at this
  obtain ⟨s, hs0, L, b, he⟩ := exists_eq_similarity_of_boundaryMap_infty hinf
  rcases eq_or_ne s 1 with rfl | hs1
  · exact ⟨L, b, he⟩
  exfalso
  obtain ⟨v, hv⟩ := exists_smul_linearIsometryEquiv_add_eq hs0 hs1 L b
  have hs' : (fixedBoundary (a * g * a⁻¹)).Subsingleton := by
    rw [fixedBoundary_conj_eq_image]
    exact hs.image _
  refine OnePoint.infty_ne_coe v (hs' hinf ?_)
  rw [he, mem_fixedBoundary, boundaryMap_similarity_coe, hv]

variable {ε : ℝ}

/-- The nontrivial elements of the stabiliser of a parabolic fixed point fix only that point. -/
theorem subsingleton_of_mem_cuspStab
    (hshare : ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → ∀ ξ, ξ ∈ fixedBoundary g → ξ ∈ fixedBoundary h →
      fixedBoundary g = fixedBoundary h)
    {a τ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hτ : τ ∈ cuspStab Γ a) (hτ1 : τ ≠ 1)
    (hτs : (fixedBoundary τ).Subsingleton) (hg : g ∈ cuspStab Γ a) (hg1 : g ≠ 1) :
    fixedBoundary g = fixedBoundary τ ∧ (fixedBoundary g).Subsingleton := by
  have h := hshare g hg.1 τ hτ.1 hg1 hτ1 _ hg.2 hτ.2
  exact ⟨h, h ▸ hτs⟩

/-- The stabiliser of a parabolic fixed point preserves the heights of its charts. -/
theorem height_apply_of_mem_cuspStab
    (hshare : ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → ∀ ξ, ξ ∈ fixedBoundary g → ξ ∈ fixedBoundary h →
      fixedBoundary g = fixedBoundary h)
    {a τ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hτ : τ ∈ cuspStab Γ a) (hτ1 : τ ≠ 1)
    (hτs : (fixedBoundary τ).Subsingleton) {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hg : g ∈ cuspStab Γ a) :
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)), ∀ x, a (g x) = similarity 1 one_pos L b (a x) := by
  rcases eq_or_ne g 1 with rfl | hg1
  · exact ⟨LinearIsometryEquiv.refl ℝ _, 0, fun x => ext_horiz (by simp) (by simp)⟩
  obtain ⟨L, b, he⟩ := exists_eq_similarity_one_of_subsingleton hg.2
    (subsingleton_of_mem_cuspStab hshare hτ hτ1 hτs hg hg1).2
  exact ⟨L, b, fun x => by rw [← he, conj_apply_apply]⟩

/-- In a chart at a parabolic fixed point the stabiliser is cobounded on the horospheres, and the
points below height one that it moves little are near the orbit of the base point. -/
theorem IsTorsionFreeLattice.exists_cusp_bound (hΓ : IsTorsionFreeLattice Γ) (hε : 0 < ε)
    (hshort : ∀ x, ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → dist (g x) x ≤ ε → dist (h x) x ≤ ε →
      fixedBoundary g = fixedBoundary h)
    (hshare : ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → ∀ ξ, ξ ∈ fixedBoundary g → ξ ∈ fixedBoundary h →
      fixedBoundary g = fixedBoundary h)
    {a τ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hτ : τ ∈ cuspStab Γ a) (hτ1 : τ ≠ 1)
    (hτs : (fixedBoundary τ).Subsingleton) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ v, ∃ g ∈ cuspStab Γ a, ‖horiz (a (g (a.symm (mk' 0 1 one_pos)))) - v‖ ≤ B) ∧
      ∀ x, ∀ h ∈ cuspStab Γ a, h ≠ 1 → dist (h x) x ≤ ε → (a x).height < 1 →
        ∃ g ∈ cuspStab Γ a, dist x (g (a.symm (mk' 0 1 one_pos))) ≤ B := by
  classical
  set p0 := a.symm (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos) with hp0
  obtain ⟨R, hR0, hR⟩ := hΓ.exists_radius p0 hε
  set F := {f | f ∈ Γ ∧ dist (f p0) p0 ≤ ε + 2 * R}
  -- for each of finitely many elements one translation to the cusp
  let pick : (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) → HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
    fun f => if h : ∃ k, k ∈ Γ ∧ boundaryMap k⁻¹ (cuspPoint a) ∈ fixedBoundary f
      then h.choose else 1
  obtain ⟨B₀, hB₀⟩ :=
    ((hΓ.finite_le p0 (ε + 2 * R)).image fun f => dist (pick f p0) p0).bddAbove
  set B₁ := R + |B₀| with hB₁
  -- below a short point a point near the orbit of the stabiliser
  have key : ∀ (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t), ∀ h ∈ cuspStab Γ a, h ≠ 1 →
      dist (h (a.symm (mk' v t ht))) (a.symm (mk' v t ht)) ≤ ε →
      ∃ r, ∃ hr : 0 < r, r ≤ t ∧ ∃ g ∈ cuspStab Γ a, dist (a.symm (mk' v r hr)) (g p0) ≤ B₁ := by
    intro v t ht h hh hh1 hd
    have hhs := subsingleton_of_mem_cuspStab hshare hτ hτ1 hτs hh hh1
    have hinf : boundaryMap (a * h * a⁻¹) ∞ = ∞ := by
      have := boundaryMap_mem_fixedBoundary_conj (a := a) hh.2
      rwa [boundaryMap_cuspPoint] at this
    have hv : boundaryMap a⁻¹ (v : OnePoint _) ∉ fixedBoundary h := fun hm => by
      have := congrArg (boundaryMap a) (hhs.2 hm hh.2)
      rw [boundaryMap_apply_inv, boundaryMap_cuspPoint] at this
      exact OnePoint.coe_ne_infty v this
    obtain ⟨r, hr, hrt, hthick, h', hh', hh'1, hfix, he⟩ :=
      hΓ.exists_lower_thick hε hshort hh.1 hh1 hinf ht hv hd
    refine ⟨r, hr, hrt, ?_⟩
    set y := a.symm (mk' v r hr)
    obtain ⟨k, hk, hky⟩ := hR y hthick
    set f := k⁻¹ * h' * k
    have hf : f ∈ F := ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hk) hh') hk, by
      rw [← k.dist_eq, show k (f p0) = h' (k p0) from k.apply_symm_apply _]
      linarith [dist_triangle4 (h' (k p0)) (h' y) y (k p0), h'.dist_eq (k p0) y,
        dist_comm (k p0) y]⟩
    have hff : fixedBoundary f = boundaryMap k⁻¹ '' fixedBoundary h := by
      rw [← hfix, ← fixedBoundary_conj_eq_image, inv_inv]
    have hkξ : boundaryMap k⁻¹ (cuspPoint a) ∈ fixedBoundary f := hff ▸ Set.mem_image_of_mem _ hh.2
    have hex : ∃ k, k ∈ Γ ∧ boundaryMap k⁻¹ (cuspPoint a) ∈ fixedBoundary f := ⟨k, hk, hkξ⟩
    have hpick : pick f ∈ Γ ∧ boundaryMap (pick f)⁻¹ (cuspPoint a) ∈ fixedBoundary f := by
      simp only [pick, dif_pos hex]
      exact hex.choose_spec
    refine ⟨k * (pick f)⁻¹, ⟨Γ.mul_mem hk (Γ.inv_mem hpick.1), ?_⟩, ?_⟩
    · have heq : boundaryMap (pick f)⁻¹ (cuspPoint a) = boundaryMap k⁻¹ (cuspPoint a) := by
        have hfs : (fixedBoundary f).Subsingleton := by
          rw [hff]
          exact hhs.2.image _
        exact hfs hpick.2 hkξ
      rw [mem_fixedBoundary, boundaryMap_mul, heq, boundaryMap_apply_inv]
    · have h1 : dist ((k * (pick f)⁻¹) (pick f p0)) ((k * (pick f)⁻¹) p0) ≤ |B₀| := by
        rw [IsometryEquiv.dist_eq]
        exact (hB₀ (Set.mem_image_of_mem _ hf)).trans (le_abs_self _)
      rw [show (k * (pick f)⁻¹) (pick f p0) = k p0 from
        congrArg k ((pick f).symm_apply_apply p0)] at h1
      linarith [dist_triangle y (k p0) ((k * (pick f)⁻¹) p0)]
  -- in the chart
  have hchart : ∀ g ∈ cuspStab Γ a, ∀ x, (a (g x)).height = (a x).height := fun g hg x => by
    obtain ⟨L, b, hL⟩ := height_apply_of_mem_cuspStab hshare hτ hτ1 hτs hg
    rw [hL, height_similarity, one_mul]
  have hap0 : a p0 = mk' 0 1 one_pos := a.apply_symm_apply _
  have hbound : ∀ (v : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r), ∀ g ∈ cuspStab Γ a,
      dist (a.symm (mk' v r hr)) (g p0) ≤ B₁ →
      ‖horiz (a (g p0)) - v‖ ≤ exp B₁ ∧ exp (-B₁) ≤ r := by
    intro v r hr g hg hd
    rw [← a.dist_eq, a.apply_symm_apply, dist_comm] at hd
    have hg1 : (a (g p0)).height = 1 := by rw [hchart g hg, hap0, height_mk']
    constructor
    · have h1 := (norm_horiz_sub_le_norm_sub (a (g p0)) (mk' v r hr)).trans
        (norm_sub_le_height_mul_exp_dist _ _)
      rw [horiz_mk', hg1, one_mul] at h1
      linarith [exp_le_exp.2 hd]
    · have h1 := height_mul_exp_neg_dist_le (a (g p0)) (mk' v r hr)
      rw [hg1, one_mul, height_mk'] at h1
      exact (exp_le_exp.2 (neg_le_neg hd)).trans h1
  refine ⟨max (exp B₁) (1 + (exp B₁ ^ 2 + 1 ^ 2 + 1) / (2 * exp (-B₁))),
    le_max_of_le_left (exp_pos _).le, fun v => ?_, fun x h hh hh1 hd hlow => ?_⟩
  · obtain ⟨L, b, hL⟩ := height_apply_of_mem_cuspStab hshare hτ hτ1 hτs hτ
    obtain ⟨H, hH1, hH⟩ := exists_height_dist_lt (n := n) ‖L v + b - v‖ hε
    have hd := hH L b v H (by linarith) le_rfl le_rfl
    rw [← a.apply_symm_apply (mk' v H (by linarith)), ← hL, IsometryEquiv.dist_eq] at hd
    obtain ⟨r, hr, -, g, hg, hgd⟩ := key v H _ τ hτ hτ1 hd.le
    exact ⟨g, hg, ((hbound v r hr g hg hgd).1).trans (le_max_left _ _)⟩
  · obtain ⟨r, hr, hrt, g, hg, hgd⟩ := key (horiz (a x)) (a x).height (height_pos' _) h hh hh1
      (by rwa [mk'_horiz_height, a.symm_apply_apply])
    obtain ⟨h1, h2⟩ := hbound _ r hr g hg hgd
    refine ⟨g, hg, le_max_of_le_right ?_⟩
    rw [← a.dist_eq]
    refine dist_le_of_bounds ?_ (exp_pos _) (h2.trans hrt) hlow.le (by rwa [norm_sub_rev])
    rw [hchart g hg, hap0, height_mk']

/-- Every parabolic fixed point has a chart in which every point of height at least `exp (-3)` is
moved less than `ε` by the stabiliser. -/
theorem IsTorsionFreeLattice.exists_cusp_chart (hΓ : IsTorsionFreeLattice Γ) (hε : 0 < ε)
    (hshort : ∀ x, ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → dist (g x) x ≤ ε → dist (h x) x ≤ ε →
      fixedBoundary g = fixedBoundary h)
    (hshare : ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → ∀ ξ, ξ ∈ fixedBoundary g → ξ ∈ fixedBoundary h →
      fixedBoundary g = fixedBoundary h)
    {τ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hτΓ : τ ∈ Γ) (hτ1 : τ ≠ 1)
    (hτs : (fixedBoundary τ).Subsingleton) {ξ : OnePoint (EuclideanSpace ℝ (Fin n))}
    (hξ : ξ ∈ fixedBoundary τ) :
    ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, cuspPoint a = ξ ∧
      ∀ x, exp (-3) ≤ (a x).height → ∃ h ∈ cuspStab Γ a, h ≠ 1 ∧ dist (h x) x < ε := by
  obtain ⟨a, ha⟩ := exists_boundaryMap_eq_infty ξ
  have hcp := cuspPoint_eq_of_boundaryMap ha
  have hτ : τ ∈ cuspStab Γ a := ⟨hτΓ, hcp ▸ hξ⟩
  obtain ⟨B, -, hco, -⟩ := hΓ.exists_cusp_bound hε hshort hshare hτ hτ1 hτs
  obtain ⟨L, b, hL⟩ := height_apply_of_mem_cuspStab hshare hτ hτ1 hτs hτ
  obtain ⟨H, hH1, hH⟩ := exists_height_dist_lt (n := n) (2 * B + ‖b‖) hε
  set c := exp (-3) / H
  have hc : 0 < c := div_pos (exp_pos _) (by linarith)
  set σ := similarity c hc (LinearIsometryEquiv.refl ℝ _) (0 : EuclideanSpace ℝ (Fin n))
  have hcp' : cuspPoint (a.trans σ) = cuspPoint a := by
    refine cuspPoint_eq_of_boundaryMap ?_
    rw [boundaryMap_trans, boundaryMap_cuspPoint, boundaryMap_similarity_infty]
  refine ⟨a.trans σ, hcp'.trans hcp, fun x hx => ?_⟩
  have hst : cuspStab Γ (a.trans σ) = cuspStab Γ a := by
    ext g
    rw [mem_cuspStab, mem_cuspStab, hcp']
  have hxH : H ≤ (a x).height := by
    rw [IsometryEquiv.trans_apply, height_similarity, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)] at hx
    exact le_of_mul_le_mul_left hx (exp_pos _)
  obtain ⟨g, hg, hgv⟩ := hco (horiz (a x))
  obtain ⟨L', b', hL'⟩ := height_apply_of_mem_cuspStab hshare hτ hτ1 hτs hg
  rw [hL', a.apply_symm_apply, horiz_similarity, horiz_mk', one_smul, map_zero, zero_add] at hgv
  refine ⟨g * τ * g⁻¹, hst.symm ▸ mul_mem (mul_mem hg hτ) (inv_mem hg),
    fun h => hτ1 (conj_eq_one_iff.1 h), ?_⟩
  obtain ⟨y, rfl⟩ := g.surjective x
  rw [dist_conj_apply g τ y, ← a.dist_eq, hL, ← mk'_horiz_height (a y)]
  have hy : (a y).height = (a (g y)).height := by rw [hL', height_similarity, one_mul]
  refine hH L b _ _ (height_pos' _) ?_ (hy ▸ hxH)
  have h1 : ‖horiz (a y)‖ ≤ B := by
    rw [hL', horiz_similarity, one_smul, norm_sub_rev, add_sub_cancel_right, L'.norm_map] at hgv
    exact hgv
  calc ‖L (horiz (a y)) + b - horiz (a y)‖ ≤ ‖L (horiz (a y))‖ + ‖b‖ + ‖horiz (a y)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * B + ‖b‖ := by rw [L.norm_map]; linarith

/-- The powers of an isometry that is linear of ratio `s` in a chart scale the chart by powers
of `s`. -/
theorem height_norm_horiz_zpow {a f : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} {s : ℝ} (hs : 0 < s)
    {L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, a (f x) = similarity s hs L 0 (a x)) (m : ℤ) (x : HalfSpaceModel n) :
    (a ((f ^ m) x)).height = s ^ m * (a x).height ∧
      ‖horiz (a ((f ^ m) x))‖ = s ^ m * ‖horiz (a x)‖ := by
  have hstep : ∀ y, (a (f y)).height = s * (a y).height ∧
      ‖horiz (a (f y))‖ = s * ‖horiz (a y)‖ := fun y => by
    rw [hf, height_similarity, horiz_similarity, add_zero, norm_smul, L.norm_map,
      norm_of_nonneg hs.le]
    exact ⟨rfl, rfl⟩
  induction m using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, IsometryEquiv.mul_apply, (hstep _).1, (hstep _).2,
      hi.1, hi.2, zpow_add₀ hs.ne', zpow_one, mul_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩
  | pred i hi =>
    obtain ⟨e1, e2⟩ := hstep ((f ^ (-(i : ℤ) - 1)) x)
    have he : f ((f ^ (-(i : ℤ) - 1)) x) = (f ^ (-(i : ℤ))) x := by
      rw [← IsometryEquiv.mul_apply, mul_self_zpow, sub_add_cancel]
    rw [he, hi.1] at e1
    rw [he, hi.2] at e2
    rw [zpow_sub₀ hs.ne', zpow_one, div_mul_eq_mul_div, div_mul_eq_mul_div, e1, e2]
    exact ⟨(mul_div_cancel_left₀ _ hs.ne').symm, (mul_div_cancel_left₀ _ hs.ne').symm⟩

/-- The points moved at most `ε` by elements with the fixed points of a given loxodromic element
are near the orbit. -/
theorem IsTorsionFreeLattice.exists_tube_bound (hΓ : IsTorsionFreeLattice Γ) (hε : 0 < ε)
    (hshare : ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → ∀ ξ, ξ ∈ fixedBoundary g → ξ ∈ fixedBoundary h →
      fixedBoundary g = fixedBoundary h)
    {f : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hfΓ : f ∈ Γ) (hf1 : f ≠ 1)
    (hfs : ¬(fixedBoundary f).Subsingleton) (p0 : HalfSpaceModel n) :
    ∃ B : ℝ, ∀ x, ∀ h ∈ Γ, h ≠ 1 → fixedBoundary h = fixedBoundary f → dist (h x) x ≤ ε →
      ∃ g ∈ Γ, dist x (g p0) ≤ B := by
  classical
  obtain ⟨ξ, hξ, η, hη, hne⟩ := Set.not_subsingleton_iff.1 hfs
  obtain ⟨a, haξ, haη⟩ := exists_boundaryMap_pair hne
  set e : HalfSpaceModel n := mk' 0 1 one_pos with he
  have hform : ∀ h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      h ∈ Γ → h ≠ 1 → fixedBoundary h = fixedBoundary f →
      ∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        s ≠ 1 ∧ ∀ x, a (h x) = similarity s hs L 0 (a x) := by
    intro h hh h1 hfix
    have hinf := boundaryMap_mem_fixedBoundary_conj (a := a) (hfix.symm ▸ hξ)
    have h0 := boundaryMap_mem_fixedBoundary_conj (a := a) (hfix.symm ▸ hη)
    rw [haξ] at hinf
    rw [haη] at h0
    obtain ⟨s, hs, L, b, hL⟩ := exists_eq_similarity_of_boundaryMap_infty hinf
    rw [mem_fixedBoundary, hL, boundaryMap_similarity_coe] at h0
    obtain rfl : b = 0 := by simpa using OnePoint.coe_injective h0
    refine ⟨s, hs, L, fun hs1 => h1 (hΓ.free h hh (a.symm e) (a.injective ?_)),
      fun x => by rw [← hL, conj_apply_apply]⟩
    rw [← conj_apply_apply a h (a.symm e), hL, a.apply_symm_apply, he]
    exact ext_horiz (by simp) (by simp [hs1])
  choose! s hs L hs1 hL using hform
  -- the bound of the angle at the axis
  set A := {h | h ∈ Γ ∧ dist (h (a.symm e)) (a.symm e) ≤ ε}
  obtain ⟨M, hM⟩ := ((hΓ.finite_le (a.symm e) ε).image
    fun h => 2 * s h * (cosh ε - 1) / (s h - 1) ^ 2).bddAbove
  obtain ⟨f₁, hf₁Γ, hf₁1, hfix₁, hf₁s⟩ : ∃ f₁, f₁ ∈ Γ ∧ f₁ ≠ 1 ∧
      fixedBoundary f₁ = fixedBoundary f ∧
      ∃ (s₁ : ℝ) (hs₁ : 0 < s₁) (L₁ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        1 < s₁ ∧ ∀ x, a (f₁ x) = similarity s₁ hs₁ L₁ 0 (a x) := by
    rcases (hs1 f hfΓ hf1 rfl).lt_or_gt with hlt | hgt
    · refine ⟨f⁻¹, Γ.inv_mem hfΓ, inv_ne_one.2 hf1, ?_, (s f)⁻¹, inv_pos.2 (hs f hfΓ hf1 rfl),
        (L f).symm, (one_lt_inv₀ (hs f hfΓ hf1 rfl)).2 hlt, fun x => ?_⟩
      · refine hshare _ (Γ.inv_mem hfΓ) f hfΓ (inv_ne_one.2 hf1) hf1 ξ ?_ hξ
        rw [mem_fixedBoundary]
        conv_lhs => rw [← (mem_fixedBoundary.1 hξ)]
        exact boundaryMap_inv_apply f ξ
      · have h := hL f hfΓ hf1 rfl (f⁻¹ x)
        rw [show f (f⁻¹ x) = x from f.apply_symm_apply x] at h
        have h' := (IsometryEquiv.symm_apply_eq (similarity _ _ _ _)).2 h
        rw [similarity_symm, map_zero, smul_zero, neg_zero] at h'
        exact h'.symm
    · exact ⟨f, hfΓ, hf1, rfl, s f, hs f hfΓ hf1 rfl, L f, hgt, hL f hfΓ hf1 rfl⟩
  obtain ⟨s₁, hs₁, L₁, h1s, hL₁⟩ := hf₁s
  refine ⟨1 + ((√|M| * s₁) ^ 2 + s₁ ^ 2 + 1) / 2 + dist (a.symm e) p0,
    fun x h hh h1 hfix hd => ?_⟩
  have hS := hs h hh h1 hfix
  have hd' : cosh (dist (similarity (s h) hS (L h) 0 (mk' (horiz (a x)) (a x).height
      (height_pos' _))) (mk' (horiz (a x)) (a x).height (height_pos' _))) ≤ cosh ε := by
    rw [mk'_horiz_height, ← hL h hh h1 hfix, IsometryEquiv.dist_eq, cosh_le_cosh,
      abs_of_nonneg dist_nonneg, abs_of_pos hε]
    exact hd
  rw [cosh_dist_similarity, add_zero] at hd'
  set t := (a x).height
  set v := horiz (a x)
  have ht : 0 < t := height_pos' _
  have hA : h ∈ A := by
    refine ⟨hh, ?_⟩
    rw [← a.dist_eq, hL h hh h1 hfix, a.apply_symm_apply, he]
    refine (cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 hε.le)).1 ?_
    rw [cosh_dist_similarity]
    refine le_trans ?_ hd'
    simp only [map_zero, smul_zero, add_zero, sub_zero, norm_zero]
    rw [zero_pow two_ne_zero, zero_div, zero_add]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have hratio : ‖v‖ ^ 2 ≤ |M| * t ^ 2 := by
    have hM' := (hM (Set.mem_image_of_mem _ hA)).trans (le_abs_self M)
    have hsq : 0 < (s h - 1) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 (hs1 h hh h1 hfix))
    rw [div_le_iff₀ hsq] at hM'
    have hlow : |s h - 1| * ‖v‖ ≤ ‖s h • L h v - v‖ := by
      refine le_trans ?_ (abs_norm_sub_norm_le _ _)
      rw [norm_smul, (L h).norm_map, norm_of_nonneg hS.le, ← abs_norm v, ← abs_mul, abs_norm,
        sub_mul, one_mul]
    have h2 := pow_le_pow_left₀ (by positivity) hlow 2
    rw [mul_pow, sq_abs] at h2
    have h3 : (‖s h • L h v - v‖ ^ 2 / t ^ 2 + (s h - 1) ^ 2) / (2 * s h) ≤ cosh ε - 1 := by
      linarith
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : ‖s h • L h v - v‖ ^ 2 / t ^ 2 ≤ |M| * (s h - 1) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)] at h4
    refine le_of_mul_le_mul_left ?_ hsq
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (inv_pos.2 ht) h1s
  refine ⟨(f₁ ^ (m + 1))⁻¹, Γ.inv_mem (Γ.zpow_mem hf₁Γ _), ?_⟩
  rw [← (f₁ ^ (m + 1)).dist_eq, show (f₁ ^ (m + 1)) ((f₁ ^ (m + 1))⁻¹ p0) = p0 from
    (f₁ ^ (m + 1)).apply_symm_apply p0]
  refine (dist_triangle _ (a.symm e) _).trans (add_le_add ?_ le_rfl)
  rw [← a.dist_eq, a.apply_symm_apply]
  obtain ⟨e1, e2⟩ := height_norm_horiz_zpow hs₁ hL₁ (m + 1) x
  have hlo : 1 ≤ s₁ ^ (m + 1) * t := by
    rw [inv_eq_one_div, div_lt_iff₀ ht] at hm2
    exact hm2.le
  have hhi : s₁ ^ (m + 1) * t ≤ s₁ := by
    rw [inv_eq_one_div, le_div_iff₀ ht] at hm1
    rw [zpow_add_one₀ hs₁.ne']
    nlinarith
  refine (dist_le_of_bounds (y := e) (height_mk' _ _ _) one_pos (e1 ▸ hlo) (e1 ▸ hhi) ?_).trans_eq
    (by rw [mul_one])
  rw [he, horiz_mk', sub_zero, e2]
  have hv : ‖v‖ ≤ √|M| * t := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, sq_sqrt (abs_nonneg M)]
    exact hratio
  calc s₁ ^ (m + 1) * ‖v‖ ≤ s₁ ^ (m + 1) * (√|M| * t) :=
        mul_le_mul_of_nonneg_left hv (zpow_pos hs₁ _).le
    _ = √|M| * (s₁ ^ (m + 1) * t) := by ring
    _ ≤ √|M| * s₁ := mul_le_mul_of_nonneg_left hhi (sqrt_nonneg _)

end Hyperbolic.HalfSpaceModel
