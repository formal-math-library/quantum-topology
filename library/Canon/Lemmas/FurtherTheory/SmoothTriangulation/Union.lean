/-
Patches that are linear over a graph are enlarged by a part of the graph.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedra
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedron
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gluing a chart to a patch

Let a part of a subset `M` of a normed space be the graph of a map `g` of class `C¹`, and let a
patch of `M` be `g` after a linear map `ℓ` over this part.  Then the patch is joined with a cube of
the chart into one patch: in a larger space of tuples the polyhedron of the patch is laid out by the
affine map `x ↦ (x, 1, ℓ x - y₀)`, and a point `y` of the cube goes to the point over it in the patch,
cut off piecewise affinely, with `y - y₀` as its last coordinates.

## Main result

* `FurtherTheory.SmoothTriangulation.IsPatch.exists_union`
-/

open Set Geometry Geometry.SimplicialComplex Metric Filter Topology PiecewiseLinear

open scoped NNReal

namespace FurtherTheory.SmoothTriangulation

/-- A real number cut off at `a` and `-a`. -/
theorem abs_clamp_sub_le (a b t u : ℝ) :
    |max (-a) (min a t) - max (-b) (min b u)| ≤ max |a - b| |t - u| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (abs_min_sub_min_le_max _ _ _ _))
  rw [← abs_neg]
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  congr 1
  ring

/-- A cut off number is at most as large as the bound. -/
theorem abs_clamp_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : |max (-a) (min a t)| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- A number within the bound is not cut off. -/
theorem clamp_eq {a t : ℝ} (h : |t| ≤ a) : max (-a) (min a t) = t := by
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

section Pack

variable {q n m : ℕ} (e : Fin q ⊕ Unit ⊕ Fin n ≃ Fin m)

/-- Two tuples and a number between them, written as one tuple. -/
def pack (a : Fin q → ℝ) (t : ℝ) (b : Fin n → ℝ) : Fin m → ℝ :=
  fun k => Sum.elim a (Sum.elim (fun _ => t) b) (e.symm k)

/-- Packed tuples are as close as their parts. -/
theorem dist_pack_le {a a' : Fin q → ℝ} {t t' : ℝ} {b b' : Fin n → ℝ} {L : ℝ}
    (ha : dist a a' ≤ L) (ht : dist t t' ≤ L) (hb : dist b b' ≤ L) :
    dist (pack e a t b) (pack e a' t' b') ≤ L := by
  refine (dist_pi_le_iff (dist_nonneg.trans ht)).2 fun k => ?_
  rcases h : e.symm k with i | i | i
  · simpa [pack, h] using (dist_le_pi_dist a a' i).trans ha
  · simpa [pack, h] using ht
  · simpa [pack, h] using (dist_le_pi_dist b b' i).trans hb

/-- Packed selections among finitely many affine maps are one. -/
theorem isAffineSelectionOn_pack {E : Type*} [AddCommGroup E] [Module ℝ E] {a : E → Fin q → ℝ}
    {t : E → ℝ} {b : E → Fin n → ℝ} {s : Set E} (ha : IsAffineSelectionOn a s)
    (ht : IsAffineSelectionOn t s) (hb : IsAffineSelectionOn b s) :
    IsAffineSelectionOn (fun x => pack e (a x) (t x) (b x)) s := by
  refine isAffineSelectionOn_pi fun k => ?_
  rcases h : e.symm k with i | i | i
  · exact (ha.affine_comp (LinearMap.proj i : (Fin q → ℝ) →ₗ[ℝ] ℝ).toAffineMap).congr
      fun x _ => by simp [pack, h]
  · exact ht.congr fun x _ => by simp [pack, h]
  · exact (hb.affine_comp (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap).congr
      fun x _ => by simp [pack, h]

end Pack

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Set F} {q n : ℕ}
  {K : SimplicialComplex ℝ (Fin q → ℝ)} {h : (Fin q → ℝ) → F}

/-- The map of a patch is injective on its polyhedron. -/
theorem IsPatch.injOn (H : IsPatch M K h) : InjOn h K.space := fun x hx y hy hxy => by
  obtain ⟨c, hc, he⟩ := H.expanding
  have := he x hx y hy
  rw [hxy, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this hc)
    (norm_nonneg _)))

variable {g : (Fin n → ℝ) → F} {π : F →L[ℝ] Fin n → ℝ} {y₀ : Fin n → ℝ} {r : ℝ} {V : Set F}
  {ℓ : (Fin q → ℝ) →ₗ[ℝ] Fin n → ℝ}

/-- Over a smaller ball of the chart the points of the patch are given by finitely many affine
maps. -/
theorem IsPatch.exists_affine_inverse (H : IsPatch M K h) (hg : Continuous g)
    (hπ : ∀ y, π (g y) = y) (hV : IsOpen V) (hMV : M ∩ V = g '' ball y₀ r)
    (hℓ : ∀ x ∈ K.space, h x ∈ g '' ball y₀ r → h x = g (ℓ x)) {s : ℝ} (hs : s < r) :
    ∃ A : Finset ((Fin n → ℝ) →ᵃ[ℝ] Fin q → ℝ),
      ∀ y ∈ closedBall y₀ s, ∀ x ∈ K.space, h x = g y → ∃ a ∈ A, x = a y := by
  classical
  have hc : Continuous h := H.contDiff.continuous
  have hS : IsCompact (K.space ∩ h ⁻¹' (g '' closedBall y₀ s)) :=
    (isCompact_space H.finite).inter_right
      (((isCompact_closedBall y₀ s).image hg).isClosed.preimage hc)
  obtain ⟨δ, hδ, hδV⟩ := hS.exists_thickening_subset_open (hV.preimage hc) fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hx.2
    have : h x ∈ M ∩ V := hMV ▸ ⟨y, closedBall_subset_ball hs hy, hyx⟩
    exact this.2
  obtain ⟨T, hT, hTK, hd⟩ := exists_fine_subdivision H.finite (half_pos hδ)
  have hex : ∀ σ : Finset (Fin q → ℝ), ∃ b : (Fin n → ℝ) →ᵃ[ℝ] Fin q → ℝ,
      InjOn ℓ (convexHull ℝ (σ : Set (Fin q → ℝ))) →
        ∀ x ∈ convexHull ℝ (σ : Set (Fin q → ℝ)), b (ℓ x) = x := fun σ => by
    by_cases hinj : InjOn ℓ (convexHull ℝ (σ : Set (Fin q → ℝ)))
    · obtain ⟨b, hb⟩ := exists_affine_leftInverse (convex_convexHull ℝ _) ℓ.toAffineMap hinj
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hinj⟩
  choose b hb using hex
  refine ⟨hT.toFinset.image b, fun y hy x hx hxy => ?_⟩
  have hxT : x ∈ T.space := hTK ▸ hx
  obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 hxT
  refine ⟨b σ, Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hσ), ?_⟩
  have hin : ∀ z ∈ convexHull ℝ (σ : Set (Fin q → ℝ)), z ∈ K.space ∧ h z = g (ℓ z) := by
    intro z hz
    have hzK : z ∈ K.space := hTK ▸ T.convexHull_subset_space hσ hz
    refine ⟨hzK, hℓ z hzK (hMV ▸ ⟨H.mapsTo hzK, hδV (mem_thickening_iff.2
      ⟨x, ⟨hx, y, hy, hxy.symm⟩, (hd σ hσ z hz x hxσ).trans_lt (half_lt_self hδ)⟩)⟩)⟩
  have hinj : InjOn ℓ (convexHull ℝ (σ : Set (Fin q → ℝ))) := fun z hz w hw hzw =>
    H.injOn (hin z hz).1 (hin w hw).1 (by rw [(hin z hz).2, (hin w hw).2, hzw])
  have hxy' : ℓ x = y := by rw [← hπ (ℓ x), ← (hin x hxσ).2, hxy, hπ]
  rw [← hxy', hb σ hinj x hxσ]

/-- The point of the patch over a point of the chart, cut off to a Lipschitz selection among
finitely many affine maps. -/
theorem IsPatch.exists_clamped_inverse (H : IsPatch M K h) (hg : ContDiff ℝ 1 g)
    (hπ : ∀ y, π (g y) = y) (hV : IsOpen V) (hMV : M ∩ V = g '' ball y₀ r)
    (hℓ : ∀ x ∈ K.space, h x ∈ g '' ball y₀ r → h x = g (ℓ x)) {s : ℝ} (hs : s < r)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ interior (ball y₀ s ∩ g ⁻¹' (h '' K.space))) :
    ∃ (μ : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → Fin q → ℝ),
      IsAffineSelectionOn μ univ ∧ IsAffineSelectionOn f (closedBall y₀ s) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ closedBall y₀ s, ∀ z ∈ closedBall y₀ s,
        dist (μ y) (μ z) ≤ L * dist y z ∧ dist (f y) (f z) ≤ L * dist y z) ∧
      (∀ y, 1 / 2 < μ y → f y ∈ K.space ∧ h (f y) = g y) ∧ ∀ y ∈ C, μ y = 1 := by
  classical
  obtain ⟨μ, ⟨k, hk⟩, hμ, hμ01, hμ1, hμ0⟩ := exists_cutoff hC isOpen_interior hCs
  obtain ⟨R, hR, hKR⟩ := (isCompact_space H.finite).isBounded.exists_pos_norm_le
  obtain ⟨A, hA⟩ := H.exists_affine_inverse hg.continuous hπ hV hMV hℓ hs
  obtain ⟨c, hc, hexp⟩ := H.expanding
  obtain ⟨Lg, hLg⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall y₀ s)
    (isCompact_closedBall y₀ s)
  -- the point over `y`
  have hover : ∀ y, ∃ x, μ y ≠ 0 → x ∈ K.space ∧ h x = g y := fun y => by
    by_cases hy : μ y = 0
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨x, hx, hxy⟩ := (interior_subset (hμ0 y hy)).2
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
  choose X hX using hover
  have hXs : ∀ y, μ y ≠ 0 → y ∈ closedBall y₀ s := fun y hy =>
    ball_subset_closedBall (interior_subset (hμ0 y hy)).1
  let f : (Fin n → ℝ) → Fin q → ℝ := fun y i =>
    max (-(2 * R * μ y)) (min (2 * R * μ y) (X y i))
  have hpos : ∀ y, 0 ≤ 2 * R * μ y := fun y => mul_nonneg (by positivity) (hμ01 y).1
  have hdμ : ∀ y z, |μ y - μ z| ≤ k * dist y z := fun y z => by
    simpa [Real.dist_eq] using hk.dist_le_mul y z
  refine ⟨μ, f, hμ, isAffineSelectionOn_pi fun i => ?_,
    ⟨k + (2 * R * k + c⁻¹ * Lg), by positivity, fun y hy z hz => ⟨?_, ?_⟩⟩,
    fun y hy => ?_, hμ1⟩
  · -- where the cut-off vanishes, and where it does not
    have h1 : IsAffineSelectionOn (fun y => f y i) {y | μ y = 0} :=
      (isAffineSelectionOn_const (0 : ℝ) _).congr fun y hy => by
        have hy : μ y = 0 := hy
        simp [f, hy]
    have h2 : IsAffineSelectionOn (fun y => X y i) {y | μ y ≠ 0} := by
      have : IsAffineSelectionOn X {y | μ y ≠ 0} := ⟨A, fun y hy =>
        hA y (hXs y hy) (X y) (hX y hy).1 (hX y hy).2⟩
      exact this.affine_comp (LinearMap.proj i : (Fin q → ℝ) →ₗ[ℝ] ℝ).toAffineMap
    have h3 : IsAffineSelectionOn (fun y => 2 * R * μ y) {y | μ y ≠ 0} :=
      (hμ.mono (subset_univ _)).const_smul (2 * R)
    exact (isAffineSelectionOn_union h1 (h3.neg.max (h3.min h2))).mono fun y _ => em (μ y = 0)
  · rw [Real.dist_eq]
    refine (hdμ y z).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have : 0 ≤ 2 * R * k + c⁻¹ * Lg := by positivity
    linarith
  · refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [Real.dist_eq]
    have hk0 : 0 ≤ (k : ℝ) := k.2
    have hLg0 : 0 ≤ c⁻¹ * (Lg : ℝ) := by positivity
    have hscale : |2 * R * μ y - 2 * R * μ z| ≤ 2 * R * k * dist y z := by
      have h2R : (0 : ℝ) < 2 * R := by positivity
      rw [← mul_sub, abs_mul, abs_of_pos h2R, mul_assoc (2 * R) (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (hdμ y z) h2R.le
    have hmono : 2 * R * k * dist y z ≤ (k + (2 * R * k + c⁻¹ * Lg)) * dist y z :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    by_cases hy0 : μ y = 0
    · have : f y i = 0 := by simp [f, hy0]
      rw [this, zero_sub, abs_neg]
      refine (abs_clamp_le (hpos z) _).trans (le_trans ?_ hmono)
      rw [hy0, mul_zero, zero_sub, abs_neg, abs_of_nonneg (hpos z)] at hscale
      exact hscale
    by_cases hz0 : μ z = 0
    · have : f z i = 0 := by simp [f, hz0]
      rw [this, sub_zero]
      refine (abs_clamp_le (hpos y) _).trans (le_trans ?_ hmono)
      rw [hz0, mul_zero, sub_zero, abs_of_nonneg (hpos y)] at hscale
      exact hscale
    refine (abs_clamp_sub_le _ _ _ _).trans (max_le (hscale.trans hmono) ?_)
    have h1 := hexp _ (hX y hy0).1 _ (hX z hz0).1
    rw [(hX y hy0).2, (hX z hz0).2, ← dist_eq_norm, ← dist_eq_norm] at h1
    have h2 : dist (X y) (X z) ≤ c⁻¹ * Lg * dist y z := by
      rw [mul_assoc, ← div_le_iff₀' (inv_pos.2 hc), div_inv_eq_mul, mul_comm]
      exact h1.trans (hLg.dist_le_mul y hy z hz)
    have h3 := (dist_le_pi_dist (X y) (X z) i).trans h2
    rw [Real.dist_eq] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have : 0 ≤ 2 * R * k := by positivity
    linarith
  · have hy0 : μ y ≠ 0 := by linarith
    have hf : f y = X y := funext fun i => clamp_eq <| by
      have := (norm_le_pi_norm (X y) i).trans (hKR _ (hX y hy0).1)
      rw [Real.norm_eq_abs] at this
      nlinarith
    rw [hf]
    exact hX y hy0

/-- A patch that over the graph of `g` is `g` after a linear map is enlarged by a part of the
graph. -/
theorem IsPatch.exists_union (H : IsPatch M K h) {A : Set F} (hA : IsCompact A)
    (hAh : ∀ m ∈ A, h '' K.space ∈ 𝓝[M] m) (hg : ContDiff ℝ 1 g) (hπ : ∀ y, π (g y) = y)
    (hV : IsOpen V) (hMV : M ∩ V = g '' ball y₀ r)
    (hℓ : ∀ x ∈ K.space, h x ∈ g '' ball y₀ r → h x = g (ℓ x)) {r' : ℝ} (hr : r' < r) :
    ∃ (q' : ℕ) (K' : SimplicialComplex ℝ (Fin q' → ℝ)) (h' : (Fin q' → ℝ) → F),
      IsPatch M K' h' ∧ ∀ m ∈ A ∪ g '' closedBall y₀ r', h' '' K'.space ∈ 𝓝[M] m := by
  classical
  rcases lt_or_ge r' 0 with hr0 | hr0
  · refine ⟨q, K, h, H, fun m hm => hm.elim (hAh m) fun hm => ?_⟩
    rw [closedBall_eq_empty.2 hr0, image_empty] at hm
    exact absurd hm (notMem_empty m)
  obtain ⟨r₁, hr₁, h1r⟩ := exists_between hr
  obtain ⟨r₂, hr₂, h2r⟩ := exists_between h1r
  obtain ⟨s, hs, hsr⟩ := exists_between h2r
  obtain ⟨c, hc, hexp⟩ := H.expanding
  have hN := isCompact_space H.finite
  have hcont : Continuous h := H.contDiff.continuous
  have hgc : Continuous g := hg.continuous
  have hgM : ∀ y ∈ ball y₀ r, g y ∈ M ∩ V := fun y hy => hMV ▸ mem_image_of_mem g hy
  -- a smaller polyhedron near which the patch covers `M`
  have hO : IsOpen {m | h '' K.space ∈ 𝓝[M] m} :=
    isOpen_iff_mem_nhds.2 fun m hm => eventually_nhds_nhdsWithin.2 hm
  obtain ⟨K₁, hK₁, hK₁K, δ, hδ, hδK₁⟩ := exists_complex_inside H.finite
    (hN.inter_right (hA.isClosed.preimage hcont)) (hO.preimage hcont) fun x hx => hAh _ hx.2
  -- the part of the chart over it, and the point of the patch over a point of the chart
  have hC : IsCompact (closedBall y₀ r₂ ∩ g ⁻¹' (h '' K₁.space)) :=
    (isCompact_closedBall y₀ r₂).inter_right
      (((isCompact_space hK₁).image hcont).isClosed.preimage hgc)
  have hCs : closedBall y₀ r₂ ∩ g ⁻¹' (h '' K₁.space) ⊆
      interior (ball y₀ s ∩ g ⁻¹' (h '' K.space)) := fun y ⟨hy, x, hx, hxy⟩ => by
    have hys : y ∈ ball y₀ s := closedBall_subset_ball hs hy
    have ht : Tendsto g (𝓝 y) (𝓝[M] g y) := tendsto_nhdsWithin_iff.2 ⟨hgc.continuousAt, by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hsr.le hys)] with z hz
      exact (hgM z hz).1⟩
    refine mem_interior_iff_mem_nhds.2 (inter_mem (isOpen_ball.mem_nhds hys) (ht ?_))
    rw [← hxy]
    exact (hK₁K hx).2
  obtain ⟨μ, f, hμ, hf, ⟨L, hL, hlip⟩, hfX, hμ1⟩ :=
    H.exists_clamped_inverse hg hπ hV hMV hℓ hsr hC hCs
  -- the two pieces in the larger space of tuples
  let e := Fintype.equivFin (Fin q ⊕ Unit ⊕ Fin n)
  let j₁ : (Fin q → ℝ) → Fin (Fintype.card (Fin q ⊕ Unit ⊕ Fin n)) → ℝ := fun x =>
    pack e x 1 (ℓ x - y₀)
  let j₂ : (Fin n → ℝ) → Fin (Fintype.card (Fin q ⊕ Unit ⊕ Fin n)) → ℝ := fun y =>
    pack e (f y) (μ y) (y - y₀)
  let h' : (Fin (Fintype.card (Fin q ⊕ Unit ⊕ Fin n)) → ℝ) → F := fun p =>
    Real.smoothTransition (2 * p (e (.inr (.inl ()))) - 1) • h (fun i => p (e (.inl i))) +
      (1 - Real.smoothTransition (2 * p (e (.inr (.inl ()))) - 1)) •
        g (y₀ + fun j => p (e (.inr (.inr j))))
  have hj₁ : ∀ x, h' (j₁ x) = h x := fun x => by
    have h1 : Real.smoothTransition (2 * 1 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h', j₁, pack, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [h1, sub_self, one_smul, zero_smul, add_zero]
  have hj₂ : ∀ y, h' (j₂ y) = g y := fun y => by
    have hy : (y₀ + fun j => y j - y₀ j) = y := funext fun j => add_sub_cancel (y₀ j) (y j)
    rcases le_or_gt (μ y) (1 / 2) with hle | hlt
    · have h1 : Real.smoothTransition (2 * μ y - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [h', j₂, pack, h1, hy]
    · simp only [h', j₂, pack, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply]
      rw [hy, (hfX y hlt).2, ← add_smul, add_sub_cancel, one_smul]
  -- they agree where they overlap
  have hglue : ∀ x ∈ K₁.space, h x ∈ g '' closedBall y₀ r₂ →
      ℓ x ∈ closedBall y₀ r₂ ∧ h x = g (ℓ x) ∧ j₁ x = j₂ (ℓ x) := by
    rintro x hx ⟨y, hy, hxy⟩
    have hxK := (hK₁K hx).1
    have hxl : h x = g (ℓ x) := hℓ x hxK ⟨y, closedBall_subset_ball h2r hy, hxy⟩
    have hyx : y = ℓ x := by rw [← hπ y, hxy, hxl, hπ]
    subst hyx
    have hμx : μ (ℓ x) = 1 := hμ1 _ ⟨hy, x, hx, hxy.symm⟩
    have hfx := hfX (ℓ x) (by rw [hμx]; norm_num)
    refine ⟨hy, hxl, ?_⟩
    simp only [j₁, j₂]
    rw [hμx, H.injOn hfx.1 hxK (hfx.2.trans hxy)]
  have hj₁lip : ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ x z, dist (j₁ x) (j₁ z) ≤ L₁ * dist x z := by
    refine ⟨1 + ‖LinearMap.toContinuousLinearMap ℓ‖, by positivity, fun x z => ?_⟩
    have h1 : dist x z ≤ (1 + ‖LinearMap.toContinuousLinearMap ℓ‖) * dist x z :=
      le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right (norm_nonneg _))
    refine dist_pack_le e h1 (by rw [dist_self]; positivity) ?_
    rw [dist_sub_right, dist_eq_norm, ← map_sub]
    refine ((LinearMap.toContinuousLinearMap ℓ).le_opNorm (x - z)).trans ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  obtain ⟨L₁, hL₁, hlip₁⟩ := hj₁lip
  have hlip₂ : ∀ y ∈ closedBall y₀ s, ∀ z ∈ closedBall y₀ s,
      dist (j₂ y) (j₂ z) ≤ (L + 1) * dist y z := fun y hy z hz => by
    have h1 : L * dist y z ≤ (L + 1) * dist y z :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    refine dist_pack_le e ((hlip y hy z hz).2.trans h1) ((hlip y hy z hz).1.trans h1) ?_
    rw [dist_sub_right]
    exact le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_left hL)
  have h1s : closedBall y₀ r₁ ⊆ closedBall y₀ s := closedBall_subset_closedBall (hr₂.trans hs).le
  -- the complexes
  have hP₁ := isCompactPolyhedron_image ⟨K₁, hK₁, rfl⟩ (j := j₁)
    (LipschitzWith.of_dist_le_mul (K := ⟨L₁, hL₁⟩) hlip₁).continuous.continuousOn
    (isAffineSelectionOn_pack e (isAffineSelectionOn_affine (AffineMap.id ℝ _) _)
      (isAffineSelectionOn_const 1 _) ((isAffineSelectionOn_affine ℓ.toAffineMap _).sub
        (isAffineSelectionOn_const y₀ _))) fun x _ z _ hxz => funext fun i => by
      simpa [j₁, pack] using congrFun hxz (e (.inl i))
  obtain ⟨B, hB, hBs, -⟩ := exists_space_eq_Icc (fun i => y₀ i - r₁) (fun i => y₀ i + r₁)
    (L := ∅) finite_empty
  have hBs' : B.space = closedBall y₀ r₁ := by
    rw [hBs]
    ext y
    rw [mem_closedBall, dist_pi_le_iff (hr0.trans hr₁.le), mem_Icc, Pi.le_def, Pi.le_def,
      ← forall_and]
    refine forall_congr' fun i => ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hP₂ := isCompactPolyhedron_image ⟨B, hB, rfl⟩ (j := j₂)
    (hBs' ▸ (LipschitzOnWith.of_dist_le_mul (K := ⟨L + 1, by positivity⟩) fun y hy z hz =>
      hlip₂ y (h1s hy) z (h1s hz)).continuousOn)
    (isAffineSelectionOn_pack e (hf.mono (hBs' ▸ h1s)) (hμ.mono (subset_univ _))
      ((isAffineSelectionOn_affine (AffineMap.id ℝ _) _).sub (isAffineSelectionOn_const y₀ _)))
    fun y _ z _ hyz => funext fun i => by
      simpa [j₂, pack] using congrFun hyz (e (.inr (.inr i)))
  obtain ⟨T, hT, hTs⟩ := isCompactPolyhedron_union hP₁ hP₂
  rw [hBs'] at hTs
  refine ⟨_, T, h', ⟨hT, ?_, fun p hp => ?_, ?_⟩, ?_⟩
  · have hχ : ContDiff ℝ 1 fun p : Fin (Fintype.card (Fin q ⊕ Unit ⊕ Fin n)) → ℝ =>
        Real.smoothTransition (2 * p (e (.inr (.inl ()))) - 1) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_apply ℝ ℝ (e (.inr (.inl ()))))).sub contDiff_const)
    exact (hχ.smul (H.contDiff.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (e (.inl i))))).add
      ((contDiff_const.sub hχ).smul (hg.comp (contDiff_const.add
        (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ (e (.inr (.inr j)))))))
  · rw [hTs] at hp
    rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact hj₁ x ▸ H.mapsTo (hK₁K hx).1
    · exact hj₂ y ▸ (hgM y (closedBall_subset_ball h1r hy)).1
  · -- far from the chart the two pieces keep a distance
    have hW : IsOpen (V ∩ π ⁻¹' ball y₀ r₂) := hV.inter (isOpen_ball.preimage π.continuous)
    have hdisj : Disjoint (h '' (K₁.space ∩ h ⁻¹' (V ∩ π ⁻¹' ball y₀ r₂)ᶜ))
        (g '' closedBall y₀ r₁) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ ⟨y, hy, hxy⟩
      refine hx ?_
      rw [← hxy]
      refine ⟨(hgM y (closedBall_subset_ball h1r hy)).2, ?_⟩
      rw [mem_preimage, hπ]
      exact closedBall_subset_ball hr₂ hy
    obtain ⟨d, hd, hdist⟩ := exists_pos_forall_lt_edist
      (((isCompact_space hK₁).inter_right (hW.isClosed_compl.preimage hcont)).image hcont)
      ((isCompact_closedBall y₀ r₁).image hgc).isClosed hdisj
    obtain ⟨C, hCT⟩ := isBounded_iff.1 (isCompact_space hT).isBounded
    have hd' : (0 : ℝ) < d := hd
    let Λ : ℝ := L₁ * c⁻¹ + (L + 1) * ‖π‖ + |C| / d + 1
    have hΛ₁ : L₁ * c⁻¹ ≤ Λ := by
      have : 0 ≤ (L + 1) * ‖π‖ + |C| / d + 1 := by positivity
      simp only [Λ]
      linarith
    have hΛ₂ : (L + 1) * ‖π‖ ≤ Λ := by
      have : 0 ≤ L₁ * c⁻¹ + |C| / d + 1 := by positivity
      simp only [Λ]
      linarith
    have hΛ₃ : |C| / d ≤ Λ := by
      have : 0 ≤ L₁ * c⁻¹ + (L + 1) * ‖π‖ + 1 := by positivity
      simp only [Λ]
      linarith
    have hΛ : 0 < Λ := by positivity
    have h11 : ∀ x ∈ K₁.space, ∀ z ∈ K₁.space, dist (j₁ x) (j₁ z) ≤ Λ * dist (h x) (h z) := by
      intro x hx z hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hΛ₁ dist_nonneg)
      rw [mul_assoc]
      refine (hlip₁ x z).trans (mul_le_mul_of_nonneg_left ?_ hL₁)
      rw [le_inv_mul_iff₀ hc, dist_eq_norm, dist_eq_norm]
      exact hexp x (hK₁K hx).1 z (hK₁K hz).1
    have h22 : ∀ y ∈ closedBall y₀ s, ∀ z ∈ closedBall y₀ s,
        dist (j₂ y) (j₂ z) ≤ Λ * dist (g y) (g z) := by
      intro y hy z hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hΛ₂ dist_nonneg)
      rw [mul_assoc]
      refine (hlip₂ y hy z hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [hπ] using π.dist_le_opNorm (g y) (g z)
    have h12 : ∀ x ∈ K₁.space, ∀ y ∈ closedBall y₀ r₁,
        dist (j₁ x) (j₂ y) ≤ Λ * dist (h x) (g y) := by
      intro x hx y hy
      by_cases hxW : h x ∈ V ∩ π ⁻¹' ball y₀ r₂
      · have hxM : h x ∈ g '' ball y₀ r := hMV ▸ ⟨H.mapsTo (hK₁K hx).1, hxW.1⟩
        obtain ⟨z, hz, hzx⟩ := hxM
        have hz₂ : z ∈ closedBall y₀ r₂ := by
          have := hxW.2
          rw [← hzx, mem_preimage, hπ] at this
          exact ball_subset_closedBall this
        obtain ⟨h1, h2, h3⟩ := hglue x hx ⟨z, hz₂, hzx⟩
        rw [h3, h2]
        exact h22 _ (closedBall_subset_closedBall hs.le h1) y (h1s hy)
      · have h1 := hdist (h x) ⟨x, ⟨hx, hxW⟩, rfl⟩ (g y) ⟨y, hy, rfl⟩
        rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at h1
        have h2 : dist (j₁ x) (j₂ y) ≤ |C| := (hCT (hTs ▸ Or.inl ⟨x, hx, rfl⟩)
          (hTs ▸ Or.inr ⟨y, hy, rfl⟩)).trans (le_abs_self C)
        refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hΛ₃ dist_nonneg))
        rw [div_mul_eq_mul_div, le_div_iff₀ hd']
        exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg C)
    refine ⟨Λ⁻¹, inv_pos.2 hΛ, fun p hp p' hp' => ?_⟩
    rw [inv_mul_le_iff₀ hΛ, ← dist_eq_norm, ← dist_eq_norm]
    rw [hTs] at hp hp'
    rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases hp' with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hj₁, hj₁]
      exact h11 x hx x' hx'
    · rw [hj₁, hj₂]
      exact h12 x hx y' hy'
    · rw [hj₁, hj₂, dist_comm, dist_comm (g y)]
      exact h12 x' hx' y hy
    · rw [hj₂, hj₂]
      exact h22 y (h1s hy) y' (h1s hy')
  · rintro m (hm | ⟨y, hy, rfl⟩)
    · by_cases hmK : m ∈ h '' K.space
      · obtain ⟨x₀, hx₀, rfl⟩ := hmK
        filter_upwards [hAh _ hm, mem_nhdsWithin_of_mem_nhds
          (ball_mem_nhds (h x₀) (mul_pos hc hδ))] with m' hm' hb
        obtain ⟨x, hx, rfl⟩ := hm'
        have hxx : dist x x₀ < δ := by
          have := hexp x hx x₀ hx₀
          rw [← dist_eq_norm, ← dist_eq_norm] at this
          exact lt_of_mul_lt_mul_left (this.trans_lt hb) hc.le
        exact ⟨j₁ x, hTs ▸ Or.inl ⟨x, hδK₁ ⟨hx, mem_thickening_iff.2 ⟨x₀, ⟨hx₀, hm⟩, hxx⟩⟩, rfl⟩,
          hj₁ x⟩
      · have hcl : (h '' K.space)ᶜ ∈ 𝓝[M] m := mem_nhdsWithin_of_mem_nhds
          ((hN.image hcont).isClosed.isOpen_compl.mem_nhds hmK)
        filter_upwards [hAh m hm, hcl] with m' h1 h2
        exact absurd h1 h2
    · have hyr : y ∈ ball y₀ r₁ := closedBall_subset_ball hr₁ hy
      have hWn : V ∩ π ⁻¹' ball y₀ r₁ ∈ 𝓝 (g y) :=
        (hV.inter (isOpen_ball.preimage π.continuous)).mem_nhds
          ⟨(hgM y (ball_subset_ball h1r.le hyr)).2, by rwa [mem_preimage, hπ]⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hWn, self_mem_nhdsWithin] with m' h1 h2
      obtain ⟨z, hz, rfl⟩ : m' ∈ g '' ball y₀ r := hMV ▸ ⟨h2, h1.1⟩
      have hz₁ : z ∈ closedBall y₀ r₁ := by
        have := h1.2
        rw [mem_preimage, hπ] at this
        exact ball_subset_closedBall this
      exact ⟨j₂ z, hTs ▸ Or.inr ⟨z, hz₁, rfl⟩, hj₂ z⟩

end FurtherTheory.SmoothTriangulation
