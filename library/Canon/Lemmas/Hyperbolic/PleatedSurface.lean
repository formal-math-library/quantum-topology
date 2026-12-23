/-
Lemmas for pleated surfaces: invariance, sign twists, and the ideal triangle as a pleated surface.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.Hyperbolic.IdealTriangle
import Canon.CharacterVariety.Character
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lemmas for pleated surfaces

* `isGeodesicLine_image_smul`, `isIdealTriangle_image_smul`: the Möbius action of `SL(2, ℂ)`
  preserves geodesic lines and ideal triangles.
* `signSL`, `signTwist`, `signSL_smul`, `character_signTwist`: twisting a homomorphism to
  `SL(2, ℂ)` by a homomorphism to the signs `±1` changes neither the action on hyperbolic space
  nor, up to the sign, the character.
* `fromPath_trans_symm_mul`: the composition law for the loops `α β⁻¹` in the fundamental group.
* `exists_path_fromPath_eq`: on a covering, every element of the fundamental group of the base
  moves a given point of the cover to some point; `eq_or_eq_neg_of_smul_eq`: two matrices that
  act in the same way on an ideal triangle are equal or opposite.
* `triangleChart`: an explicit homeomorphism from the ideal triangle of barycentric coordinates
  onto the ideal triangle with vertices `0`, `1`, `∞` of the upper half-space
  (`isEmbedding_triangleChart`, `range_triangleChart`), which sends the three sides onto
  geodesic lines (`isGeodesicLine_image_triangleChart`).
* `triangleChart_edge`, `triangleChart_face`: for a triangulation of the ideal triangle by
  itself, `triangleChart` sends the edges and the face homeomorphically onto geodesic lines and
  an ideal triangle.
-/

open Matrix Topology

namespace Hyperbolic

namespace Pleated

open UpperHalfSpace Geodesic Surface

/-- The Möbius action of `SL(2, ℂ)` sends geodesic lines to geodesic lines. -/
theorem isGeodesicLine_image_smul (g : SpecialLinearGroup (Fin 2) ℂ) {L : Set UpperHalfSpace}
    (hL : IsGeodesicLine L) : IsGeodesicLine ((fun p : UpperHalfSpace => g • p) '' L) := by
  obtain ⟨h, rfl⟩ := (verticalLine_or_halfCircle_iff L).mp hL
  exact (verticalLine_or_halfCircle_iff _).mpr ⟨g * h, image_smul_image_smul g h _⟩

/-- The Möbius action of `SL(2, ℂ)` sends ideal triangles to ideal triangles. -/
theorem isIdealTriangle_image_smul (g : SpecialLinearGroup (Fin 2) ℂ) {T : Set UpperHalfSpace}
    (hT : IsIdealTriangle T) : IsIdealTriangle ((fun p : UpperHalfSpace => g • p) '' T) := by
  obtain ⟨h, rfl⟩ := hT
  exact ⟨g * h, image_smul_image_smul g h _⟩

/-- A single point is not a geodesic line. -/
theorem not_isGeodesicLine_singleton (q : UpperHalfSpace) : ¬ IsGeodesicLine {q} := by
  intro h
  obtain ⟨g, hg⟩ := (verticalLine_or_halfCircle_iff _).mp h
  obtain ⟨γ, hγ, hr⟩ := exists_isometry_range_eq g
  rw [← hg] at hr
  have h0 : γ 0 = q := by
    have : γ 0 ∈ Set.range γ := ⟨0, rfl⟩
    rwa [hr] at this
  have h1 : γ 1 = q := by
    have : γ 1 ∈ Set.range γ := ⟨1, rfl⟩
    rwa [hr] at this
  have h2 := hγ.dist_eq 1 0
  rw [h0, h1, dist_self] at h2
  simp at h2

/-- The matrix `-1` acts trivially on the upper half-space. -/
theorem neg_one_smul (p : UpperHalfSpace) : (-1 : SpecialLinearGroup (Fin 2) ℂ) • p = p := by
  apply UpperHalfSpace.ext
  · rw [smul_z_of_lower_left_eq_zero _ (by simp)]
    simp
  · rw [smul_t_of_lower_left_eq_zero _ (by simp)]
    simp

/-- In the fundamental group, the classes of the loops `α β⁻¹` and `β γ⁻¹` built from three paths
with a common origin and a common end multiply to the class of `α γ⁻¹`; in Mathlib's product the
second factor is run first. -/
theorem fromPath_trans_symm_mul {S : Type*} [TopologicalSpace S] {s v w u : S} (α : Path s v)
    (β : Path s w) (γ : Path s u) (h₁ : v = w) (h₂ : w = u) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β.trans (γ.symm.cast h₂ rfl))) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans (β.symm.cast h₁ rfl))) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (α.trans (γ.symm.cast (h₁.trans h₂) rfl))) := by
  subst h₁ h₂
  rw [FundamentalGroup.mul_def]
  simp only [Path.cast_rfl_rfl]
  show (Path.Homotopic.Quotient.mk (α.trans β.symm)).trans
      (Path.Homotopic.Quotient.mk (β.trans γ.symm)) = Path.Homotopic.Quotient.mk (α.trans γ.symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk β).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- For a covering map `p : X → S`, every element `γ` of the fundamental group of `S` and every
path `a` of `X` from the base point to a point `x`, there are a point `y` over the same point of
`S` and a path `b` from the base point to `y` such that the loop that follows the image of `a`
and returns along the image of `b` represents `γ`: the group element `γ` moves `x` to `y`. -/
theorem exists_path_fromPath_eq {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (p : C(X, S)) (hp : IsCoveringMap p) {x₀' x : X}
    (a : Path x₀' x) (γ : FundamentalGroup S (p x₀')) :
    ∃ (y : X) (b : Path x₀' y) (h : p x = p y),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((a.map p.continuous).cast rfl rfl).trans ((b.map p.continuous).symm.cast h rfl))) =
        γ := by
  obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ⁻¹)
  set q : Path (p x₀') (p x) := ℓ.trans (a.map p.continuous) with hq
  have hq0 : q.toContinuousMap 0 = p x₀' := q.source
  have hlift : p ∘ hp.liftPath q.toContinuousMap x₀' hq0 = q := hp.liftPath_lifts _ _ _
  have hzero : hp.liftPath q.toContinuousMap x₀' hq0 0 = x₀' := hp.liftPath_zero _ _ _
  have hone : p x = p (hp.liftPath q.toContinuousMap x₀' hq0 1) := by
    have := congrFun hlift 1
    rw [Function.comp_apply] at this
    rw [this]
    exact q.target.symm
  refine ⟨_, ⟨hp.liftPath q.toContinuousMap x₀' hq0, hzero, rfl⟩, hone, ?_⟩
  have e1 : (((a.map p.continuous).cast rfl rfl).trans
      (((⟨hp.liftPath q.toContinuousMap x₀' hq0, hzero, rfl⟩ : Path x₀' _).map
        p.continuous).symm.cast hone rfl)) = (a.map p.continuous).trans q.symm := by
    refine Path.ext (funext fun t => ?_)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · show p (hp.liftPath q.toContinuousMap x₀' hq0 (unitInterval.symm _)) = q (unitInterval.symm _)
      exact congrFun hlift _
  rw [e1, hq, Path.trans_symm]
  have e2 : Path.Homotopic.Quotient.mk ((a.map p.continuous).trans
      ((a.map p.continuous).symm.trans ℓ.symm)) = Path.Homotopic.Quotient.mk ℓ.symm := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [e2, Path.Homotopic.Quotient.mk_symm, hℓ]
  show (γ⁻¹)⁻¹ = γ
  exact inv_inv γ

/-- A matrix of `SL(2, ℂ)` that fixes every point of the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²`
of the vertical half-plane over the real axis is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_fixes_triangle (g : SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ p ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t}, g • p = p) : g = 1 ∨ g = -1 := by
  have hax : ∀ t : ℝ, ∀ ht : 0 < t, g • mk 0 t ht = mk 0 t ht := fun t ht =>
    h _ (verticalLine_zero_subset_triangle (show mk 0 t ht ∈ {p : UpperHalfSpace | p.z = 0} from rfl))
  have ht : ∀ t : ℝ, 0 < t →
      Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * t ^ 2 = 1 := by
    intro t ht
    have hpos := denom_pos g ht
    have h1 := congrArg UpperHalfSpace.t (hax t ht)
    rw [smul_t_of_z_eq_zero g rfl, mk_t, div_eq_iff hpos.ne'] at h1
    have h2 : t * 1 = t * (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * t ^ 2) := by
      rw [mul_one]
      exact h1
    exact (mul_left_cancel₀ ht.ne' h2).symm
  have hC : Complex.normSq (g 1 0) = 0 := by
    have h1 := ht 1 one_pos
    have h2 := ht 2 two_pos
    linarith
  have hD : Complex.normSq (g 1 1) = 1 := by
    have h1 := ht 1 one_pos
    rw [hC] at h1
    linarith
  have hc : g 1 0 = 0 := Complex.normSq_eq_zero.mp hC
  have hd : g 1 1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hD
    exact zero_ne_one hD
  have hb : g 0 1 = 0 := by
    have h1 := congrArg UpperHalfSpace.z (hax 1 one_pos)
    rw [smul_z_of_lower_left_eq_zero g hc, mk_z, mul_zero, zero_add, div_eq_zero_iff] at h1
    exact h1.resolve_right hd
  have had : g 0 0 = g 1 1 := by
    have h1 := congrArg UpperHalfSpace.z (h _ (verticalLine_one_subset_triangle
      (show mk 1 1 one_pos ∈ {p : UpperHalfSpace | p.z = 1} from rfl)))
    rw [smul_z_of_lower_left_eq_zero g hc, mk_z, mul_one, hb, add_zero, div_eq_one_iff_eq hd] at h1
    exact h1
  have hdet := det_eq g
  rw [hb, zero_mul, sub_zero, ← had] at hdet
  have ha : g 0 0 = 1 ∨ g 0 0 = -1 := by
    have : g 0 0 ^ 2 = 1 := by rw [sq]; exact hdet
    exact sq_eq_one_iff.mp this
  rcases ha with ha | ha
  · left
    refine ext_entries ?_ ?_ ?_ ?_
    · rw [ha]; simp
    · rw [hb]; simp
    · rw [hc]; simp
    · rw [← had, ha]; simp
  · right
    refine ext_entries ?_ ?_ ?_ ?_
    · rw [ha]; simp
    · rw [hb]; simp
    · rw [hc]; simp
    · rw [← had, ha]; simp

/-- Two matrices of `SL(2, ℂ)` that act in the same way on the points of an ideal triangle are
equal or opposite. -/
theorem eq_or_eq_neg_of_smul_eq {g g' : SpecialLinearGroup (Fin 2) ℂ} {Δ : Set UpperHalfSpace}
    (hΔ : IsIdealTriangle Δ) (h : ∀ q ∈ Δ, g • q = g' • q) : g' = g ∨ g' = -g := by
  obtain ⟨k, rfl⟩ := hΔ
  have hfix : ∀ q ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t}, (k⁻¹ * g⁻¹ * g' * k) • q = q := by
    intro q hq
    have h1 := h (k • q) ⟨q, hq, rfl⟩
    rw [mul_smul, mul_smul, mul_smul, ← h1, inv_smul_smul, inv_smul_smul]
  rcases eq_one_or_eq_neg_one_of_fixes_triangle _ hfix with h1 | h1
  · left
    have h2 : g⁻¹ * g' = 1 := by
      have := congrArg (fun m => k * m * k⁻¹) h1
      simpa [mul_assoc] using this
    exact (inv_mul_eq_one.mp h2).symm
  · right
    have h2 : g⁻¹ * g' = -1 := by
      have := congrArg (fun m => k * m * k⁻¹) h1
      simpa [mul_assoc] using this
    have h3 : g' = g * (g⁻¹ * g') := by rw [mul_inv_cancel_left]
    rw [h3, h2, mul_neg, mul_one]

/-- The homomorphism from the units `±1` of `ℤ` to `SL(2, ℂ)` sending `-1` to the matrix `-1`. -/
def signSL : ℤˣ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun u := if u = 1 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

/-- The matrices `±1` are central in `SL(2, ℂ)`. -/
theorem signSL_mul_comm (u : ℤˣ) (g : SpecialLinearGroup (Fin 2) ℂ) :
    signSL u * g = g * signSL u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signSL]

/-- The matrices `±1` act trivially on the upper half-space. -/
theorem signSL_smul (u : ℤˣ) (p : UpperHalfSpace) : signSL u • p = p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signSL]
  · simpa [signSL] using neg_one_smul p

/-- The twist of a homomorphism to `SL(2, ℂ)` by a homomorphism to `±1`. -/
def signTwist {G : Type*} [Group G] (ε : G →* ℤˣ) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    G →* SpecialLinearGroup (Fin 2) ℂ where
  toFun γ := signSL (ε γ) * ρ γ
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (signSL (ε b)),
      signSL_mul_comm (ε b), mul_assoc]

/-- The value of the twist of a homomorphism by a homomorphism to `±1`. -/
theorem signTwist_apply {G : Type*} [Group G] (ε : G →* ℤˣ)
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (γ : G) :
    signTwist ε ρ γ = signSL (ε γ) * ρ γ :=
  rfl

/-- The character of the twist of a homomorphism by a homomorphism to `±1` is the product of
the sign and the character. -/
theorem character_signTwist {G : Type*} [Group G] (ε : G →* ℤˣ)
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (γ : G) :
    CharacterVariety.character (signTwist ε ρ) γ =
      ((ε γ : ℤ) : ℂ) * CharacterVariety.character ρ γ := by
  unfold CharacterVariety.character
  rw [signTwist_apply]
  rcases Int.units_eq_one_or (ε γ) with h | h <;> rw [h] <;>
    simp [signSL, Matrix.trace_neg]

/-- The identity map is a covering map. -/
theorem isCoveringMap_id (X : Type*) [TopologicalSpace X] : IsCoveringMap (id : X → X) := by
  intro x
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      (Homeomorph.Set.univ X).trans
        ((Homeomorph.prodPUnit X).symm.trans ((Homeomorph.Set.univ X).symm.prodCongr
          (Homeomorph.refl Unit))), fun _ => rfl⟩
  exact h.to_isEvenlyCovered_preimage

/-- Barycentric coordinates of a point of the ideal triangle: the sum of the first two is
positive. -/
theorem add_pos_of_mem_idealTriangle {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    0 < x 0 + x 1 := by
  have h1 := idealTriangle_sum hx 0
  have h2 := idealTriangle_lt_one hx 2
  simp only [zero_add] at h1
  have e : (0 : Fin 3) + 2 = 2 := rfl
  linarith

/-- Barycentric coordinates of a point of the ideal triangle: the second elementary symmetric
function is positive, since at least two coordinates are positive. -/
theorem sym_pos_of_mem_idealTriangle {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    0 < x 0 * x 1 + x 1 * x 2 + x 2 * x 0 := by
  have h1 := idealTriangle_sum hx 0
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2] at h1
  have n0 := idealTriangle_nonneg hx 0
  have n1 := idealTriangle_nonneg hx 1
  have n2 := idealTriangle_nonneg hx 2
  have l0 := idealTriangle_lt_one hx 0
  have l1 := idealTriangle_lt_one hx 1
  have l2 := idealTriangle_lt_one hx 2
  rcases n0.eq_or_lt with h0 | h0
  · have h3 : 0 < x 1 := by linarith
    have h4 : 0 < x 2 := by linarith
    rw [← h0]
    nlinarith [mul_pos h3 h4]
  · have h3 : 0 < x 1 + x 2 := by linarith
    nlinarith [mul_pos h0 h3, mul_nonneg n1 n2]

/-- The chart of the ideal triangle onto the ideal triangle with vertices `0`, `1`, `∞` of the
upper half-space: the point with barycentric coordinates `(x₀, x₁, x₂)` is sent to the point over
`x₁ / (x₀ + x₁)` at height `√(x₀ x₁ + x₁ x₂ + x₂ x₀) / (x₀ + x₁)`. -/
noncomputable def triangleChart (x : idealTriangle) : UpperHalfSpace :=
  mk ((x.1 1 / (x.1 0 + x.1 1) : ℝ) : ℂ)
    (√(x.1 0 * x.1 1 + x.1 1 * x.1 2 + x.1 2 * x.1 0) / (x.1 0 + x.1 1))
    (div_pos (Real.sqrt_pos.mpr (sym_pos_of_mem_idealTriangle x.2))
      (add_pos_of_mem_idealTriangle x.2))

/-- The inverse of `triangleChart`, as a map defined on the whole upper half-space. -/
noncomputable def triangleChartInv (p : UpperHalfSpace) : Fin 3 → ℝ :=
  ![(1 - p.z.re) / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)),
    p.z.re / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)),
    1 - 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re))]

/-- The denominator of `triangleChartInv` is positive. -/
theorem triangleChartInv_denom_pos (p : UpperHalfSpace) :
    0 < 1 + p.t ^ 2 - p.z.re * (1 - p.z.re) := by
  nlinarith [sq_nonneg (p.z.re - 1 / 2), sq_nonneg p.t]

/-- The map `triangleChartInv` is a left inverse of `triangleChart`. -/
theorem triangleChartInv_triangleChart (x : idealTriangle) :
    triangleChartInv (triangleChart x) = x.1 := by
  have hD := add_pos_of_mem_idealTriangle x.2
  have hw := sym_pos_of_mem_idealTriangle x.2
  have h1 := idealTriangle_sum x.2 0
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2] at h1
  have hden : 1 + (triangleChart x).t ^ 2 - (triangleChart x).z.re * (1 - (triangleChart x).z.re)
      = 1 / (x.1 0 + x.1 1) := by
    simp only [triangleChart, mk_t, mk_z, Complex.ofReal_re, div_pow, Real.sq_sqrt hw.le]
    field_simp
    nlinarith
  funext i
  unfold triangleChartInv
  rw [hden]
  fin_cases i
  · simp only [triangleChart, mk_z, Complex.ofReal_re, Fin.zero_eta, cons_val_zero]
    field_simp
    ring
  · simp only [triangleChart, mk_z, Complex.ofReal_re, Fin.mk_one, cons_val_one, cons_val_zero]
    field_simp
  · simp only [Fin.reduceFinMk, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons,
      head_cons]
    field_simp
    linarith

/-- The complex coordinate is continuous on the upper half-space. -/
theorem continuous_z : Continuous (UpperHalfSpace.z) :=
  continuous_fst.comp continuous_coords

/-- The height is continuous on the upper half-space. -/
theorem continuous_t : Continuous (UpperHalfSpace.t) :=
  continuous_snd.comp continuous_coords

/-- The map `triangleChartInv` is continuous. -/
theorem continuous_triangleChartInv : Continuous triangleChartInv := by
  have hre : Continuous fun p : UpperHalfSpace => p.z.re := Complex.continuous_re.comp continuous_z
  have hden : Continuous fun p : UpperHalfSpace => 1 + p.t ^ 2 - p.z.re * (1 - p.z.re) :=
    ((continuous_const.add (continuous_t.pow 2)).sub (hre.mul (continuous_const.sub hre)))
  have hne : ∀ p : UpperHalfSpace, 1 + p.t ^ 2 - p.z.re * (1 - p.z.re) ≠ 0 :=
    fun p => (triangleChartInv_denom_pos p).ne'
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_const.sub hre).div hden hne
  · exact hre.div hden hne
  · exact continuous_const.sub (continuous_const.div hden hne)

/-- The map `triangleChart` is continuous. -/
theorem continuous_triangleChart : Continuous triangleChart := by
  rw [isOpenEmbedding_coords.isInducing.continuous_iff]
  have h : ∀ i : Fin 3, Continuous fun x : idealTriangle => x.1 i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  have hD : Continuous fun x : idealTriangle => x.1 0 + x.1 1 := (h 0).add (h 1)
  have hne : ∀ x : idealTriangle, x.1 0 + x.1 1 ≠ 0 :=
    fun x => (add_pos_of_mem_idealTriangle x.2).ne'
  exact (Complex.continuous_ofReal.comp ((h 1).div hD hne)).prodMk
    ((((((h 0).mul (h 1)).add ((h 1).mul (h 2))).add ((h 2).mul (h 0))).sqrt).div hD hne)

/-- The map `triangleChart` is a homeomorphism onto its image. -/
theorem isEmbedding_triangleChart : Topology.IsEmbedding triangleChart := by
  refine Topology.IsEmbedding.of_comp continuous_triangleChart continuous_triangleChartInv ?_
  have e : triangleChartInv ∘ triangleChart = Subtype.val :=
    funext triangleChartInv_triangleChart
  rw [e]
  exact Topology.IsEmbedding.subtypeVal

/-- On the ideal triangle with vertices `0`, `1`, `∞` the map `triangleChartInv` takes its values
in the ideal triangle of barycentric coordinates. -/
theorem triangleChartInv_mem {p : UpperHalfSpace}
    (hp : p ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    triangleChartInv p ∈ idealTriangle := by
  obtain ⟨-, h2, h3, h4⟩ := hp
  have hd := triangleChartInv_denom_pos p
  have ht := p.t_pos
  have hd1 : 1 ≤ 1 + p.t ^ 2 - p.z.re * (1 - p.z.re) := by nlinarith
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact div_nonneg (by linarith) hd.le
    · exact div_nonneg h2 hd.le
    · show 0 ≤ 1 - 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re))
      rw [sub_nonneg, div_le_one hd]
      exact hd1
  · rw [Fin.sum_univ_three]
    show (1 - p.z.re) / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) +
      p.z.re / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) +
      (1 - 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re))) = 1
    field_simp
    ring
  · fin_cases i
    · show (1 - p.z.re) / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) ≠ 1
      rw [Ne, div_eq_one_iff_eq hd.ne']
      intro h
      nlinarith [sq_nonneg p.z.re]
    · show p.z.re / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) ≠ 1
      rw [Ne, div_eq_one_iff_eq hd.ne']
      intro h
      nlinarith [sq_nonneg (1 - p.z.re)]
    · show 1 - 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) ≠ 1
      intro h
      have h5 : 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) = 0 := by linarith
      exact (one_div_pos.mpr hd).ne' h5

/-- On the ideal triangle with vertices `0`, `1`, `∞` the map `triangleChartInv` is a right
inverse of `triangleChart`. -/
theorem triangleChart_triangleChartInv {p : UpperHalfSpace}
    (hp : p ∈ {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    triangleChart ⟨triangleChartInv p, triangleChartInv_mem hp⟩ = p := by
  have hd := triangleChartInv_denom_pos p
  have ht := p.t_pos
  have e0 : triangleChartInv p 0 = (1 - p.z.re) / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := rfl
  have e1 : triangleChartInv p 1 = p.z.re / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := rfl
  have e2 : triangleChartInv p 2 = 1 - 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := rfl
  have hsum : triangleChartInv p 0 + triangleChartInv p 1 =
      1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := by
    rw [e0, e1]
    field_simp
    ring
  apply UpperHalfSpace.ext
  · simp only [triangleChart, mk_z]
    rw [hsum, e1]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      field_simp
    · rw [Complex.ofReal_im, hp.1]
  · simp only [triangleChart, mk_t]
    rw [hsum]
    have hw : triangleChartInv p 0 * triangleChartInv p 1 +
        triangleChartInv p 1 * triangleChartInv p 2 + triangleChartInv p 2 * triangleChartInv p 0
        = (p.t / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re))) ^ 2 := by
      rw [e0, e1, e2]
      field_simp
      ring
    rw [hw, Real.sqrt_sq (div_pos ht hd).le]
    field_simp

/-- The map `triangleChart` sends the ideal triangle of barycentric coordinates onto the ideal
triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` over the real axis. -/
theorem range_triangleChart :
    Set.range triangleChart = {p : UpperHalfSpace | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
      p.z.re * (1 - p.z.re) ≤ p.t * p.t} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have hD := add_pos_of_mem_idealTriangle x.2
    have hw := sym_pos_of_mem_idealTriangle x.2
    have n0 := idealTriangle_nonneg x.2 0
    have n1 := idealTriangle_nonneg x.2 1
    have n2 := idealTriangle_nonneg x.2 2
    simp only [triangleChart, Set.mem_ofPred_eq, mk_z, mk_t, Complex.ofReal_im, Complex.ofReal_re,
      true_and]
    refine ⟨div_nonneg n1 hD.le, (div_le_one hD).mpr (by linarith), ?_⟩
    rw [div_mul_div_comm, Real.mul_self_sqrt hw.le]
    have e : x.1 1 / (x.1 0 + x.1 1) * (1 - x.1 1 / (x.1 0 + x.1 1)) =
        x.1 0 * x.1 1 / ((x.1 0 + x.1 1) * (x.1 0 + x.1 1)) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hD hD).le
  · intro hp
    exact ⟨_, triangleChart_triangleChartInv hp⟩

/-- The image under `triangleChart` of the points of the ideal triangle whose barycentric
coordinate `i` vanishes, in terms of `triangleChartInv`. -/
theorem image_triangleChart_coord_eq_zero (i : Fin 3) :
    triangleChart '' {x : idealTriangle | x.1 i = 0} =
      {p : UpperHalfSpace | (p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧
        p.z.re * (1 - p.z.re) ≤ p.t * p.t) ∧ triangleChartInv p i = 0} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have h := Set.mem_range_self (f := triangleChart) x
      rwa [range_triangleChart] at h
    · rw [triangleChartInv_triangleChart]
      exact hx
  · rintro ⟨hp, hi⟩
    exact ⟨⟨_, triangleChartInv_mem hp⟩, hi, triangleChart_triangleChartInv hp⟩

/-- The map `triangleChart` sends the side of the ideal triangle opposite to the vertex `2` onto
the half-circle `x (1 - x) = t²` over the real axis, with end points `0` and `1`. -/
theorem image_triangleChart_side_two :
    triangleChart '' {x : idealTriangle | x.1 2 = 0} =
      {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  rw [image_triangleChart_coord_eq_zero]
  ext p
  have hd := triangleChartInv_denom_pos p
  have e2 : triangleChartInv p 2 = 1 - 1 / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := rfl
  constructor
  · rintro ⟨hp, hi⟩
    rw [e2, sub_eq_zero, eq_comm, div_eq_one_iff_eq hd.ne'] at hi
    exact ⟨hp.1, by linarith⟩
  · intro hp
    refine ⟨halfCircle_zero_one_subset_triangle hp, ?_⟩
    rw [e2, sub_eq_zero, eq_comm, div_eq_one_iff_eq hd.ne']
    have h2 := hp.2
    linarith

/-- The map `triangleChart` sends the side of the ideal triangle opposite to the vertex `0` onto
the vertical line over `1`. -/
theorem image_triangleChart_side_zero :
    triangleChart '' {x : idealTriangle | x.1 0 = 0} = {p : UpperHalfSpace | p.z = 1} := by
  rw [image_triangleChart_coord_eq_zero]
  ext p
  have hd := triangleChartInv_denom_pos p
  have e0 : triangleChartInv p 0 = (1 - p.z.re) / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := rfl
  constructor
  · rintro ⟨hp, hi⟩
    rw [e0, div_eq_zero_iff] at hi
    have h1 : p.z.re = 1 := by
      rcases hi with hi | hi
      · linarith
      · exact absurd hi hd.ne'
    exact Complex.ext h1 hp.1
  · intro hp
    refine ⟨verticalLine_one_subset_triangle hp, ?_⟩
    rw [e0, show p.z = 1 from hp]
    simp

/-- The map `triangleChart` sends the side of the ideal triangle opposite to the vertex `1` onto
the vertical line over `0`. -/
theorem image_triangleChart_side_one :
    triangleChart '' {x : idealTriangle | x.1 1 = 0} = {p : UpperHalfSpace | p.z = 0} := by
  rw [image_triangleChart_coord_eq_zero]
  ext p
  have hd := triangleChartInv_denom_pos p
  have e1 : triangleChartInv p 1 = p.z.re / (1 + p.t ^ 2 - p.z.re * (1 - p.z.re)) := rfl
  constructor
  · rintro ⟨hp, hi⟩
    rw [e1, div_eq_zero_iff] at hi
    have h1 : p.z.re = 0 := hi.resolve_right hd.ne'
    exact Complex.ext h1 hp.1
  · intro hp
    refine ⟨verticalLine_zero_subset_triangle hp, ?_⟩
    rw [e1, show p.z = 0 from hp]
    simp

/-- The ideal triangle of barycentric coordinates is convex. -/
theorem convex_idealTriangle : Convex ℝ idealTriangle := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin 3) hx.1 hy.1 ha hb hab, fun i => ?_⟩
  have h1 := idealTriangle_lt_one hx i
  have h2 := idealTriangle_lt_one hy i
  show a * x i + b * y i ≠ 1
  rcases ha.eq_or_lt with h | h
  · rw [← h] at hab ⊢
    have hb1 : b = 1 := by linarith
    rw [hb1]
    linarith
  · nlinarith

/-- The barycentre belongs to the ideal triangle. -/
theorem barycentre_mem_idealTriangle : (fun _ => 1 / 3 : Fin 3 → ℝ) ∈ idealTriangle := by
  refine ⟨⟨fun i => by norm_num, ?_⟩, fun i => by norm_num⟩
  rw [Fin.sum_univ_three]
  norm_num

/-- The ideal triangle of barycentric coordinates is simply connected. -/
theorem simplyConnectedSpace_idealTriangle : SimplyConnectedSpace idealTriangle := by
  have := convex_idealTriangle.contractibleSpace ⟨_, barycentre_mem_idealTriangle⟩
  infer_instance

/-- In the ideal triangle, the set of points with a vanishing barycentric coordinate `i` (a side
of the triangle) is preconnected. -/
theorem isPreconnected_coord_eq_zero (i : Fin 3) :
    IsPreconnected {x : idealTriangle | x.1 i = 0} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {x : idealTriangle | x.1 i = 0} : Set (Fin 3 → ℝ)) =
      idealTriangle ∩ {x | x i = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h1⟩, h2, rfl⟩
  rw [e]
  refine (convex_idealTriangle.inter ?_).isPreconnected
  intro x hx y hy a b _ _ _
  show a * x i + b * y i = 0
  rw [show x i = 0 from hx, show y i = 0 from hy]
  simp

/-- In the ideal triangle, the set of points with no vanishing barycentric coordinate (the
interior of the triangle) is preconnected. -/
theorem isPreconnected_coord_ne_zero :
    IsPreconnected {x : idealTriangle | ∀ i, x.1 i ≠ 0} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : (Subtype.val '' {x : idealTriangle | ∀ i, x.1 i ≠ 0} : Set (Fin 3 → ℝ)) =
      idealTriangle ∩ {x | ∀ i, 0 < x i} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, fun i => lt_of_le_of_ne (idealTriangle_nonneg y.2 i) (hy i).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h1⟩, fun i => (h2 i).ne', rfl⟩
  rw [e]
  refine (convex_idealTriangle.inter ?_).isPreconnected
  intro x hx y hy a b ha hb hab i
  show 0 < a * x i + b * y i
  rcases ha.eq_or_lt with h | h
  · rw [← h] at hab ⊢
    have hb1 : b = 1 := by linarith
    rw [hb1]
    simpa using hy i
  · have := mul_pos h (hx i)
    have := mul_nonneg hb (hy i).le
    linarith

/-- In the ideal triangle, every point is a limit of points with no vanishing barycentric
coordinate: the closure of the interior of the triangle is the whole triangle. -/
theorem closure_coord_ne_zero :
    closure {x : idealTriangle | ∀ i, x.1 i ≠ 0} = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rw [closure_subtype]
  have hcont : Continuous fun t : ℝ => (1 - t) • x.1 + t • (fun _ => 1 / 3 : Fin 3 → ℝ) := by
    fun_prop
  have h0 : Filter.Tendsto (fun t : ℝ => (1 - t) • x.1 + t • (fun _ => 1 / 3 : Fin 3 → ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x.1) := by
    have h1 := hcont.tendsto 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hmem : (1 - t) • x.1 + t • (fun _ => 1 / 3 : Fin 3 → ℝ) ∈ idealTriangle :=
    convex_idealTriangle x.2 barycentre_mem_idealTriangle (by linarith [ht.2]) ht.1.le (by ring)
  refine ⟨⟨_, hmem⟩, fun i => ?_, rfl⟩
  have h1 := idealTriangle_nonneg x.2 i
  have h2 : 0 ≤ (1 - t) * x.1 i := mul_nonneg (by linarith [ht.2]) h1
  show (1 - t) * x.1 i + t * (1 / 3) ≠ 0
  have := ht.1
  linarith

/-- The half-circle `x (1 - x) = t²` over the real axis is a geodesic line. -/
theorem isGeodesicLine_halfCircle_zero_one :
    IsGeodesicLine {p : UpperHalfSpace | p.z.im = 0 ∧ p.z.re * (1 - p.z.re) = p.t * p.t} := by
  refine Or.inr ⟨1 / 2, 1, 1 / 2, one_ne_zero, by norm_num, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, mul_one, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨p.z.re - 1 / 2, Complex.ext ?_ ?_⟩, ?_⟩
    · simp
    · simpa using h1
    · rw [h1]
      linarith
  · rintro ⟨⟨s, hs⟩, h2⟩
    have h1 : p.z.im = 0 := by
      rw [hs]
      simp
    exact ⟨h1, by rw [h1] at h2; linarith⟩

/-- The map `triangleChart` sends every side of the ideal triangle onto a geodesic line. -/
theorem isGeodesicLine_image_triangleChart (e : Fin 3) :
    IsGeodesicLine (triangleChart '' {x : idealTriangle | x.1 (e + 2) = 0}) := by
  fin_cases e
  · exact image_triangleChart_side_two ▸ isGeodesicLine_halfCircle_zero_one
  · exact image_triangleChart_side_zero ▸ Or.inl ⟨1, rfl⟩
  · exact image_triangleChart_side_one ▸ Or.inl ⟨0, rfl⟩

section TriangulationB

variable (T : IdealTriangulation idealTriangle Unit (Fin 3))

/-- For a triangulation of the ideal triangle by itself, the edge `e` is the side on which the
barycentric coordinate `e + 2` vanishes. -/
theorem edgeSet_eq_of_faceMap_eq (hface : ∀ x, T.faceMap () x = x)
    (hside : ∀ k, T.side () k = k) (e : Fin 3) :
    T.edgeSet e = {x : idealTriangle | x.1 (e + 2) = 0} := by
  ext s
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    rw [hside] at hk
    subst hk
    rw [hface]
    exact hx
  · intro h
    exact ⟨(), e, s, hside e, h, hface s⟩

/-- For a triangulation of the ideal triangle by itself, the complement of the edges is the set
of points with no vanishing barycentric coordinate. -/
theorem compl_iUnion_edgeSet_of_faceMap_eq (hface : ∀ x, T.faceMap () x = x)
    (hside : ∀ k, T.side () k = k) :
    (⋃ e, T.edgeSet e)ᶜ = {x : idealTriangle | ∀ i, x.1 i ≠ 0} := by
  ext s
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
    edgeSet_eq_of_faceMap_eq T hface hside]
  constructor
  · intro h i
    have := h (i + 1)
    rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero] at this
  · intro h e
    exact h (e + 2)

/-- For a triangulation of the ideal triangle by itself, the map `triangleChart` restricted to
any connected component of an edge is a homeomorphism onto a geodesic line. -/
theorem triangleChart_edge (hface : ∀ x, T.faceMap () x = x) (hside : ∀ k, T.side () k = k)
    (e : Fin 3) (x : idealTriangle) (hx : x ∈ T.edgeSet e) :
    Topology.IsEmbedding ((connectedComponentIn (T.edgeSet e) x).domRestrict triangleChart) ∧
      IsGeodesicLine (triangleChart '' connectedComponentIn (T.edgeSet e) x) := by
  rw [edgeSet_eq_of_faceMap_eq T hface hside] at hx ⊢
  rw [(isPreconnected_coord_eq_zero _).connectedComponentIn hx]
  exact ⟨isEmbedding_triangleChart.comp Topology.IsEmbedding.subtypeVal,
    isGeodesicLine_image_triangleChart e⟩

/-- For a triangulation of the ideal triangle by itself, the map `triangleChart` restricted to
the closure of any connected component of the complement of the edges is a homeomorphism onto an
ideal triangle. -/
theorem triangleChart_face (hface : ∀ x, T.faceMap () x = x) (hside : ∀ k, T.side () k = k)
    (x : idealTriangle) (hx : x ∈ (⋃ e, T.edgeSet e)ᶜ) :
    Topology.IsEmbedding
        ((closure (connectedComponentIn (⋃ e, T.edgeSet e)ᶜ x)).domRestrict triangleChart) ∧
      IsIdealTriangle (triangleChart '' closure (connectedComponentIn (⋃ e, T.edgeSet e)ᶜ x)) := by
  rw [compl_iUnion_edgeSet_of_faceMap_eq T hface hside] at hx ⊢
  rw [isPreconnected_coord_ne_zero.connectedComponentIn hx, closure_coord_ne_zero, Set.image_univ,
    range_triangleChart]
  refine ⟨isEmbedding_triangleChart.comp Topology.IsEmbedding.subtypeVal, 1, ?_⟩
  simp only [one_smul, Set.image_id']
  rfl

end TriangulationB

/-- The ideal triangle is triangulated by itself: there is an ideal triangulation of it with one
face, whose characteristic map is the identity and whose three sides are three distinct
edges. -/
theorem exists_triangulation_idealTriangle :
    ∃ T : IdealTriangulation idealTriangle Unit (Fin 3),
      (∀ x, T.faceMap () x = x) ∧ ∀ k, T.side () k = k := by
  have hglue : ∀ p q : (_ : Unit) × idealTriangle,
      ¬ SideGlued (fun _ k => k : Unit → Fin 3 → Fin 3) p q := by
    rintro p q ⟨k, l, hne, hs, -⟩
    exact hne (Prod.ext rfl hs)
  refine ⟨{ side := fun _ k => k
            finite_faces := inferInstance
            side_surjective := fun e => ⟨(), e, rfl⟩
            side_le_two := fun p q r hpq hqr => Or.inl (Prod.ext rfl hpq)
            toHomeomorph :=
              IdealRealization.homeomorphOfIsQuotientMap (fun p => p.2)
                (IsQuotientMap.of_inverse (f := Sigma.mk ()) continuous_sigmaMk
                  (continuous_sigma fun _ => continuous_id) fun _ => rfl)
                (fun p q => by
                  constructor
                  · intro h
                    exact Or.inl (Sigma.ext rfl (heq_of_eq h))
                  · rintro (rfl | h)
                    · rfl
                    · exact absurd h (hglue p q)) }, fun x => rfl, fun k => rfl⟩

/-- The map that agrees with `triangleChart` on the sides of the ideal triangle and is constant
on its interior. -/
noncomputable def collapsedChart (q : UpperHalfSpace) (x : idealTriangle) : UpperHalfSpace :=
  open Classical in if ∃ i, x.1 i = 0 then triangleChart x else q

/-- On the sides of the ideal triangle `collapsedChart` is `triangleChart`. -/
theorem collapsedChart_of_coord_eq_zero (q : UpperHalfSpace) {x : idealTriangle} {i : Fin 3}
    (h : x.1 i = 0) : collapsedChart q x = triangleChart x :=
  if_pos ⟨i, h⟩

/-- In the interior of the ideal triangle `collapsedChart` is constant. -/
theorem collapsedChart_of_coord_ne_zero (q : UpperHalfSpace) {x : idealTriangle}
    (h : ∀ i, x.1 i ≠ 0) : collapsedChart q x = q :=
  if_neg (by push Not; exact h)

/-- Two distinct points in the interior of the ideal triangle. -/
theorem exists_ne_coord_ne_zero :
    ∃ a b : idealTriangle, a ≠ b ∧ (∀ i, a.1 i ≠ 0) ∧ ∀ i, b.1 i ≠ 0 := by
  have hb : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∈ idealTriangle := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_three]
      simp only [cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
      norm_num
    · fin_cases i <;> norm_num
  refine ⟨⟨_, barycentre_mem_idealTriangle⟩, ⟨_, hb⟩, ?_, fun i => by norm_num, fun i => ?_⟩
  · intro h
    have h1 := congrFun (congrArg Subtype.val h) 0
    norm_num at h1
  · fin_cases i <;> norm_num

section TriangulationB

variable (T : IdealTriangulation idealTriangle Unit (Fin 3))

/-- For a triangulation of the ideal triangle by itself, the closure of the connected component
of any point in the complement of the edges is the whole triangle. -/
theorem closure_connectedComponentIn_compl_edges (hface : ∀ x, T.faceMap () x = x)
    (hside : ∀ k, T.side () k = k) (x : idealTriangle) (hx : x ∈ (⋃ e, T.edgeSet e)ᶜ) :
    closure (connectedComponentIn (⋃ e, T.edgeSet e)ᶜ x) = Set.univ := by
  rw [compl_iUnion_edgeSet_of_faceMap_eq T hface hside] at hx ⊢
  rw [isPreconnected_coord_ne_zero.connectedComponentIn hx, closure_coord_ne_zero]

/-- For a triangulation of the ideal triangle by itself, the map `collapsedChart` restricted to
any connected component of an edge is a homeomorphism onto a geodesic line. -/
theorem collapsedChart_edge (hface : ∀ x, T.faceMap () x = x) (hside : ∀ k, T.side () k = k)
    (q : UpperHalfSpace) (e : Fin 3) (x : idealTriangle) (hx : x ∈ T.edgeSet e) :
    Topology.IsEmbedding
        ((connectedComponentIn (T.edgeSet e) x).domRestrict (collapsedChart q)) ∧
      IsGeodesicLine (collapsedChart q '' connectedComponentIn (T.edgeSet e) x) := by
  have hsub : ∀ y ∈ connectedComponentIn (T.edgeSet e) x, collapsedChart q y = triangleChart y := by
    intro y hy
    have h1 := connectedComponentIn_subset _ _ hy
    rw [edgeSet_eq_of_faceMap_eq T hface hside] at h1
    exact collapsedChart_of_coord_eq_zero q h1
  have e1 : (connectedComponentIn (T.edgeSet e) x).domRestrict (collapsedChart q) =
      (connectedComponentIn (T.edgeSet e) x).domRestrict triangleChart :=
    funext fun y => hsub y y.2
  rw [e1, Set.image_congr hsub]
  exact triangleChart_edge T hface hside e x hx

end TriangulationB

end Pleated

end Hyperbolic
