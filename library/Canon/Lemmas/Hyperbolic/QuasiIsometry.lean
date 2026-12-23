/-
Quasi-isometries between metric spaces: bijections that almost preserve distances, and bijections
near maps that almost preserve distances.
-/
import Canon.Hyperbolic.GeometricLimit
import Canon.Lemmas.Hyperbolic.NearBijection
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Quasi-isometries from maps that almost preserve distances

* `Hyperbolic.IsQuasiIsometricEmbedding.forall_dist`: the two bounds of a quasi-isometric
  embedding hold for all pairs of points when `c ≥ 0`.
* `Hyperbolic.IsQuasiIsometricEmbedding.mono`, `Hyperbolic.IsQuasiIsometry.mono`: the constants
  `K` and `c` may be increased.
* `Hyperbolic.isQuasiIsometry_of_bijective`: a bijection that satisfies the two bounds with
  constants `K ≥ 1` and `c ≥ 0` is a `(K, K c)`-quasi-isometry, with its inverse as the map in
  the other direction.
* `Hyperbolic.exists_isQuasiIsometry_of_maps`,
  `Hyperbolic.exists_isQuasiIsometry_closedBall_of_maps`: if a map `F`, which need not be
  bijective, satisfies the two bounds and its image comes within `c` of every point, then there
  is a `(K, 22 c)`-quasi-isometry, provided that the two spaces have at most continuum many
  points and their balls of radius `c` have continuum many.
-/

universe u v

namespace Hyperbolic

open Cardinal

variable {α : Type u} {β : Type v} [PseudoMetricSpace α] [PseudoMetricSpace β] {K c : ℝ}
  {f : α → β}

/-- For `c ≥ 0` the two bounds of a quasi-isometric embedding hold for all pairs of points, also
for two equal points. -/
theorem IsQuasiIsometricEmbedding.forall_dist (h : IsQuasiIsometricEmbedding K c f) (hc : 0 ≤ c)
    (x y : α) :
    K⁻¹ * dist x y - c ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y + c := by
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, mul_zero, zero_sub, zero_add]
    exact ⟨by linarith, hc⟩
  · exact h.2 x y hxy

/-- The constants of a quasi-isometric embedding may be increased. -/
theorem IsQuasiIsometricEmbedding.mono (h : IsQuasiIsometricEmbedding K c f) (hK : 0 < K)
    {K' c' : ℝ} (hKK' : K ≤ K') (hcc' : c ≤ c') : IsQuasiIsometricEmbedding K' c' f := by
  refine ⟨h.1, fun x y hxy => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 x y hxy
  have hd : 0 ≤ dist x y := dist_nonneg
  have hinv : K'⁻¹ ≤ K⁻¹ := inv_anti₀ hK hKK'
  have e1 := mul_le_mul_of_nonneg_right hinv hd
  have e2 := mul_le_mul_of_nonneg_right hKK' hd
  exact ⟨by linarith, by linarith⟩

/-- The constants of a quasi-isometry may be increased. -/
theorem IsQuasiIsometry.mono (h : IsQuasiIsometry K c f) (hK : 0 < K) {K' c' : ℝ}
    (hKK' : K ≤ K') (hcc' : c ≤ c') : IsQuasiIsometry K' c' f := by
  obtain ⟨hf, g, hg, h1, h2⟩ := h
  exact ⟨hf.mono hK hKK' hcc', g, hg.mono hK hKK' hcc', fun x => (h1 x).trans hcc',
    fun y => (h2 y).trans hcc'⟩

/-- A bijection `h` with `K⁻¹ d(a, a') - c ≤ d(h a, h a') ≤ K d(a, a') + c` for all points, where
`K ≥ 1` and `c ≥ 0`, is a `(K, K c)`-quasi-isometry: its inverse satisfies the two bounds with
the constants `K` and `K c`. -/
theorem isQuasiIsometry_of_bijective {h : α → β} (hb : Function.Bijective h) (hK : 1 ≤ K)
    (hc : 0 ≤ c)
    (hh : ∀ a a', K⁻¹ * dist a a' - c ≤ dist (h a) (h a') ∧
      dist (h a) (h a') ≤ K * dist a a' + c) :
    IsQuasiIsometry K (K * c) h := by
  have hK0 : 0 < K := by linarith
  have hcK : c ≤ K * c := by nlinarith
  have hinv : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hinv0 : 0 < K⁻¹ := inv_pos.2 hK0
  refine ⟨⟨hb, fun x y _ => ⟨by linarith [(hh x y).1], by linarith [(hh x y).2]⟩⟩,
    (Equiv.ofBijective h hb).symm, ⟨(Equiv.ofBijective h hb).symm.bijective, fun b b' _ => ?_⟩,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2⟩ := hh ((Equiv.ofBijective h hb).symm b) ((Equiv.ofBijective h hb).symm b')
    rw [Equiv.ofBijective_apply_symm_apply h hb b,
      Equiv.ofBijective_apply_symm_apply h hb b'] at h1 h2
    set d := dist ((Equiv.ofBijective h hb).symm b) ((Equiv.ofBijective h hb).symm b') with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have hKK : K * K⁻¹ = 1 := mul_inv_cancel₀ hK0.ne'
    constructor
    · have e1 : K⁻¹ * (dist b b' - c) ≤ K⁻¹ * (K * d) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv0.le
      have e2 : K⁻¹ * (K * d) = d := by rw [← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]
      have e3 : K⁻¹ * c ≤ c := by nlinarith
      nlinarith
    · have e1 : K * (K⁻¹ * d) ≤ K * (dist b b' + c) :=
        mul_le_mul_of_nonneg_left (by linarith) hK0.le
      have e2 : K * (K⁻¹ * d) = d := by rw [← mul_assoc, hKK, one_mul]
      nlinarith
  · rw [Equiv.ofBijective_symm_apply_apply, dist_self]
    positivity
  · rw [Equiv.ofBijective_apply_symm_apply h hb y, dist_self]
    positivity

/-- A quasi-isometry near a map that almost preserves distances: let `F : α → β` satisfy
`K⁻¹ d(a, a') - c ≤ d(F a, F a') ≤ K d(a, a') + c` for all points, with `1 ≤ K ≤ 2` and `c > 0`,
and let `G : β → α` be a map for which `F (G b)` is within `c` of `b` for all `b`. If `α` and `β`
have at most continuum many points and all their open balls of radius `c` have at least continuum
many, then there is a `(K, 22 c)`-quasi-isometry from `α` to `β`. The maps `F` and `G` need not
be injective or surjective. -/
theorem exists_isQuasiIsometry_of_maps {F : α → β} {G : β → α} (hK1 : 1 ≤ K) (hK2 : K ≤ 2)
    (hc : 0 < c)
    (hF : ∀ a a', K⁻¹ * dist a a' - c ≤ dist (F a) (F a') ∧
      dist (F a) (F a') ≤ K * dist a a' + c)
    (hG : ∀ b, dist (F (G b)) b ≤ c) (hα : Cardinal.mk α ≤ 𝔠) (hβ : Cardinal.mk β ≤ 𝔠)
    (hballα : ∀ a : α, 𝔠 ≤ Cardinal.mk (Metric.ball a c))
    (hballβ : ∀ b : β, 𝔠 ≤ Cardinal.mk (Metric.ball b c)) :
    ∃ h : α → β, IsQuasiIsometry K (22 * c) h := by
  obtain ⟨h, hb, hh⟩ := Metric.exists_bijective_forall_dist_le (F := F) (G := G) (K := K)
    (c := c) (δ := c) (by linarith) hc.le hc (fun a a' => (hF a a').2) hG
    (fun b => by
      calc lift.{v} (Cardinal.mk α) ≤ lift.{v} 𝔠 := lift_le.2 hα
        _ = lift.{u} 𝔠 := by rw [lift_continuum, lift_continuum]
        _ ≤ lift.{u} (Cardinal.mk (Metric.ball b c)) := lift_le.2 (hballβ b))
    (fun a => by
      calc lift.{u} (Cardinal.mk β) ≤ lift.{u} 𝔠 := lift_le.2 hβ
        _ = lift.{v} 𝔠 := by rw [lift_continuum, lift_continuum]
        _ ≤ lift.{v} (Cardinal.mk (Metric.ball a c)) := lift_le.2 (hballα a))
  have hη : ∀ a, dist (F a) (h a) ≤ 5 * c := fun a => (hh a).trans (by nlinarith)
  have key : ∀ a a', K⁻¹ * dist a a' - 11 * c ≤ dist (h a) (h a') ∧
      dist (h a) (h a') ≤ K * dist a a' + 11 * c := by
    intro a a'
    have t1 := dist_triangle4 (h a) (F a) (F a') (h a')
    have t2 := dist_triangle4 (F a) (h a) (h a') (F a')
    rw [dist_comm (h a) (F a)] at t1
    rw [dist_comm (h a') (F a')] at t2
    obtain ⟨f1, f2⟩ := hF a a'
    constructor <;> linarith [hη a, hη a']
  exact ⟨h, (isQuasiIsometry_of_bijective hb hK1 (by positivity) key).mono (by linarith) le_rfl
    (by nlinarith)⟩

/-- A quasi-isometry of closed balls near a map that almost preserves distances: the statement of
`Hyperbolic.exists_isQuasiIsometry_of_maps` for the closed balls of radius `r` about points `x`
and `y` of two metric spaces with at most continuum many points, in which every point `a` of
either closed ball has continuum many points of the closed ball within `c` of it. -/
theorem exists_isQuasiIsometry_closedBall_of_maps {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {y : Y} {r : ℝ}
    {F : Metric.closedBall x r → Metric.closedBall y r}
    {G : Metric.closedBall y r → Metric.closedBall x r} (hK1 : 1 ≤ K) (hK2 : K ≤ 2) (hc : 0 < c)
    (hF : ∀ a a', K⁻¹ * dist a a' - c ≤ dist (F a) (F a') ∧
      dist (F a) (F a') ≤ K * dist a a' + c)
    (hG : ∀ b, dist (F (G b)) b ≤ c) (hX : Cardinal.mk X ≤ 𝔠) (hY : Cardinal.mk Y ≤ 𝔠)
    (hballX : ∀ a ∈ Metric.closedBall x r,
      𝔠 ≤ Cardinal.mk {b : X | b ∈ Metric.closedBall x r ∧ dist b a < c})
    (hballY : ∀ a ∈ Metric.closedBall y r,
      𝔠 ≤ Cardinal.mk {b : Y | b ∈ Metric.closedBall y r ∧ dist b a < c}) :
    ∃ h : Metric.closedBall x r → Metric.closedBall y r, IsQuasiIsometry K (22 * c) h := by
  have hsubX : ∀ a : Metric.closedBall x r,
      Cardinal.mk {b : X | b ∈ Metric.closedBall x r ∧ dist b a < c} ≤
        Cardinal.mk (Metric.ball a c) := by
    intro a
    refine Cardinal.mk_le_of_injective (f := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩) fun b b' hbb' => ?_
    exact Subtype.ext
      (congrArg (fun z : Metric.ball a c => ((z : Metric.closedBall x r) : X)) hbb')
  have hsubY : ∀ a : Metric.closedBall y r,
      Cardinal.mk {b : Y | b ∈ Metric.closedBall y r ∧ dist b a < c} ≤
        Cardinal.mk (Metric.ball a c) := by
    intro a
    refine Cardinal.mk_le_of_injective (f := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩) fun b b' hbb' => ?_
    exact Subtype.ext
      (congrArg (fun z : Metric.ball a c => ((z : Metric.closedBall y r) : Y)) hbb')
  exact exists_isQuasiIsometry_of_maps hK1 hK2 hc hF hG ((Cardinal.mk_set_le _).trans hX)
    ((Cardinal.mk_set_le _).trans hY) (fun a => (hballX a a.2).trans (hsubX a))
    fun b => (hballY b b.2).trans (hsubY b)

end Hyperbolic
