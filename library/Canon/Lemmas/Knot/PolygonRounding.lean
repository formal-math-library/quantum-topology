/-
Rounding the corners of a simple closed polygon of 3-space by an ambient isotopy.
-/
import Canon.Knot.Polygonal
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.CornerFamily
import Canon.Lemmas.Knot.LinkOfPeriodic
import Canon.Lemmas.Knot.PolygonParam
import Canon.Lemmas.Knot.RoundedCurve
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Topology.HomeomorphFamily
import Canon.Lemmas.Topology.PeriodicInjective

/-!
# Polygonal knots are ambient isotopic to smooth knots

A simple closed polygon of `ℝ³` becomes a smooth knot when its corners are rounded, and the
rounding is done by an ambient isotopy with compact support: near each vertex a shear along the
bisector of the corner pushes the two edges onto a smooth arc, and moves nothing outside a small
ball about the vertex.  Carried to the 3-sphere by the inverse stereographic projection, the
polygon is therefore ambient isotopic to the image of a smooth knot.

* `Knot.exists_family_round_param`: the family together with parametrisations of the polygon
  and of the knot that are joined by simple, locally monotone curves.
* `Knot.exists_family_round_of_injOn_polygonPath`: the family of homeomorphisms that rounds the
  closed polygonal path through given vertices, fixing a given closed set disjoint from it.
* `Knot.exists_link_ambientIsotopic_of_injOn_polygonPath`: the statement for the closed
  polygonal path through given vertices.
* `Knot.IsPolygonal.exists_link_ambientIsotopic`: the statement for a polygonal knot.
-/

open scoped ContDiff Manifold

namespace Knot

/-- The corners of a simple closed polygon with the vertices `v 0, …, v n` are rounded by an
ambient isotopy as in `Knot.exists_family_round_of_injOn_polygonPath`, and moreover the polygon
and the smooth knot are run through by curves `p` and `γ` of period `n + 1` whose straight
interpolations are free of double points and rise along one direction in short windows. -/
theorem exists_family_round_param {n : ℕ}
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (hinj : Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (hFP : Disjoint F (polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))) :
    ∃ (p γ : ℝ → EuclideanSpace ℝ (Fin 3)) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (Ψ : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin 3) => Ψ q.1 q.2) ∧
        Ψ 0 = Homeomorph.refl _ ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
        (∀ t, ∀ x ∈ F, Ψ t x = x) ∧
        K.carrier = Ψ 1 '' (polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) ∧
        Continuous p ∧ Continuous γ ∧
        Function.Periodic p (n + 1) ∧ Function.Periodic γ (n + 1) ∧
        (∀ i : Fin (n + 1), p (i : ℕ) = v i ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, p ((i : ℕ) + x) ∈ segment ℝ (v i) (v (i + 1))) ∧
        (∀ θ, K 0 θ = γ (((n : ℝ) + 1) / (2 * Real.pi) * θ)) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t,
          (1 - u) • p s + u • γ s = (1 - u) • p t + u • γ t →
            ∃ k : ℤ, s - t = k * ((n : ℝ) + 1)) ∧
        ∀ s, ∃ w : EuclideanSpace ℝ (Fin 3), ∃ ρ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          StrictMonoOn (fun x => inner ℝ w ((1 - u) • p x + u • γ x))
            (Set.Icc (s - ρ) (s + ρ)) := by
  obtain ⟨p, c, d, hc, hpc, hper, hpinj, hrange, hd, hplus, hminus, hsmooth, hedges⟩ :=
    exists_periodic_param_edges v hinj
  have hL : (0 : ℝ) < n + 1 := by positivity
  -- the closed set `F` keeps away from the vertices
  obtain ⟨δ, hδ, hδF⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ (i : Fin (n + 1)), ∀ x ∈ F, δ ≤ ‖x - p ((i : ℕ) : ℤ)‖ := by
    have hpos : ∀ i : Fin (n + 1), ∃ η : ℝ, 0 < η ∧ ∀ x ∈ F, η ≤ ‖x - p ((i : ℕ) : ℤ)‖ := by
      intro i
      have hnot : p ((i : ℕ) : ℤ) ∉ F := fun h =>
        Set.disjoint_left.1 hFP h (hrange ▸ Set.mem_range_self _)
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl _ hnot
      refine ⟨η, hη, fun x hx => ?_⟩
      by_contra hlt
      exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 hlt) hx
    choose η hηpos hηF using hpos
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ η ⟨0, Finset.mem_univ _⟩
    exact ⟨η i₀, hηpos i₀, fun i x hx => (hi₀ i (Finset.mem_univ i)).trans (hηF i x hx)⟩
  -- the corner at the integer `k`: `p (k + x) = p k + x • A k + |x| • B k`
  obtain ⟨A, hAdef⟩ : ∃ A : ℤ → EuclideanSpace ℝ (Fin 3),
      ∀ k, A k = (c / 2) • (d k + d (k - 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ → EuclideanSpace ℝ (Fin 3),
      ∀ k, B k = (c / 2) • (d k - d (k - 1)) := ⟨_, fun _ => rfl⟩
  have hcorner : ∀ (k : ℤ) (x : ℝ), |x| ≤ 1 / 3 → p (k + x) = p k + x • A k + |x| • B k := by
    intro k x hx
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx ⊢
      rw [hplus k x h0 hx, hAdef, hBdef]
      module
    · rw [abs_of_nonpos h0] at hx ⊢
      rw [hminus k x (by linarith) h0, hAdef, hBdef]
      module
  have hAB : ∀ k, inner ℝ (A k) (B k) = 0 := by
    intro k
    rw [hAdef, hBdef, inner_smul_left, inner_smul_right,
      (real_inner_add_sub_eq_zero_iff _ _).2 (by rw [hd, hd]), mul_zero, mul_zero]
  have hnorm : ∀ k, ‖A k‖ ^ 2 + ‖B k‖ ^ 2 = c ^ 2 := by
    intro k
    have h := parallelogram_law_with_norm ℝ (d k) (d (k - 1))
    rw [hd, hd] at h
    rw [hAdef, hBdef, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linear_combination (c / 2) ^ 2 * h
  have hA : ∀ k, A k ≠ 0 := by
    intro k hk
    have h1 := hcorner k (1 / 3) (by norm_num [abs_of_pos])
    have h2 := hcorner k (-(1 / 3)) (by norm_num [abs_of_pos])
    rw [hk, smul_zero, add_zero] at h1 h2
    rw [abs_neg] at h2
    obtain ⟨m, hm⟩ := hpinj _ _ (h1.trans h2.symm)
    have hm' : (2 : ℝ) / 3 = m * (n + 1) := by linarith
    rcases le_or_gt m 0 with h | h
    · have h' : (m : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  -- every integer is congruent modulo `n + 1` to one of `0, …, n`
  have hidx : ∀ k : ℤ, ∃ (i : Fin (n + 1)) (j : ℤ),
      (k : ℝ) = ((i : ℕ) : ℤ) + j * ((n : ℝ) + 1) := by
    intro k
    have hn : (0 : ℤ) < (n : ℤ) + 1 := by positivity
    have h1 := Int.emod_nonneg k hn.ne'
    have h2 := Int.emod_lt_of_pos k hn
    refine ⟨⟨(k % ((n : ℤ) + 1)).toNat, by omega⟩, k / ((n : ℤ) + 1), ?_⟩
    have h3 := Int.emod_add_mul_ediv k ((n : ℤ) + 1)
    have h4 : (((k % ((n : ℤ) + 1)).toNat : ℤ) : ℝ) = ((k % ((n : ℤ) + 1) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h1]
    rw [h4]
    have h5 : ((k % ((n : ℤ) + 1) + ((n : ℤ) + 1) * (k / ((n : ℤ) + 1)) : ℤ) : ℝ) = k := by
      rw [h3]
    push_cast at h5
    linarith
  choose idx jdx hidx using hidx
  have hshift : ∀ (i : Fin (n + 1)) (j : ℤ) (x : ℝ),
      p (((i : ℕ) : ℤ) + j * ((n : ℝ) + 1) + x) = p (((i : ℕ) : ℤ) + x) := by
    intro i j x
    rw [add_right_comm]
    exact hper.int_mul j _
  -- a curve without double points keeps away from itself
  obtain ⟨ε, hε, hloc⟩ :=
    hper.exists_pos_forall_dist_lt_imp hL hpc hpinj (δ := 1 / 6) (by norm_num)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min (1 / 12) (ε / (8 * c))) (δ / (4 * c)) := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hr4 : r ≤ 1 / 12 := hrdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hrε : 8 * (c * r) ≤ ε := by
    have h : r ≤ ε / (8 * c) := hrdef ▸ (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hrδ : 4 * c * r ≤ δ := by
    have h : r ≤ δ / (4 * c) := hrdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hcr : 0 < c * r := mul_pos hc hr
  -- the isotopies that round the corners, and their composite
  choose κ Φ hκ hκ0 hΦc hΦ0 hΦsupp hΦmove hΦcorner using fun i : Fin (n + 1) =>
    exists_corner_family (p ((i : ℕ) : ℤ)) (A ((i : ℕ) : ℤ)) (B ((i : ℕ) : ℤ)) (hAB _) (hA _)
      hc hr (hnorm _)
  obtain ⟨Ψ, hΨc, hΨ0, hΨfix, hΨone⟩ := Homeomorph.exists_family_comp (n + 1) Φ hΦc hΦ0
  -- the corner at `i` is far from the other vertices
  have hfar : ∀ i j : Fin (n + 1), j ≠ i → ∀ x : ℝ, |x| ≤ 1 / 3 →
      ε ≤ ‖p (((i : ℕ) : ℤ) + x) - p ((j : ℕ) : ℤ)‖ := by
    intro i j hji x hx
    by_contra hlt
    rw [← dist_eq_norm] at hlt
    obtain ⟨k, hk⟩ := hloc _ _ (not_le.1 hlt)
    have h1 : |((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - k * ((n : ℤ) + 1) : ℤ) : ℝ)| < 1 := by
      push_cast at hk ⊢
      have h2 := abs_lt.1 hk
      have h3 := abs_le.1 hx
      rw [abs_lt]
      constructor <;> linarith
    have h4 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - k * ((n : ℤ) + 1) = 0 := by
      have h5 : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - k * ((n : ℤ) + 1)| < 1 := by
        exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 h5
    have hi := i.isLt
    have hj := j.isLt
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h | h
      · nlinarith
      · nlinarith
    rw [hk0] at h4
    exact hji (Fin.ext (by omega))
  -- the isotopy at `i` does not move the points of the polygon away from the corner at `i`
  have hfix : ∀ (i : Fin (n + 1)) (s : ℝ),
      (∀ j : ℤ, r ≤ |s - (((i : ℕ) : ℤ) + j * ((n : ℝ) + 1))|) → Φ i 1 (p s) = p s := by
    intro i s hs
    by_cases hnear : ∃ j : ℤ, |s - (((i : ℕ) : ℤ) + j * ((n : ℝ) + 1))| ≤ 1 / 3
    · obtain ⟨j, hj⟩ := hnear
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = s - (((i : ℕ) : ℤ) + j * ((n : ℝ) + 1)) := ⟨_, rfl⟩
      have hs' : s = ((i : ℕ) : ℤ) + j * ((n : ℝ) + 1) + x := by rw [hx]; ring
      rw [← hx] at hj
      have hrx : r ≤ |x| := hx ▸ hs j
      rw [hs', hshift, hcorner _ x hj, hΦcorner, hκ0 i x hrx, sub_zero]
    · have h1 : ε ≤ ‖p s - p ((i : ℕ) : ℤ)‖ := by
        by_contra hlt
        rw [← dist_eq_norm] at hlt
        obtain ⟨k, hk⟩ := hloc _ _ (not_le.1 hlt)
        refine hnear ⟨k, ?_⟩
        rw [← sub_sub]
        linarith
      exact hΦsupp i 1 _ (by linarith)
  -- the rounded curve
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ∀ s, γ s = Ψ 1 (p s) :=
    ⟨_, fun _ => rfl⟩
  have hγ1 : ∀ (k : ℤ) (x : ℝ), |x| ≤ 1 / 3 →
      γ (k + x) = p ((idx k : ℕ) : ℤ) + x • A ((idx k : ℕ) : ℤ) +
        (|x| - κ (idx k) x) • B ((idx k : ℕ) : ℤ) := by
    intro k x hx
    have hy : p (k + x) = p ((idx k : ℕ) : ℤ) + x • A ((idx k : ℕ) : ℤ) +
        |x| • B ((idx k : ℕ) : ℤ) := by
      rw [hidx k, hshift, hcorner _ x hx]
    have hy' : p (k + x) = p (((idx k : ℕ) : ℤ) + x) := by rw [hidx k, hshift]
    have hout : ∀ j, j ≠ idx k → 8 * (c * r) ≤ ‖p (k + x) - p ((j : ℕ) : ℤ)‖ := fun j hj =>
      hrε.trans (hy' ▸ hfar (idx k) j hj x hx)
    rw [hγdef, hΨone (idx k) (p (k + x)) (fun j hj => hΦsupp j 1 _ (by linarith [hout j hj]))
      (fun j hj => hΦsupp j 1 _ ?_), hy, hΦcorner]
    have h1 := hΦmove (idx k) 1 (p (k + x))
    have h2 := hout j hj
    have h3 : ‖p (k + x) - p ((j : ℕ) : ℤ)‖ ≤
        ‖Φ (idx k) 1 (p (k + x)) - p ((j : ℕ) : ℤ)‖ + ‖Φ (idx k) 1 (p (k + x)) - p (k + x)‖ := by
      rw [← norm_neg (Φ (idx k) 1 (p (k + x)) - p (k + x))]
      refine (le_of_eq ?_).trans (norm_add_le _ _)
      congr 1
      abel
    linarith
  have hγ2 : ∀ s : ℝ, (∀ k : ℤ, r ≤ |s - k|) → γ s = p s := by
    intro s hs
    rw [hγdef]
    refine hΨfix 1 _ fun i => hfix i s fun j => ?_
    have h := hs (((i : ℕ) : ℤ) + j * ((n : ℤ) + 1))
    push_cast at h
    exact h
  obtain ⟨hγsmooth, hγd⟩ := contDiff_and_deriv_ne_zero_of_rounded (γ := γ) (p := p)
    (lt_of_le_of_lt hr4 (by norm_num)) (fun k => p ((idx k : ℕ) : ℤ))
    (fun k => A ((idx k : ℕ) : ℤ)) (fun k => B ((idx k : ℕ) : ℤ)) (fun k x => |x| - κ (idx k) x)
    (fun k => hκ (idx k)) (fun k => hAB _) (fun k => hA _) hγ1 hγ2 hsmooth
  have hγper : Function.Periodic γ ((n : ℝ) + 1) := fun s => by
    rw [hγdef, hγdef, hper s]
  have hγinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * ((n : ℝ) + 1) := fun s t h => by
    rw [hγdef, hγdef] at h
    exact hpinj s t ((Ψ 1).injective h)
  obtain ⟨K, hKapply⟩ := Link.exists_apply_eq hL hγsmooth hγper hγd hγinj
  have hK : K.carrier = Set.range γ := by
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, hKapply]
    constructor
    · rintro ⟨i, θ, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t / (((n : ℝ) + 1) / (2 * Real.pi)), by
        rw [mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) / (2 * Real.pi) ≠ 0)]⟩
  -- the straight interpolation between the polygon and the rounded curve
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ u s, q u s = (1 - u) • p s + u • γ s := ⟨_, fun _ _ => rfl⟩
  have hqoff : ∀ u s : ℝ, (∀ k : ℤ, r ≤ |s - k|) → q u s = p s := fun u s hs => by
    rw [hq, hγ2 s hs]
    module
  -- near the vertex `k` the height along `A` is linear, with slope `‖A‖²`
  have hqheight : ∀ (u : ℝ) (k : ℤ) (x : ℝ), |x| ≤ 1 / 3 →
      inner ℝ (A ((idx k : ℕ) : ℤ)) (q u (k + x)) =
        inner ℝ (A ((idx k : ℕ) : ℤ)) (p ((idx k : ℕ) : ℤ)) + x * ‖A ((idx k : ℕ) : ℤ)‖ ^ 2 := by
    intro u k x hx
    have hy : p (k + x) = p ((idx k : ℕ) : ℤ) + x • A ((idx k : ℕ) : ℤ) +
        |x| • B ((idx k : ℕ) : ℤ) := by
      rw [hidx k, hshift, hcorner _ x hx]
    rw [hq, hy, hγ1 k x hx]
    simp only [inner_add_right, inner_smul_right, hAB, real_inner_self_eq_norm_sq]
    ring
  have hqper : ∀ u, Function.Periodic (q u) ((n : ℝ) + 1) := fun u s => by
    rw [hq, hq, hper, hγper]
  -- the rounded curve is close to the polygon
  have hγclose : ∀ s, ‖γ s - p s‖ ≤ c * r := by
    intro s
    by_cases hs : ∀ k : ℤ, r ≤ |s - k|
    · rw [hγ2 s hs, sub_self, norm_zero]
      exact hcr.le
    · obtain ⟨k, hk⟩ := not_forall.1 hs
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = s - k := ⟨_, rfl⟩
      have hx' : |x| ≤ 1 / 3 := by
        rw [hx]
        linarith [not_le.1 hk]
      obtain rfl : s = k + x := by rw [hx]; ring
      have hy : p (k + x) = p ((idx k : ℕ) : ℤ) + x • A ((idx k : ℕ) : ℤ) +
          |x| • B ((idx k : ℕ) : ℤ) := by
        rw [hidx k, hshift, hcorner _ x hx']
      rw [hγ1 k x hx', ← hΦcorner (idx k) x, ← hy]
      exact hΦmove _ 1 _
  have hqinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, q u s = q u t →
      ∃ k : ℤ, s - t = k * ((n : ℝ) + 1) := by
    intro u hu
    have key : ∀ s t, q u s = q u t → (∃ k : ℤ, |s - k| < r) →
        ∃ k : ℤ, s - t = k * ((n : ℝ) + 1) := by
      rintro s t h ⟨k, hk⟩
      have hd : ∀ x, ‖q u x - p x‖ ≤ c * r := fun x => by
        rw [hq, show (1 - u) • p x + u • γ x - p x = u • (γ x - p x) by module, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hγclose x)
      have hlt : dist (p s) (p t) < ε := by
        have h1 := dist_triangle (p s) (q u s) (p t)
        rw [dist_comm (p s) (q u s), dist_eq_norm (q u s), h, dist_eq_norm (q u t)] at h1
        have h2 := hd s
        rw [h] at h2
        linarith [hd t]
      obtain ⟨j, hj⟩ := hloc _ _ hlt
      refine ⟨j, ?_⟩
      have hs' : |s - k| ≤ 1 / 3 := by linarith
      have ht' : |t + j * ((n : ℝ) + 1) - k| ≤ 1 / 3 := by
        have h1 := abs_lt.1 hj
        have h2 := abs_lt.1 hk
        rw [abs_le]
        constructor <;> linarith
      have e1 := hqheight u k _ hs'
      have e2 := hqheight u k _ ht'
      rw [add_sub_cancel, (hqper u).int_mul j] at e2
      rw [add_sub_cancel, h, e2] at e1
      have h3 := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hA _)))
        (add_left_cancel e1)
      linarith
    intro s t h
    by_cases hs : ∃ k : ℤ, |s - k| < r
    · exact key s t h hs
    by_cases ht : ∃ k : ℤ, |t - k| < r
    · obtain ⟨j, hj⟩ := key t s h.symm ht
      exact ⟨-j, by push_cast; linarith⟩
    · simp only [not_exists, not_lt] at hs ht
      rw [hqoff u s hs, hqoff u t ht] at h
      exact hpinj s t h
  -- every parameter has a window in which all interpolating curves rise
  have hqwin : ∀ s, ∃ w : EuclideanSpace ℝ (Fin 3), ∃ ρ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      StrictMonoOn (fun x => inner ℝ w (q u x)) (Set.Icc (s - ρ) (s + ρ)) := by
    intro s
    by_cases hnear : |s - round s| < 1 / 3
    · refine ⟨A ((idx (round s) : ℕ) : ℤ), 1 / 3 - |s - round s|, by linarith,
        fun u _ x hx y hy hxy => ?_⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |s - round s|)
      have hx' : |x - round s| ≤ 1 / 3 :=
        abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hy' : |y - round s| ≤ 1 / 3 :=
        abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have e1 := hqheight u (round s) _ hx'
      have e2 := hqheight u (round s) _ hy'
      rw [add_sub_cancel] at e1 e2
      show inner ℝ _ (q u x) < inner ℝ _ (q u y)
      rw [e1, e2, add_lt_add_iff_left]
      have hpos : 0 < ‖A ((idx (round s) : ℕ) : ℤ)‖ ^ 2 :=
        pow_pos (norm_pos_iff.2 (hA _)) 2
      exact mul_lt_mul_of_pos_right (by linarith) hpos
    · -- away from the vertices the polygon rises along its velocity
      obtain ⟨U, hU⟩ : ∃ U : Set ℝ, U = Set.Ioo (s - 1 / 6) (s + 1 / 6) := ⟨_, rfl⟩
      have hUfar : ∀ x ∈ U, ∀ k : ℤ, r ≤ |x - k| := fun x hx k => by
        rw [hU] at hx
        have h1 := (not_lt.1 hnear).trans (round_le s k)
        have h2 := abs_sub_le s x k
        have h3 : |s - x| ≤ 1 / 6 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
        linarith
      have hUint : ∀ x ∈ U, ∀ k : ℤ, x ≠ k := fun x hx k e => by
        have h := hUfar x hx k
        rw [e, sub_self, abs_zero] at h
        linarith
      have hsU : s ∈ U := by
        rw [hU]
        constructor <;> linarith
      have hUo : IsOpen U := hU ▸ isOpen_Ioo
      have hpU : ContDiffOn ℝ ∞ p U := fun x hx =>
        (hsmooth x (hUint x hx)).1.contDiffWithinAt
      have hdc : ContinuousOn (fun x => inner ℝ (deriv p s) (deriv p x)) U :=
        continuousOn_const.inner (hpU.continuousOn_deriv_of_isOpen hUo (by simp))
      have hdpos : 0 < inner ℝ (deriv p s) (deriv p s) := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.2 (hsmooth s (hUint s hsU)).2) 2
      have hev : {x | x ∈ U ∧ 0 < inner ℝ (deriv p s) (deriv p x)} ∈ nhds s := by
        refine Filter.inter_mem (hUo.mem_nhds hsU) ?_
        exact (hdc.continuousAt (hUo.mem_nhds hsU)).eventually (lt_mem_nhds hdpos)
      obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
      rw [Real.closedBall_eq_Icc] at hball
      refine ⟨deriv p s, ρ, hρ, fun u _ => ?_⟩
      have hmono : StrictMonoOn (fun x => inner ℝ (deriv p s) (p x))
          (Set.Icc (s - ρ) (s + ρ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (continuous_const.inner hpc).continuousOn fun x hx => ?_
        obtain ⟨hxU, hxpos⟩ := hball (interior_subset hx)
        have h1 : HasDerivAt p (deriv p x) x :=
          ((hsmooth x (hUint x hxU)).1.differentiableAt (by simp)).hasDerivAt
        have h2 : HasDerivAt (fun y => inner ℝ (deriv p s) (p y))
            (inner ℝ (deriv p s) (deriv p x)) x :=
          (innerSL ℝ (deriv p s)).hasFDerivAt.comp_hasDerivAt x h1
        rw [h2.deriv]
        exact hxpos
      intro x hx y hy hxy
      show inner ℝ _ (q u x) < inner ℝ _ (q u y)
      rw [hqoff u x (hUfar x (hball hx).1), hqoff u y (hUfar y (hball hy).1)]
      exact hmono hx hy hxy
  -- the composite isotopy has compact support
  have hR : ∀ (t : unitInterval) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ i : Fin (n + 1), ‖p ((i : ℕ) : ℤ)‖ + 4 * c * r ≤ ‖x‖ → Ψ t x = x := by
    intro t x hx
    refine hΨfix t x fun i => hΦsupp i t x ?_
    have h1 : ‖p ((i : ℕ) : ℤ)‖ ≤ ∑ i : Fin (n + 1), ‖p ((i : ℕ) : ℤ)‖ :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) => ‖p ((i : ℕ) : ℤ)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have h2 := norm_sub_norm_le x (p ((i : ℕ) : ℤ))
    linarith
  refine ⟨p, γ, K, Ψ, hΨc, hΨ0, ⟨_, hR⟩, fun t x hx => ?_, ?_, hpc, hγsmooth.continuous, hper, hγper,
    hedges, hKapply 0, fun u hu => ?_, fun s => ?_⟩
  · -- no corner isotopy reaches the closed set `F`
    exact hΨfix t x fun i => hΦsupp i t x (hrδ.trans (hδF i x hx))
  · rw [hK, ← hrange]
    ext y
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, hγdef]
  · simpa only [hq] using hqinj u hu
  · simpa only [hq] using hqwin s

/-- The corners of a simple closed polygon of `ℝ³`, given by its vertices, are rounded by an
ambient isotopy that moves nothing far from the vertices: for every closed set `F` disjoint from
the polygon there are a smooth knot `K` of `ℝ³` and a jointly continuous family `Ψ t`,
`0 ≤ t ≤ 1`, of homeomorphisms of `ℝ³`, with `Ψ 0` the identity, none moving a point of large
norm or a point of `F`, such that `Ψ 1` maps the polygon onto the image of `K`. -/
theorem exists_family_round_of_injOn_polygonPath {n : ℕ}
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (hinj : Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (hFP : Disjoint F (polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (Ψ : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin 3) => Ψ q.1 q.2) ∧
        Ψ 0 = Homeomorph.refl _ ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
        (∀ t, ∀ x ∈ F, Ψ t x = x) ∧
        K.carrier = Ψ 1 '' (polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) := by
  obtain ⟨-, -, K, Ψ, h₁, h₂, h₃, h₄, h₅, -⟩ := exists_family_round_param v hinj hF hFP
  exact ⟨K, Ψ, h₁, h₂, h₃, h₄, h₅⟩

/-- The image in the 3-sphere of a simple closed polygon of `ℝ³`, given by its vertices, is
ambient isotopic to the image of a smooth knot of `ℝ³`: the corners are rounded by an ambient
isotopy that moves nothing far from the vertices. -/
theorem exists_link_ambientIsotopic_of_injOn_polygonPath {n : ℕ}
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (hinj : Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      AmbientIsotopic (stereoInv '' (polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)))
        K.toSphere.carrier := by
  obtain ⟨K, Ψ, hΨc, hΨ0, ⟨R, hR⟩, -, hK⟩ :=
    exists_family_round_of_injOn_polygonPath v hinj isClosed_empty (Set.empty_disjoint _)
  refine ⟨K, ?_⟩
  rw [Link.carrier_toSphere, hK]
  exact ambientIsotopic_stereoInv_image_of_family Ψ hΨc hΨ0 R hR _

/-- The image in the 3-sphere of a polygonal knot of `ℝ³` is ambient isotopic to the image of a
smooth knot of `ℝ³`. -/
theorem IsPolygonal.exists_link_ambientIsotopic {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolygonal P) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      AmbientIsotopic (stereoInv '' P) K.toSphere.carrier := by
  obtain ⟨n, v, hinj, rfl⟩ := hP
  exact exists_link_ambientIsotopic_of_injOn_polygonPath v hinj

end Knot
