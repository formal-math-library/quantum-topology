/-
Blending the gaps of two foams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.BraidBox
import Canon.Lemmas.FoamCategories.SpaceFoam.GeneralPosition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Blending the gaps of two foams

The gaps of one foam are replaced by those of another one in a part of the plane. Where the two are
mixed they are shifted a little, so that the blended gaps are in general position.

## Main definitions

* `FoamCat.SpaceFoam.blend`: the blended gaps.
* `FoamCat.SpaceFoam.cutoff`: the cut-off functions of finitely many discs.

## Main results

* `FoamCat.SpaceFoam.ae_isGenericAt_blend`: blended gaps are in general position.
* `FoamCat.SpaceFoam.isClose_blend`: they are near the given ones.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ}

/-! ### Functions which vanish outside a square -/

/-- The derivative of a smooth function which vanishes outside an open square vanishes there too. -/
theorem fderiv_eq_zero_of_square {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, r ≤ |z.re| ∨ r ≤ |z.im| → u z = 0) {z : ℂ} (hz : r ≤ |z.re| ∨ r ≤ |z.im|) :
    fderiv ℝ u z = 0 := by
  have hc : Continuous fun s : ℝ => fderiv ℝ u ((1 + s) * z) :=
    (hu.continuous_fderiv (by simp)).comp (by fun_prop)
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Complex.ofReal_zero, add_zero, one_mul] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  have h2 : r < |((1 + s) * z : ℂ).re| ∨ r < |((1 + s) * z : ℂ).im| := by
    have e : ((1 + s) * z : ℂ) = ((1 + s : ℝ) : ℂ) * z := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 1 + s)]
    refine hz.imp (fun h => ?_) fun h => ?_ <;> nlinarith
  have h3 : ∀ᶠ w in 𝓝 ((1 + s) * z : ℂ), r ≤ |w.re| ∨ r ≤ |w.im| := by
    rcases h2 with h2 | h2
    · exact (Complex.continuous_re.abs.continuousAt.eventually_const_lt h2).mono
        fun w hw => .inl hw.le
    · exact (Complex.continuous_im.abs.continuousAt.eventually_const_lt h2).mono
        fun w hw => .inr hw.le
  have h4 : u =ᶠ[𝓝 ((1 + s) * z : ℂ)] fun _ => 0 := h3.mono h
  rw [h4.fderiv_eq, fderiv_fun_const]
  rfl

/-! ### Blending two systems of gaps -/

/-- The gaps `h` are replaced by `h'` where `S` is `1`; in between they are shifted where `θ` does
not vanish. -/
def blend (c : Fin N → ℝ) (θ S : ℂ → ℝ) (h h' : ℕ → ℂ → ℝ) : ℕ → ℂ → ℝ :=
  shift c (fun z => θ z * (S z * (1 - S z))) fun k z => h k z + S z * (h' k z - h k z)

section Blend

variable {θ S : ℂ → ℝ} {h h' : ℕ → ℂ → ℝ}

/-- The derivative of the blended gaps. -/
theorem fderiv_blend (c : Fin N → ℝ) (hθ : ContDiff ℝ ∞ θ) (hS : ContDiff ℝ ∞ S)
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) (hh' : ∀ k, ContDiff ℝ ∞ (h' k)) (k : ℕ) (z : ℂ) :
    fderiv ℝ (blend c θ S h h' k) z = fderiv ℝ (h k) z +
      (S z • (fderiv ℝ (h' k) z - fderiv ℝ (h k) z) + (h' k z - h k z) • fderiv ℝ S z) -
        coeff c k • fderiv ℝ (fun z => θ z * (S z * (1 - S z))) z := by
  have hd : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt f (fderiv ℝ f z) z := fun hf =>
    (hf.differentiable (by simp) z).hasFDerivAt
  exact (((hd (hh k)).add ((hd hS).mul ((hd (hh' k)).sub (hd (hh k))))).sub
    ((hd (hθ.mul (hS.mul (contDiff_const.sub hS)))).const_mul (coeff c k))).fderiv

/-- **Blended gaps are in general position** for almost all shifts. -/
theorem ae_isGenericAt_blend (hθ : ContDiff ℝ ∞ θ) (hS : ContDiff ℝ ∞ S)
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) (hh' : ∀ k, ContDiff ℝ ∞ (h' k)) (hS1 : ∀ z, 0 ≤ S z ∧ S z ≤ 1)
    (hθ1 : ∀ z, 0 ≤ θ z) {r : ℝ} (hr : 0 < r) (hθ0 : ∀ z, θ z = 0 → r ≤ |z.re| ∨ r ≤ |z.im|)
    (ho : ∀ k, k = 0 ∨ N ≤ k → ∀ z, h k z = 1) (ho' : ∀ k, k = 0 ∨ N ≤ k → ∀ z, h' k z = 1)
    (heq : ∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → h' k z = h k z) (hg : ∀ z, IsGenericAt h z)
    (hg' : ∀ z, IsGenericAt h' z) : ∀ᵐ c : Fin N → ℝ, ∀ z, IsGenericAt (blend c θ S h h') z := by
  have hβ : ContDiff ℝ ∞ fun z => θ z * (S z * (1 - S z)) :=
    hθ.mul (hS.mul (contDiff_const.sub hS))
  have hβ0 : ∀ z, 0 ≤ θ z * (S z * (1 - S z)) := fun z =>
    mul_nonneg (hθ1 z) (mul_nonneg (hS1 z).1 (sub_nonneg.2 (hS1 z).2))
  filter_upwards [ae_isGenericAt_shift (N := N) (g := fun k z => h k z + S z * (h' k z - h k z))
    (fun k => (hh k).add (hS.mul ((hh' k).sub (hh k)))) hβ fun k hk z => by
      rw [ho k hk, ho' k hk]; ring] with c hc z
  by_cases hz : θ z * (S z * (1 - S z)) = 0
  · have h1 : fderiv ℝ (fun z => θ z * (S z * (1 - S z))) z = 0 :=
      IsLocalMin.fderiv_eq_zero (.of_forall fun w => hz.le.trans (hβ0 w))
    have h2 := fderiv_blend c hθ hS hh hh'
    have h3 : ∀ k, blend c θ S h h' k z = h k z + S z * (h' k z - h k z) := fun k => by
      rw [blend, shift, hz, mul_zero, sub_zero]
    rcases mul_eq_zero.1 hz with hz | hz
    · have h4 : ∀ k, h' k z = h k z := fun k => heq k z (hθ0 z hz)
      have h5 : ∀ k, fderiv ℝ (h' k) z = fderiv ℝ (h k) z := fun k => by
        have h6 := fderiv_eq_zero_of_square ((hh' k).sub (hh k)) hr
          (fun w hw => sub_eq_zero.2 (heq k w hw)) (hθ0 z hz)
        rw [fderiv_fun_sub ((hh' k).differentiable (by simp) z) ((hh k).differentiable (by simp) z)]
          at h6
        exact sub_eq_zero.1 h6
      exact (hg z).congr (fun k => by rw [h3, h4, sub_self, mul_zero, add_zero])
        fun k => by rw [h2, h1, h4, h5]; simp
    · rcases mul_eq_zero.1 hz with hz | hz
      · have h4 : fderiv ℝ S z = 0 :=
          IsLocalMin.fderiv_eq_zero (.of_forall fun w => hz.le.trans (hS1 w).1)
        exact (hg z).congr (fun k => by rw [h3, hz, zero_mul, add_zero])
          fun k => by rw [h2, h1, h4, hz]; simp
      · have h4 : fderiv ℝ S z = 0 :=
          IsLocalMax.fderiv_eq_zero (.of_forall fun w => (hS1 w).2.trans_eq (sub_eq_zero.1 hz))
        exact (hg' z).congr (fun k => by rw [h3, ← sub_eq_zero.1 hz]; ring)
          fun k => by rw [h2, h1, h4, ← sub_eq_zero.1 hz]; simp
  · exact hc z hz

/-- The multiples are small. -/
theorem abs_coeff_le (c : Fin N → ℝ) (k : ℕ) : |coeff c k| ≤ ‖c‖ := by
  rw [coeff]
  split_ifs with hk
  · exact norm_le_pi_norm c ⟨k, hk.2⟩
  · rw [abs_zero]
    exact norm_nonneg c

/-- A point between two points near `y` is near `y`. -/
theorem dist_add_smul_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x x' y : E}
    {δ t : ℝ} (hx : dist x y < δ) (hx' : dist x' y < δ) (ht : 0 ≤ t ∧ t ≤ 1) :
    dist (x + t • (x' - x)) y < δ :=
  (convex_ball y δ).add_smul_sub_mem hx hx' ht

/-- A point moved by a little is still near `y`. -/
theorem dist_sub_lt {E : Type*} [NormedAddCommGroup E] {x y v : E} {δ ε : ℝ} (hx : dist x y < δ)
    (hv : ‖v‖ ≤ ε) : dist (x - v) y < δ + ε := by
  refine (dist_triangle (x - v) x y).trans_lt ?_
  rw [dist_comm, dist_eq_norm, sub_sub_cancel]
  linarith

/-- **Blended gaps are near** the given ones. -/
theorem isClose_blend {g : ℕ → ℂ → ℝ} {c : Fin N → ℝ} {δ B : ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hS : ContDiff ℝ ∞ S) (hh : ∀ k, ContDiff ℝ ∞ (h k)) (hh' : ∀ k, ContDiff ℝ ∞ (h' k))
    (hS1 : ∀ z, 0 ≤ S z ∧ S z ≤ 1) (hB : ∀ z, ‖fderiv ℝ S z‖ ≤ B ∧ ‖θ z * (S z * (1 - S z))‖ ≤ B ∧
      ‖fderiv ℝ (fun z => θ z * (S z * (1 - S z))) z‖ ≤ B) (hc : ‖c‖ < δ) (hg : IsClose δ g h)
    (hg' : IsClose δ g h') : IsClose ((1 + 3 * B) * δ) g (blend c θ S h h') := fun k z => by
  have hδ : 0 < δ := (norm_nonneg c).trans_lt hc
  obtain ⟨hB1, hB2, hB3⟩ := hB z
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB1
  have hck : ‖coeff c k‖ ≤ δ := (abs_coeff_le c k).trans hc.le
  constructor
  · refine (dist_sub_lt (dist_add_smul_sub_lt (hg k z).1 (hg' k z).1 (hS1 z)) (ε := δ * B)
      ?_).trans_le (by nlinarith)
    rw [norm_mul]
    exact mul_le_mul hck hB2 (norm_nonneg _) hδ.le
  · have h3 : ‖coeff c k • fderiv ℝ (fun z => θ z * (S z * (1 - S z))) z -
        (h' k z - h k z) • fderiv ℝ S z‖ ≤ δ * B + (δ + δ) * B := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul hck hB3 (norm_nonneg _) hδ.le
      · rw [norm_smul, ← dist_eq_norm]
        exact mul_le_mul ((dist_triangle_right _ _ _).trans (add_le_add (hg' k z).1.le
          (hg k z).1.le)) hB1 (norm_nonneg _) (by linarith)
    have h4 := dist_sub_lt (dist_add_smul_sub_lt (hg k z).2 (hg' k z).2 (hS1 z)) h3
    rw [fderiv_blend c hθ hS hh hh']
    convert h4 using 2
    · abel
    · ring

end Blend

/-! ### Cut-off functions -/

/-- The function that is `1` where one of the bump functions at the points of `u` is. -/
def cutoff (b : ∀ p : ℂ, ContDiffBump p) (u : Finset ℂ) (z : ℂ) : ℝ :=
  1 - ∏ p ∈ u, (1 - b p z)

section Cutoff

variable (b : ∀ p : ℂ, ContDiffBump p) (u : Finset ℂ)

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff b u) :=
  contDiff_const.sub (contDiff_prod fun p _ => contDiff_const.sub (b p).contDiff)

theorem cutoff_mem (z : ℂ) : 0 ≤ cutoff b u z ∧ cutoff b u z ≤ 1 := by
  have h0 : ∀ p ∈ u, 0 ≤ 1 - b p z := fun p _ => sub_nonneg.2 (b p).le_one
  have h1 : ∏ p ∈ u, (1 - b p z) ≤ 1 :=
    Finset.prod_le_one h0 fun p _ => sub_le_self _ (b p).nonneg
  exact ⟨sub_nonneg.2 h1, sub_le_self _ (Finset.prod_nonneg h0)⟩

theorem cutoff_empty (z : ℂ) : cutoff b ∅ z = 0 := by
  rw [cutoff, Finset.prod_empty, sub_self]

variable {b u}

theorem cutoff_eq_one {p z : ℂ} (hp : p ∈ u) (hz : z ∈ closedBall p (b p).rIn) :
    cutoff b u z = 1 := by
  rw [cutoff, Finset.prod_eq_zero hp (by rw [(b p).one_of_mem_closedBall hz, sub_self]), sub_zero]

theorem cutoff_insert {p z : ℂ} (hp : p ∉ u) (hz : z ∉ closedBall p (b p).rOut) :
    cutoff b (insert p u) z = cutoff b u z := by
  rw [cutoff, Finset.prod_insert hp, (b p).zero_of_le_dist (not_le.1 hz).le, sub_zero, one_mul,
    cutoff]

theorem hasCompactSupport_cutoff : HasCompactSupport (cutoff b u) := by
  refine .intro (u.isCompact_biUnion fun p _ => isCompact_closedBall p (b p).rOut) fun z hz => ?_
  have h : ∀ p ∈ u, z ∉ closedBall p (b p).rOut := fun p hp h => hz (mem_biUnion hp h)
  rw [cutoff, Finset.prod_eq_one fun p hp => by
    rw [(b p).zero_of_le_dist (not_le.1 (h p hp)).le, sub_zero], sub_self]

/-- The cut-off functions of all subsets of a finite set are bounded together, with their
derivatives. -/
theorem exists_bound_cutoff {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (b : ∀ p : ℂ, ContDiffBump p)
    (t : Finset ℂ) : ∃ B, ∀ u ⊆ t, ∀ z, ‖fderiv ℝ (cutoff b u) z‖ ≤ B ∧
      ‖θ z * (cutoff b u z * (1 - cutoff b u z))‖ ≤ B ∧
        ‖fderiv ℝ (fun z => θ z * (cutoff b u z * (1 - cutoff b u z))) z‖ ≤ B := by
  have key : ∀ u, ∃ B, ∀ z, ‖fderiv ℝ (cutoff b u) z‖ ≤ B ∧
      ‖θ z * (cutoff b u z * (1 - cutoff b u z))‖ ≤ B ∧
        ‖fderiv ℝ (fun z => θ z * (cutoff b u z * (1 - cutoff b u z))) z‖ ≤ B := fun u => by
    have hS := contDiff_cutoff b u
    have hc : HasCompactSupport (cutoff b u) := hasCompactSupport_cutoff
    have hf : ContDiff ℝ ∞ fun z => θ z * (cutoff b u z * (1 - cutoff b u z)) :=
      hθ.mul (hS.mul (contDiff_const.sub hS))
    have hfc : HasCompactSupport fun z => θ z * (cutoff b u z * (1 - cutoff b u z)) :=
      (hc.mul_right (f' := fun z => 1 - cutoff b u z)).mul_left (f := θ)
    obtain ⟨B₁, h₁⟩ := (hS.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hc.fderiv ℝ)
    obtain ⟨B₂, h₂⟩ := hf.continuous.bounded_above_of_compact_support hfc
    obtain ⟨B₃, h₃⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hfc.fderiv ℝ)
    exact ⟨max B₁ (max B₂ B₃), fun z => ⟨(h₁ z).trans (le_max_left _ _),
      (h₂ z).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h₃ z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  choose B hB using key
  obtain ⟨M, hM⟩ := (t.powerset.image B).exists_le
  refine ⟨M, fun u hu z => ?_⟩
  have h := hM _ (Finset.mem_image_of_mem B (Finset.mem_powerset.2 hu))
  exact ⟨(hB u z).1.trans h, (hB u z).2.1.trans h, (hB u z).2.2.trans h⟩

end Cutoff

end FoamCat.SpaceFoam
