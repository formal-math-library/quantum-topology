/-
Bounds near the rim of a round disc.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.FloerLinks.Picture.Separation
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Functions near their simple zeros, and the rim of a disc

A periodic function with simple zeros is at least a fixed multiple of the distance to a zero or
else above a fixed bound.  Applied to the squared distance from the centre of a disc along
transversal curves, this bounds small displacements of the curves by the distance to the rim.

## Main definitions

* `FloerLinks.MorseFlat.discFun c r`: negative inside, zero on the rim, positive outside.

## Main results

* `FloerLinks.MorseFlat.exists_zeroBound`: the bound at simple zeros.
* `FloerLinks.MorseFlat.abs_discFun_sub_le`: a Lipschitz bound.
* `FloerLinks.MorseFlat.isGeneric_reparam`: changes of the parameters keep general position.
-/

open Set Filter Topology FoamCat
open Diagram (SameParam IsCircleReparam)
open FloerLinks.Picture (IsGeneric IsDoublePair)

noncomputable section

namespace FloerLinks.MorseFlat

/-- The squared distance from the centre less the squared radius. -/
def discFun (c : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - r ^ 2

variable {c : ℝ × ℝ} {r : ℝ}

/-- The disc is where the function is not positive. -/
theorem mem_roundDisc_iff_discFun {p : ℝ × ℝ} : p ∈ roundDisc c r ↔ discFun c r p ≤ 0 := by
  simp only [roundDisc, discFun, sub_nonpos, mem_ofPred_eq]

/-- The interior of the disc is where the function is negative. -/
theorem mem_interior_iff_discFun {p : ℝ × ℝ} (hr : r ≠ 0) :
    p ∈ interior (roundDisc c r) ↔ discFun c r p < 0 := by
  refine ⟨fun hp => ?_, fun hp => lt_mem_interior (sub_neg.1 hp)⟩
  have hle := mem_roundDisc_iff_discFun.1 (interior_subset hp)
  refine hle.lt_of_ne fun h0 => ?_
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • (p - c) ∈ roundDisc c r :=
    (Continuous.tendsto' (f := fun t : ℝ => p + t • (p - c)) (by fun_prop) 0 p (by simp)).eventually
      (mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨t, hmem, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 := mem_roundDisc_iff_discFun.1 hmem
  simp only [discFun, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub] at h1 h0
  have ht' : (0 : ℝ) < t := ht
  nlinarith [pow_pos (abs_pos.2 hr) 2, sq_abs r, mul_pos ht' (pow_pos (abs_pos.2 hr) 2),
    mul_nonneg (sq_nonneg t) (sq_nonneg r)]

/-- The rim is where the function vanishes. -/
theorem mem_frontier_iff_discFun {p : ℝ × ℝ} (hr : r ≠ 0) :
    p ∈ frontier (roundDisc c r) ↔ discFun c r p = 0 := by
  rw [(isCompact_roundDisc c r).isClosed.frontier_eq, Set.mem_sdiff, mem_interior_iff_discFun hr,
    mem_roundDisc_iff_discFun, not_lt]
  exact le_antisymm_iff.symm

/-- The function is continuous. -/
theorem continuous_discFun : Continuous (discFun c r) := by
  unfold discFun
  fun_prop

/-- The function at a point and at one of the disc differ by a multiple of their distance. -/
theorem abs_discFun_sub_le {x z : ℝ × ℝ} {R : ℝ} (hr : 0 ≤ r) (hx : ‖x - c‖ ≤ R)
    (hz : z ∈ roundDisc c r) : |discFun c r x - discFun c r z| ≤ 2 * (R + r) * ‖x - z‖ := by
  have hz' : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ r ^ 2 := hz
  have hz1 : |z.1 - c.1| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z.2 - c.2)]) hr
  have hz2 : |z.2 - c.2| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z.1 - c.1)]) hr
  have hx1 : |x.1 - c.1| ≤ R := (norm_fst_le (x - c)).trans hx
  have hx2 : |x.2 - c.2| ≤ R := (norm_snd_le (x - c)).trans hx
  have hd1 : |x.1 - z.1| ≤ ‖x - z‖ := norm_fst_le (x - z)
  have hd2 : |x.2 - z.2| ≤ ‖x - z‖ := norm_snd_le (x - z)
  have key : ∀ u v w : ℝ, |u - w| ≤ R → |v - w| ≤ r → |u - v| ≤ ‖x - z‖ →
      |(u - w) ^ 2 - (v - w) ^ 2| ≤ (R + r) * ‖x - z‖ := fun u v w hu hv huv => by
    rw [sq_sub_sq, abs_mul, show u - w - (v - w) = u - v by ring]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hu hv)) huv (abs_nonneg _)
      (add_nonneg ((abs_nonneg _).trans hx1) hr)
  calc |discFun c r x - discFun c r z|
      = |((x.1 - c.1) ^ 2 - (z.1 - c.1) ^ 2) + ((x.2 - c.2) ^ 2 - (z.2 - c.2) ^ 2)| := by
        congr 1
        simp only [discFun]
        ring
    _ ≤ (R + r) * ‖x - z‖ + (R + r) * ‖x - z‖ :=
        (abs_add_le _ _).trans (add_le_add (key _ _ _ hx1 hz1 hd1) (key _ _ _ hx2 hz2 hd2))
    _ = 2 * (R + r) * ‖x - z‖ := by ring

/-- A periodic function with simple zeros is above a bound or above a multiple of the distance to
a zero. -/
theorem exists_zeroBound {g : ℝ → ℝ} (hg : Differentiable ℝ g) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic g T) (hz : ∀ a, g a = 0 → deriv g a ≠ 0) :
    ∃ κ > 0, ∀ θ, κ ≤ |g θ| ∨ ∃ a, g a = 0 ∧ κ * |θ - a| ≤ |g θ| := by
  let Q : ℝ → ℝ → Prop := fun κ θ => κ ≤ |g θ| ∨ ∃ a, g a = 0 ∧ κ * |θ - a| ≤ |g θ|
  have hmono : ∀ {κ κ' θ}, κ ≤ κ' → Q κ' θ → Q κ θ := fun h hQ => hQ.imp h.trans
    fun ⟨a, ha, hle⟩ => ⟨a, ha, (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans hle⟩
  obtain ⟨κ, hκ, h⟩ : ∃ κ > 0, ∀ θ ∈ Icc 0 T, Q κ θ := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ κ > 0, ∀ θ ∈ s, Q κ θ)
      ⟨1, one_pos, fun _ h => h.elim⟩ (fun s t hst ⟨κ, hκ, h⟩ => ⟨κ, hκ, fun θ hθ => h θ (hst hθ)⟩)
      (fun s t ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩ => ⟨min κ κ', lt_min hκ hκ', fun θ hθ => hθ.elim
        (fun hθ => hmono (min_le_left _ _) (h θ hθ))
        fun hθ => hmono (min_le_right _ _) (h' θ hθ)⟩) fun x _ => ?_
    by_cases hx : g x = 0
    · set d := deriv g x
      have hd : 0 < |d| := abs_pos.2 (hz x hx)
      have hev := (hasDerivAt_iff_isLittleO.1 (hg x).hasDerivAt).bound (half_pos hd)
      refine ⟨{y | |d| / 2 * |y - x| ≤ |g y|}, mem_nhdsWithin_of_mem_nhds ?_, |d| / 2, half_pos hd,
        fun θ hθ => Or.inr ⟨x, hx, hθ⟩⟩
      filter_upwards [hev] with y hy
      rw [hx, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hy
      have := abs_sub_abs_le_abs_sub ((y - x) * d) (g y)
      rw [abs_sub_comm] at this
      show |d| / 2 * |y - x| ≤ |g y|
      nlinarith [abs_mul (y - x) d]
    · have hd : 0 < |g x| := abs_pos.2 hx
      exact ⟨{y | |g x| / 2 ≤ |g y|}, mem_nhdsWithin_of_mem_nhds
        ((hg.continuous.abs.continuousAt.eventually_const_lt (half_lt_self hd)).mono
          fun y hy => le_of_lt hy), |g x| / 2, half_pos hd, fun θ hθ => Or.inl hθ⟩
  refine ⟨κ, hκ, fun θ => ?_⟩
  set q := toIcoDiv hT 0 θ
  have hmem := toIcoMod_mem_Ico hT 0 θ
  have e : toIcoMod hT 0 θ = θ - q * T := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  rw [zero_add, e] at hmem
  have hq : g (θ - q * T) = g θ := hp.sub_int_mul_eq q
  rcases h _ (Ico_subset_Icc_self hmem) with h1 | ⟨a, ha, h1⟩
  · exact Or.inl (hq ▸ h1)
  · refine Or.inr ⟨a + q * T, by rw [hp.int_mul q a, ha], ?_⟩
    rw [hq] at h1
    rwa [show θ - (a + q * T) = θ - q * T - a by ring]

/-- Changes of the parameters keep the general position. -/
theorem isGeneric_reparam {n : ℕ} {f : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (hf : IsGeneric f)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i)) :
    IsGeneric fun i t => f i (φ i t) := by
  have hd : ∀ i t, deriv (fun x => f i (φ i x)) t = deriv (φ i) t • deriv (f i) (φ i t) :=
    fun i t => ((hf.contDiff i).differentiable one_ne_zero _).hasDerivAt.scomp t
      (((hφ i).1.differentiable (by simp)) t).hasDerivAt |>.deriv
  refine ⟨fun i => (hf.contDiff i).comp ((hφ i).1.of_le (by exact_mod_cast le_top)),
    fun i t => by simp only [(hφ i).2.1, hf.periodic i _],
    fun i t => by rw [hd]; exact smul_ne_zero ((hφ i).2.2 t).ne' (hf.deriv_ne i _),
    fun i j s t h => ?_, fun i j k s t u h h' => ?_⟩
  · rw [hd, hd, LinearIndependent.pair_iff]
    intro a b hab
    rw [smul_smul, smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hf.transversal i j (φ i s) (φ j t)
      ⟨h.1, fun e => h.2 ((Diagram.sameParam_reparam_iff hφ).1 e)⟩) _ _ hab
    exact ⟨(mul_eq_zero_iff_right ((hφ i).2.2 s).ne').1 h1,
      (mul_eq_zero_iff_right ((hφ j).2.2 t).ne').1 h2⟩
  · exact (hf.no_triple i j k _ _ _ h h').imp (Diagram.sameParam_reparam_iff hφ).1
      (Or.imp (Diagram.sameParam_reparam_iff hφ).1 (Diagram.sameParam_reparam_iff hφ).1)

end FloerLinks.MorseFlat

end
