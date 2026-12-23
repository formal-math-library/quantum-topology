import Canon.Diagram.Plane
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Legendrian.Desingularise
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Every Legendrian link is Legendrian isotopic to one with a generic front

For a polynomial `g` the map `(x, y, z) ↦ (x + g'(y), y, z + y g'(y) - g(y))` carries Legendrian
curves of the contact form `dz - y dx` to Legendrian curves, and it is joined to the identity by
the same maps for the multiples of `g`.  The polynomials of degree at most five for which the
front of the moved link is not generic form the image of finitely many five-dimensional families
in a six-dimensional space, so some polynomial makes the front generic.

## Main definitions and results

* `Knot.Link.dualShift`: the map given by a polynomial of degree at most five.
* `Knot.Link.exists_isLegendrian_family_generic`: a Legendrian isotopy to a generic front.
-/

open scoped Manifold ContDiff
open Diagram (SameParam)
open Set

noncomputable section

/-- The image of a set of points at which a map is `C¹` has dimension at most that of the
source. -/
theorem ContDiffAt.dimH_image_le_finrank {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) : dimH (f '' s) ≤ Module.finrank ℝ E := by
  refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
    ((dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E))
  obtain ⟨K, t, ht, hK⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

namespace Knot.Link

/-- The value at `y` of the polynomial with coefficients `P`. -/
def polyVal (P : Fin 6 → ℝ) (y : ℝ) : ℝ :=
  P 0 + P 1 * y + P 2 * y ^ 2 + P 3 * y ^ 3 + P 4 * y ^ 4 + P 5 * y ^ 5

/-- The value at `y` of the derivative of the polynomial with coefficients `P`. -/
def polyVal' (P : Fin 6 → ℝ) (y : ℝ) : ℝ :=
  P 1 + 2 * P 2 * y + 3 * P 3 * y ^ 2 + 4 * P 4 * y ^ 3 + 5 * P 5 * y ^ 4

/-- The coefficients of the polynomial with coefficients `P` in the powers of `y - c`. -/
def recentre (c : ℝ) (P : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![polyVal P c, polyVal' P c,
    P 2 + 3 * P 3 * c + 6 * P 4 * c ^ 2 + 10 * P 5 * c ^ 3,
    P 3 + 4 * P 4 * c + 10 * P 5 * c ^ 2, P 4 + 5 * P 5 * c, P 5]

/-- Recentring back gives the polynomial. -/
theorem recentre_neg_recentre (c : ℝ) (P : Fin 6 → ℝ) : recentre (-c) (recentre c P) = P := by
  funext k
  fin_cases k <;> simp [recentre, polyVal, polyVal'] <;> ring

/-- The map `(x, y, z) ↦ (x + g'(y), y, z + y g'(y) - g(y))` for the polynomial `g` with
coefficients `P`. -/
def dualShift (P : Fin 6 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0 + polyVal' P (v 1), v 1, v 2 + v 1 * polyVal' P (v 1) - polyVal P (v 1)]

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The first derivative of the shifted `x`-coordinate. -/
theorem hasDerivAt_dualShift_zero (P : Fin 6 → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u => dualShift P (L i u) 0)
      (deriv (L i) t 0 + 2 * recentre (L i t 1) P 2 * deriv (L i) t 1) t := by
  have hy := L.hasDerivAt_apply i 1 t
  refine ((L.hasDerivAt_apply i 0 t).add
    (((((hasDerivAt_const t (P 1)).add (hy.const_mul (2 * P 2))).add
      ((hy.pow 2).const_mul (3 * P 3))).add ((hy.pow 3).const_mul (4 * P 4))).add
      ((hy.pow 4).const_mul (5 * P 5)))).congr_deriv ?_
  simp [recentre]
  ring

/-- The shifted curve is smooth in the coefficients and the parameter. -/
theorem contDiff_dualShift (i : Fin n) (P : Fin 6 → ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => dualShift (q.1 • P) (L i q.2) := by
  have h0 := (L.contDiff_apply i 0).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
  have h1 := (L.contDiff_apply i 1).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
  have h2 := (L.contDiff_apply i 2).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
  simp only [Function.comp_def] at h0 h1 h2
  rw [contDiff_euclidean]
  intro c
  fin_cases c
  · simp [dualShift, polyVal']
    fun_prop
  · simpa [dualShift] using h1
  · simp [dualShift, polyVal, polyVal']
    fun_prop

variable {L}

/-- The coefficients of the cube and the fourth power of a quintic from its value and slope. -/
private theorem cusp_coefficients {a b c d h A R : ℝ} (hh : h ≠ 0)
    (eA : A = 2 * a * h + 3 * b * h ^ 2 + 4 * c * h ^ 3 + 5 * d * h ^ 4)
    (eR : R = a * h ^ 2 + b * h ^ 3 + c * h ^ 4 + d * h ^ 5) :
    (4 * (R - a * h ^ 2 - d * h ^ 5) - (A - 2 * a * h - 5 * d * h ^ 4) * h) / h ^ 3 = b ∧
      ((A - 2 * a * h - 5 * d * h ^ 4) * h - 3 * (R - a * h ^ 2 - d * h ^ 5)) / h ^ 4 = c := by
  subst eA eR
  constructor <;> field_simp <;> ring

/-- The two top coefficients of a cubic from its values and slopes at two points. -/
private theorem cubic_coefficients (a b c d : ℝ) {h k : ℝ} (hm : k - h ≠ 0) :
    (3 * (a + b * k + c * k ^ 2 + d * k ^ 3 - (a + b * h + c * h ^ 2 + d * h ^ 3) -
            (b + 2 * c * h + 3 * d * h ^ 2) * (k - h)) -
          (b + 2 * c * k + 3 * d * k ^ 2 - (b + 2 * c * h + 3 * d * h ^ 2)) * (k - h)) /
        (k - h) ^ 2 = c + 3 * d * h ∧
      ((b + 2 * c * k + 3 * d * k ^ 2 - (b + 2 * c * h + 3 * d * h ^ 2)) * (k - h) -
          2 * (a + b * k + c * k ^ 2 + d * k ^ 3 - (a + b * h + c * h ^ 2 + d * h ^ 3) -
            (b + 2 * c * h + 3 * d * h ^ 2) * (k - h))) / (k - h) ^ 3 = d := by
  constructor <;> field_simp <;> ring

/-- **A generic front by a Legendrian isotopy.**  A Legendrian link has a smooth family of
Legendrian links from it to a Legendrian link with a generic front: the zeros of `x'` are simple,
`x'` does not vanish at a double point of the front, and the front has no triple point. -/
theorem exists_isLegendrian_family_generic
    (hleg : ∀ i t, deriv (L i) t 2 = L i t 1 * deriv (L i) t 0) :
    ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L ∧ (∀ u i t, deriv (F u i) t 2 = F u i t 1 * deriv (F u i) t 0) ∧
      (∀ i t, deriv (F 1 i) t 0 = 0 → deriv (fun u => deriv (F 1 i) u 0) t ≠ 0) ∧
      (∀ i j s t, F 1 i s 0 = F 1 j t 0 → F 1 i s 2 = F 1 j t 2 → ¬ SameParam i j s t →
        deriv (F 1 i) s 0 ≠ 0) ∧
      ∀ i j k s t u, F 1 i s 0 = F 1 j t 0 → F 1 i s 2 = F 1 j t 2 → F 1 j t 0 = F 1 k u 0 →
        F 1 j t 2 = F 1 k u 2 →
        SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  classical
  -- the coefficients that leave a degenerate cusp
  let fa : Fin n → (Fin 5 → ℝ) → (Fin 6 → ℝ) := fun i v =>
    let q2 := -deriv (L i) (v 0) 0 / (2 * deriv (L i) (v 0) 1)
    recentre (-L i (v 0) 1) ![v 1, v 2, q2,
      -(deriv (fun r => deriv (L i) r 0) (v 0) + 2 * q2 * deriv (fun r => deriv (L i) r 1) (v 0)) /
        (6 * deriv (L i) (v 0) 1 ^ 2), v 3, v 4]
  let Sa : Fin n → Set (Fin 5 → ℝ) := fun i => {v | deriv (L i) (v 0) 1 ≠ 0}
  -- those that leave a cusp on another branch
  let fb : Fin n × Fin n → (Fin 5 → ℝ) → (Fin 6 → ℝ) := fun p v =>
    let h := L p.2 (v 1) 1 - L p.1 (v 0) 1
    let A := L p.1 (v 0) 0 - L p.2 (v 1) 0
    let q2 := -deriv (L p.1) (v 0) 0 / (2 * deriv (L p.1) (v 0) 1)
    let U := L p.2 (v 1) 1 * A - (L p.1 (v 0) 2 - L p.2 (v 1) 2) - q2 * h ^ 2 - v 4 * h ^ 5
    let V := A - 2 * q2 * h - 5 * v 4 * h ^ 4
    recentre (-L p.1 (v 0) 1) ![v 2, v 3, q2, (4 * U - V * h) / h ^ 3, (V * h - 3 * U) / h ^ 4,
      v 4]
  let Sb : Fin n × Fin n → Set (Fin 5 → ℝ) := fun p =>
    {v | deriv (L p.1) (v 0) 1 ≠ 0 ∧ L p.2 (v 1) 1 - L p.1 (v 0) 1 ≠ 0}
  -- those that leave a triple point
  let fc : Fin n × Fin n × Fin n → (Fin 5 → ℝ) → (Fin 6 → ℝ) := fun p v =>
    let h := L p.2.1 (v 1) 1 - L p.1 (v 0) 1
    let k := L p.2.2 (v 2) 1 - L p.1 (v 0) 1
    let A := L p.1 (v 0) 0 - L p.2.1 (v 1) 0
    let A' := L p.1 (v 0) 0 - L p.2.2 (v 2) 0
    let a := (L p.2.1 (v 1) 1 * A - (L p.1 (v 0) 2 - L p.2.1 (v 1) 2)) / h ^ 2
    let b := (A - 2 * h * a) / h ^ 2
    let a' := (L p.2.2 (v 2) 1 * A' - (L p.1 (v 0) 2 - L p.2.2 (v 2) 2)) / k ^ 2
    let b' := (A' - 2 * k * a') / k ^ 2
    let m := k - h
    let U := a' - a - b * m
    let e := (3 * U - (b' - b) * m) / m ^ 2
    let f := ((b' - b) * m - 2 * U) / m ^ 3
    recentre (-L p.1 (v 0) 1) ![v 3, v 4, a - b * h + e * h ^ 2 - f * h ^ 3,
      b - 2 * h * e + 3 * h ^ 2 * f, e - 3 * h * f, f]
  let Sc : Fin n × Fin n × Fin n → Set (Fin 5 → ℝ) := fun p =>
    {v | L p.2.1 (v 1) 1 - L p.1 (v 0) 1 ≠ 0 ∧ L p.2.2 (v 2) 1 - L p.1 (v 0) 1 ≠ 0 ∧
      L p.2.2 (v 2) 1 - L p.1 (v 0) 1 - (L p.2.1 (v 1) 1 - L p.1 (v 0) 1) ≠ 0}
  obtain ⟨P, hPa, hPb, hPc⟩ : ∃ P : Fin 6 → ℝ, (∀ i, ∀ v ∈ Sa i, fa i v ≠ P) ∧
      (∀ p, ∀ v ∈ Sb p, fb p v ≠ P) ∧ ∀ p, ∀ v ∈ Sc p, fc p v ≠ P := by
    have hpoly : ∀ (c : (Fin 5 → ℝ) → ℝ) (q : (Fin 5 → ℝ) → Fin 6 → ℝ) (v : Fin 5 → ℝ),
        ContDiffAt ℝ 1 c v → (∀ k, ContDiffAt ℝ 1 (fun w => q w k) v) →
        ContDiffAt ℝ 1 (fun w => recentre (c w) (q w)) v := by
      intro c q v hc hq
      have := hq 0; have := hq 1; have := hq 2; have := hq 3; have := hq 4; have := hq 5
      rw [contDiffAt_pi]
      intro k
      fin_cases k <;> simp [recentre, polyVal, polyVal'] <;> fun_prop
    have hpr : ∀ m : Fin 5, ContDiff ℝ 1 fun v : Fin 5 → ℝ => v m := fun m => by fun_prop
    have hL : ∀ (i : Fin n) (c : Fin 3) (m : Fin 5),
        ContDiff ℝ 1 fun v : Fin 5 → ℝ => L i (v m) c :=
      fun i c m => ((L.contDiff_apply i c).of_le (by simp)).comp (hpr m)
    have hL' : ∀ (i : Fin n) (c : Fin 3) (m : Fin 5),
        ContDiff ℝ 1 fun v : Fin 5 → ℝ => deriv (L i) (v m) c :=
      fun i c m => ((L.contDiff_deriv_apply i c).of_le (by simp)).comp (hpr m)
    have hL'' : ∀ (i : Fin n) (c : Fin 3) (m : Fin 5),
        ContDiff ℝ 1 fun v : Fin 5 → ℝ => deriv (fun r => deriv (L i) r c) (v m) :=
      fun i c m => (((contDiff_infty_iff_deriv.1 (L.contDiff_deriv_apply i c)).2).of_le
        (by simp)).comp (hpr m)
    have hd : Dense ((⋃ i, fa i '' Sa i) ∪ (⋃ p, fb p '' Sb p) ∪ ⋃ p, fc p '' Sc p)ᶜ := by
      refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt (?_ : _ ≤ ((5 : ℕ) : ENNReal)) ?_)
      · simp only [dimH_union, dimH_iUnion, max_le_iff, iSup_le_iff]
        refine ⟨⟨fun i => ?_, fun p => ?_⟩, fun p => ?_⟩ <;>
          refine (ContDiffAt.dimH_image_le_finrank ?_).trans_eq (by simp)
        · intro v (hv : deriv (L i) (v 0) 1 ≠ 0)
          have hy := (hL i 1 0).contDiffAt (x := v)
          have ha := (hL' i 0 0).contDiffAt (x := v)
          have hb := (hL' i 1 0).contDiffAt (x := v)
          have ha' := (hL'' i 0 0).contDiffAt (x := v)
          have hb' := (hL'' i 1 0).contDiffAt (x := v)
          refine hpoly _ _ v (by fun_prop) fun k => ?_
          fin_cases k <;> simp <;> fun_prop (disch := simp [hv])
        · intro v (hv : deriv (L p.1) (v 0) 1 ≠ 0 ∧ L p.2 (v 1) 1 - L p.1 (v 0) 1 ≠ 0)
          have hx := (hL p.1 0 0).contDiffAt (x := v)
          have hy := (hL p.1 1 0).contDiffAt (x := v)
          have hz := (hL p.1 2 0).contDiffAt (x := v)
          have hx1 := (hL p.2 0 1).contDiffAt (x := v)
          have hy1 := (hL p.2 1 1).contDiffAt (x := v)
          have hz1 := (hL p.2 2 1).contDiffAt (x := v)
          have ha := (hL' p.1 0 0).contDiffAt (x := v)
          have hb := (hL' p.1 1 0).contDiffAt (x := v)
          refine hpoly _ _ v (by fun_prop) fun k => ?_
          fin_cases k <;> simp <;> fun_prop (disch := simp [hv.1, hv.2])
        · intro v (hv : L p.2.1 (v 1) 1 - L p.1 (v 0) 1 ≠ 0 ∧
            L p.2.2 (v 2) 1 - L p.1 (v 0) 1 ≠ 0 ∧
            L p.2.2 (v 2) 1 - L p.1 (v 0) 1 - (L p.2.1 (v 1) 1 - L p.1 (v 0) 1) ≠ 0)
          have hx := (hL p.1 0 0).contDiffAt (x := v)
          have hy := (hL p.1 1 0).contDiffAt (x := v)
          have hz := (hL p.1 2 0).contDiffAt (x := v)
          have hx1 := (hL p.2.1 0 1).contDiffAt (x := v)
          have hy1 := (hL p.2.1 1 1).contDiffAt (x := v)
          have hz1 := (hL p.2.1 2 1).contDiffAt (x := v)
          have hx2 := (hL p.2.2 0 2).contDiffAt (x := v)
          have hy2 := (hL p.2.2 1 2).contDiffAt (x := v)
          have hz2 := (hL p.2.2 2 2).contDiffAt (x := v)
          have h3 : L p.2.2 (v 2) 1 - L p.2.1 (v 1) 1 ≠ 0 := by simpa using hv.2.2
          refine hpoly _ _ v (by fun_prop) fun k => ?_
          fin_cases k <;> simp <;> fun_prop (disch := simp [hv.1, hv.2.1, h3])
      · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        exact Nat.cast_lt.2 (by norm_num)
    obtain ⟨P, hP⟩ := hd.nonempty
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and] at hP
    exact ⟨P, hP.1.1, hP.1.2, hP.2⟩
  have hΦ : ∀ (u : ℝ) i, ContDiff ℝ ∞ fun t => dualShift (u • P) (L i t) := fun u i =>
    (L.contDiff_dualShift i P).comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
  have hcoord : ∀ (u : ℝ) i t c, deriv (fun r => dualShift (u • P) (L i r)) t c =
      deriv (fun r => dualShift (u • P) (L i r) c) t := fun u i t c =>
    deriv_euclidean_apply ((hΦ u i).differentiable (by simp) t) c
  have hd0 : ∀ (u : ℝ) i t, deriv (fun r => dualShift (u • P) (L i r)) t 0 =
      deriv (L i) t 0 + 2 * recentre (L i t 1) (u • P) 2 * deriv (L i) t 1 := fun u i t => by
    rw [hcoord]
    exact (L.hasDerivAt_dualShift_zero (u • P) i t).deriv
  have hd1 : ∀ (u : ℝ) i t, deriv (fun r => dualShift (u • P) (L i r)) t 1 = deriv (L i) t 1 :=
    fun u i t => by
      rw [hcoord]
      simpa [dualShift] using (L.hasDerivAt_apply i 1 t).deriv
  have hd2 : ∀ (u : ℝ) i t, deriv (fun r => dualShift (u • P) (L i r)) t 2 =
      L i t 1 * (deriv (L i) t 0 + 2 * recentre (L i t 1) (u • P) 2 * deriv (L i) t 1) := by
    intro u i t
    have hy := L.hasDerivAt_apply i 1 t
    have h : HasDerivAt (fun r => L i r 2 + (u • P) 2 * L i r 1 ^ 2 +
        2 * (u • P) 3 * L i r 1 ^ 3 + 3 * (u • P) 4 * L i r 1 ^ 4 +
        4 * (u • P) 5 * L i r 1 ^ 5 - (u • P) 0)
        (L i t 1 * (deriv (L i) t 0 +
          2 * recentre (L i t 1) (u • P) 2 * deriv (L i) t 1)) t := by
      refine ((((((L.hasDerivAt_apply i 2 t).add ((hy.pow 2).const_mul ((u • P) 2))).add
        ((hy.pow 3).const_mul (2 * (u • P) 3))).add ((hy.pow 4).const_mul (3 * (u • P) 4))).add
        ((hy.pow 5).const_mul (4 * (u • P) 5))).sub_const ((u • P) 0)).congr_deriv ?_
      rw [hleg]
      simp [recentre]
      ring
    rw [hcoord, ← h.deriv]
    congr 1
    funext r
    simp [dualShift, polyVal, polyVal']
    ring
  have hinj : ∀ (u : ℝ) i j s t, dualShift (u • P) (L i s) = dualShift (u • P) (L j t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t h
    have h1 : L i s 1 = L j t 1 := by
      simpa [dualShift] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [dualShift, h1] at h0 h2
    exact L.injective (PiLp.ext fun c => by fin_cases c <;> assumption)
  have hne : ∀ (u : ℝ) i t, deriv (fun r => dualShift (u • P) (L i r)) t ≠ 0 := by
    intro u i t h
    have e1 : deriv (L i) t 1 = 0 := by
      rw [← hd1 u, h]
      rfl
    have e0 : deriv (L i) t 0 = 0 := by
      have := hd0 u i t
      rw [h, e1] at this
      simpa using this.symm
    exact L.deriv_ne_zero i t (PiLp.ext fun c => by
      fin_cases c
      · exact e0
      · exact e1
      · simpa [e0] using hleg i t)
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (fun i t => dualShift (u • P) (L i t)) (hΦ u)
      (fun i t => by simp only [L.periodic i t]) (hne u) (hinj u)
  have hF : ∀ u i, F u i = fun t => dualShift (u • P) (L i t) := fun _ _ => rfl
  refine ⟨F, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hF] using L.contDiff_dualShift i P
  · refine Knot.Link.ext fun i t => ?_
    rw [hF]
    ext c
    fin_cases c <;> simp [dualShift, polyVal, polyVal']
  · intro u i t
    rw [hF, hd2, hd0]
    simp [dualShift]
  · intro i t h1 h2
    simp only [hF, one_smul] at h1 h2
    have hd0' : (fun r => deriv (fun r => dualShift P (L i r)) r 0) = fun r => deriv (L i) r 0 +
        2 * recentre (L i r 1) P 2 * deriv (L i) r 1 := funext fun r => by
      have := hd0 1 i r
      rwa [one_smul] at this
    rw [congrFun hd0' t] at h1
    rw [hd0'] at h2
    have hy := L.hasDerivAt_apply i 1 t
    have h3 : HasDerivAt (fun r => deriv (L i) r 0 + 2 * recentre (L i r 1) P 2 * deriv (L i) r 1)
        (deriv (fun r => deriv (L i) r 0) t + 6 * recentre (L i t 1) P 3 * deriv (L i) t 1 ^ 2 +
          2 * recentre (L i t 1) P 2 * deriv (fun r => deriv (L i) r 1) t) t := by
      refine ((L.hasDerivAt_deriv_apply i 0 t).add (((((hasDerivAt_const t (P 2)).add
        (hy.const_mul (3 * P 3))).add ((hy.pow 2).const_mul (6 * P 4))).add
        ((hy.pow 3).const_mul (10 * P 5))).const_mul 2 |>.mul
          (L.hasDerivAt_deriv_apply i 1 t))).congr_deriv ?_
      simp [recentre]
      ring
    rw [h3.deriv] at h2
    have hb : deriv (L i) t 1 ≠ 0 := by
      intro h0
      exact deriv_apply_one_ne_zero hleg (by rw [h0, mul_zero, add_zero] at h1; exact h1) h0
    set q := recentre (L i t 1) P with hq
    refine hPa i ![t, q 0, q 1, q 4, q 5] hb ?_
    simp only [fa, Matrix.cons_val_zero]
    rw [← recentre_neg_recentre (L i t 1) P, ← hq]
    congr 1
    have e2 : -deriv (L i) t 0 / (2 * deriv (L i) t 1) = q 2 := by
      rw [show deriv (L i) t 0 = -(2 * q 2 * deriv (L i) t 1) from add_eq_zero_iff_eq_neg.1 h1]
      field_simp
    funext k
    fin_cases k <;> simp [e2]
    rw [show deriv (fun r => deriv (L i) r 0) t =
      -(6 * q 3 * deriv (L i) t 1 ^ 2) - 2 * q 2 * deriv (fun r => deriv (L i) r 1) t by linarith]
    field_simp
    ring
  · intro i j s t hx hz hsp ha
    simp only [hF, one_smul] at hx hz ha
    have ha' := hd0 1 i s
    rw [one_smul, ha] at ha'
    have hh : L j t 1 - L i s 1 ≠ 0 := by
      intro h0
      refine hsp (hinj 1 i j s t ?_)
      rw [one_smul]
      ext c
      fin_cases c
      · exact hx
      · simp [dualShift]
        exact le_antisymm (sub_nonneg.1 h0.ge) (sub_nonpos.1 h0.le)
      · exact hz
    have hb : deriv (L i) s 1 ≠ 0 := by
      intro h0
      exact deriv_apply_one_ne_zero hleg (by rw [h0, mul_zero, add_zero] at ha'; exact ha'.symm) h0
    set q := recentre (L i s 1) P with hq
    simp [dualShift] at hx hz
    refine hPb (i, j) ![s, t, q 0, q 1, q 5] ⟨hb, hh⟩ ?_
    simp only [fb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← recentre_neg_recentre (L i s 1) P, ← hq]
    congr 1
    have e2 : -deriv (L i) s 0 / (2 * deriv (L i) s 1) = q 2 := by
      rw [show deriv (L i) s 0 = -(2 * q 2 * deriv (L i) s 1) from add_eq_zero_iff_eq_neg.1
          ha'.symm]
      field_simp
    have eA : L i s 0 - L j t 0 = 2 * q 2 * (L j t 1 - L i s 1) +
        3 * q 3 * (L j t 1 - L i s 1) ^ 2 + 4 * q 4 * (L j t 1 - L i s 1) ^ 3 +
        5 * q 5 * (L j t 1 - L i s 1) ^ 4 := by
      simp [hq, recentre, polyVal'] at hx ⊢
      linear_combination hx
    have eR : L j t 1 * (L i s 0 - L j t 0) - (L i s 2 - L j t 2) =
        q 2 * (L j t 1 - L i s 1) ^ 2 + q 3 * (L j t 1 - L i s 1) ^ 3 +
        q 4 * (L j t 1 - L i s 1) ^ 4 + q 5 * (L j t 1 - L i s 1) ^ 5 := by
      simp [hq, recentre, polyVal, polyVal'] at hx hz ⊢
      linear_combination L j t 1 * hx - hz
    simp only [Matrix.cons_val]
    rw [e2, (cusp_coefficients hh eA eR).1, (cusp_coefficients hh eA eR).2]
    funext k
    fin_cases k <;> rfl
  · intro i j k s t u hx hz hx' hz'
    simp only [hF, one_smul] at hx hz hx' hz'
    by_contra hcon
    rw [not_or, not_or] at hcon
    have hy : ∀ {a b : Fin n} {v w : ℝ}, dualShift P (L a v) 0 = dualShift P (L b w) 0 →
        dualShift P (L a v) 2 = dualShift P (L b w) 2 → ¬ SameParam a b v w →
        L b w 1 - L a v 1 ≠ 0 := by
      intro a b v w e0 e2 hne' h0
      refine hne' (hinj 1 a b v w ?_)
      rw [one_smul]
      ext c
      fin_cases c
      · exact e0
      · simp [dualShift]
        exact le_antisymm (sub_nonneg.1 h0.ge) (sub_nonpos.1 h0.le)
      · exact e2
    have hh := hy hx hz hcon.1
    have hk := hy (hx.trans hx') (hz.trans hz') hcon.2.2
    have hm := hy hx' hz' hcon.2.1
    set q := recentre (L i s 1) P with hq
    have hm' : L k u 1 - L i s 1 - (L j t 1 - L i s 1) ≠ 0 := by
      rwa [sub_sub_sub_cancel_right]
    refine hPc (i, j, k) ![s, t, u, q 0, q 1] ⟨hh, hk, hm'⟩ ?_
    have hX := hx.trans hx'
    have hZ := hz.trans hz'
    simp [dualShift] at hx hz hX hZ
    simp only [fc, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← recentre_neg_recentre (L i s 1) P, ← hq]
    congr 1
    have ea : ∀ (w : Fin n) (r : ℝ), L w r 1 - L i s 1 ≠ 0 →
        L i s 0 + polyVal' P (L i s 1) = L w r 0 + polyVal' P (L w r 1) →
        L i s 2 + L i s 1 * polyVal' P (L i s 1) - polyVal P (L i s 1) =
          L w r 2 + L w r 1 * polyVal' P (L w r 1) - polyVal P (L w r 1) →
        (L w r 1 * (L i s 0 - L w r 0) - (L i s 2 - L w r 2)) / (L w r 1 - L i s 1) ^ 2 =
            q 2 + q 3 * (L w r 1 - L i s 1) + q 4 * (L w r 1 - L i s 1) ^ 2 +
              q 5 * (L w r 1 - L i s 1) ^ 3 ∧
        (L i s 0 - L w r 0 - 2 * (L w r 1 - L i s 1) *
            (q 2 + q 3 * (L w r 1 - L i s 1) + q 4 * (L w r 1 - L i s 1) ^ 2 +
              q 5 * (L w r 1 - L i s 1) ^ 3)) / (L w r 1 - L i s 1) ^ 2 =
            q 3 + 2 * q 4 * (L w r 1 - L i s 1) + 3 * q 5 * (L w r 1 - L i s 1) ^ 2 := by
      intro w r hd e0 e2
      constructor <;> rw [div_eq_iff (pow_ne_zero 2 hd)] <;>
        simp [hq, recentre, polyVal, polyVal'] at e0 e2 ⊢
      · linear_combination L w r 1 * e0 - e2
      · linear_combination e0
    obtain ⟨e1, e1'⟩ := ea j t hh hx hz
    obtain ⟨e2, e2'⟩ := ea k u hk hX hZ
    simp only [Matrix.cons_val]
    rw [e1, e1', e2, e2', (cubic_coefficients _ _ _ _ hm').1, (cubic_coefficients _ _ _ _ hm').2]
    funext l
    fin_cases l <;> simp <;> ring

end Knot.Link
