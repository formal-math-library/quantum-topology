/-
Full twists of the solid torus in a collar of a level disc.
-/
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Twisting a link in the solid torus

The solid torus is `D × ℝ` with the heights taken modulo `1`.  The twist turns every level disc
about its centre, by `N` full turns between the heights `l + δ` and `l + 2 δ` for each integer
`l`, and by whole turns elsewhere.  A link of the open solid torus is given by lifts of its
components to `D × ℝ`; twisting or rotating the lifts gives again a link.

## Main definitions

* `FloerLinks.GrigsbyNi.Seam.twist`: the twist.
* `FloerLinks.GrigsbyNi.Seam.IsTubeLift`: curves in `D × ℝ` lift a link.

## Main results

* `FloerLinks.GrigsbyNi.Seam.IsTubeLift.exists_twisted`: the twisted link.
-/

open Knot Set
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

/-- The number of turns at the height `h`: it climbs by one between `l + δ` and `l + 2 δ`. -/
def stair (δ h : ℝ) : ℝ := ⌊h⌋ + Real.smoothTransition ((Int.fract h - δ) / δ)

/-- Over a whole number the staircase rises by that number. -/
theorem stair_add_int (δ h : ℝ) (k : ℤ) : stair δ (h + k) = stair δ h + k := by
  rw [stair, stair, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

variable {δ : ℝ}

/-- The number of turns is `l` from `l - (1 - 2 δ)` to `l + δ`. -/
theorem stair_eq (hδ : 0 < δ) {h : ℝ} {l : ℤ} (h1 : (l : ℝ) - 1 + 2 * δ ≤ h) (h2 : h ≤ l + δ)
    (hδ' : 2 * δ < 1) : stair δ h = l := by
  rcases lt_or_ge h l with hl | hl
  · have hf : ⌊h⌋ = l - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [stair, Int.fract, hf, Real.smoothTransition.one_of_one_le]
    · push_cast
      ring
    · rw [le_div_iff₀ hδ]
      push_cast
      linarith
  · have hf : ⌊h⌋ = l := Int.floor_eq_iff.2 ⟨hl, by linarith⟩
    rw [stair, Int.fract, hf, Real.smoothTransition.zero_of_nonpos, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

/-- The staircase is smooth. -/
theorem contDiff_stair (hδ : 0 < δ) (hδ' : 2 * δ < 1) : ContDiff ℝ ∞ (stair δ) := by
  refine contDiff_iff_contDiffAt.2 fun h => ?_
  rcases eq_or_ne (Int.fract h) 0 with hf | hf
  · have hh : h = (⌊h⌋ : ℝ) := by linarith [Int.self_sub_floor h]
    refine (contDiffAt_const (c := (⌊h⌋ : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show h - (1 - 2 * δ) < h by linarith)
      (show h < h + δ by linarith)] with x hx
    exact stair_eq hδ (by linarith [hx.1]) (by linarith [hx.2]) hδ'
  · have hpos : 0 < Int.fract h := (Int.fract_nonneg h).lt_of_ne hf.symm
    have hsm : ContDiff ℝ ∞ fun x : ℝ =>
        (⌊h⌋ : ℝ) + Real.smoothTransition ((x - ⌊h⌋ - δ) / δ) :=
      contDiff_const.add (Real.smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const δ))
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (⌊h⌋ : ℝ) < h by linarith [Int.self_sub_floor h])
      (Int.lt_floor_add_one h)] with x hx
    have hx' : ⌊x⌋ = ⌊h⌋ := Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩
    simp [stair, Int.fract, hx']

/-- The rotation of every level disc by the angle `θ`. -/
def rotate (θ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (Complex.exp ((θ : ℂ) * Complex.I) * p.1, p.2)

/-- `N` full twists of the solid torus in the collars `(l + δ, l + 2 δ)`. -/
def twist (N : ℤ) (δ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  rotate (2 * Real.pi * N * stair δ p.2) p

/-- A rotation keeps the distance from the centre. -/
theorem norm_rotate (θ : ℝ) (p : ℂ × ℝ) : ‖(rotate θ p).1‖ = ‖p.1‖ := by
  simp [rotate, Complex.norm_exp_ofReal_mul_I]

/-- Rotations compose by adding their angles. -/
theorem rotate_rotate (θ θ' : ℝ) (p : ℂ × ℝ) : rotate θ (rotate θ' p) = rotate (θ + θ') p := by
  simp only [rotate, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [mul_assoc]

/-- The rotation by zero does nothing. -/
theorem rotate_zero (p : ℂ × ℝ) : rotate 0 p = p := by simp [rotate]

/-- The rotation by whole turns does nothing. -/
theorem rotate_two_pi_mul (k : ℤ) (p : ℂ × ℝ) : rotate (2 * Real.pi * k) p = p := by
  have h : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  simp only [rotate, h, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Rotations are smooth in the angle and the point. -/
theorem contDiff_rotate : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => rotate x.1 x.2 :=
  (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).mul
      (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)

/-- A twist keeps the distance from the centre. -/
theorem norm_twist (N : ℤ) (δ : ℝ) (p : ℂ × ℝ) : ‖(twist N δ p).1‖ = ‖p.1‖ := norm_rotate _ _

/-- Twists compose by adding their numbers of turns. -/
theorem twist_twist (N M : ℤ) (δ : ℝ) (p : ℂ × ℝ) :
    twist N δ (twist M δ p) = twist (N + M) δ p := by
  rw [twist, twist, rotate_rotate, twist]
  congr 1
  simp only [rotate]
  push_cast
  ring

/-- No twist does nothing. -/
theorem twist_zero (δ : ℝ) (p : ℂ × ℝ) : twist 0 δ p = p := by simp [twist, rotate_zero]

/-- A twist is smooth. -/
theorem contDiff_twist (hδ : 0 < δ) (hδ' : 2 * δ < 1) (N : ℤ) :
    ContDiff ℝ ∞ (twist N δ) :=
  contDiff_rotate.comp ((contDiff_const.mul ((contDiff_stair hδ hδ').comp contDiff_snd)).prodMk
    contDiff_id)

/-- The twist respects the identification of the heights modulo `1`. -/
theorem twist_fst_eq (N : ℤ) {p q : ℂ × ℝ} (h1 : p.1 = q.1) {k : ℤ} (h2 : p.2 = q.2 + k) :
    (twist N δ p).1 = (twist N δ q).1 := by
  have h : 2 * Real.pi * N * stair δ p.2 =
      2 * Real.pi * N * stair δ q.2 + 2 * Real.pi * ((N * k : ℤ) : ℝ) := by
    rw [h2, stair_add_int]
    push_cast
    ring
  have hp : p = (q.1, q.2 + k) := Prod.ext h1 h2
  rw [twist, h, ← rotate_rotate, rotate_two_pi_mul, twist, hp]
  rfl

variable {m : ℕ}

/-- Curves in `D × ℝ` that lift the components of a link of the solid torus. -/
structure IsTubeLift (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (e : Fin m → ℝ → ℂ × ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (e j)
  norm_lt : ∀ j t, ‖(e j t).1‖ < 1
  apply_eq : ∀ j t, L j t = closureMap (e j t)

namespace IsTubeLift

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {e : Fin m → ℝ → ℂ × ℝ}

/-- A lifted link lies in the thickened annulus. -/
theorem isAnnular (h : IsTubeLift L e) : L.IsAnnular := fun j t => by
  rw [h.apply_eq]
  exact closureMap_mem_thickenedAnnulus (h.norm_lt j t)

/-- The lifts of a link are immersed. -/
theorem deriv_ne_zero (h : IsTubeLift L e) (j : Fin m) (t : ℝ) : deriv (e j) t ≠ 0 := by
  intro h0
  refine L.deriv_ne_zero j t ?_
  have he := ((h.contDiff j).differentiable (by simp) t).hasDerivAt
  rw [h0] at he
  have := ((contDiff_closureMap.differentiable (by simp) (e j t)).hasFDerivAt.comp_hasDerivAt t he)
  rw [map_zero] at this
  rw [show L j = fun x => closureMap (e j x) from funext (h.apply_eq j)]
  exact this.deriv

/-- The lift returns after a period, up to a whole height. -/
theorem exists_add_period (h : IsTubeLift L e) (j : Fin m) (t : ℝ) :
    (e j (t + 2 * Real.pi)).1 = (e j t).1 ∧
      ∃ k : ℤ, (e j (t + 2 * Real.pi)).2 = (e j t).2 + k :=
  (closureMap_eq_iff (h.norm_lt j _) (h.norm_lt j t)).1
    (by rw [← h.apply_eq, ← h.apply_eq, L.periodic j t])

/-- **The lifts followed by a motion of the solid torus lift a link.** -/
theorem exists_map (h : IsTubeLift L e) {φ ψ : ℂ × ℝ → ℂ × ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψφ : ∀ p, ψ (φ p) = p) (hnorm : ∀ p, ‖(φ p).1‖ = ‖p.1‖)
    (hsnd : ∀ p, (φ p).2 = p.2)
    (hfst : ∀ (p q : ℂ × ℝ) (k : ℤ), p.1 = q.1 → p.2 = q.2 + k → (φ p).1 = (φ q).1)
    (hfst' : ∀ (p q : ℂ × ℝ) (k : ℤ), p.1 = q.1 → p.2 = q.2 + k → (ψ p).1 = (ψ q).1) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, IsTubeLift L' fun j t => φ (e j t) := by
  have hlt : ∀ j t, ‖(φ (e j t)).1‖ < 1 := fun j t => (hnorm _).trans_lt (h.norm_lt j t)
  refine ⟨Link.ofContDiff (fun j t => closureMap (φ (e j t)))
    (fun j => contDiff_closureMap.comp (hφ.comp (h.contDiff j))) (fun j t => ?_) (fun j t => ?_)
    (fun i j s t hst => ?_), fun j => hφ.comp (h.contDiff j), hlt, fun j t => rfl⟩
  · obtain ⟨h1, k, hk⟩ := h.exists_add_period j t
    exact (closureMap_eq_iff (hlt j _) (hlt j t)).2
      ⟨hfst _ _ k h1 hk, k, by rw [hsnd, hsnd, hk]⟩
  · refine deriv_closureMap_comp_ne_zero ((hφ.comp (h.contDiff j)).differentiable (by simp) t)
      (hlt j t) fun h0 => h.deriv_ne_zero j t ?_
    have hd : HasDerivAt (fun x => φ (e j x)) (deriv (fun x => φ (e j x)) t) t :=
      ((hφ.comp (h.contDiff j)).differentiable (by simp) t).hasDerivAt
    rw [h0] at hd
    have := (hψ.differentiable (by simp) (φ (e j t))).hasFDerivAt.comp_hasDerivAt t hd
    rw [map_zero] at this
    have he : ψ ∘ (fun x => φ (e j x)) = e j := funext fun x => hψφ _
    rw [he] at this
    exact this.deriv
  · obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff (hlt i s) (hlt j t)).1 hst
    refine L.injective ?_
    rw [h.apply_eq, h.apply_eq]
    refine (closureMap_eq_iff (h.norm_lt i s) (h.norm_lt j t)).2 ⟨?_, k, by rwa [hsnd, hsnd] at hk⟩
    have := hfst' _ _ k h1 hk
    rwa [hψφ, hψφ] at this

/-- **The twisted link.** -/
theorem exists_twisted (h : IsTubeLift L e) (hδ : 0 < δ) (hδ' : 2 * δ < 1) (N : ℤ) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsTubeLift L' fun j t => twist N δ (e j t) :=
  h.exists_map (contDiff_twist hδ hδ' N) (contDiff_twist hδ hδ' (-N))
    (fun p => by rw [twist_twist, neg_add_cancel, twist_zero]) (norm_twist N δ) (fun _ => rfl)
    (fun _ _ _ h1 h2 => twist_fst_eq N h1 h2) fun _ _ _ h1 h2 => twist_fst_eq (-N) h1 h2

end IsTubeLift

end FloerLinks.GrigsbyNi.Seam
