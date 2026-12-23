/-
The group of a cable contains a root of a longitude times a power of the meridian; the figure-eight
knot group does not.
-/
import Canon.Knot.Cable
import Canon.Knot.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosedBraidTubeMeridian
import Canon.Lemmas.Braid.FigureEightLongitude
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.FigureEightPeripheral
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.Sphere
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The figure-eight knot is not a cable

A curve of type `(p, q)` on the boundary torus of a tube of a knot `J` can be pushed, off itself,
towards the core of the tube, where it becomes the core run through `q` times.  So in the group of
a `(p, q)`-cable some longitude `ℓ μ ^ e` is a `q`-th power.  The group of the figure-eight knot
has a parabolic representation over the ring `ℤ[ω]`, `ω² + ω + 1 = 0`, in which the meridian is
`(1 1; 0 1)` and the longitude is `-(1 c; 0 1)` with `c = 2 + 4 ω`; the product `ℓ μ ^ e` is then
a `q`-th power only for `q = ±1`.

* `Knot.IsCable.exists_zpow_eq_longitude_mul`: the root in the group of a cable.
* `Knot.IsIteratedCable.exists_isCable`: an iterated cable is a cable with `|q| > 1` of a knot.
* `Knot.not_isCable_figureEight`: the figure-eight knot is not a cable with `|q| > 1`.
-/

open scoped Manifold
open Metric unitInterval FundamentalGroup

namespace Knot

variable {J C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Near a curve of type `(p, q)` on the boundary torus of a tube, the parallel curves of a
slightly smaller radius lie in any tube of the curve. -/
theorem Tube.IsTorusCurve.exists_radius {T : Tube J} {p q : ℤ} (h : T.IsTorusCurve p q C)
    (T' : Tube C) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ρ ∈ Set.Icc r 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      T 0 (q * (2 * Real.pi * s),
        (ρ : ℂ) * Complex.exp (p * (2 * Real.pi * s) * Complex.I)) ∈ Set.range (T' 0) := by
  let G : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    T 0 (q * (2 * Real.pi * z.2),
      (z.1 : ℂ) * Complex.exp (p * (2 * Real.pi * z.2) * Complex.I))
  have hG : Continuous G := (T.contMDiff 0).continuous.comp (by fun_prop)
  have hU : IsOpen (G ⁻¹' Set.range (T' 0)) := (T'.isOpenMap 0).isOpen_range.preimage hG
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G (1, s) ∈ Set.range (T' 0) := by
    intro s _
    refine ⟨(2 * Real.pi * s, 0), ?_⟩
    rw [T'.core, h]
    simp [G]
  have h2 : ∀ᶠ ρ in nhds (1 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1, G (ρ, s) ∈ Set.range (T' 0) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => hU.mem_nhds (h1 s hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨max (1 / 2) (1 - δ / 2), lt_of_lt_of_le one_half_pos (le_max_left _ _),
    max_lt one_half_lt_one (by linarith), fun ρ hρ => hball ?_⟩
  have hρ' : 1 - δ / 2 ≤ ρ := le_trans (le_max_right _ _) hρ.1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [hρ.2]⟩

/-- In the group of the curve of type `(p, q)` on the boundary torus of a tube, the parallel times
some power of the meridian, for any tube of the curve, is a `q`-th power: pushed towards the core,
the curve becomes the core run through `q` times. -/
theorem Tube.IsTorusCurve.exists_zpow_eq {T : Tube J} {p q : ℤ} (h : T.IsTorusCurve p q C)
    (T' : Tube C) :
    ∃ (g : FundamentalGroup C.complement (T'.basePoint 0)) (e : ℤ),
      g ^ q = T'.parallelClass 0 * T'.meridianClass 0 ^ e := by
  obtain ⟨r, hr0, hr1, hr⟩ := h.exists_radius T'
  let G : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    T 0 (q * (2 * Real.pi * z.2),
      (z.1 : ℂ) * Complex.exp (p * (2 * Real.pi * z.2) * Complex.I))
  have hG : Continuous G := (T.contMDiff 0).continuous.comp (by fun_prop)
  have hper : ∀ ρ : ℝ, G (ρ, 1) = G (ρ, 0) := by
    intro ρ
    have h1 : Complex.exp ((p : ℂ) * (2 * Real.pi * ((1 : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I p]
      congr 1
      push_cast
      ring
    have h3 : Function.Periodic (fun t : ℝ => T 0 (t, (ρ : ℂ))) (2 * Real.pi) :=
      fun t => T.periodic 0 t (ρ : ℂ)
    have h2 := (h3.int_mul q) 0
    simp only [zero_add] at h2
    simp only [G]
    rw [h1]
    simpa using h2
  -- points of the tube of `J` off its boundary torus are off the curve
  have hoff : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 → T 0 (t, w) ∈ C.complement := by
    intro t w hw
    rw [Link.mem_complement]
    intro i u hu
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h u] at hu
    rw [← (T.injective hu).2.1, Complex.norm_exp_ofReal_mul_I] at hw
    exact lt_irrefl _ hw
  have hGoff : ∀ ρ s : ℝ, |ρ| < 1 → G (ρ, s) ∈ C.complement := by
    intro ρ s hρ
    refine hoff _ _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (p : ℂ) * (2 * Real.pi * (s : ℂ)) * Complex.I =
        ((p * (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ
  -- the loop of radius `r`
  let y : C.complement := ⟨G (r, 0), hGoff _ _ (by rwa [abs_of_pos hr0])⟩
  let c : Path y y :=
    { toFun := fun s => ⟨G (r, s), hGoff _ _ (by rwa [abs_of_pos hr0])⟩
      continuous_toFun := Continuous.subtype_mk (hG.comp (by fun_prop)) _
      source' := rfl
      target' := Subtype.ext (hper r) }
  -- it follows the curve inside the tube of the curve
  have hyT : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Set.range (T' 0) :=
    hr r ⟨le_rfl, hr1.le⟩ 0 ⟨le_rfl, zero_le_one⟩
  let H : C(I × I, Set.range (T' 0)) :=
    ⟨fun z => ⟨G (1 - z.1 * (1 - r), z.2),
        hr _ ⟨by nlinarith [z.1.2.1, z.1.2.2], by nlinarith [z.1.2.1, z.1.2.2]⟩ _ z.2.2⟩,
      Continuous.subtype_mk (hG.comp (by fun_prop)) _⟩
  obtain ⟨γ, -, hγ⟩ := T'.exists_path_forall_transport_eq_zpow 0 hyT
  obtain ⟨e, he⟩ := hγ c H ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (by simp)
    (fun ρ => Subtype.ext (hper _).symm)
    (fun s => by
      show G (1 - ((0 : I) : ℝ) * (1 - r), s) = C 0 (2 * Real.pi * s)
      rw [h]
      simp [G])
    (fun s => by
      show G (1 - ((1 : I) : ℝ) * (1 - r), s) = G (r, s)
      simp)
  -- the core of the tube of `J`, run through `q` times
  let F : ℝ × ℝ → C.complement := fun x =>
    ⟨T 0 (2 * Real.pi * x.1, 0), hoff _ _ (by simp)⟩
  have hF : Continuous F :=
    Continuous.subtype_mk ((T.contMDiff 0).continuous.comp (by fun_prop)) _
  have hF₁ : ∀ u v, F (u + 1, v) = F (u, v) := fun u v => by
    apply Subtype.ext
    show T 0 (2 * Real.pi * (u + 1), 0) = T 0 (2 * Real.pi * u, 0)
    rw [mul_add, mul_one, T.periodic]
  have hF₂ : ∀ u v, F (u, v + 1) = F (u, v) := fun _ _ => rfl
  let y₀ : C.complement := F (0, 0)
  let cq : Path y₀ y₀ := gridLoop hF hF₁ hF₂ rfl q 0
  let K : C(I × I, C.complement) :=
    ⟨fun z => ⟨G (z.1 * r, z.2), hGoff _ _ (by
        rw [abs_of_nonneg (mul_nonneg z.1.2.1 hr0.le)]
        nlinarith [z.1.2.2])⟩,
      Continuous.subtype_mk (hG.comp (by fun_prop)) _⟩
  obtain ⟨δ, hδ⟩ := exists_path_of_freeHomotopy K (fun ρ => Subtype.ext (hper _).symm) cq c
    (fun s => by
      apply Subtype.ext
      rw [gridLoop_apply]
      show T 0 (2 * Real.pi * ((0 : ℝ) + s * q), 0) = G (((0 : I) : ℝ) * r, s)
      simp [G]
      congr 2
      ring)
    (fun s => by
      apply Subtype.ext
      show G (r, s) = G (((1 : I) : ℝ) * r, s)
      simp)
  have hpow := gridLoop_eq_zpow_mul_zpow hF hF₁ hF₂ (x := (0, 0)) (y := y₀) rfl q 0
  rw [zpow_zero, mul_one] at hpow
  refine ⟨fundamentalGroupMulEquivOfPath γ (fundamentalGroupMulEquivOfPath δ
    (fromPath (Path.Homotopic.Quotient.mk (gridLoop hF hF₁ hF₂ (rfl : F (0, 0) = y₀) 1 0)))),
    e, ?_⟩
  rw [← map_zpow, ← map_zpow, ← hpow, hδ, he]

/-- In the group of a `(p, q)`-cable, for every peripheral pair `(μ, ℓ)`, some `ℓ μ ^ e` is a
`q`-th power. -/
theorem IsCable.exists_zpow_eq_longitude_mul {p q : ℤ} (h : IsCable p q J C) {x : C.complement}
    {μ ℓ : FundamentalGroup C.complement x} (hp : IsPeripheralPair C μ ℓ) :
    ∃ (g : FundamentalGroup C.complement x) (e : ℤ), g ^ q = ℓ * μ ^ e := by
  obtain ⟨T, -, -, C', hC', hiso⟩ := h
  obtain ⟨T', hz, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere C' isOpen_univ (Set.subset_univ _)
  have hp' : IsPeripheralPair C' (T'.meridianClass 0) (T'.parallelClass 0) :=
    ⟨T', hz, ho, Path.refl _, fundamentalGroupMulEquivOfPath_refl _,
      fundamentalGroupMulEquivOfPath_refl _⟩
  obtain ⟨g, e, hg⟩ := hC'.exists_zpow_eq T'
  obtain ⟨f, hμ, hℓ⟩ := hiso.symm.exists_mulEquiv_of_isPeripheralPair hp' hp
  exact ⟨f g, e, by rw [← map_zpow, hg, map_mul, map_zpow, hμ, hℓ]⟩

/-- The last cabling of an iterated cable: it is a cable, with `|q| > 1`, of some knot. -/
theorem IsIteratedCable.exists_isCable {l : List (ℤ × ℤ)} (h : IsIteratedCable l J C) :
    ∃ (p q : ℤ) (J' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      1 < |q| ∧ IsCable p q J' C := by
  obtain ⟨hne, hq, hc⟩ := h
  induction l generalizing J with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    obtain ⟨J₁, hJ₁, hl⟩ := hc
    cases l with
    | nil =>
      obtain rfl : C = J₁ := hl
      exact ⟨a.1, a.2, J, hq a List.mem_cons_self, hJ₁⟩
    | cons b l =>
      exact ih (List.cons_ne_nil _ _) (fun c hc' => hq c (List.mem_cons_of_mem _ hc')) hl

/-! ### The parabolic representation of the figure-eight knot group -/

namespace FigureEightParabolic

open Matrix (SpecialLinearGroup)

/-- The image of the Artin relators of the figure-eight word under the parabolic
representation is trivial, and the longitude goes to `-(1 c; 0 1)`, `c = 2 + 4 ω`. -/
theorem exists_hom :
    ∃ ρ : PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord)) →*
        SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-1) (-1)),
      (ρ (PresentedGroup.of 0) : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))) =
          !![1, 1; 0, 1] ∧
        (ρ Braid.figureEightLongitude : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))) =
          !![-1, ⟨-2, -4⟩; 0, -1] := by
  let f : Fin 3 → SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-1) (-1)) :=
    ![⟨!![1, 1; 0, 1], by decide⟩,
      ⟨!![⟨1, -1⟩, ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 1⟩], by decide⟩,
      ⟨!![1, 0; ⟨0, -1⟩, 1], by decide⟩]
  have hf : ∀ r ∈ Set.range (Braid.artinRelator Braid.figureEightWord),
      FreeGroup.lift f r = 1 := by
    rintro r ⟨k, rfl⟩
    revert k
    decide +kernel
  refine ⟨PresentedGroup.toGroup hf, ?_, ?_⟩
  · rw [PresentedGroup.toGroup.of]; rfl
  · simp only [Braid.figureEightLongitude, map_mul, map_inv, PresentedGroup.toGroup.of, f]
    decide +kernel

/-- An element of `SL₂` over `ℤ[ω]` with the power `-(1 d; 0 1)`, where the `ω`-coefficient of
`d` is `±4`, is that element to the power `±1`. -/
theorem natAbs_eq_one_of_pow {n : ℕ}
    {X : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))}
    {d : QuadraticAlgebra ℤ (-1) (-1)} (hd : d.im = 4 ∨ d.im = -4)
    (hX : (X : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))) ^ n = !![-1, d; 0, -1]) :
    n = 1 := by
  set M : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) (-1)) := X.1
  have hcomm : M * !![-1, d; 0, -1] = !![-1, d; 0, -1] * M := by
    rw [← hX]; exact (Commute.self_pow M n).eq
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  -- a triangular matrix with both diagonal entries equal
  have hd0 : d.im ≠ 0 := by omega
  have hnorm : 0 < d.re * d.re - d.re * d.im + d.im * d.im := by
    rcases hd with h | h <;> rw [h] <;> nlinarith [sq_nonneg (2 * d.re - d.im)]
  have hzero : ∀ x : QuadraticAlgebra ℤ (-1) (-1), d * x = 0 → x = 0 := by
    intro x hx
    have hre := congrArg QuadraticAlgebra.re hx
    have him := congrArg QuadraticAlgebra.im hx
    simp at hre him
    have h1 : (d.re * d.re - d.re * d.im + d.im * d.im) * x.re = 0 := by
      linear_combination (d.re - d.im) * hre + d.im * him
    have h2 : (d.re * d.re - d.re * d.im + d.im * d.im) * x.im = 0 := by
      linear_combination (-d.im) * hre + d.re * him
    exact QuadraticAlgebra.ext ((mul_eq_zero.1 h1).resolve_left hnorm.ne')
      ((mul_eq_zero.1 h2).resolve_left hnorm.ne')
  have hc : M 1 0 = 0 := hzero _ h00
  have ha : M 1 1 = M 0 0 :=
    (sub_eq_zero.1 (hzero (M 0 0 - M 1 1) (by linear_combination h01))).symm
  set a := M 0 0 with ha'
  set b := M 0 1 with hb'
  have haa : a * a = 1 := by
    have h := X.2
    rw [Matrix.det_fin_two] at h
    change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at h
    rw [ha, hc] at h
    linear_combination h
  have hM : M = !![a, b; 0, a] := by
    rw [Matrix.eta_fin_two M, hc, ha]
  have hpow : ∀ k : ℕ, M ^ k = !![a ^ k, k * (a ^ (k + 1) * b); 0, a ^ k] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, ih, hM]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      linear_combination (-(a ^ k) * b) * haa
  rw [hpow] at hX
  have e00 : a ^ n = (-1 : QuadraticAlgebra ℤ (-1) (-1)) := by
    simpa using congrFun (congrFun hX 0) 0
  have e01 : (n : QuadraticAlgebra ℤ (-1) (-1)) * (a ^ (n + 1) * b) = d := by
    simpa using congrFun (congrFun hX 0) 1
  -- the power is odd and divides `4`
  have hodd : Odd n := by
    by_contra hn
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 hn
    rw [← two_mul, pow_mul, sq, haa, one_pow] at e00
    exact absurd e00 (by decide)
  have him := congrArg QuadraticAlgebra.im e01
  rw [← nsmul_eq_mul, QuadraticAlgebra.im_smul, nsmul_eq_mul] at him
  have h4 : n ∣ 4 := by
    have : (n : ℤ) ∣ d.im := ⟨_, him.symm⟩
    have h' : (n : ℤ) ∣ 4 := by
      rcases hd with h | h <;> rw [h] at this
      · exact this
      · exact dvd_neg.1 this
    exact_mod_cast h'
  have hle : n ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  interval_cases n <;>
    first
      | rfl
      | exact absurd h4 (by decide)
      | exact absurd hodd (by decide)

/-- No `ℓ μ ^ e` of the figure-eight knot group, for a meridian `μ` and a longitude `ℓ` as in the
Artin presentation, is a proper power. -/
theorem natAbs_eq_one_of_zpow_eq
    {g m l : PresentedGroup (Set.range (Braid.artinRelator Braid.figureEightWord))} {q e : ℤ}
    (hm : m = PresentedGroup.of 0 ∨ m = (PresentedGroup.of 0)⁻¹)
    (hl : l = Braid.figureEightLongitude ∨ l = Braid.figureEightLongitude⁻¹)
    (h : g ^ q = l * m ^ e) : q.natAbs = 1 := by
  obtain ⟨ρ, hA, hL⟩ := exists_hom
  -- the powers of the meridian and the longitude
  obtain ⟨k, hk⟩ : ∃ k : ℤ, m ^ e = PresentedGroup.of 0 ^ k := by
    rcases hm with rfl | rfl
    exacts [⟨e, rfl⟩, ⟨-e, by rw [inv_zpow, _root_.zpow_neg]⟩]
  have hAk : ∀ k : ℤ,
      ((ρ (PresentedGroup.of 0) ^ k : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))) :
          Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))) =
        !![1, (k : QuadraticAlgebra ℤ (-1) (-1)); 0, 1] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ i ih =>
      rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih, hA]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    | pred i ih =>
      rw [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ih, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, hA]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  obtain ⟨d, hd, hr⟩ : ∃ d : (QuadraticAlgebra ℤ (-1) (-1)), (d.im = 4 ∨ d.im = -4) ∧
      (ρ (g ^ q) : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) (-1))) =
        !![-1, d; 0, -1] := by
    rw [h, hk, map_mul, map_zpow, Matrix.SpecialLinearGroup.coe_mul, hAk]
    rcases hl with rfl | rfl
    · refine ⟨⟨-2, -4⟩ - (k : QuadraticAlgebra ℤ (-1) (-1)), by simp, ?_⟩
      rw [hL]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · refine ⟨-⟨-2, -4⟩ - (k : QuadraticAlgebra ℤ (-1) (-1)), by simp, ?_⟩
      rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hL]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  -- replace a negative power by a positive power of the inverse
  rw [map_zpow] at hr
  obtain ⟨N, rfl | rfl⟩ := q.eq_nat_or_neg
  · rw [zpow_natCast, Matrix.SpecialLinearGroup.coe_pow] at hr
    simpa using natAbs_eq_one_of_pow hd hr
  · rw [_root_.zpow_neg, ← inv_zpow, zpow_natCast, Matrix.SpecialLinearGroup.coe_pow] at hr
    simpa using natAbs_eq_one_of_pow hd hr

end FigureEightParabolic

/-- The figure-eight knot is not a `(p, q)`-cable with `|q| > 1` of any knot. -/
theorem not_isCable_figureEight {p q : ℤ} (hq : 1 < |q|) :
    ¬ IsCable p q J figureEight.toSphere := by
  rintro ⟨T, hz, ho, C', hC', hiso'⟩
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hisoL⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  obtain ⟨x, μ, ℓ, Θ, hp, hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  have hcab : IsCable p q J L.toSphere :=
    ⟨T, hz, ho, C', hC', (hisoL.symm.trans hiso).toSphere.trans hiso'⟩
  obtain ⟨g, e, hg⟩ := hcab.exists_zpow_eq_longitude_mul hp
  have h1 := FigureEightParabolic.natAbs_eq_one_of_zpow_eq hμ hℓ (g := Θ g) (q := q) (e := e)
    (by rw [← map_zpow, hg, map_mul, map_zpow])
  rw [Int.abs_eq_natAbs, h1] at hq
  norm_num at hq

end Knot
