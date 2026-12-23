/-
The conjecture of Berest and Samuelson on all knots, as we read and formalise it, fails in Lean
off the roots of unity.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.LongitudeDivisibility
import Canon.Lemmas.FurtherProofs.Refutations.ThetaFunctional
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Refutation

/-!
# The conjecture of Berest and Samuelson on all knots

Conjecture 1 of Berest and Samuelson, *Double affine Hecke algebras and generalized Jones
polynomials*, says that for every knot the double affine Hecke algebra with the parameters `t₁` and
`t₂` keeps the nonsymmetric skein module of the knot complement inside its localisation. Our formalisation of it fails in Lean
for every `A = q` that is not a root of unity.

**The witness** is the torus knot of type `(4, 3)` with the empty link `∅` beside it, and the
operator `T₀` at `t₁ = 1` and any `t₂` other than `1` and `-1`. If `T₀` kept the module, some skein
`u` would satisfy
`((A + A⁻¹) ^ 2 - μ ^ 2) u = (A⁻¹ - A) μ ∅ + A ^ 2 (1, 1)_T ∅ - A ^ (-2) (1, -1)_T ∅`,
for the meridian `μ`. We construct a linear functional `φ` on the skein module under which `μ`
becomes the number `-(A + A⁻¹)`. It sends the left side to zero and the right side to
`(A ^ 2 - A ^ (-2)) φ(∅)`, which is not zero.

**The functional** is read off the coloured Jones polynomials of odd colour. Those of the skeins
beside the knot are sums of powers `A ^ (12 j ^ 2 + b j)` up to a power of the full twist, and the
functional picks out one class of exponents `b` that occurs for the empty link.

## Main results

* `FurtherProofs.exists_meridianFunctional`: the functional.
* `FurtherProofs.denominator_smul_ne`: the skein `u` does not exist.
* `FurtherProofs.not_daha_deformation_all_knots`: **the conjecture, as we read and formalise it, fails in Lean.**
-/

open Skein Skein.QuantumTorus Polynomial ConjectureProofs.DAHA DAHA.RankOne Metric
open scoped Manifold

noncomputable section

namespace FurtherProofs

variable (A : ℂˣ)

/-- The increments of a Gaussian sum along a progression of difference two are, up to constant
factors, the terms of two theta series. -/
theorem exists_gaussianSum_eq {s : ℤ → ℕ → ℂ} (hs : ∀ (c : ℤ) (m : ℕ), s c (m + 1) - s c m =
      (((A ^ 4) ^ (12 * (m : ℤ) ^ 2 + c * m) : ℂˣ) : ℂ)) (r : ℕ) (b : ℤ) :
    ∃ (u v : ℂˣ) (x : ℂ), (fun m => gaussianSum A (2 * b) (2 * m + r)) =
      (u : ℂ) • s (12 * (r + 1) + b) + (v : ℂ) • s (12 * (r + 1) - b) + x • 1 := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ → ℂˣ, ∀ (c : ℤ) (m : ℕ),
      (((-1) ^ (((2 * m + r : ℕ) : ℤ) + 1) * A ^ (12 * (((2 * m + r : ℕ) : ℤ) + 1) ^ 2 +
        2 * c * (((2 * m + r : ℕ) : ℤ) + 1)) : ℂˣ) : ℂ) =
      w c * (((A ^ 4) ^ (12 * (m : ℤ) ^ 2 + (12 * (r + 1) + c) * m) : ℂˣ) : ℂ) := by
    refine ⟨fun c => (-1) ^ ((r : ℤ) + 1) * A ^ (12 * ((r : ℤ) + 1) ^ 2 + 2 * c * (r + 1)),
      fun c m => ?_⟩
    have hsign : (-1 : ℂˣ) ^ (((2 * m + r : ℕ) : ℤ) + 1) = (-1) ^ ((r : ℤ) + 1) := by
      push_cast
      rw [add_assoc, zpow_add, zpow_mul]
      simp
    rw [← Units.val_mul, hsign, ← zpow_natCast A 4, ← zpow_mul, mul_assoc ((-1 : ℂˣ) ^ _),
      ← zpow_add]
    congr 3
    push_cast
    ring
  refine ⟨w b, w (-b), gaussianSum A (2 * b) r - w b * s (12 * (r + 1) + b) 0 -
    w (-b) * s (12 * (r + 1) - b) 0, funext fun m => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  induction m with
  | zero => rw [mul_zero, zero_add]; ring
  | succ m ih =>
    have h := gaussianSum_add_two A (2 * b) (2 * m + r)
    rw [hw b m, sub_eq_add_neg (12 * _), ← neg_mul, ← mul_neg, hw (-b) m, ← sub_eq_add_neg, ← hs,
      ← hs] at h
    rw [show 2 * (m + 1) + r = 2 * m + r + 2 by ring]
    linear_combination h + ih

/-- A linear functional on sequences under which the powers of `A ^ (4 m)` behave as those of
`A⁻¹`, and which is known on the Gaussian sums of the torus knot. -/
theorem exists_gaussianFunctional (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) :
    ∃ (S : Submodule ℂ (ℕ → ℂ)) (θ : (ℕ → ℂ) →ₗ[ℂ] ℂ),
      (∀ f ∈ S, ∀ k : ℤ, (fun m : ℕ => ((A ^ (4 * k * m) : ℂˣ) : ℂ) * f m) ∈ S ∧
        θ (fun m : ℕ => ((A ^ (4 * k * m) : ℂˣ) : ℂ) * f m) = ((A ^ (-k) : ℂˣ) : ℂ) * θ f) ∧
      (∀ (r : ℕ) (b : ℤ), (fun m => gaussianSum A (2 * b) (2 * m + r)) ∈ S ∧
        (¬ (24 : ℤ) ∣ 12 * r + b - 19 → ¬ (24 : ℤ) ∣ 12 * r - b - 19 →
          θ (fun m => gaussianSum A (2 * b) (2 * m + r)) = 0)) ∧
      θ (fun m => gaussianSum A 14 (2 * m + 1)) ≠ 0 := by
  obtain ⟨S, θ, hmul, hsum⟩ := exists_thetaFunctional (q := A ^ 4) (fun n hn h => hA (4 * n)
    (by omega) (by rw [← Units.val_pow_eq_pow_val, pow_mul, h, Units.val_one]))
    (a := 12) (by norm_num) 31 A⁻¹
  -- sequences with the increments of one theta series
  obtain ⟨s, hs⟩ : ∃ s : ℤ → ℕ → ℂ, ∀ c m, s c (m + 1) - s c m =
      (((A ^ 4) ^ (12 * (m : ℤ) ^ 2 + c * m) : ℂˣ) : ℂ) :=
    ⟨fun c m => ∑ i ∈ Finset.range m, (((A ^ 4) ^ (12 * (i : ℤ) ^ 2 + c * i) : ℂˣ) : ℂ),
      fun c m => by dsimp only; rw [Finset.sum_range_succ, add_sub_cancel_left]⟩
  have hone : (1 : ℕ → ℂ) ∈ S ∧ θ 1 = 0 := by
    have h1 := hsum 31 (s 31) (hs 31)
    have h2 := hsum 31 (s 31 + 1) fun m => by simpa using hs 31 m
    refine ⟨by simpa using sub_mem h2.1 h1.1, ?_⟩
    have := h2.2.1 rfl
    rw [map_add, h1.2.1 rfl] at this
    simpa using this
  refine ⟨S, θ, fun f hf k => ?_, fun r b => ?_, ?_⟩
  · have h := hmul f hf k
    simp only [← zpow_natCast A 4, ← zpow_mul, ← mul_assoc, inv_zpow, ← zpow_neg] at h
    exact h
  · obtain ⟨u, v, x, hx⟩ := exists_gaussianSum_eq A hs r b
    rw [hx]
    refine ⟨add_mem (add_mem (S.smul_mem _ (hsum _ _ (hs _)).1) (S.smul_mem _ (hsum _ _ (hs _)).1))
      (S.smul_mem _ hone.1), fun h1 h2 => ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, hone.2, (hsum _ _ (hs _)).2.2 (by omega),
      (hsum _ _ (hs _)).2.2 (by omega)]
    simp
  · obtain ⟨u, v, x, hx⟩ := exists_gaussianSum_eq A hs 1 7
    rw [show (14 : ℤ) = 2 * 7 by norm_num, hx, map_add, map_add, map_smul, map_smul, map_smul,
      hone.2, (hsum _ _ (hs _)).2.1 (by norm_num), (hsum _ _ (hs _)).2.2 (by norm_num)]
    simp

/-- The sequences of values in the sphere of the skeins beside the torus knot lie in every subspace
that contains the Gaussian sums. -/
theorem torusKnotValue_mem {S : Submodule ℂ (ℕ → ℂ)} {r : ℕ}
    (hS : ∀ b : ℤ, (fun m => gaussianSum A (2 * b) (2 * m + r)) ∈ S) (i l : ℕ) :
    (fun m => torusKnotValue A
      ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ i)
      ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ l) (2 * m + r)) ∈ S := by
  set P : Submodule ℂ (QuantumTorus ℂ A detForm) :=
    Submodule.span ℂ (Set.range fun a : ℤ => e A detForm (a, -a)) with hP
  have hmem : ∀ a : ℤ, e A detForm (a, -a) ∈ P := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hmul : P * P ≤ P := by
    rw [hP, Submodule.span_mul_span, Submodule.span_le, Set.mul_subset_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [e_mul_e, Prod.mk_add_mk, show -a + -b = -(a + b) by ring]
    exact P.smul_mem _ (hmem _)
  have hpow : ∀ i : ℕ, ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) :
      QuantumTorus ℂ A detForm) ^ i ∈ P := fun i => by
    induction i with
    | zero =>
      rw [pow_zero, ← e_zero (q := A) (ω := detForm)]
      exact hmem 0
    | succ i ih =>
      rw [pow_succ]
      refine hmul (Submodule.mul_mem_mul ih ?_)
      rw [coe_threaded]
      exact add_mem (hmem 1) (hmem (-1))
  suffices h : ∀ x ∈ P, ∀ y ∈ P, (fun m => torusKnotValue A x y (2 * m + r)) ∈ S by
    simpa using h _ (hpow i) _ (hpow l)
  intro x hx y hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    simp only [torusKnotValue_e]
    have h1 := hS (3 * a + 4 * b + 7)
    have h2 := hS (3 * a + 4 * b - 1)
    rw [show 2 * (3 * a + 4 * b + 7) = b - a + 7 * (a + b) + 14 by ring] at h1
    rw [show 2 * (3 * a + 4 * b - 1) = b - a + 7 * (a + b) - 2 by ring] at h2
    exact S.smul_mem _ (sub_mem (S.smul_mem _ h1) (S.smul_mem _ h2))
  | zero_left y hy => convert S.zero_mem; simp [torusKnotValue]
  | zero_right x hx => convert S.zero_mem; simp [torusKnotValue]
  | add_left x x' y _ _ _ ih ih' =>
    convert add_mem ih ih' using 1
    funext m
    simp [torusKnotValue, add_mul]
  | add_right x y y' _ _ _ ih ih' =>
    convert add_mem ih ih' using 1
    funext m
    simp [torusKnotValue, mul_add]
  | smul_left a x y _ _ ih =>
    convert S.smul_mem a ih using 1
    funext m
    simp [torusKnotValue]
  | smul_right a x y _ _ ih =>
    convert S.smul_mem a ih using 1
    funext m
    simp [torusKnotValue]

/-- The functional on the values in the sphere of the skeins beside the torus knot: it is not zero
on the odd colours of the knot itself, and zero on the even ones. -/
theorem exists_torusKnotFunctional (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) :
    ∃ (S : Submodule ℂ (ℕ → ℂ)) (θ : (ℕ → ℂ) →ₗ[ℂ] ℂ),
      (∀ f ∈ S, ∀ k : ℤ, (fun m : ℕ => ((A ^ (4 * k * m) : ℂˣ) : ℂ) * f m) ∈ S ∧
        θ (fun m : ℕ => ((A ^ (4 * k * m) : ℂˣ) : ℂ) * f m) = ((A ^ (-k) : ℂˣ) : ℂ) * θ f) ∧
      (∀ r i l : ℕ, (fun m => torusKnotValue A
        ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ i)
        ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ l) (2 * m + r)) ∈ S) ∧
      θ (fun m => torusKnotValue A 1 1 (2 * m + 1)) ≠ 0 ∧
      ∀ r : ℕ, r = 0 ∨ r = 2 → θ (fun m => torusKnotValue A 1 1 (2 * m + r)) = 0 := by
  obtain ⟨S, θ, hmul, hgauss, hne⟩ := exists_gaussianFunctional A hA
  have hknot : ∀ r, (fun m => torusKnotValue A 1 1 (2 * m + r)) =
      ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ •
        (((A ^ (2 : ℤ) : ℂˣ) : ℂ) • (fun m => gaussianSum A (2 * 7) (2 * m + r)) -
          ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) • fun m => gaussianSum A (2 * (-1)) (2 * m + r)) :=
    fun r => funext fun m => by
      have h := torusKnotValue_e A 0 0 (2 * m + r)
      rw [neg_zero, show e A detForm ((0 : ℤ), (0 : ℤ)) = (1 : QuantumTorus ℂ A detForm) from
        e_zero] at h
      rw [h]
      norm_num
  refine ⟨S, θ, hmul, fun r => torusKnotValue_mem A fun b => (hgauss r b).1, ?_, fun r hr => ?_⟩
  · rw [hknot, map_smul, map_sub, map_smul, map_smul, (hgauss 1 (-1)).2 (by norm_num) (by norm_num),
      smul_zero, sub_zero]
    refine smul_ne_zero (inv_ne_zero fun h => hA 4 (by norm_num) ?_)
      (smul_ne_zero (Units.ne_zero _) hne)
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    linear_combination (A : ℂ) ^ 2 * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * h1
  · rw [hknot, map_smul, map_sub, map_smul, map_smul, (hgauss r 7).2 (by omega) (by omega),
      (hgauss r (-1)).2 (by omega) (by omega)]
    simp

variable {A}
  {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A)}

/-- The empty link beside the torus knot is the skein without curves. -/
theorem empty_eq_torusKnotSkein : KnotSkeinModule.empty knot43 ℂ A = torusKnotSkein A 0 0 := by
  rw [torusKnotSkein, show (![0, 0] : Fin 2 → ℕ) = fun _ => 0 by funext i; fin_cases i <;> rfl,
    cable_zero]
  rfl

/-- **A functional that sends the meridian to a number.** Off the roots of unity there is a linear
functional on the skein module of the torus knot of type `(4, 3)` under which the meridian becomes
`-(A + A⁻¹)`. It is not zero on the empty link, and zero on the longitude, also after the
meridian. -/
theorem exists_meridianFunctional (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hρ : IsKnotPeripheralAction knot43 A ρ) :
    ∃ φ : KnotSkeinModule knot43 ℂ A →ₗ[ℂ] ℂ,
      (∀ v, φ (ρ (threaded A detForm (1, 0)) v) = -((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) * φ v) ∧
      φ (KnotSkeinModule.empty knot43 ℂ A) ≠ 0 ∧
      φ (ρ (threaded A detForm (0, 1)) (KnotSkeinModule.empty knot43 ℂ A)) = 0 ∧
      φ (ρ (threaded A detForm (0, 1)) (ρ (threaded A detForm (1, 0))
        (KnotSkeinModule.empty knot43 ℂ A))) = 0 := by
  obtain ⟨S, θ, hmul, hS, hne, hzero⟩ := exists_torusKnotFunctional A hA
  obtain ⟨E, -, -, hE, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  set ψ : SphereSkeinModule ℂ A →ₗ[ℂ] ℂ := E.toLinearMap
  have hd : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => hA 4 (by norm_num) <| by
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    linear_combination (A : ℂ) ^ 2 * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * h1
  obtain ⟨k, hk⟩ := inclusion_longitude_torusKnotSkein A hd hρ
  -- the colours of one parity, after division by a factor of the odd ones
  obtain ⟨g, hg⟩ : ∃ g : ℕ → KnotSkeinModule knot43 ℂ A →ₗ[ℂ] (ℕ → ℂ), ∀ r v m, g r v m =
      (((twistFactor A k (2 * m + 1))⁻¹ : ℂˣ) : ℂ) * colourValue A ψ ρ v (2 * m + r) :=
    ⟨fun r => LinearMap.pi fun m => (((twistFactor A k (2 * m + 1))⁻¹ : ℂˣ) : ℂ) •
      (ψ ∘ₗ inclusionToSphere knot43 ℂ A ∘ₗ ρ (aeval (threaded A detForm (0, 1))
        (Chebyshev.S ℂ (((2 * m + r : ℕ) : ℤ) - 1)))), fun r v m => rfl⟩
  have hval : ∀ r i l m, g r (torusKnotSkein A i l) m =
      (((twistFactor A k (2 * m + 1))⁻¹ * twistFactor A k (2 * m + r) : ℂˣ) : ℂ) *
        torusKnotValue A ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ i)
          ((threaded A detForm (1, -1) : symmetricSubalgebra A detForm) ^ l) (2 * m + r) :=
    fun r i l m => by
      rw [hg, colourValue, hk, map_smul, show ψ _ = 1 from hE, smul_eq_mul, mul_one, ← mul_assoc,
        Units.val_mul]
  have hmer : ∀ r v, g r (ρ (threaded A detForm (1, 0)) v) =
      -((A ^ (2 * r : ℤ) : ℂˣ) : ℂ) • (fun m : ℕ => ((A ^ (4 * 1 * m : ℤ) : ℂˣ) : ℂ) * g r v m) +
      -((A ^ (-(2 * r) : ℤ) : ℂˣ) : ℂ) •
        (fun m : ℕ => ((A ^ (4 * (-1) * m : ℤ) : ℂˣ) : ℂ) * g r v m) := fun r v => by
    funext m
    have h1 : A ^ (2 * (2 * m + r)) = A ^ (2 * r : ℤ) * A ^ (4 * 1 * m : ℤ) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
    have h2 : (A ^ (2 * (2 * m + r)))⁻¹ = A ^ (-(2 * r) : ℤ) * A ^ (4 * (-1) * m : ℤ) := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add]
      congr 1
      push_cast
      ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg]
    rw [colourValue_meridian ψ hρ, h2, h1, Units.val_mul, Units.val_mul]
    ring
  have hlon : ∀ v, g 1 (ρ (threaded A detForm (0, 1)) v) = g 2 v + g 0 v := fun v => by
    funext m
    simp only [hg, Pi.add_apply, colourValue_longitude ψ hρ, mul_add, add_zero]
  have hmem : ∀ v, g 1 v ∈ S := by
    suffices h : ⊤ ≤ S.comap (g 1) from fun v => h trivial
    rw [← span_meridian_torusKnotSkein_eq_top A hρ, Submodule.span_le]
    rintro _ ⟨⟨j, i, l⟩, rfl⟩
    change g 1 ((ρ (threaded A detForm (1, 0)) ^ j) (torusKnotSkein A i l)) ∈ S
    induction j with
    | zero =>
      rw [pow_zero, Module.End.one_apply]
      convert hS 1 i l using 1
      funext m
      rw [hval, inv_mul_cancel, Units.val_one, one_mul]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, hmer]
      exact add_mem (S.smul_mem _ (hmul _ ih _).1) (S.smul_mem _ (hmul _ ih _).1)
  -- the sequences on which the functional vanishes
  set N : Submodule ℂ (ℕ → ℂ) := S ⊓ LinearMap.ker θ
  have hN : ∀ f ∈ N, ∀ j : ℤ, (fun m : ℕ => ((A ^ (4 * j * m) : ℂˣ) : ℂ) * f m) ∈ N :=
    fun f hf j => ⟨(hmul f hf.1 j).1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, (hmul f hf.1 j).2, show θ f = 0 from hf.2, mul_zero]⟩
  have hc : ∀ n : ℕ, twistFactor A k (n + 1) =
      twistFactor A k n * (-(A * A ^ (2 * n))) ^ k := fun n => by
    rw [twistFactor, twistFactor, ← mul_zpow]
    congr 1
    rw [neg_eq_neg_one_mul (A * A ^ (2 * n)),
      show ((n + 1 : ℕ) : ℤ) ^ 2 - 1 = ((n : ℤ) ^ 2 - 1) + (1 + (2 * n : ℕ)) by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 by push_cast; ring,
      zpow_add, zpow_add, zpow_add, zpow_one, zpow_one, zpow_natCast]
    exact (mul_mul_mul_comm _ _ _ _)
  have heven : ∀ r : ℕ, r = 0 ∨ r = 2 → g r (torusKnotSkein A 0 0) ∈ N := fun r hr => by
    obtain ⟨u, j, hu⟩ : ∃ (u : ℂˣ) (j : ℤ), ∀ m : ℕ,
        (twistFactor A k (2 * m + 1))⁻¹ * twistFactor A k (2 * m + r) = u * A ^ (4 * j * m) := by
      have h : ∀ m : ℕ, (A ^ (4 * m : ℕ)) ^ k = A ^ (4 * k * m) := fun m => by
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        push_cast
        ring
      obtain rfl | rfl := hr
      · refine ⟨((-A) ^ k)⁻¹, -k, fun m => ?_⟩
        rw [hc, mul_inv_rev, add_zero, inv_mul_cancel_right, ← neg_mul, mul_zpow, mul_inv,
          show 2 * (2 * m) = 4 * m by ring, h, ← zpow_neg A]
        congr 2
        ring
      · refine ⟨(-A ^ 3) ^ k, k, fun m => ?_⟩
        rw [hc (2 * m + 1), inv_mul_cancel_left, ← h, ← mul_zpow, neg_mul, ← pow_succ', ← pow_add]
        congr 3
        ring
    convert N.smul_mem (u : ℂ) (hN _ ⟨by simpa using hS r 0 0, hzero r hr⟩ j) using 1
    funext m
    rw [hval, hu, Units.val_mul, mul_assoc, pow_zero]
    rfl
  have hmerN : ∀ r v, g r v ∈ N → g r (ρ (threaded A detForm (1, 0)) v) ∈ N := fun r v hv => by
    rw [hmer]
    exact add_mem (N.smul_mem _ (hN _ hv _)) (N.smul_mem _ (hN _ hv _))
  have hlonN : ∀ v, g 0 v ∈ N → g 2 v ∈ N → θ (g 1 (ρ (threaded A detForm (0, 1)) v)) = 0 :=
    fun v h0 h2 => by
      rw [hlon]
      exact (add_mem h2 h0).2
  refine ⟨θ ∘ₗ g 1, fun v => ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.comp_apply, hmer, map_add, map_smul, (hmul _ (hmem v) _).2, smul_eq_mul]
    have e1 : ((A ^ (2 * (1 : ℕ) : ℤ) : ℂˣ) : ℂ) * ((A ^ (-1 : ℤ) : ℂˣ) : ℂ) = A := by
      rw [← Units.val_mul, ← zpow_add]
      norm_num
    have e2 : ((A ^ (-(2 * (1 : ℕ)) : ℤ) : ℂˣ) : ℂ) * ((A ^ (- -1 : ℤ) : ℂˣ) : ℂ) =
        ((A⁻¹ : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← zpow_add]
      norm_num
    linear_combination -θ (g 1 v) * (e1 + e2)
  · rw [empty_eq_torusKnotSkein, LinearMap.comp_apply]
    convert hne using 2
    funext m
    rw [hval, inv_mul_cancel, Units.val_one, one_mul, pow_zero]
  · rw [empty_eq_torusKnotSkein]
    exact hlonN _ (heven 0 (Or.inl rfl)) (heven 2 (Or.inr rfl))
  · rw [empty_eq_torusKnotSkein]
    exact hlonN _ (hmerN _ _ (heven 0 (Or.inl rfl))) (hmerN _ _ (heven 2 (Or.inr rfl)))

/-- **The skein that `T₀` would need does not exist**, off the roots of unity: a certain sum of
curves of the boundary torus is no multiple of `(A + A⁻¹) ^ 2 - μ ^ 2`, for the meridian `μ`. -/
theorem denominator_smul_ne (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hρ : IsKnotPeripheralAction knot43 A ρ) (u : KnotSkeinModule knot43 ℂ A) :
    ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (threaded A detForm (1, 0)) (ρ (threaded A detForm (1, 0)) u) ≠
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (threaded A detForm (1, 0)) (KnotSkeinModule.empty knot43 ℂ A) +
        (A : ℂ) ^ 2 • ρ (threaded A detForm (1, 1)) (KnotSkeinModule.empty knot43 ℂ A) -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 •
          ρ (threaded A detForm (1, -1)) (KnotSkeinModule.empty knot43 ℂ A) := by
  intro hu
  obtain ⟨φ, hμ, hne, h1, h2⟩ := exists_meridianFunctional hA hρ
  have hflip : threaded A detForm (-1, 1) = threaded A detForm (1, -1) := by
    rw [← threaded_neg, Prod.neg_mk, neg_neg]
  have e1 := congrArg φ (apply_threaded_apply ρ 1 0 0 1 (KnotSkeinModule.empty knot43 ℂ A))
  have e2 := congrArg φ (apply_threaded_apply ρ 0 1 1 0 (KnotSkeinModule.empty knot43 ℂ A))
  have e3 := congrArg φ hu
  simp only [map_add, map_sub, map_smul, hμ, h1, h2, smul_eq_mul, Units.val_inv_eq_inv_val]
    at e1 e2 e3
  norm_num [hflip] at e1 e2
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have h : ((A : ℂ) ^ 4 - 1) ^ 2 * φ (KnotSkeinModule.empty knot43 ℂ A) = 0 := by
    linear_combination (norm := (field_simp; ring))
      -((A : ℂ) ^ 4 * ((A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2)) * e3 +
        (A : ℂ) ^ 4 * ((A : ℂ) ^ 3 + (A : ℂ)⁻¹ ^ 3) * e1 -
        (A : ℂ) ^ 4 * ((A : ℂ) + (A : ℂ)⁻¹) * e2
  exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 (hA 4 (by norm_num)))) hne h

/-- **`T₀` does not keep the nonsymmetric skein module** of the torus knot of type `(4, 3)`, at
`t₁ = 1` and every `t₂` other than `1` and `-1`, wherever the localisation is injective. -/
theorem not_preserves_affineHeckeOperator (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hρ : IsKnotPeripheralAction knot43 A ρ) {t₂ : ℂˣ} (ht : t₂ ^ 2 ≠ 1)
    (hinj : Function.Injective (β := LocalizedInducedModule ρ)
      (localizationMap A (InducedModule ρ))) :
    ¬ ∃ y, affineHeckeOperator A 1 t₂ • localizationMap A (InducedModule ρ)
      (toInducedModule ρ (KnotSkeinModule.empty knot43 ℂ A)) =
        localizationMap A (InducedModule ρ) y := fun h => by
  have hκ : IsUnit ((t₂ : ℂ) - ((t₂⁻¹ : ℂˣ) : ℂ)) := isUnit_iff_ne_zero.2 fun h0 => ht <| by
    rw [sq, ← inv_eq_iff_mul_eq_one]
    exact Units.ext (sub_eq_zero.1 h0).symm
  obtain ⟨u, hu⟩ := exists_denominator_smul_eq (isNonsymmetricModule_inducedModule ρ) hinj hκ _ h
  exact denominator_smul_ne hA hρ u hu

variable (A) in
/-- **The conjecture on all knots, as we read and formalise it, fails in Lean**, for every
`A = q` that is not a root of unity: for
some knot the nonsymmetric skein module does not embed in its localisation, or it does and some
operator of the deformed algebra does not keep it. -/
theorem not_daha_deformation_all_knots (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) :
    ¬ ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A)),
      IsKnotPeripheralAction K A ρ →
      Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
      ∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y : InducedModule ρ,
        a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y :=
  fun h => by
    obtain ⟨ρ, hρ, -⟩ := existsUnique_isKnotPeripheralAction knot43 ℂ A
    obtain ⟨hinj, hp⟩ := h knot43 ρ hρ
    refine not_preserves_affineHeckeOperator hA hρ (t₂ := Units.mk0 2 two_ne_zero)
      (fun e => by norm_num [Units.ext_iff] at e) hinj (hp 1 (Units.mk0 2 two_ne_zero) _ ?_ _)
    rw [deformedAlgebra_eq_adjoin]
    exact Algebra.subset_adjoin (by simp)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
