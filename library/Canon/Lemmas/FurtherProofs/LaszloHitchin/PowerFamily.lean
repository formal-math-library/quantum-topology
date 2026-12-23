/-
Families of holomorphic sections of the powers of the prequantum line bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ConeFrame

/-!
# Families of sections of all powers

Products and quotients of holomorphic sections of the powers of the line bundle are holomorphic
sections, the exponents adding up.  A section without zeros and its products with holomorphic
coordinates are homogeneous coordinates.

## Main definitions and results

* `LaszloHitchin.vcov_smul`: the rule of Leibniz.
* `LaszloHitchin.IsPowerFamily`: families of holomorphic sections of the `k`-th power.
* `LaszloHitchin.IsPowerFamily.smul`, `LaszloHitchin.IsPowerFamily.of_smul`: products and quotients.
* `LaszloHitchin.IsPowerFamily.isConeFrame`: homogeneous coordinates.
-/

noncomputable section

open Filter Topology FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {V F : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] {k l : ℕ}

section Section

variable {ζ : IrrTotal Q → V} {s : IrrTotal Q → ℂ} {p : IrrTotal Q}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- **The rule of Leibniz** for covariant derivatives, the exponents adding up. -/
theorem vcov_smul (hs : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p)
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    vcov (k + l) (fun p => s p • ζ p) p v = vcov k s p v • ζ p + s p • vcov l ζ p v := by
  have h0 := (hs.prodMk_space hζ).hasMFDerivAt
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
    (((ContinuousLinearMap.fst ℝ ℂ V).hasMFDerivAt (x := (s p, ζ p))).comp p h0).mfderiv
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] V => L v)
    (((ContinuousLinearMap.snd ℝ ℂ V).hasMFDerivAt (x := (s p, ζ p))).comp p h0).mfderiv
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] V => L v)
    (((isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := V)).hasFDerivAt
      (s p, ζ p)).hasMFDerivAt.comp p h0).mfderiv
  have h4 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) (fun p => s p • ζ p) p v) : V) =
      s p • (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) +
        (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v) : ℂ) • ζ p :=
    h3.trans (congrArg₂ (fun (a : ℂ) (b : V) => s p • b + a • ζ p) h1.symm h2.symm)
  simp only [vcov, h4, smul_eq_mul]
  push_cast
  module

/-- The covariant derivative of a function is its derivative. -/
theorem vcov_zero (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    vcov 0 ζ p v = (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) := by
  simp [vcov]

/-- Products of holomorphic sections are holomorphic. -/
theorem IsHolomorphicSection.smul (hs : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p)
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p)
    (hsh : IsHolomorphicSection h hh k s p) (hζh : IsHolomorphicSection h hh l ζ p) :
    IsHolomorphicSection h hh (k + l) (fun p => s p • ζ p) p := fun v w hvw => by
  rw [vcov_smul hs hζ, vcov_smul hs hζ, hsh v w hvw, hζh v w hvw, smul_add, smul_assoc,
    smul_comm (s p)]

/-- A section is holomorphic if its product with a holomorphic one without zeros is. -/
theorem IsHolomorphicSection.of_smul (hs : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p)
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p)
    (hsh : IsHolomorphicSection h hh k s p) (h0 : s p ≠ 0)
    (hsζ : IsHolomorphicSection h hh (k + l) (fun p => s p • ζ p) p) :
    IsHolomorphicSection h hh l ζ p := fun v w hvw => by
  have h1 := hsζ v w hvw
  rw [vcov_smul hs hζ, vcov_smul hs hζ, hsh v w hvw, smul_add, smul_assoc,
    smul_comm Complex.I (s p), add_right_inj] at h1
  exact smul_right_injective V h0 h1

end Section

section Family

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T}
  {O : Set (IrrTotal Q)} {ζ : T → IrrTotal Q → V} {s : T → IrrTotal Q → ℂ}

/-- Over the set `O` of the circle bundle the functions `ζ y`, for the parameters `y` in `W`, are
sections of the `k`-th power of the line bundle with values in `V`, holomorphic for the complex
structure of `h y` and smooth in the parameter and the point together. -/
structure IsPowerFamily (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (W : Set T) (O : Set (IrrTotal Q)) (k : ℕ)
    (ζ : T → IrrTotal Q → V) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, V) ∞
    (fun x : T × IrrTotal Q => ζ x.1 x.2) (W ×ˢ O)
  smul_eq : ∀ y ∈ W, ∀ p ∈ O, ∀ p' ∈ O, ∀ c : Circle, c • p.1 = p'.1 →
    ζ y p = (c : ℂ) ^ k • ζ y p'
  isHolomorphicSection : ∀ y ∈ W, ∀ p ∈ O, IsHolomorphicSection (h y) (hh y) k (ζ y) p

/-- Sections over smaller sets. -/
theorem IsPowerFamily.mono {W' : Set T} {O' : Set (IrrTotal Q)} (hζ : IsPowerFamily h hh W O k ζ)
    (hW : W' ⊆ W) (hO : O' ⊆ O) : IsPowerFamily h hh W' O' k ζ :=
  ⟨hζ.contMDiffOn.mono (Set.prod_mono hW hO),
    fun y hy p hp p' hp' => hζ.smul_eq y (hW hy) p (hO hp) p' (hO hp'),
    fun y hy p hp => hζ.isHolomorphicSection y (hW hy) p (hO hp)⟩

variable (hW : IsOpen W) (hO : IsOpen O)

include hW hO

/-- The sections are differentiable. -/
theorem IsPowerFamily.mdifferentiableAt (hζ : IsPowerFamily h hh W O k ζ) {y : T} (hy : y ∈ W)
    {p : IrrTotal Q} (hp : p ∈ O) :
    MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) (ζ y) p :=
  (ContMDiffAt.comp p (f := fun p => (y, p)) (g := fun x : T × IrrTotal Q => ζ x.1 x.2)
    (hζ.contMDiffOn.contMDiffAt ((hW.prod hO).mem_nhds ⟨hy, hp⟩))
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

/-- **Products of sections.** -/
theorem IsPowerFamily.smul (hs : IsPowerFamily h hh W O k s) (hζ : IsPowerFamily h hh W O l ζ) :
    IsPowerFamily h hh W O (k + l) fun y p => s y p • ζ y p where
  contMDiffOn := contDiff_smul.contMDiff.comp_contMDiffOn
    (hs.contMDiffOn.prodMk_space hζ.contMDiffOn)
  smul_eq y hy p hp p' hp' c hc := by
    rw [hs.smul_eq y hy p hp p' hp' c hc, hζ.smul_eq y hy p hp p' hp' c hc, pow_add, smul_assoc,
      smul_comm (s y p'), smul_smul]
  isHolomorphicSection y hy p hp := .smul (hs.mdifferentiableAt hW hO hy hp)
    (hζ.mdifferentiableAt hW hO hy hp) (hs.isHolomorphicSection y hy p hp)
    (hζ.isHolomorphicSection y hy p hp)

omit hW in
/-- Functions with the same values. -/
theorem IsPowerFamily.congr {ζ' : T → IrrTotal Q → V} (hζ : IsPowerFamily h hh W O k ζ)
    (h' : ∀ y ∈ W, ∀ p ∈ O, ζ' y p = ζ y p) : IsPowerFamily h hh W O k ζ' where
  contMDiffOn := hζ.contMDiffOn.congr fun x hx => h' x.1 hx.1 x.2 hx.2
  smul_eq y hy p hp p' hp' c hc := by
    rw [h' y hy p hp, h' y hy p' hp', hζ.smul_eq y hy p hp p' hp' c hc]
  isHolomorphicSection y hy p hp := fun v w hvw => by
    have h1 : ζ' y =ᶠ[𝓝 p] ζ y := by
      filter_upwards [hO.mem_nhds hp] with p hp using h' y hy p hp
    rw [vcov_congr h1, vcov_congr h1, hζ.isHolomorphicSection y hy p hp v w hvw]

/-- **Quotients of sections.** -/
theorem IsPowerFamily.of_smul (hs : IsPowerFamily h hh W O k s)
    (h0 : ∀ y ∈ W, ∀ p ∈ O, s y p ≠ 0)
    (hsζ : IsPowerFamily h hh W O (k + l) fun y p => s y p • ζ y p) :
    IsPowerFamily h hh W O l ζ := by
  have h1 : ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, V) ∞
      (fun x : T × IrrTotal Q => ζ x.1 x.2) (W ×ˢ O) := fun x hx => by
    have h2 := (contDiffAt_inv ℝ (h0 x.1 hx.1 x.2 hx.2)).contMDiffAt.comp_contMDiffWithinAt x
      (hs.contMDiffOn x hx)
    refine (contDiff_smul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
      (h2.prodMk_space (hsζ.contMDiffOn x hx))).congr (fun y hy => ?_) ?_
    · exact (inv_smul_smul₀ (h0 y.1 hy.1 y.2 hy.2) _).symm
    · exact (inv_smul_smul₀ (h0 x.1 hx.1 x.2 hx.2) _).symm
  refine ⟨h1, fun y hy p hp p' hp' c hc => ?_, fun y hy p hp => ?_⟩
  · have h2 := hs.smul_eq y hy p hp p' hp' c hc
    refine smul_right_injective V (h0 y hy p hp) ((hsζ.smul_eq y hy p hp p' hp' c hc).trans ?_)
    change (c : ℂ) ^ (k + l) • s y p' • ζ y p' = s y p • (c : ℂ) ^ l • ζ y p'
    rw [h2, pow_add, smul_eq_mul, mul_smul, mul_smul, smul_comm (s y p')]
  · exact .of_smul (hs.mdifferentiableAt hW hO hy hp)
      ((ContMDiffAt.comp p (f := fun p => (y, p)) (g := fun x : T × IrrTotal Q => ζ x.1 x.2)
        (h1.contMDiffAt ((hW.prod hO).mem_nhds ⟨hy, hp⟩))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
      (hs.isHolomorphicSection y hy p hp) (h0 y hy p hp) (hsζ.isHolomorphicSection y hy p hp)

/-- Holomorphic functions of functions. -/
theorem IsPowerFamily.comp (hζ : IsPowerFamily h hh W O 0 ζ) {G : T × V → F}
    (hG : ∀ y ∈ W, ∀ p ∈ O, ContDiffAt ℝ ∞ G (y, ζ y p))
    (hGd : ∀ y ∈ W, ∀ p ∈ O, DifferentiableAt ℂ (fun x => G (y, x)) (ζ y p)) :
    IsPowerFamily h hh W O 0 fun y p => G (y, ζ y p) where
  contMDiffOn x hx := (hG x.1 hx.1 x.2 hx.2).contMDiffAt.comp_contMDiffWithinAt x
    (contMDiffWithinAt_fst.prodMk_space (hζ.contMDiffOn x hx))
  smul_eq y hy p hp p' hp' c hc := by
    have h1 := hζ.smul_eq y hy p hp p' hp' c hc
    rw [pow_zero, one_smul] at h1 ⊢
    rw [h1]
  isHolomorphicSection y hy p hp := fun v w hvw => by
    have h1 : ∀ v, vcov 0 (fun p => G (y, ζ y p)) p v =
        fderiv ℂ (fun x => G (y, x)) (ζ y p) (vcov 0 (ζ y) p v) := fun v => by
      have h2 := ((hGd y hy p hp).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p
        (hζ.mdifferentiableAt hW hO hy hp).hasMFDerivAt
      rw [vcov_zero, vcov_zero]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] F => L v) h2.mfderiv
    rw [h1, h1, hζ.isHolomorphicSection y hy p hp v w hvw, map_smul]

/-- **Homogeneous coordinates** from holomorphic coordinates and a section without zeros. -/
theorem IsPowerFamily.isConeFrame (hs : IsPowerFamily h hh W O 1 s)
    (hζ : IsPowerFamily h hh W O 0 ζ) (h0 : ∀ y ∈ W, ∀ p ∈ O, s y p ≠ 0)
    (hO' : ∀ p ∈ O, ∀ p', Q.projIrr p' = Q.projIrr p → p' ∈ O)
    (hinj : ∀ y ∈ W, ∀ p ∈ O, ∀ p' ∈ O, ζ y p' = ζ y p → Q.projIrr p' = Q.projIrr p)
    (himm : ∀ y ∈ W, ∀ p ∈ O, ∀ v, vcov 0 (ζ y) p v = 0 → Q.dproj p v = 0) :
    IsConeFrame h hh W O fun y p => (s y p, s y p • ζ y p) := by
  have h1 := hs.smul hW hO hζ
  have h2 {y : T} (hy : y ∈ W) {p : IrrTotal Q} (hp : p ∈ O) :=
    (hs.mdifferentiableAt hW hO hy hp).prodMk_space (h1.mdifferentiableAt hW hO hy hp)
  refine ⟨⟨hs.contMDiffOn.prodMk_space h1.contMDiffOn, fun y hy p hp c p' hc => ?_,
    fun y hy p hp => ?_⟩, hW, hO, hO', fun y hy p hp h => h0 y hy p hp (congrArg Prod.fst h),
      fun y hy p hp p' hp' a h => ?_, fun y hy p hp v a h => himm y hy p hp v ?_⟩
  · have hp' := hO' p hp p' (Subtype.ext ((Q.proj_eq_iff p.1 p'.1).2 ⟨c, hc⟩).symm)
    exact Prod.ext (by simpa using hs.smul_eq y hy p hp p' hp' c hc)
      (by simpa using h1.smul_eq y hy p hp p' hp' c hc)
  · exact (hs.isHolomorphicSection y hy p hp).prodMk (hs.mdifferentiableAt hW hO hy hp)
      (h1.isHolomorphicSection y hy p hp) (h1.mdifferentiableAt hW hO hy hp)
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    refine hinj y hy p hp p' hp' (smul_right_injective V (h0 y hy p' hp') (h4.trans ?_))
    exact (smul_smul a _ _).trans (congrArg (· • ζ y p) h3.symm)
  · have h3 := vcov_comp (k := 1) (h2 hy hp) (ContinuousLinearMap.fst ℂ ℂ V).differentiableAt
      (by rw [ContinuousLinearMap.fderiv, Nat.cast_one, one_smul]) v
    have h4 := vcov_comp (k := 1) (h2 hy hp) (ContinuousLinearMap.snd ℂ ℂ V).differentiableAt
      (by rw [ContinuousLinearMap.fderiv, Nat.cast_one, one_smul]) v
    rw [ContinuousLinearMap.fderiv, h] at h3 h4
    replace h3 : vcov 1 (s y) p v = a * s y p := h3
    replace h4 : vcov (1 + 0) (fun p => s y p • ζ y p) p v = a • s y p • ζ y p := h4
    rw [vcov_smul (hs.mdifferentiableAt hW hO hy hp) (hζ.mdifferentiableAt hW hO hy hp), h3,
      mul_smul, add_eq_left] at h4
    exact (smul_eq_zero.1 h4).resolve_left (h0 y hy p hp)

end Family

end LaszloHitchin
