/-
Factors of Hopf maps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Factors of Hopf maps

The two functions of a Hopf bundle may be multiplied by squares of functions without zeros, and on a
simply connected manifold by all functions without zeros.  They may also be replaced by the
conjugate functions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_of_sq_mul`: factors which are squares.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_of_algHom`: conjugate functions.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_of_mul`: factors on a simply connected
  manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- Each complex number has a principal root. -/
theorem exists_rootSign_eq_one (w : ℂ) : ∃ c, c ^ 2 = w ∧ rootSign c = 1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  obtain h | h := Int.units_eq_one_or (rootSign c)
  · exact ⟨c, hc, h⟩
  obtain rfl | h0 := eq_or_ne c 0
  · exact ⟨0, hc, by simp [rootSign]⟩
  · exact ⟨-c, by rw [neg_sq, hc], by simpa [h] using rootSign_mul (a := -1) (.inr h0)⟩

/-- The sign of the image of a root under an odd map, in terms of that of the principal root. -/
private theorem rootSign_apply_mul {μ : ℂ → ℂ} (hμ : ∀ c, μ (-c) = -μ c ∧ (μ c = 0 → c = 0))
    {c r : ℂ} (h : r ^ 2 = c ^ 2) (hc : rootSign c = 1) :
    rootSign (μ c) * rootSign (μ r) = rootSign r := by
  by_cases h0 : r = c
  · rw [h0, hc, Int.units_mul_self]
  have h1 : r = -c := (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_left h0
  have h2 : c ≠ 0 := fun h2 => h0 (by rw [h1, h2, neg_zero])
  have h3 {u : ℂ} (hu : u ≠ 0) : rootSign (-u) = -rootSign u := by
    simpa using rootSign_mul (a := -1) (.inr hu)
  rw [h1, (hμ c).1, h3 (mt (hμ c).2 h2), h3 h2, hc, mul_neg, Int.units_mul_self]

/-- The sign of a multiple of a root, in terms of that of the principal root. -/
theorem rootSign_mul_of_sq_eq {a c r : ℂ} (ha : a ≠ 0) (h : r ^ 2 = c ^ 2) (hc : rootSign c = 1) :
    rootSign (a * r) = rootSign (a * c) * rootSign r := by
  rw [← rootSign_apply_mul (μ := (a * ·)) (fun w => ⟨mul_neg a w, (mul_eq_zero_iff_left ha).1⟩) h
    hc, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Smooth square roots** of functions without zeros on a simply connected manifold. -/
private theorem exists_contMDiff_sq_eq [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [SimplyConnectedSpace M] [ChartedSpace H M] {a : M → ℂ} (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a)
    (h0 : ∀ x, a x ≠ 0) : ∃ s : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ s ∧ ∀ x, s x ≠ 0 ∧ s x ^ 2 = a x := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨a, ha.continuous⟩ (Complex.exp_log (h0 x₀)) h0
  replace hL (x : M) : Complex.exp (L x) = a x := congrFun hL x
  refine ⟨fun x => Complex.exp (L x / 2), fun x => ?_, fun x => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  · have h1 : ∀ᶠ y in 𝓝 x, |(L y - L x).im| < Real.pi :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [Real.pi_pos])
    have h2 : ContDiffAt ℝ ∞ (fun w => Complex.exp ((L x + Complex.log (w / a x)) / 2)) (a x) :=
      (ContDiffAt.add contDiffAt_const (ContDiffAt.comp (a x) ((Complex.contDiffAt_log
        (by simp [h0 x])).restrict_scalars ℝ) (contDiffAt_id.div_const _))).div_const 2 |>.cexp
    refine (h2.contMDiffAt.comp x (ha x)).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
    rw [abs_lt] at hy
    rw [Function.comp_apply, ← hL, ← hL, ← Complex.exp_sub, Complex.log_exp hy.1 hy.2.le,
      add_sub_cancel]
  · rw [← Complex.exp_nat_mul, ← hL]
    congr 1
    push_cast
    ring

variable [FiniteDimensional ℝ E] {n : ℕ}

section

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X n}
  {F : QuaternionBundle T} {ψ ψ' : X → ℂ × ℂ} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Other functions have the same bundle if odd maps carry the roots to roots. -/
private theorem QuaternionBundle.IsHopfBy.exists_of_odd (h : F.IsHopfBy ψ U) {μ ν : X → ℂ → ℂ}
    (hμ : ∀ x c, μ x (-c) = -μ x c ∧ (μ x c = 0 → c = 0))
    (hν : ∀ x c, ν x (-c) = -ν x c ∧ (ν x c = 0 → c = 0))
    (hs : ∀ (W : Set (Cover I X)) (r : Cover I X → ℂ × ℂ), ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞ r W →
      ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => (μ (proj y) (r y).1, ν (proj y) (r y).2)) W)
    (hψ : ∀ x c d, (c ^ 2, d ^ 2) = ψ x → (μ x c ^ 2, ν x d ^ 2) = ψ' x) :
    ∃ U', F.IsHopfBy ψ' U' := by
  choose c hc using exists_rootSign_eq_one
  let ε (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    signTurn (rootSign (μ x (c (ψ x).1))) (rootSign (ν x (c (ψ x).2)))
  refine ⟨fun x => (ε x).trans (U x), fun x p q => ?_, fun x => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, ε, signTurn_map_mul, h.map_mul]
  obtain ⟨W, r, V, hx, hr, hV, hVU⟩ := h.exists_frame x
  refine ⟨W, fun y => (μ (proj y) (r y).1, ν (proj y) (r y).2), V, hx,
    ⟨hr.isOpen, hs W r hr.contMDiffOn, fun hy => hψ _ _ _ (hr.sq_eq hy)⟩, hV, fun y hy hyr => ?_⟩
  rw [hVU y hy hyr]
  refine LinearIsometryEquiv.ext fun p => congrArg (U (proj y)) ?_
  have h1 := hr.sq_eq hy
  show signTurn _ _ p = signTurn _ _ (signTurn _ _ p)
  rw [signTurn_signTurn,
    rootSign_apply_mul (hμ _) ((congrArg Prod.fst h1).trans (hc _).1.symm) (hc _).2,
    rootSign_apply_mul (hν _) ((congrArg Prod.snd h1).trans (hc _).1.symm) (hc _).2]

/-- **Factors which are squares** do not change the bundle of a Hopf map. -/
theorem QuaternionBundle.IsHopfBy.exists_of_sq_mul {s : X → ℂ × ℂ} (h : F.IsHopfBy ψ U)
    (hs : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ fun y : Cover I X => s (proj y))
    (h0 : ∀ x, (s x).1 ≠ 0 ∧ (s x).2 ≠ 0)
    (hψ : ∀ x, ψ' x = ((s x).1 ^ 2 * (ψ x).1, (s x).2 ^ 2 * (ψ x).2)) : ∃ U', F.IsHopfBy ψ' U' := by
  refine h.exists_of_odd (μ := fun x c => (s x).1 * c) (ν := fun x c => (s x).2 * c)
    (fun x c => ⟨mul_neg _ _, (mul_eq_zero_iff_left (h0 x).1).1⟩)
    (fun x c => ⟨mul_neg _ _, (mul_eq_zero_iff_left (h0 x).2).1⟩) (fun W r hr => ?_)
    fun x c d h1 => ?_
  · have h1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℂ × ℂ => (p.1.1 * p.2.1, p.1.2 * p.2.2) := by fun_prop
    exact h1.contMDiff.comp_contMDiffOn (hs.contMDiffOn.prodMk_space hr)
  · rw [mul_pow, mul_pow, hψ, ← h1]

/-- **Conjugate functions** have the same bundle: each function may be replaced by its image under
an automorphism of the complex numbers over the real ones. -/
theorem QuaternionBundle.IsHopfBy.exists_of_algHom (h : F.IsHopfBy ψ U) (σ τ : ℂ →ₐ[ℝ] ℂ) :
    ∃ U', F.IsHopfBy (fun x => (σ (ψ x).1, τ (ψ x).2)) U' := by
  refine h.exists_of_odd (μ := fun _ => σ) (ν := fun _ => τ)
    (fun _ c => ⟨map_neg σ c, (map_eq_zero σ).1⟩) (fun _ c => ⟨map_neg τ c, (map_eq_zero τ).1⟩)
    (fun W r hr => ?_) fun x c d h1 => ?_
  · exact (σ.toLinearMap.toContinuousLinearMap.prodMap
      τ.toLinearMap.toContinuousLinearMap).contMDiff.comp_contMDiffOn hr
  · rw [← map_pow, ← map_pow, ← h1]

end

/-- **Factors on a simply connected manifold** do not change the bundle of a Hopf map. -/
theorem QuaternionBundle.IsHopfBy.exists_of_mul [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [SimplyConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
    {T : MetricFrame I M n} {F : QuaternionBundle T} {ψ ψ' a : M → ℂ × ℂ}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ U) (hp : ContMDiff I I ∞ (proj : Cover I M → M))
    (ha : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ a) (h0 : ∀ x, (a x).1 ≠ 0 ∧ (a x).2 ≠ 0)
    (hψ : ∀ x, ψ' x = ((a x).1 * (ψ x).1, (a x).2 * (ψ x).2)) : ∃ U', F.IsHopfBy ψ' U' := by
  obtain ⟨s, hs, hsa⟩ := exists_contMDiff_sq_eq (contDiff_fst.contMDiff.comp ha) fun x => (h0 x).1
  obtain ⟨t, ht, hta⟩ := exists_contMDiff_sq_eq (contDiff_snd.contMDiff.comp ha) fun x => (h0 x).2
  exact h.exists_of_sq_mul (s := fun x => (s x, t x)) ((hs.prodMk_space ht).comp hp)
    (fun x => ⟨(hsa x).1, (hta x).1⟩) fun x => by rw [hψ, (hsa x).2, (hta x).2]; rfl

end FurtherProofs.Orbifold
