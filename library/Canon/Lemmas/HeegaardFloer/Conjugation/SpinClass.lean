/-
The Spin^c structure of a generator read on the conjugate diagram.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Manifold.ChartLinearChange
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Conjugate diagrams and `Spin^c` structures

The negative of a gradient-like field is gradient-like for the diagram with the handlebodies and
the two kinds of circles exchanged, a zero of index `k` becoming one of index `3 - k`, and its
trajectories are those of the field run backwards.  So the structure of a generator on the
exchanged diagram is the conjugate of its structure.

## Main results

* `HeegaardFloer.HasStandardZero.neg`: the zeros of the negative field.
* `HeegaardFloer.IsGeneratorSpinClass.conjugate`: `s_z(x)` on the exchanged diagram is conjugate
  to `s_z(x)`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace HeegaardFloer

open IsGeneratorSpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The negative of a standard zero of index `k` is one of index `3 - k`: read the chart with its
coordinates in the opposite order. -/
theorem HasStandardZero.neg {w : ∀ q : M, TangentSpace (𝓡 3) q} {p : M} {k : ℕ} (hk : k ≤ 3)
    (h : HasStandardZero w p k) : HasStandardZero (fun q => -w q) p (3 - k) := by
  obtain ⟨e, he, hp, h0, hw⟩ := h
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), R v i = v i.rev :=
    ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toContinuousLinearEquiv,
      fun v i => by simp [LinearIsometryEquiv.piLpCongrLeft]⟩
  refine ⟨_, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas he R, by simpa using hp,
    by simp [h0], fun q hq => ?_⟩
  have hq' : q ∈ e.source := by simpa using hq
  have he' : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le (by simp) he) hq'
  have hd : mfderiv (𝓡 3) (𝓡 3) (fun y => R (e y)) q (-w q) =
      R (-(show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e q (w q))) := by
    rw [show (fun y => R (e y)) = R ∘ e from rfl,
      mfderiv_comp q R.differentiableAt.mdifferentiableAt he', mfderiv_eq_fderiv, R.fderiv]
    exact congrArg R (map_neg (mfderiv (𝓡 3) (𝓡 3) e q) (w q))
  refine hd.trans (PiLp.ext fun i => ?_)
  rw [hR, hw q hq']
  simp only [PiLp.neg_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph, hR]
  have hi := i.is_lt
  have hv : (i.rev : ℕ) = 2 - i := by rw [Fin.val_rev]; omega
  rw [hv]
  split_ifs <;> first | omega | ring

/-- The negative of a field compatible with a diagram is compatible with the diagram in which the
handlebodies and the two kinds of circles are exchanged. -/
theorem IsCompatibleField.neg {g g' : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {α' β' : Fin g' → Circle → M} (τ σ : Fin g' ≃ Fin g) (hα : ∀ i, range (α' i) = range (β (τ i)))
    (hβ : ∀ j, range (β' j) = range (α (σ j))) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (h : IsCompatibleField H₁ H₂ α β w) :
    IsCompatibleField H₂ H₁ α' β' fun q => -w q := by
  obtain ⟨hw, a₀, b₀, a, b, f, c, ha, hb, hia, hib, ha₀, hb₀, hz, ⟨z0, z1, z2, z3⟩, hf, hinc,
    ⟨hs, hl, hu⟩, hαc, hβc⟩ := h
  have ra : range (a ∘ σ) = range a := σ.surjective.range_comp a
  have rb : range (b ∘ τ) = range b := τ.surjective.range_comp b
  refine ⟨?_, b₀, a₀, b ∘ τ, a ∘ σ, fun q => -f q, -c, by rwa [rb], by rwa [ra],
    hib.comp τ.injective, hia.comp σ.injective, by rwa [rb], by rwa [ra], fun q => ?_,
    ⟨HasStandardZero.neg (le_refl 3) z3, fun i => HasStandardZero.neg (by norm_num) (z2 (τ i)),
      fun j => HasStandardZero.neg (by norm_num) (z1 (σ j)),
      HasStandardZero.neg (by norm_num) z0⟩,
    hf.neg, fun q hq => ?_, ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun i => ?_,
    fun j => ?_⟩
  · exact hw.neg_section
  · rw [neg_eq_zero, hz, rb, ra, Set.union_comm]
  · have hwq : w q ≠ 0 := fun e => hq (neg_eq_zero.2 e)
    have e₁ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -f y) q = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q :=
      mfderiv_neg
    have e₂ : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -f y) q (-w q)) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)) := by
      rw [e₁]
      exact (congrArg Neg.neg (map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q) (w q))).trans (neg_neg _)
    exact e₂.symm ▸ hinc q hwq
  · simpa using hs q hq.symm
  · simpa using hu q hq
  · simpa using hl q hq
  · rw [hα, hβc, Set.inter_comm H₂]
    ext q
    constructor <;> rintro ⟨hq, γ, hγ, hγ0, hlim⟩ <;> refine ⟨hq, γ ∘ (· * (-1 : ℝ)), ?_, by simpa, ?_⟩
    · convert hγ.comp_mul (-1) using 1; funext p; simp
    · exact hlim.comp (by simpa using tendsto_neg_atBot_atTop)
    · convert hγ.comp_mul (-1) using 1; funext p; simp
    · exact hlim.comp (by simpa using tendsto_neg_atTop_atBot)
  · rw [hβ, hαc, Set.inter_comm H₂]
    ext q
    constructor <;> rintro ⟨hq, γ, hγ, hγ0, hlim⟩ <;> refine ⟨hq, γ ∘ (· * (-1 : ℝ)), ?_, by simpa, ?_⟩
    · convert hγ.comp_mul (-1) using 1; funext p; simp
    · exact hlim.comp (by simpa using tendsto_neg_atTop_atBot)
    · convert hγ.comp_mul (-1) using 1; funext p; simp
    · exact hlim.comp (by simpa using tendsto_neg_atBot_atTop)

/-- **The structure of a generator on the conjugate diagram.**  With the handlebodies and the two
kinds of circles exchanged, the `Spin^c` structure of a tuple is conjugated. -/
theorem IsGeneratorSpinClass.conjugate [T2Space M] [TopologicalSpace.MetrizableSpace M] {g g' : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M}
    (τ σ π : Fin g' ≃ Fin g) (hα : ∀ i, range (α' i) = range (β (τ i)))
    (hβ : ∀ j, range (β' j) = range (α (σ j))) {z : M} {x : Fin g → M} {x' : Fin g' → M}
    (hx : ∀ k, x' k = x (π k)) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    IsGeneratorSpinClass H₂ H₁ α' β' z x' (SmoothEulerStructure.conj s) := by
  obtain ⟨w, hw, B₀, B, γ₀, γ, hB₀, hB, hd₀, hd, ⟨hγ₀, hγ₀z, hγ₀B⟩, hγ, v, hv, hvw, rfl⟩ := h
  have hrange : ∀ c : ℝ → M, range (c ∘ (· * (-1 : ℝ))) = range c := fun c =>
    Function.Surjective.range_comp (fun t => ⟨-t, by simp⟩) c
  refine ⟨fun q => -w q, IsCompatibleField.neg τ σ hα hβ hw, B₀, B ∘ π, γ₀ ∘ (· * (-1 : ℝ)),
    fun k => γ (π k) ∘ (· * (-1 : ℝ)), hB₀, fun k => hB _, fun k => hd₀ _,
    fun k l hkl => hd (π.injective.ne hkl), ⟨?_, by simpa, by rwa [hrange]⟩,
    fun k => ⟨?_, by simpa [hx] using (hγ (π k)).2.1, by rw [hrange]; exact (hγ (π k)).2.2⟩,
    fun q => -v q, hv.neg, fun q hq => ?_, (SmoothEulerStructure.conj_mk_eq_mk_neg hv).symm⟩
  · convert hγ₀.comp_mul (-1) using 1; funext p; simp
  · convert (hγ (π k)).1.comp_mul (-1) using 1; funext p; simp
  · simp only [Function.comp_apply, π.surjective.iUnion_comp fun k => B k] at hq
    exact congrArg Neg.neg (hvw q hq)

end HeegaardFloer
