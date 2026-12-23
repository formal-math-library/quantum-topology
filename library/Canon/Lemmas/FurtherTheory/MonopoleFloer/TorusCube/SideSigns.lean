/-
The signs of the trajectories which are the sides of a square on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.SquareSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Squares
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.VertexGap

/-!
# Signs of the sides of squares on the flat three-torus

One component of the one-form moves from `-1` to `1`, and other constant data in the boundary of
the blow-up move at another time.  The two motions, one after the other in both orders, are the
sides of a square.

## Main result

* `TorusCube.exists_trajectorySigns_cube`: the product of the signs of the four trajectories.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open SliceDatum (sliceTerms_congr cylinderOperator_congr)
open Manifold.FlatTorus
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

attribute [local instance] SliceDatum.normedSections SliceDatum.innerSections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
  {hT : SolvableOperator (freeOperator hn)} {ν : Fin 3 → ℝ} {β s : ℝ}

/-- An operator and its formal adjoint. -/
private theorem inner_eq_of_adjoint {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {Q Q' : End ℝ S} {B : Completion S →L[ℝ] Completion S} (h : ∀ v : S, B v = Q v)
    (h' : ∀ v : S, ContinuousLinearMap.adjoint B v = Q' v) (v w : S) : ⟪Q v, w⟫ = ⟪v, Q' w⟫ := by
  rw [← Completion.inner_coe, ← h, ← ContinuousLinearMap.adjoint_inner_right, h',
    Completion.inner_coe]

section Terms

variable {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} (hm : IsConverging m) (hp : IsConverging p)
  (h1 : ∀ a, ‖p a‖ = 1) (h0 : HasRates ν β)

include h0 in
/-- The gap at a critical point. -/
private theorem eq_zero_of_hasRates {m : Fin 3 → ℝ} {p : ℍ[ℝ]} (hm : ∀ j, m j ^ 2 = 1)
    (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
    {Q Q' : End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    {B : Completion (FrameFields datum.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields datum.isLocalFrameOn SpinorPair)}
    (hQ : ∀ v : FrameFields datum.isLocalFrameOn SpinorPair,
      extendedSection (deformedHessian datum.isLocalFrameOn datum.field (cubePerturbation ν β) 0
        (cubePoint m 0 p) (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (h : ∀ v : FrameFields datum.isLocalFrameOn SpinorPair, B v = Q v)
    (h' : ∀ v : FrameFields datum.isLocalFrameOn SpinorPair,
      ContinuousLinearMap.adjoint B v = Q' v) (τ : ℝ)
    (x y : Completion (FrameFields datum.isLocalFrameOn SpinorPair))
    (hxy : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 :=
  eq_zero_of_isWeakEigenvector_datum (fun j => pow_ne_zero_iff two_ne_zero |>.1 (by simp [hm j])) hp
    hs (h0 m s hm (sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs)) hQ
      (inner_eq_of_adjoint h h') hxy

include hm hp h1 h0

/-- The terms along a path of constant data. -/
private theorem exists_hasGappedTerms (hm1 : ∀ j, m ⊤ j ^ 2 = 1)
    (hs : unitI * p ⊤ * unitI = s • p ⊤) : ∃ B, SliceDatum.HasGappedTerms (D := datum) hT
      (cubePerturbation ν β) (fun a => cubePoint (m a) 0 (p a)) B := by
  obtain ⟨K, hK, N, hN, e0, e1⟩ := exists_haveOperators_datum (hT := hT) (ν := ν) (β := β) hm hp h1
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN isConverging_switchTime
  refine ⟨B, K, N, k', ⟨e0, e1, hB, hB'⟩, eq_zero_of_hasRates h0 hm1 (h1 ⊤) hs (e0 ⊤) (fun v => ?_)
    (hB' ⊤ ⊤)⟩
  rw [hB.apply_coe]
  simp [switchTime]

end Terms

section Square

variable {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} {k : Fin 3}
  {K N : EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
  {B B' : C(EReal × EReal, Completion (FrameFields datum.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields datum.isLocalFrameOn SpinorPair))} {γ : EReal → BlownUp datum.Slice}

/-- **The sides of a square**: the terms at its points are those of the paths. -/
private theorem eq_of_hasGappedTerms (h₀ : ∀ x : ℝ,
      HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
        (fun b => cubePoint (Function.update (m b) k x) 0 (p b)) hn 0
          fun b => K b + ((x + 1) / 2) • (N b - K b))
    (h : IsSquareTerm hT (fun a b => K b + ((crossTime a + 1) / 2) • (N b - K b)) B)
    (h' : SliceDatum.HasGappedTerms (D := datum) hT (cubePerturbation ν β) γ B') {a b c : EReal}
    (hc : cubePoint (Function.update (m b) k (crossTime a)) 0 (p b) = γ c) :
    B (a, b) = B' (⊤, c) := by
  obtain ⟨K', N', k', h', -⟩ := h'
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (B (a, b)).continuous (B' (⊤, c)).continuous
  | ih v =>
    rw [h.apply_coe, h'.isSquareTerm.apply_coe, (h₀ _).eq_of_eq h'.haveOperators_zero hc]
    simp [switchTime]

/-- **The product of the signs of the sides of a square**: the component `k` of the one-form moves
from `-1` to `1`, and the data `m` and `p` move at another time.  The product is that of the
coherent signs of the borders, up to the parities of the framings. -/
theorem exists_trajectorySigns_cube [i : MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]
    (hm : IsConverging m) (hp : IsConverging p) (h1 : ∀ a, ‖p a‖ = 1) (h0 : HasRates ν β)
    (hm₀ : ∀ j, m ⊥ j ^ 2 = 1) (hm₁ : ∀ j, m ⊤ j ^ 2 = 1) {s₀ s₁ : ℝ}
    (hs₀ : unitI * p ⊥ * unitI = s₀ • p ⊥) (hs₁ : unitI * p ⊤ * unitI = s₁ • p ⊤)
    {b c f g f₀₀ f₁₀ f₀₁ f₁₁ : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    {S : EReal → EReal → BlownUp (FlatTorus 3)}
    (hS : ∀ a b, S a b = cubePoint (Function.update (m b) k (crossTime a)) 0 (p b))
    (lb : b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t : ℝ => S ⊤ t) fun _ => 0) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (lc : c.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t : ℝ => S ⊥ t) fun _ => 0) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (lf : f.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t : ℝ => S t ⊥) fun _ => 0) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (lg : g.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t : ℝ => S t ⊤) fun _ => 0) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (l₀₀ : f₀₀.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (S ⊥ ⊥)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (l₁₀ : f₁₀.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (S ⊤ ⊥)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (l₀₁ : f₀₁.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (S ⊥ ⊤)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (l₁₁ : f₁₁.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (S ⊤ ⊤)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    {R : ℤ}
    (hR : ∀ {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
      {hT : SolvableOperator (freeOperator hn)}
      {K N : EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
      {k' : EReal → EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
      {B : C(EReal × EReal, Completion (FrameFields datum.isLocalFrameOn SpinorPair) →L[ℝ]
        Completion (FrameFields datum.isLocalFrameOn SpinorPair))},
      (∀ x : ℝ, HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
        (fun b => cubePoint (Function.update (m b) k x) 0 (p b)) hn 0
          fun b => K b + ((x + 1) / 2) • (N b - K b)) →
      IsSquareTerm hT (fun a b => K b + ((crossTime a + 1) / 2) • (N b - K b)) B →
      (∀ a b (v : FrameFields datum.isLocalFrameOn SpinorPair),
        ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v) →
      (∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type}
        {L : 𝓛 → Completion (SmoothSection datum.pairs) →L[ℝ]
          Completion (SmoothSection datum.pairs)}
        {σ : 𝓛 → 𝓛 → BorderFunction datum.pairs.cylinder.jets
          (Lp SlicePair 2 datum.metric.cylinder.volume)},
        datum.AreSigns L σ → ∀ {x x' y y' : 𝓛}, L x = datum.sliceTerms B δ (⊤, ⊥) →
        L x' = datum.sliceTerms B δ (⊥, ⊥) → L y = datum.sliceTerms B δ (⊤, ⊤) →
        L y' = datum.sliceTerms B δ (⊥, ⊤) → ∀ {sb sc sf sg : ℤ},
          SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
          SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊥ 0) (σ y' x') c sc →
          SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
          SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊤) (σ y y') g sg →
          sb * sf * (sc * sg) = R) :
    ∃ εb εc εf εg : ℤ,
      ((∀ s, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => S ⊤ t) b f₁₀ f₁₁ s ↔ s = εb) ∧
      (∀ s, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => S ⊥ t) c f₀₀ f₀₁ s ↔ s = εc) ∧
      (∀ s, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => S t ⊥) f f₀₀ f₁₀ s ↔ s = εf) ∧
      ∀ s, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => S t ⊤) g f₀₁ f₁₁ s ↔ s = εg) ∧
      εb * εf * (εc * εg) = (-1) ^ (b.m * (f₁₀.m + f₁₀.n) + f.m * (f₀₀.m + f₀₀.n) +
        (c.m * (f₀₀.m + f₀₀.n) + g.m * (f₀₁.m + f₀₁.n))) * R := by
  obtain rfl : i = borel (FlatTorus 3) := BorelSpace.measurable_eq
  obtain rfl : S = fun a b => cubePoint (Function.update (m b) k (crossTime a)) 0 (p b) :=
    funext fun a => funext fun b => hS a b
  let S (a b : EReal) : BlownUp datum.Slice :=
    cubePoint (Function.update (m b) k (crossTime a)) 0 (p b)
  have hn := SeibergWitten.contMDiff_direction datum.isLocalFrameOn datum.field
    datum.contMDiff_field datum.field_ne_zero
  have hT := solvableOperator_of_frame datum.contMDiff_field datum.field_ne_zero (hn := hn)
  have c1 (x : ℝ) : IsConverging fun a => Function.update (m a) k x :=
    isConverging_comp hm (g := fun m => Function.update m k x) (contDiff_pi.2 fun j => by
      by_cases hj : j = k
      · subst hj
        simpa using contDiff_const
      · simpa [hj] using contDiff_apply ℝ ℝ j)
  have c2 (a : EReal) : IsConverging fun b => Function.update (m a) k (crossTime b) :=
    isConverging_comp isConverging_crossTime (contDiff_update _ _ _)
  have h2 {m : Fin 3 → ℝ} (hm : ∀ j, m j ^ 2 = 1) {x : ℝ} (hx : x ^ 2 = 1) (j : Fin 3) :
      Function.update m k x j ^ 2 = 1 := by
    by_cases hj : j = k
    · subst hj
      simpa using hx
    · simpa [hj] using hm j
  have h3 : crossTime ⊥ ^ 2 = 1 := by norm_num [crossTime]
  have h4 : crossTime ⊤ ^ 2 = 1 := one_pow 2
  obtain ⟨K, hK, N, hN, e0⟩ := exists_haveOperators_square (hT := hT) (ν := ν) (β := β) hm hp h1 k
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN
    (isConverging_comp isConverging_crossTime (g := fun x => (x + 1) / 2) (by fun_prop))
  obtain ⟨Bb, hb⟩ : ∃ B, SliceDatum.HasGappedTerms hT (cubePerturbation ν β) (S ⊤) B :=
    exists_hasGappedTerms (c1 _) hp h1 h0 (h2 hm₁ h4) hs₁
  obtain ⟨Bc, hc⟩ : ∃ B, SliceDatum.HasGappedTerms hT (cubePerturbation ν β) (S ⊥) B :=
    exists_hasGappedTerms (c1 _) hp h1 h0 (h2 hm₁ h3) hs₁
  obtain ⟨Bf, hf⟩ : ∃ B, SliceDatum.HasGappedTerms hT (cubePerturbation ν β) (fun a => S a ⊥) B :=
    exists_hasGappedTerms (c2 _) (.const (p ⊥)) (fun _ => h1 ⊥) h0 (h2 hm₀ h4) hs₀
  obtain ⟨Bg, hg⟩ : ∃ B, SliceDatum.HasGappedTerms hT (cubePerturbation ν β) (fun a => S a ⊤) B :=
    exists_hasGappedTerms (c2 _) (.const (p ⊤)) (fun _ => h1 ⊤) h0 (h2 hm₁ h4) hs₁
  refine SliceDatum.exists_trajectorySigns_square hb hc hf hg rfl rfl rfl rfl lb lc lf lg l₀₀ l₁₀
    l₀₁ l₁₁ ?_
  filter_upwards [hR e0 hB hB' (eq_zero_of_hasRates h0 (h2 hm₁ h4) (h1 ⊤) hs₁ (e0 (crossTime ⊤) ⊤)
    (hB.apply_coe _ _) (hB' ⊤ ⊤))] with δ h hδ 𝓛 L σ hσ x x' y y' hx hx' hy hy' sb sc sf sg gb gc
    gf gg
  have k1 {a b c : EReal} (h : S a b = S ⊤ c) := eq_of_hasGappedTerms e0 hB hb h
  have k2 {a b c : EReal} (h : S a b = S ⊥ c) := eq_of_hasGappedTerms e0 hB hc h
  have k3 {a b c : EReal} (h : S a b = S c ⊥) := eq_of_hasGappedTerms e0 hB hf h
  have k4 {a b c : EReal} (h : S a b = S c ⊤) := eq_of_hasGappedTerms e0 hB hg h
  refine h hδ hσ (hx.trans (sliceTerms_congr (k1 rfl).symm δ))
    (hx'.trans (sliceTerms_congr (k2 rfl).symm δ)) (hy.trans (sliceTerms_congr (k1 rfl).symm δ))
    (hy'.trans (sliceTerms_congr (k2 rfl).symm δ)) ?_ ?_ ?_ ?_
  · rwa [cylinderOperator_congr (B' := Bb) (a' := ⊤) (b' := 0) fun t => k1 rfl]
  · rwa [cylinderOperator_congr (B' := Bc) (a' := ⊤) (b' := 0) fun t => k2 rfl]
  · rwa [cylinderOperator_congr (B' := Bf) (a' := ⊤) (b' := 0) fun t => k3 rfl]
  · rwa [cylinderOperator_congr (B' := Bg) (a' := ⊤) (b' := 0) fun t => k4 rfl]

end Square

end FurtherTheory.TorusCube
