/-
Twisted forms given by their components.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Operations
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Twisted forms from components

A form with values in bilinear forms on a finite-dimensional space is the same thing as its real
components, bilinear in the two vectors.  So real forms along pairs of parallel sections that are
bilinear and correspond under the changes of the sections are the components of a twisted form;
in particular every twisted form has a twisted derivative.

## Main results

* `Gauge.AxelrodSinger.exists_bilinearValued`: a form from its components.
* `Gauge.AxelrodSinger.exists_twisted_of_components`: a twisted form from its components.
* `Gauge.AxelrodSinger.exists_twistedDeriv`: twisted derivatives exist.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- **A form with values in bilinear forms from its components**, bilinear in the vectors. -/
theorem exists_bilinearValued {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : E → E → X [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ (c : ℝ) (ξ ξ' ζ : E), g (c • ξ + ξ') ζ = c • g ξ ζ + g ξ' ζ ∧
      g ζ (c • ξ + ξ') = c • g ζ ξ + g ζ ξ') :
    ∃ A : X [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ), ∀ v ξ ζ, A v ξ ζ = g ξ ζ v := by
  classical
  have h0 : ∀ ζ, g 0 ζ = 0 ∧ g ζ 0 = 0 := fun ζ => by
    obtain ⟨h1, h2⟩ := h 1 0 0 ζ
    simp only [one_smul, add_zero] at h1 h2
    exact ⟨add_eq_left.1 h1.symm, add_eq_left.1 h2.symm⟩
  set b := finBasis ℝ E
  set f : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun c => LinearMap.toContinuousLinearMap (b.coord c)
  refine ⟨∑ c, ∑ d, (ContinuousLinearMap.toSpanSingleton ℝ
    ((f c).smulRight (f d) : E →L[ℝ] E →L[ℝ] ℝ)).compContinuousAlternatingMap (g (b c) (b d)),
    fun v ξ ζ => ?_⟩
  let Λ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => g x y v)
    (fun x x' y => by
      have := (h 1 x x' y).1
      simp only [one_smul] at this
      simp [this])
    (fun c x y => by
      have := (h c x 0 y).1
      simp only [add_zero, (h0 y).1] at this
      simp [this])
    (fun x y y' => by
      have := (h 1 y y' x).2
      simp only [one_smul] at this
      simp [this])
    (fun c x y => by
      have := (h c y 0 x).2
      simp only [add_zero, (h0 x).2] at this
      simp [this])
  have key : Λ ξ ζ = ∑ c, ∑ d, b.coord c ξ * b.coord d ζ * Λ (b c) (b d) := by
    conv_lhs => rw [← b.sum_repr ξ, ← b.sum_repr ζ]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Basis.coord_apply]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  change _ = Λ ξ ζ
  rw [key]
  simp [f, Λ, mul_comm, mul_assoc]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {O : Set (M × M)}

/-- **A twisted form from its components.**  Real forms on the members of an open cover of `O`,
each read along a pair of parallel sections, bilinear in two vectors and smooth, that correspond
under the changes of the sections, are the components of a twisted form on `O`. -/
theorem exists_twisted_of_components {κ : Type*} (hO : IsOpen O) (Oκ : κ → Set (M × M))
    (hOo : ∀ i, IsOpen (Oκ i)) (hcov : O ⊆ ⋃ i, Oκ i)
    {Uκ Wκ : κ → Set M} {sκ tκ : κ → M → P.E}
    (hs : ∀ i, IsParallelSection Θ (Uκ i) (sκ i)) (ht : ∀ i, IsParallelSection Θ (Wκ i) (tκ i))
    (hOκ : ∀ i, Oκ i ⊆ Uκ i ×ˢ Wκ i)
    (g : κ → E → E → (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ)
    (hlin : ∀ i, ∀ z ∈ O, z ∈ Oκ i → ∀ (c : ℝ) (ξ ξ' ζ : E),
      g i (c • ξ + ξ') ζ z = c • g i ξ ζ z + g i ξ' ζ z ∧
        g i ζ (c • ξ + ξ') z = c • g i ζ ξ z + g i ζ ξ' z)
    (hg : ∀ i j, ∀ z ∈ O, z ∈ Oκ i → z ∈ Oκ j → ∀ a b : G, sκ j z.1 = op a • sκ i z.1 →
      tκ j z.2 = op b • tκ i z.2 → ∀ ξ ζ,
        g j ξ ζ z = g i (adjointMap I a ξ) (adjointMap I b ζ) z)
    (hsm : ∀ i ξ ζ, Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (Oκ i ∩ O) (g i ξ ζ)) :
    ∃ L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ O L ∧
        ∀ i, ∀ z ∈ O, z ∈ Oκ i → ∀ ξ ζ, pairComponent L (sκ i) (tκ i) ξ ζ z = g i ξ ζ z := by
  classical
  have key : ∀ i (z : M × M), ∃ A : (E₃ × E₃) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
      z ∈ O → z ∈ Oκ i → ∀ v ξ ζ, A v ξ ζ = g i ξ ζ z v := fun i z => by
    by_cases hz : z ∈ O ∧ z ∈ Oκ i
    · obtain ⟨A, hA⟩ := exists_bilinearValued
        (fun ξ ζ => (show (E₃ × E₃) [⋀^Fin k]→L[ℝ] ℝ from g i ξ ζ z))
        fun c ξ ξ' ζ => hlin i z hz.1 hz.2 c ξ ξ' ζ
      exact ⟨A, fun _ _ => hA⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
  choose F hF using key
  obtain ⟨L, hLe, hL⟩ := exists_twisted_of_local (Θ := Θ) O Oκ Uκ Wκ sκ tκ hs ht hOκ F
    fun i j z hz hi hj a b ha hb => by
      refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
        ContinuousLinearMap.ext fun ζ => ?_
      show F j z v ξ ζ = F i z v _ _
      rw [hF j z hz hj v ξ ζ, hg i j z hz hi hj a b ha hb]
      exact (hF i z hz hi v _ _).symm
  have hcomp : ∀ i, ∀ z ∈ O, z ∈ Oκ i → ∀ ξ ζ,
      pairComponent L (sκ i) (tκ i) ξ ζ z = g i ξ ζ z := fun i z hz hi ξ ζ => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    show L (sκ i z.1) (tκ i z.2) v ξ ζ = _
    rw [hL i z hz hi]
    exact hF i z hz hi v ξ ζ
  refine ⟨L, hLe.smooth_of_local fun z hz => ?_, hcomp⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz)
  exact ⟨Uκ i, Wκ i, sκ i, tκ i, hs i, ht i, (hOκ i hi).1, (hOκ i hi).2, Oκ i ∩ O,
    ((hOo i).inter hO).mem_nhds ⟨hi, hz⟩, (hOo i).inter hO,
    fun ξ ζ => (hsm i ξ ζ).congr ((hOo i).inter hO) fun w hw => hcomp i w hw.2 hw.1 ξ ζ⟩

variable {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
  (E →L[ℝ] E →L[ℝ] ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- The components are linear in each vector. -/
theorem pairComponent_linear (s t : M → P.E) (c : ℝ) (ξ ξ' ζ : E) :
    pairComponent L s t (c • ξ + ξ') ζ =
        c • pairComponent L s t ξ ζ + pairComponent L s t ξ' ζ ∧
      pairComponent L s t ζ (c • ξ + ξ') =
        c • pairComponent L s t ζ ξ + pairComponent L s t ζ ξ' := by
  constructor <;> funext z <;> refine ContinuousAlternatingMap.ext fun v => ?_
  · show L (s z.1) (t z.2) v (c • ξ + ξ') ζ =
      c * L (s z.1) (t z.2) v ξ ζ + L (s z.1) (t z.2) v ξ' ζ
    simp
  · show L (s z.1) (t z.2) v ζ (c • ξ + ξ') =
      c * L (s z.1) (t z.2) v ζ ξ + L (s z.1) (t z.2) v ζ ξ'
    simp

/-- **Twisted derivatives exist.** -/
theorem exists_twistedDeriv
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hO : IsOpen O) (hL : IsTwistedOn Θ O L) :
    ∃ D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ O D ∧ IsTwistedDerivOn Θ O L D := by
  choose U s hs hx using hsec
  have hsm : ∀ (i : M × M) (ξ ζ : E), Manifold.IsSmoothFormOn I₂ ((U i.1 ×ˢ U i.2) ∩ O)
      (pairComponent L (s i.1) (s i.2) ξ ζ) :=
    fun i => hL.smooth _ _ _ _ (hs i.1) (hs i.2)
  have hev : ∀ (i : M × M) (z : M × M), z ∈ U i.1 ×ˢ U i.2 →
      ∀ j : M × M, z ∈ U j.1 ×ˢ U j.2 → ∀ a b : G, s j.1 z.1 = op a • s i.1 z.1 →
        s j.2 z.2 = op b • s i.2 z.2 →
        ∀ᶠ w in 𝓝 z, s j.1 w.1 = op a • s i.1 w.1 ∧ s j.2 w.2 = op b • s i.2 w.2 := by
    intro i z hi j hj a b ha hb
    obtain ⟨a', ha'⟩ := exists_eventually_smul_eq (hs i.1) (hs j.1) hi.1 hj.1
    obtain ⟨b', hb'⟩ := exists_eventually_smul_eq (hs i.2) (hs j.2) hi.2 hj.2
    obtain rfl : a = a' := P.smul_left_injective _ (ha.symm.trans ha'.self_of_nhds)
    obtain rfl : b = b' := P.smul_left_injective _ (hb.symm.trans hb'.self_of_nhds)
    exact ((continuous_fst.tendsto z).eventually ha').and
      ((continuous_snd.tendsto z).eventually hb')
  obtain ⟨D, hD, hDc⟩ := exists_twisted_of_components (Θ := Θ) hO
    (fun i : M × M => U i.1 ×ˢ U i.2) (fun i => (hs i.1).1.prod (hs i.2).1)
    (fun z _ => mem_iUnion.2 ⟨z, hx z.1, hx z.2⟩) (fun i => hs i.1) (fun i => hs i.2)
    (fun _ => subset_rfl)
    (fun i ξ ζ => Manifold.extDeriv I₂ (pairComponent L (s i.1) (s i.2) ξ ζ))
    (fun i z hz hi c ξ ξ' ζ => by
      have hsm' : ∀ ξ ζ : E, Manifold.IsSmoothFormOn I₂ ((U i.1 ×ˢ U i.2) ∩ O)
          (c • pairComponent L (s i.1) (s i.2) ξ ζ) := fun ξ ζ => (hsm i ξ ζ).smul c
      constructor
      · rw [(pairComponent_linear _ _ c ξ ξ' ζ).1,
          (hsm' ξ ζ).extDeriv_add (hsm i ξ' ζ) ⟨hi, hz⟩, Manifold.extDeriv_smul]
        rfl
      · rw [(pairComponent_linear _ _ c ξ ξ' ζ).2,
          (hsm' ζ ξ).extDeriv_add (hsm i ζ ξ') ⟨hi, hz⟩, Manifold.extDeriv_smul]
        rfl)
    (fun i j z hz hi hj a b ha hb ξ ζ => Manifold.extDeriv_congr_of_eventuallyEq
      ((hev i z hi j hj a b ha hb).mono fun w hw =>
        hL.equivariant.pairComponent_eq hw.1 hw.2 ξ ζ))
    (fun i ξ ζ => (hsm i ξ ζ).extDeriv (((hs i.1).1.prod (hs i.2).1).inter hO))
  exact ⟨D, hD, hL.equivariant.derivOn_of_local hD.equivariant fun z hz =>
    ⟨U z.1, U z.2, s z.1, s z.2, hs z.1, hs z.2, hx z.1, hx z.2,
      fun ξ ζ => (hDc z z hz ⟨hx z.1, hx z.2⟩ ξ ζ).symm⟩⟩

end Gauge.AxelrodSinger

end
