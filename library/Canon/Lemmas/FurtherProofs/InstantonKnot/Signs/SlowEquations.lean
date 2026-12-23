/-
Slow solutions decay, and terms of order zero act on slow paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces

/-!
# Equations on slow paths

## Main results

* `FurtherProofs.InstantonKnot.hasGap_zero_of_isSymmetric`: injective symmetric operators have no
  imaginary eigenvalue.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_apply_eq_of_le`: a linear map is onto if
  it takes values in a dense part.
* `FurtherProofs.InstantonKnot.isComplexFraming_of_le`: complex framings on smaller spaces.
* `FurtherProofs.InstantonKnot.IsSlowSpace.mem_of_apply_eq_zero`: slow solutions decay at both
  ends if no limit of the equation has an imaginary eigenvalue.
* `FurtherProofs.InstantonKnot.IsBoundedTerm.apply_mem`: bounded operators keep the weights of
  paths.
* `FurtherProofs.InstantonKnot.IsSlowSpace.exists_apply`: terms of order zero act on slow paths.
* `FurtherProofs.InstantonKnot.IsPathSpace.apply_comm`: operators on paths of vectors whose terms
  are complex linear commute with the complex structure.
* `FurtherProofs.InstantonKnot.IsPathSpace.exists_isComplexFraming`: operators on paths of vectors
  with a framing have complex framings if their terms are complex linear.
-/

open Asymptotics Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Gap

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q : End ℝ S}
  {hT : SolvableOperator T} {B : Completion S →L[ℝ] Completion S}

/-- **Injective symmetric operators** have no imaginary eigenvalue. -/
theorem hasGap_zero_of_isSymmetric (hc : HasSmoothCore hT) (hB : ∀ v : S, B v = Q v)
    (hQ : ∀ n, hT.IsScaleBounded n n Q) (hQs : Q.IsSymmetric) (h0 : ∀ v, Q v - T v = 0 → v = 0) :
    HasGap T 0 B := by
  refine hasGap_of_inner_eq hB hQs fun m τ x y hm h => ?_
  obtain rfl : m = 0 := abs_nonpos_iff.1 hm
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq hc hQ hQs
  simp only [zero_smul, zero_sub, zero_add] at hv hw
  have h1 : τ * (⟪v, v⟫ + ⟪w, w⟫) = 0 := by
    have h2 := hQs.sub hT.isSymmetric v w
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hv, hw, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right] at h2
    linarith
  have h2 : τ = 0 ∨ v = 0 ∧ w = 0 := (mul_eq_zero.1 h1).imp_right fun h2 => by
    have h3 := real_inner_self_nonneg (x := v)
    have h4 := real_inner_self_nonneg (x := w)
    exact ⟨(inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith),
      (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)⟩
  obtain ⟨rfl, rfl⟩ : v = 0 ∧ w = 0 := h2.elim (fun h2 => by
    subst h2
    exact ⟨h0 v (by simpa using hv), h0 w (by simpa using hw)⟩) id
  exact ⟨Completion.coe_zero, Completion.coe_zero⟩

end Gap

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U U₁ : Submodule ℝ X} {D : X → X}

/-- A linear map is onto if it takes values in a dense part. -/
theorem WeakSpaces.Realises.exists_apply_eq_of_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {W : WeakSpaces U E F}
    {L : E →L[ℝ] F} (h : W.Realises D L) (hL : IsClosed (L.range : Set F)) (hU : U₁ ≤ U)
    (hd : DenseRange fun u : U₁ => W.value (Submodule.inclusion hU u))
    (hon : ∀ f ∈ U₁, ∃ u ∈ U, D u = f) {f : X} (hf : f ∈ U) : ∃ u ∈ U, D u = f := by
  have h1 (y : F) : y ∈ L.range := by
    refine hL.closure_subset_iff.2 ?_ (hd y)
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv, hvu⟩ := hon u u.2
    obtain ⟨x, -, hx⟩ := h.exists_weak ⟨v, hv⟩ (Submodule.inclusion hU u) hvu
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := h1 (W.value ⟨f, hf⟩)
  obtain ⟨u, -, hu⟩ := h.exists_good x ⟨f, hf⟩ hx
  exact ⟨u, u.2, hu⟩

section Framings

variable {J : X → X} {Q₀ : Set (X → ℝ)} {b : Border X X}

theorem isFraming_of_isComplexFraming (hb : b.IsComplexFraming D J J U U Q₀) :
    b.IsFraming D U U Q₀ := by
  obtain ⟨_, _, _, _, _, -, -, h⟩ := hb
  exact h

/-- Complex framings on smaller spaces. -/
theorem isComplexFraming_of_le (hb : b.IsComplexFraming D J J U U Q₀) (hU : U₁ ≤ U)
    (hb₁ : b.IsFraming D U₁ U₁ Q₀) : b.IsComplexFraming D J J U₁ U₁ Q₀ := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, -⟩ := hb
  exact ⟨k, l, ψ, Q, M, rfl, fun u hu => hQ u (hU hu), hb₁⟩

end Framings

section Kernel

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {Φ : U →ₗ[ℝ] ℝ → S} {Φ₁ : U₁ →ₗ[ℝ] ℝ → S} {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {B₀ B₁ : Completion S →L[ℝ] Completion S}

/-- **Slow solutions decay** at both ends if no limit of the equation has an imaginary
eigenvalue. -/
theorem IsSlowSpace.mem_of_apply_eq_zero (h : IsSlowSpace hT Φ 0)
    (h₁ : IsPathSpace hT Φ₁ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hU : U₁ ≤ U) (hΦ : Φ₁ = Φ ∘ₗ Submodule.inclusion hU) (hc : HasSmoothCore hT)
    (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D) (hB₀ : Tendsto B atBot (𝓝 B₀))
    (hB₁ : Tendsto B atTop (𝓝 B₁)) (g₀ : HasGap T 0 B₀) (g₁ : HasGap T 0 B₁) {u : X} (hu : u ∈ U)
    (h0 : D u = 0) : u ∈ U₁ := by
  obtain ⟨η₀, hη₀, g₀⟩ := g₀.exists_pos hT.toRegularOperator
  obtain ⟨η₁, hη₁, g₁⟩ := g₁.exists_pos hT.toRegularOperator
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hη₀ hη₁)
  obtain ⟨r, hr⟩ := (h.mem_range_iff _).1 ⟨⟨u, hu⟩, rfl⟩
  have hδ : 0 < min η r := lt_min hη r.2
  have hs := hK.isWeak ((h.solvesPath_iff hc hK hD (u := ⟨u, hu⟩) (w := 0)).2 h0)
  rw [map_zero] at hs
  have hx := coe_mem_weightedBounded (hr ⟨min η r, hδ⟩)
  have h2 := (g₀.mono (min_le_left _ _)).mem_weightedBounded (g₁.mono (min_le_right _ _))
    hT.toRegularOperator (by simpa [Completion.coe_zero, Pi.zero_def] using hs) B.continuous hx.1
    hB₀ hB₁ (δ := min η r) ((abs_of_pos hδ).trans_lt ((min_le_left _ _).trans_lt hη'))
    (isBigO_atBot_of_mem_weightedBounded hx le_rfl) (isBigO_atTop_of_mem_weightedBounded
      (weightedBounded_weightExponent_mono le_rfl (min_le_right η r) hx)) (r := η)
    ((abs_of_pos hη).trans_lt hη')
  obtain ⟨p, hp, -, hp'⟩ := hK.exists_mem_weightedPaths hc (f := 0) (zero_mem _) h2 hs
  obtain rfl : p = Φ ⟨u, hu⟩ := funext fun t => Completion.coe_injective S (hp' t)
  obtain ⟨v, hv⟩ := (h₁.mem_range_iff _).2 ⟨⟨η, hη⟩, fun _ => hp⟩
  have h3 : (v : X) = u := congrArg Subtype.val (h.injective (hΦ ▸ hv))
  exact h3 ▸ v.2

end Kernel

section Complex

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T I : End ℝ S}
  {hT : SolvableOperator T} {J : X → X}

/-- Bounded operators keep the weights of paths. -/
theorem IsBoundedTerm.apply_mem (hI : IsBoundedTerm hT I) {a b : ℝ} {p : ℝ → S}
    (hp : p ∈ weightedPaths hT a b) : (fun t => I (p t)) ∈ weightedPaths hT a b := fun n j => by
  obtain ⟨k, hk⟩ := hI.exists_isScaleBounded
  have h := ((hp (n + k) j).map (SolvableOperator.scaleMap (hk (n + k) (by omega)))).map
    (hT.inclusion ^ k)
  simpa only [SolvableOperator.scaleMap_embed, hT.inclusion_pow_embed, map_smul] using h

/-- Terms of order zero act on slow paths. -/
theorem IsSlowSpace.exists_apply {Φ : U →ₗ[ℝ] ℝ → S} {δ : ℝ} (h : IsSlowSpace hT Φ δ)
    (hI : IsBoundedTerm hT I) (u : U) : ∃ w : U, ∀ t, Φ w t = I (Φ u t) := by
  obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
  obtain ⟨w, hw⟩ := (h.mem_range_iff fun t => I (Φ u t)).2 ⟨i, fun j => hI.apply_mem (hi j)⟩
  exact ⟨w, congrFun hw⟩

/-- Terms of order zero act on paths of vectors. -/
private theorem IsPathSpace.exists_eq_apply {ι κ : Type*} {Φ : U →ₗ[ℝ] ℝ → S} {lo hi : ι → κ → ℝ}
    (h : IsPathSpace hT Φ lo hi) (hI : IsBoundedTerm hT I) (u : U) :
    ∃ v : U, Φ v = fun t => I (Φ u t) := by
  obtain ⟨i, hi'⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
  exact (h.mem_range_iff _).2 ⟨i, fun j => hI.apply_mem (hi' j)⟩

section PathSpace

variable {ι κ : Type*} [Nonempty κ] {Φ : U →ₗ[ℝ] ℝ → S} {lo hi : ι → κ → ℝ}
  (h : IsPathSpace hT Φ lo hi) (hc : HasSmoothCore hT) {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} (hK : IsOrderZero hT K B)
  (hD : IsPathOperator T K Φ D) (hI : IsBoundedTerm hT I)

include h hc hK hD hI

/-- **Operators on paths of vectors** whose terms are complex linear commute with the complex
structure. -/
theorem IsPathSpace.apply_comm (hIK : ∀ t v, T (I v) - K t (I v) = I (T v - K t v))
    (hJ : ∀ u v : U, (Φ v = fun t => I (Φ u t)) → J u = v) (u : U) : D (J u) = J (D u) := by
  choose σ hσ using h.exists_eq_apply hI
  have hσJ (u : U) : J u = σ u := hJ u _ (hσ u)
  obtain ⟨w, hw⟩ := h.exists_solvesPath hc hK u
  rw [hσJ u, hD u w hw, hσJ]
  refine hD _ _ fun t => ?_
  have h1 := hI.extension.hasFDerivAt.comp_hasDerivAt t (hw t)
  simp only [Function.comp_def, IsBoundedTerm.extension_coe, add_sub_assoc, map_add] at h1
  simpa only [hσ, add_sub_assoc, hIK] using h1

/-- **Operators on paths of vectors** with a framing have complex framings if their terms are
complex linear. -/
theorem IsPathSpace.exists_isComplexFraming (hII : ∀ v, I (I v) = -v)
    (hIK : ∀ t v, T (I v) - K t (I v) = I (T v - K t v))
    (hJ : ∀ u v : U, (Φ v = fun t => I (Φ u t)) → J u = v) {b : Border X X} {Q₀ : Set (X → ℝ)}
    (hb : b.IsFraming D U U Q₀) (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0) (hQJ : ∀ q ∈ Q₀, (fun u => -q (J u)) ∈ Q₀) :
    ∃ c : Border X X, c.IsComplexFraming D J J U U Q₀ := by
  choose σ hσ using h.exists_eq_apply hI
  have hσJ (u : U) : J u = σ u := hJ u _ (hσ u)
  have hadd (u v : U) : J (u + v : U) = J u + J v := by
    rw [hJ (u + v) (σ u + σ v) (by rw [map_add, hσ, hσ, map_add]; simp [funext_iff]), hσJ, hσJ]
    rfl
  have hsmul (c : ℝ) (u : U) : J (c • u : U) = c • J u := by
    rw [hJ (c • u) (c • σ u) (by rw [map_smul, hσ, map_smul]; simp [funext_iff]), hσJ]
    rfl
  exact FurtherProofs.InstantonKnot.exists_isComplexFraming hb (h.isLinearMap hc hK hD)
    ⟨hadd, hsmul⟩ (fun u hu => hσJ ⟨u, hu⟩ ▸ (σ ⟨u, hu⟩).2)
    (fun u hu => by
      rw [hσJ ⟨u, hu⟩, hJ (σ ⟨u, hu⟩) (-⟨u, hu⟩) (by rw [map_neg, hσ]; simp [funext_iff, hII])]
      rfl)
    (fun u hu => h.apply_comm hc hK hD hI hIK hJ ⟨u, hu⟩) hQ hsep hQJ

end PathSpace

end Complex

end FurtherProofs.InstantonKnot
