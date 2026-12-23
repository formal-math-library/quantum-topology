/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgePoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceCoefficients

/-!
# The top part of a cut trace

A cut trace is a sum over the lifts of a web to the faces.  Only the lift with the highest state at
every end contributes to the part of highest degree.

## Main definitions

* `FurtherTheorems.SLnInjective.HasHighestStates W`: all the end states of a web are highest.
* `FurtherTheorems.SLnInjective.degreePart K`: the part of degree `K` in the torus of the faces.

## Main results

* `FurtherTheorems.SLnInjective.degreePart_mk`: the part of highest degree of the value of a web.
* `FurtherTheorems.SLnInjective.degreePart_mk_eq_zero`: the parts of higher degree vanish.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- All the states at the end points of the web are highest. -/
def HasHighestStates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} (W : FramedWeb I S n) : Prop :=
  ∀ k : Fin n, (k : ℕ) + 1 ≠ n → W.states k = ∅

variable {n : ℕ} {F : Type*} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}

/-- The degree of an exponent of the faces. -/
def faceDegree (x : F × SmallVertex n → ℤ) : ℤ :=
  ∑ f : F, sideDegree fun b => x (f, b)

/-- The part of degree `K` of an element of the torus of the faces, by its coefficients. -/
def degreePart (w : Rˣ) (n : ℕ) (F : Type*) [Fintype F] (K : ℤ) :
    QuantumTorus R w (faceForm n F) →ₗ[R] (F × SmallVertex n → ℤ) → R :=
  open Classical in LinearMap.pi fun x => if faceDegree x = K then
    (Finsupp.lapply x).comp (QuantumTorus.basis w (faceForm n F)).repr.toLinearMap else 0

/-- The part of degree `K` of an element of another degree vanishes. -/
theorem degreePart_eq_zero {K K' : ℤ} {y : QuantumTorus R w (faceForm n F)}
    (hy : y ∈ exponentsIn w (faceForm n F) {x | faceDegree x = K'}) (h : K' ≠ K) :
    degreePart w n F K y = 0 := by
  funext x
  simp only [degreePart, LinearMap.pi_apply, Pi.zero_apply]
  split_ifs with hx
  · exact repr_eq_zero hy fun hx' => h (hx'.symm.trans hx)
  · rfl

/-- An element of degree `K` is determined by its part of degree `K`. -/
theorem eq_zero_of_degreePart {K : ℤ} {y : QuantumTorus R w (faceForm n F)}
    (hy : y ∈ exponentsIn w (faceForm n F) {x | faceDegree x = K})
    (h : degreePart w n F K y = 0) : y = 0 := by
  refine (QuantumTorus.basis w (faceForm n F)).repr.injective (Finsupp.ext fun x => ?_)
  rw [map_zero, Finsupp.zero_apply]
  by_cases hx : faceDegree x = K
  · have h' := congrFun h x
    simp only [degreePart, LinearMap.pi_apply, Pi.zero_apply, if_pos hx] at h'
    exact h'
  · exact repr_eq_zero hy hx

section Triangle

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)}
  {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- The exponents of the value of a web of the triangle have at most the degree of the highest
states, and less if not all the states are highest. -/
theorem exists_degree (hφ : IsTriangleHomogeneous φ₀) (U : FramedWeb (𝓡∂ 2) D n) :
    ∃ K : ℤ, φ₀ (StatedSLnSkein.mk o' R (w ^ n) U) ∈ exponentsIn w (τ.nForm n)
        {a | sideDegree (fun b => a (τ.smallVertex () b)) = K} ∧
      K ≤ {p ∈ U.carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard * stateDegree n (n - 1) ∧
      (K = {p ∈ U.carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard * stateDegree n (n - 1) ↔
        HasHighestStates U) := by
  classical
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := U.exists_param
  set X : Finset (Fin nE × Bool) :=
    Finset.univ.filter fun x => (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary D with hX
  have hinj : InjOn (fun x => (endFrame e x).proj) (X : Set (Fin nE × Bool)) := by
    intro x hx y hy h
    have h' : (endFrame e x).proj = (endFrame e y).proj := h
    exact hp.2.2.2.2.2.2.1 x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
      (by rw [h']) (by rw [h'])
  have hcard : {p ∈ U.carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard = X.card := by
    rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
    congr 1
    ext p
    constructor
    · rintro ⟨hpU, hb⟩
      obtain ⟨x, rfl⟩ := FramedWeb.exists_endFrame_eq hp hf hpU hb
      exact ⟨x, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨FramedWeb.endFrame_mem_carrier hf x, (Finset.mem_filter.1 hx).2⟩
  have hle : ∀ k : Fin n, stateDegree n k ≤ stateDegree n (n - 1) ∧
      (stateDegree n k = stateDegree n (n - 1) → (k : ℕ) + 1 = n) := by
    intro k
    have hk := k.isLt
    obtain h | h := (by omega : (k : ℕ) + 1 = n ∨ (k : ℕ) < n - 1)
    · exact ⟨le_of_eq (congrArg _ (by omega)), fun _ => h⟩
    · have := stateDegree_lt h (by omega : n - 1 < n)
      exact ⟨this.le, fun he => absurd he this.ne⟩
  have hsum : ∑ _x ∈ X, stateDegree n (n - 1) =
      {p ∈ U.carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard * stateDegree n (n - 1) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  refine ⟨∑ x ∈ X, stateDegree n (s x.1 x.2), Submodule.span_mono (image_mono fun a ha =>
    sideDegree_eq ha) (hφ U nC nE c e s hp hf hv hs), ?_, ?_⟩
  · exact hsum ▸ Finset.sum_le_sum fun x _ => (hle _).1
  · rw [← hsum, Finset.sum_eq_sum_iff_of_le fun x _ => (hle _).1]
    constructor
    · intro h k hk
      refine eq_empty_iff_forall_notMem.2 fun p hpk => hk ?_
      rw [hs] at hpk
      obtain ⟨hb, x, rfl, rfl⟩ := hpk
      exact (hle _).2 (h x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
    · intro h x hx
      by_contra hne
      have hk : ((s x.1 x.2 : Fin n) : ℕ) + 1 ≠ n := fun hk => hne (congrArg _ (by omega))
      refine eq_empty_iff_forall_notMem.1 (h _ hk) (endFrame e x).proj ?_
      rw [hs]
      exact ⟨(Finset.mem_filter.1 hx).2, x, rfl, rfl⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type*}
  {lam : IdealTriangulation S F E} {χ : F → D → S}
  {Φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] QuantumTorus R w (faceForm n F)}

/-- The degree of the product of the values of a lift. -/
theorem exists_faceDegree (hφ : IsTriangleHomogeneous φ₀) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ) {W : FramedWeb (𝓡∂ 2) S n}
    {L : F → FramedWeb (𝓡∂ 2) D n} (hL : L ∈ W.faceLifts χ) :
    ∃ K : ℤ, faceProd φ₀ L ∈ exponentsIn w (faceForm n F) {x | faceDegree x = K} ∧
      K ≤ sidePoints lam W * stateDegree n (n - 1) ∧
      (K = sidePoints lam W * stateDegree n (n - 1) ↔ ∀ f, HasHighestStates (L f)) := by
  choose K hK hle heq using fun f => exists_degree hφ (L f)
  have hsum : (sidePoints lam W : ℤ) * stateDegree n (n - 1) =
      ∑ f, ({p ∈ (L f).carrier | p.1 ∈ (𝓡∂ 2).boundary D}.ncard : ℤ) * stateDegree n (n - 1) := by
    rw [← sum_ncard_boundary_eq hτ hlam hχ hL, Nat.cast_sum, Finset.sum_mul]
  have hsub : {x : F × SmallVertex n → ℤ | ∀ f, (fun b => x (f, b)) ∈ {a | sideDegree a = K f}} ⊆
      {x | faceDegree x = ∑ f, K f} := fun x hx => Finset.sum_congr rfl fun f _ => hx f
  refine ⟨∑ f, K f, exponentsIn_mono hsub (faceProd_mem_span φ₀ L _ fun f => ?_),
    hsum ▸ Finset.sum_le_sum fun f _ => hle f, ?_⟩
  · refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
      (ofTriangle τ () (fun _ => rfl) w f).toLinearMap (hK f))
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ha, rfl⟩, (ofTriangle_e τ () (fun _ => rfl) w f a).symm⟩
  · rw [hsum, Finset.sum_eq_sum_iff_of_le fun f _ => hle f]
    exact ⟨fun h f => (heq f).1 (h f (Finset.mem_univ f)), fun h f _ => (heq f).2 (h f)⟩

omit [Fintype F] in
/-- There is at most one lift with the highest states. -/
theorem eq_of_hasHighestStates {W : FramedWeb (𝓡∂ 2) S n} {L L' : F → FramedWeb (𝓡∂ 2) D n}
    (hL : L ∈ W.faceLifts χ) (hL' : L' ∈ W.faceLifts χ) (h : ∀ f, HasHighestStates (L f))
    (h' : ∀ f, HasHighestStates (L' f)) : L = L' := by
  have hfr : ∀ f, (L f).frames = (L' f).frames := fun f => (hL.1 f).1.trans (hL'.1 f).1.symm
  have key : ∀ {U V : FramedWeb (𝓡∂ 2) D n}, U.frames = V.frames → HasHighestStates U →
      HasHighestStates V → ∀ k, U.states k ⊆ V.states k := by
    intro U V hUV hU hV k p hp
    obtain ⟨hpU, hb⟩ := U.states_subset hp
    rw [FramedWeb.carrier, hUV] at hpU
    obtain ⟨l, hl, -⟩ := V.existsUnique_states hpU hb
    have hk : (k : ℕ) + 1 = n := by_contra fun hk => eq_empty_iff_forall_notMem.1 (hU k hk) p hp
    have hl' : (l : ℕ) + 1 = n := by_contra fun hk => eq_empty_iff_forall_notMem.1 (hV l hk) p hl
    rwa [show k = l from Fin.ext (by omega)]
  exact funext fun f => FramedWeb.ext (hfr f) ((hL.1 f).2.1.trans (hL'.1 f).2.1.symm) (funext
    fun k => Subset.antisymm (key (hfr f) (h f) (h' f) k) (key (hfr f).symm (h' f) (h f) k))

/-- **The part of highest degree of the value of a web** is that of the lift with the highest
states. -/
theorem degreePart_mk (hφ : IsTriangleHomogeneous φ₀) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ)
    (hΦ : IsCutTrace φ₀ lam χ Φ) {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.IsTransverse lam.interiorEdgeSet) {L : F → FramedWeb (𝓡∂ 2) D n}
    (hL : L ∈ W.faceLifts χ) (h : ∀ f, HasHighestStates (L f)) :
    degreePart w n F (sidePoints lam W * stateDegree n (n - 1))
        (Φ (StatedSLnSkein.mk o R (w ^ n) W)) =
      degreePart w n F (sidePoints lam W * stateDegree n (n - 1)) (faceProd φ₀ L) := by
  have hfin := W.finite_faceLifts χ
  rw [hΦ W hW, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum,
    Finset.sum_eq_single L (fun L' hL' hne => ?_) fun hL' => absurd (hfin.mem_toFinset.2 hL) hL']
  obtain ⟨K, hK, -, hiff⟩ := exists_faceDegree hφ hτ hlam hχ (hfin.mem_toFinset.1 hL')
  exact degreePart_eq_zero hK fun he =>
    hne (eq_of_hasHighestStates (hfin.mem_toFinset.1 hL') hL (hiff.1 he) h)

/-- **The parts of higher degree of the value of a web vanish.** -/
theorem degreePart_mk_eq_zero (hφ : IsTriangleHomogeneous φ₀) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ)
    (hΦ : IsCutTrace φ₀ lam χ Φ) {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.IsTransverse lam.interiorEdgeSet) {K : ℤ}
    (hK : sidePoints lam W * stateDegree n (n - 1) < K) :
    degreePart w n F K (Φ (StatedSLnSkein.mk o R (w ^ n) W)) = 0 := by
  have hfin := W.finite_faceLifts χ
  rw [hΦ W hW, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun L hL => ?_
  obtain ⟨K', hK', hle, -⟩ := exists_faceDegree hφ hτ hlam hχ (hfin.mem_toFinset.1 hL)
  exact degreePart_eq_zero hK' (hle.trans_lt hK).ne

end Triangle

end FurtherTheorems.SLnInjective
