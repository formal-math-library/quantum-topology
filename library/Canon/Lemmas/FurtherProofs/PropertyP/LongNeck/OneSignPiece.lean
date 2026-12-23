/-
Halves on which the solutions near the connection zero have one sign, as pieces of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.OneSignHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SmallUnion

/-!
# Halves with one sign as pieces of nets

Let the slices of a half of a twisted space be several three-manifolds `N e`.  If the solutions near
the connection zero have one sign, then the half has data in general position for small terms on the
`N e`.  Some of its solutions tend to given critical points which are gauge equivalent to zero, and
their relative signs are `1`.

## Main definitions

* `FurtherProofs.PropertyP.MixedPiece.HasOneSign`: the solutions with the given limits have one
  sign.
* `FurtherProofs.PropertyP.TwistedHalf.mixedPiece`: a half with data and solutions.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_mixedPiece_of_hasOneSign`
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- There are solutions with the limits `k₀` at the ends.  They are near each other, and the
relative signs of their linearised problems are `1`. -/
structure MixedPiece.HasOneSign {ϑ K E : Type} [Fintype ϑ] {N : E → Type} (p : MixedPiece ϑ N K)
    (k₀ : E → K) : Prop where
  exists_point_eq : ∃ v, p.point v = k₀
  limit_eq {v v' : p.solutions} : p.point v = k₀ → p.point v' = k₀ → p.limit v = p.limit v'
  gauge_eq {v v' : p.solutions} : p.point v = k₀ → p.point v' = k₀ → p.gauge v = p.gauge v'
  isNear {v v' : p.solutions} : p.point v = k₀ → p.point v' = k₀ →
    IsNear p.half.toPiece.frame (p.value v).1 (p.value v').1
  relSign_eq {v v' : p.solutions} {D D' : TwistedJets (twistForm pairTwist) imaginaryForms
      p.half.toPiece.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume p.half.toPiece.frame)}
    {l l' : TwistedJets (twistForm pairTwist) imaginaryForms p.half.toPiece.isLocalFrameOn →L[ℝ]
      Fin p.places.length → ℍ[ℝ] × ℂ} : p.point v = k₀ → p.point v' = k₀ →
    IsInsertionLinearization p.perturbation p.insertions (p.value v).1 (p.value v).2 D l →
    IsInsertionLinearization p.perturbation p.insertions (p.value v').1 (p.value v').2 D' l' →
      relSign (border D l (p.insertions.derivPoints pairTwist (p.value v).1 (p.value v).2))
        (border D' l' (p.insertions.derivPoints pairTwist (p.value v').1 (p.value v').2)) = 1

variable {ϑ K E M : Type} {N : E → Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [CompactSpace M]
  [T2Space M]

/-- A half whose slices are the three-manifolds `N e`, with data and solutions. -/
abbrev TwistedHalf.mixedPiece {g : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} (L : TwistedHalf g A c)
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ) (φ : ∀ e, N e → M)
    {l : List (Place L.toPiece)} (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ) {Z : Type} [Fintype Z]
    (k : Z → E → K) (z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece))
    (ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]) (w : Z → M → ℍ[ℝ]) : MixedPiece ϑ N K where
  slices := M
  frame := g
  isFrame := hg
  turn := A
  field := c
  half := L
  copy := φ
  places := l
  perturbation := P
  insertions := C
  solutions := Z
  point := k
  value := z
  limit := ξ
  gauge := w

section Part

variable [∀ e, TopologicalSpace (N e)] [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)]
  [∀ e, MulAction (Fin 2 → ℤˣ) (N e)] {g : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y} {φ : ∀ e, N e → M}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [CompactSpace M]
  [T2Space M] in
/-- Gauge transformations on the parts are one on the disjoint union. -/
private theorem exists_gaugeTransform_union
    (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (f e) g (φ e))
    (hb : Bijective fun p : Σ e, N e => φ p.1 p.2) {X : Fin 3 → M → ℍ[ℝ]}
    (hX : ∀ e, ∃ v ∈ gaugeGroup (𝓡 3) pairTwist,
      gaugeTransform (f e) v (fun i y => X i (φ e y)) = 0) :
    ∃ v ∈ gaugeGroup (𝓡 3) pairTwist, gaugeTransform g v X = 0 := by
  choose u hu huX using hX
  obtain ⟨v, hv⟩ := exists_eq_of_parts hb u
  have hvu : ∀ e, (fun y => v (φ e y)) = u e := fun e => funext (hv e)
  have hs : ∀ z, ∃ e y, φ e y = z := fun z => by
    obtain ⟨⟨e, y⟩, hz⟩ := hb.2 z
    exact ⟨e, y, hz⟩
  have hvg : v ∈ gaugeGroup (𝓡 3) pairTwist := by
    refine ⟨fun z => ?_, fun z => ?_, fun k z => ?_⟩ <;> obtain ⟨e, y, rfl⟩ := hs z
    · refine contMDiffAt_of_comp_isLocalDiffeomorphAt ((hφ e).isLocalDiffeomorph y) ?_
      rw [hvu]
      exact (hu e).1 y
    · rw [hv]
      exact (hu e).2.1 y
    · rw [← (hφ e).map_smul, hv, hv]
      exact (hu e).2.2 k y
  refine ⟨v, hvg, funext₂ fun i z => ?_⟩
  obtain ⟨e, y, rfl⟩ := hs z
  rw [← (hφ e).gaugeTransform_apply hvg X i y, hvu, huX]
  rfl

end Part

section Slice

variable {o₁ : Manifold.Orientation (𝓡 3) M} {g : OrientedFrame o₁}

omit [Nonempty M] [CompactSpace M] [T2Space M] in
/-- Small terms are small for any larger bound. -/
private theorem hasSize_mono {S : SliceTerm g.isFrame pairTwist} {a b : ℝ≥0} (hab : a ≤ b)
    (h : S.HasSize a) : S.HasSize b where
  formSize_le y hA := (h.formSize_le y hA).trans (ENNReal.coe_le_coe.2 hab)
  eLpNorm_deriv_le hA ha := (h.eLpNorm_deriv_le hA ha).trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 hab) _)
  abs_function_le hA := (h.abs_function_le hA).trans (NNReal.coe_le_coe.2 hab)

omit [Nonempty M] in
/-- The level with the number `δ` at the start of the flow. -/
private theorem level_eq_signFlow_add {ht : IsTwist g.toFun pairTwist}
    (S : SliceTerm g.isFrame pairTwist)
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume g.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume g.toFun))}
    (hK₀ : K₀ ∈ symmOps _) (δ : ℝ) {β : Fin 3 → M → ℍ[ℝ]} (hβ : IsConnection (𝓡 3) pairTwist β) :
    S.level ht K₀ hβ =
      SliceTerm.signFlow ht K₀ δ 1 + S.level ht (δ • ContinuousLinearMap.id ℝ _) hβ := by
  have h1 : ∀ r : ℝ, r = 1 → (boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms
      g.isFrame) (sliceOperator ht g.isFrame) K₀ (δ • ContinuousLinearMap.id ℝ _) : ℝ) =
        r * boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms g.isFrame)
          (sliceOperator ht g.isFrame) K₀ ((r * δ) • ContinuousLinearMap.id ℝ _) := by
    rintro _ rfl
    rw [one_mul, one_mul]
  exact (SliceTerm.level_eq_add hK₀ (smul_id_mem_symmOps δ) hβ).trans
    (congrArg (· + _) (h1 _ (by simp)))

omit [Nonempty M] in
/-- The kernel at the connection zero. -/
private theorem eq_zero_of_hasNoKernel {ht : IsTwist g.toFun pairTwist}
    {S : SliceTerm g.isFrame pairTwist} (h : S.HasNoKernel ht (isConnection_zero _))
    {x : ↥(twistedJets (twistForm pairTwist) imaginaryForms g.isFrame)}
    (hx : sliceOperator ht g.isFrame x = 0) (hx' : S.operator (isConnection_zero (𝓡 3))
      (twistedValue (twistForm pairTwist) imaginaryForms g.isFrame x) = 0) : x = 0 := by
  rw [SliceTerm.HasNoKernel, connectionTerm_zero, zero_add] at h
  refine h (((congrArg₂ (· + ·) hx hx').trans (add_zero 0)).trans (map_zero _).symm)

end Slice

variable [Fintype E] [∀ e, TopologicalSpace (N e)]
  [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)] [∀ e, IsManifold (𝓡 3) ∞ (N e)]
  [∀ e, MeasurableSpace (N e)] [∀ e, BorelSpace (N e)] [∀ e, CompactSpace (N e)]
  [∀ e, T2Space (N e)] [∀ e, MulAction (Fin 2 → ℤˣ) (N e)]
  {o : ∀ e, Manifold.Orientation (𝓡 3) (N e)} {f : ∀ e, OrientedFrame (o e)}
  {ht : ∀ e, IsTwist (f e).toFun pairTwist} {V : ∀ e, Set (N e)}
  {K₀ : ∀ e, ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (f e).toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (f e).toFun))}
  {T : ∀ e, NeckTerm (f e).isFrame K}
  {o₁ : Manifold.Orientation (𝓡 3) M} {g : OrientedFrame o₁}
  {ht₁ : IsTwist g.toFun pairTwist} {φ : ∀ e, N e → M} {δ : ℝ}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}

omit [Nonempty M] in
/-- A number is no eigenvalue on a disjoint union, if it is none on the parts. -/
private theorem injective_sliceOperator_union
    (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (f e).toFun g.toFun (φ e))
    (hb : Bijective fun p : Σ e, N e => φ p.1 p.2)
    (hδ : ∀ e, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f e).isFrame) (sliceOperator (ht e) (f e).isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms g.isFrame)
      (sliceOperator ht₁ g.isFrame) (δ • ContinuousLinearMap.id ℝ _)) := by
  obtain ⟨U, V, hU, -⟩ := exists_isOperatorSum hφ hb g.isFrame (fun e => (f e).isFrame) ht₁ ht
  refine hU.injective_perturbed ?_ hδ
  exact fun v e => congrFun (map_smul V δ v) e

/-- The term on the disjoint union which is given by small terms on the parts. -/
private theorem exists_isSmallMinimum_union {L : TwistedHalf g.toFun A c}
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (f e).toFun g.toFun (φ e))
    (hb : Bijective fun p : Σ e, N e => φ p.1 p.2) (hT : ∀ e, (T e).IsRegular (ht e) (V e) (K₀ e))
    (hK₀ : ∀ e, K₀ e ∈ symmOps _)
    (hδ : ∀ e, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f e).isFrame) (sliceOperator (ht e) (f e).isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    {θ θ₀ : ℝ≥0} (hθ₀ : Fintype.card E * θ₀ ≤ θ) (hTs : ∀ e, (T e).term.HasSize θ₀)
    (hTg : ∀ e, (T e).term.HasGradientBound θ₀) (hT0 : ∀ e, (T e).term.toFun 0 = 0) {k₀ : E → K}
    (hk₀ : ∀ e, ∃ v ∈ gaugeGroup (𝓡 3) pairTwist,
      gaugeTransform (f e).toFun v ((T e).point (k₀ e)) = 0) :
    ∃ (S : SliceTerm g.isFrame pairTwist) (X : (E → K) → Fin 3 → M → ℍ[ℝ]),
      S.IsLoopSum ht₁ (⋃ e, φ e '' V e) ∧
      S.IsNeckSystem (⋃ e, φ e '' V e) X (fun k => ∑ e, (T e).level (k e)) ∧
      (∀ e D i y, S.toFun D i (φ e y) = (T e).term.toFun (fun i y => D i (φ e y)) i y) ∧
      (∀ e D d i y, S.deriv D d i (φ e y) =
        (T e).term.deriv (fun i y => D i (φ e y)) (fun i y => d i (φ e y)) i y) ∧
      (∀ k e i y, X k i (φ e y) = (T e).point (k e) i y) ∧
      L.HasIndexFormula S X (fun k => ∑ e, (T e).level (k e))
        (∑ e, SliceTerm.signFlow (ht e) (K₀ e) δ 1 - L.degree δ) ∧
      S.IsSmallMinimum ht₁ θ ∧
      ∃ v ∈ gaugeGroup (𝓡 3) pairTwist, gaugeTransform g.toFun v (X k₀) = 0 := by
  obtain ⟨S, X, hS, hX, h1, h2, h3⟩ := SliceTerm.exists_isNeckSystem_union (hf := g.isFrame)
    (ht := ht₁) hφ hb (fun e => (hT e).isLoopSum) fun e => (hT e).isNeckSystem
  have hXc := fun k => (hX.isQuietSystem.isCritical k).1
  have h4 : ∀ k e, (fun i y => X k i (φ e y)) = (T e).point (k e) := fun k e =>
    funext₂ fun i y => h3 k e i y
  -- the levels
  have h5 : ∀ k e, ∃ hx : IsConnection (𝓡 3) pairTwist fun i y => X k i (φ e y),
      (T e).term.HasNoKernel (ht e) hx ∧ (T e).level (k e) = SliceTerm.signFlow (ht e) (K₀ e) δ 1 +
        (T e).term.level (ht e) (δ • ContinuousLinearMap.id ℝ _) hx := fun k e => by
    rw [h4]
    exact ⟨_, (hT e).hasNoKernel (k e), ((hT e).level_eq (k e)).trans
      (level_eq_signFlow_add _ (hK₀ e) δ _)⟩
  choose hx hk hl using h5
  have hker : ∀ k, S.HasNoKernel ht₁ (hXc k) := fun k =>
    SliceTerm.hasNoKernel_union hφ hb h2 (hXc k) (hx k) (hk k)
  have hm : ∀ k, ∑ e, (T e).level (k e) = ∑ e, SliceTerm.signFlow (ht e) (K₀ e) δ 1 +
      S.level ht₁ (δ • ContinuousLinearMap.id ℝ _) (hXc k) := fun k =>
    (Finset.sum_congr rfl fun e _ => hl k e).trans (Finset.sum_add_distrib.trans
      (congrArg (_ + ·) (SliceTerm.level_union hφ hb h2 (hXc k) (hx k)).symm))
  -- the connection zero
  obtain ⟨v, hv, hvX⟩ := exists_gaugeTransform_union hφ hb (X := X k₀) fun e => by
    rw [h4]
    exact hk₀ e
  refine ⟨S, X, hS, hX, h1, h2, h3, fun b P B k D hP hB hB' hBk hD => ?_,
    { hasSize_mono hθ₀ (SliceTerm.hasSize_union hφ hb h1 h2 hTs) with
      hasGradientBound := ?_
      toFun_zero := funext₂ fun i z => ?_
      eq_zero := fun x hx hx' => ?_ }, v, hv, hvX⟩
  · obtain ⟨h6, h7⟩ := L.hasIndexFormula (injective_sliceOperator_union (ht₁ := ht₁) hφ hb hδ)
      hX.isQuietSystem hker hP hB hB' hBk hD
    have h8 : ∀ {a b c d s : ℝ}, c = s + b → a + b - -d = a + c - (s - d) := fun h => by
      rw [h]
      ring
    exact ⟨h6, h7.trans (h8 (hm k))⟩
  · have h6 := SliceTerm.hasGradientBound_union hφ hb h1 hTg
    refine ⟨h6.nonneg, fun hA => (h6.integral_sq_le hA).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_trans ?_ hθ₀)) (h6.nonneg hA))⟩
    have : Nonempty E := ⟨(hb.2 (Classical.arbitrary M)).choose.1⟩
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast Fintype.card_pos (α := E))
  · obtain ⟨⟨e, y⟩, rfl⟩ := hb.2 z
    exact (h1 e 0 i y).trans (congrFun (congrFun (hT0 e) i) y)
  · exact eq_zero_of_hasNoKernel ((hker k₀).gaugeTransform hv (isConnection_zero _) hvX.symm) hx hx'

variable [Finite K] {κ : E → Type} [∀ e, Finite (κ e)]
  {Ψ : ∀ e, κ e → TorusColumn (𝓡 3) (N e) (Fin 2 → ℤˣ)} {L : TwistedHalf g.toFun A c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [PreconnectedSpace L.toPiece]

/-- **A half with one sign as a piece of nets.**  The slices are the three-manifolds `N e`. -/
theorem TwistedHalf.exists_mixedPiece_of_hasOneSign (h0 : L.card = 0)
    (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (f e).toFun g.toFun (φ e))
    (hb : Bijective fun p : Σ e, N e => φ p.1 p.2) (hT : ∀ e, (T e).IsRegular (ht e) (V e) (K₀ e))
    (hK₀ : ∀ e, K₀ e ∈ symmOps _)
    (hδ : ∀ e, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f e).isFrame) (sliceOperator (ht e) (f e).isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hΨ : ∀ e, IsColumnSystem (V e) (Ψ e)) (hV : ∀ e, IsOpen (V e))
    (hVG : ∀ e, ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V e, g • y ∈ V e) {θ θ₀ : ℝ≥0} (hθ : 0 < θ)
    (h : HasOneSign L.toPiece.isLocalFrameOn g.isFrame ht₁ L.neckTime A L.neck θ)
    (hθ₀ : Fintype.card E * θ₀ ≤ θ) (hTs : ∀ e, (T e).term.HasSize θ₀)
    (hTg : ∀ e, (T e).term.HasGradientBound θ₀) (hT0 : ∀ e, (T e).term.toFun 0 = 0) {k₀ : E → K}
    (hk₀ : ∀ e, ∃ v ∈ gaugeGroup (𝓡 3) pairTwist,
      gaugeTransform (f e).toFun v ((T e).point (k₀ e)) = 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length)
        (Fin n) ℂ) (r₀ : ℝ≥0), ∀ r ≥ r₀, ∃ (Z : Type) (_ : Fintype Z) (k : Z → E → K) (z : _)
      (ξ : _) (w : _), (L.mixedPiece (N := N) g.isFrame φ P C k z ξ w).IsRegular r 1 T V
        (∑ e, SliceTerm.signFlow (ht e) (K₀ e) δ 1 - L.degree δ) ∧
      (L.mixedPiece (N := N) g.isFrame φ P C k z ξ w).HasOneSign k₀ := by
  obtain ⟨S, X, hS, hX, h1, h2, h3, hi, hSθ, v, hv, hvX⟩ := exists_isSmallMinimum_union (ht₁ := ht₁)
    (L := L) hφ hb hT hK₀ hδ hθ₀ hTs hTg hT0 hk₀
  obtain ⟨n₀, h6⟩ := L.exists_isSolutionFamily_of_hasOneSign h0 hX hS hi
    (isColumnSystem_union hφ hb hΨ) (isOpen_iUnion fun e =>
      (hφ e).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (hV e)) (fun g y hy => by
        obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨e, g • z, hVG e g z hz, (hφ e).map_smul g z⟩) hθ h hSθ hv hvX
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P, C, r₀, h7, h8⟩ := h6 n hn
  refine ⟨P, C, r₀, fun r hr => ?_⟩
  obtain ⟨Z, _, k, z, ξ, w, h9, hk₁, h10⟩ := h8 r hr
  refine ⟨Z, ‹_›, k, z, ξ, w, ⟨S, X, ⟨fun D e i y => ?_, fun D d e i y => ?_, fun k e i y => ?_⟩,
    ⟨ht₁, hS⟩, ?_, ?_⟩, ⟨hk₁, fun hs hs' => (h10 _ hs).1.trans (h10 _ hs').1.symm,
      fun hs hs' => (h10 _ hs).2.1.trans (h10 _ hs').2.1.symm,
      fun hs hs' => (h10 _ hs).2.2.2.trans (h10 _ hs').2.2.2.symm,
      fun hs hs' => h7 _ (h10 _ hs).2.2 _ (h10 _ hs').2.2 _ _ _ _ _ _⟩⟩
  · simpa using h1 e D i y
  · simpa using h2 e D d i y
  · simpa using h3 k e i y
  · simpa using hX
  · simpa using h9

end FurtherProofs.PropertyP
