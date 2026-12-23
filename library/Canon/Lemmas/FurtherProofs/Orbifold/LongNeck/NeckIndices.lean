/-
The numbers of a four-manifold with a neck are the sums of those of its halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.FarParts
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.FieldEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Exponent
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterFamily
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Products

/-!
# Numbers and necks

Over a four-manifold with cylindrical ends the index of the linearised equation is four times the
charge plus a number which depends on the limits only.  If some of the ends of two manifolds are
joined in a neck, the numbers of the whole are the sums of those of the halves.  The parts of these
numbers which do not depend on the limits have sums, too, so the numbers of the whole are determined
by the halves also if there are no critical connections on the neck.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.charge_eq_add`,
  `FurtherProofs.Orbifold.LongNeck.JoinsEnds.charge_zero_eq_add`: the charge.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.innerPart_eq_add`: the parts which do not depend
  on the limits.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.eq_add_of_hasIndices`: the numbers.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_eq_add`,
  `FurtherProofs.Orbifold.LongNeck.IsStretching.exists_eventually_eq`: longer and longer
  necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (imaginaryPair_imaginarySymbol)

open FurtherProofs.InstantonKnot (imaginaryPair_imaginarySymbol_zero imaginarySymbol)

open FurtherProofs.InstantonKnot (isDiracSymbol_imaginarySymbol)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

open FurtherProofs.InstantonKnot (imaginaryPair_imaginarySymbol)

open FurtherProofs.InstantonKnot (imaginaryPair_imaginarySymbol_zero imaginarySymbol)

open FurtherProofs.InstantonKnot (isDiracSymbol_imaginarySymbol)

omit [J.Boundaryless] in
/-- A multiple of the time on a cylinder. -/
private theorem isExponent_time (N : SliceDatum J) (δ : ℝ) :
    N.frame.cylinder.IsExponent fun p => δ * (1 * p.1) :=
  (N.frame.isNeckTime_cylinder (mul_one 1)).isExponent.const_mul δ

omit [J.Boundaryless] in
private theorem frameDeriv_time (N : SliceDatum J) (δ : ℝ) (p : ℝ × N.Slice) (i : Fin 4) :
    N.frame.cylinder.frameDeriv i (fun p => δ * (1 * p.1)) p =
      (Pi.single 0 δ : Fin 4 → ℝ) i := by
  rw [(N.frame.isNeckTime_cylinder (mul_one 1)).isExponent.frameDeriv_const_mul]
  simp only [one_mul]
  rw [N.frame.frameDeriv_fst, Pi.single_apply, mul_ite, mul_one, mul_zero]

omit [J.Boundaryless] in
/-- Bounded times on a cylinder. -/
private theorem isCompact_time (N : SliceDatum J) (a : ℝ) :
    IsCompact {p : ℝ × N.Slice | |1 * p.1| ≤ a} := by
  have h : {p : ℝ × N.Slice | |1 * p.1| ≤ a} = Icc (-a) a ×ˢ univ := by
    ext p
    simp [abs_le]
  exact h ▸ isCompact_Icc.prod isCompact_univ

/-- **The equation with a weight over a cylinder** is an isomorphism. -/
private theorem isInvertible_weightTerm {N : SliceDatum J} {δ : ℝ} (h : N.HasGap δ) :
    (N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol
      (N.frame.cylinder.weightTerm imaginarySymbol (N.isExponent_time δ))).IsInvertible := by
  obtain ⟨c, hc, hD⟩ := h
  have hF (s : ℝ) (k : Fin 1 ⊕ Fin 1) := ((N.translated s).toEnd k).isSliceBundle_imaginaryForms
  have hF' (s : ℝ) (k : Fin 1 ⊕ Fin 1) := ((N.translated s).toEnd k).isSliceBundle_imaginaryValues
  have hP (s : ℝ) (k : Fin 1 ⊕ Fin 1) :=
    ((N.translated s).toEnd k).bundle.isParallelSymbol_imaginaryPairs
  have hD' (s : ℝ) (k : Fin 1 ⊕ Fin 1) : IsSliceOperator ((hP s k).operator + δ • LinearMap.id)
      ((hP s k).operator + δ • LinearMap.id) c := by
    rcases k with k | k <;> exact hD
  have h1 (s : ℝ) := isEndOperator_weightTerm (N.translated s).isEndSystem one_pos (hF s)
    imaginaryPair_imaginarySymbol_zero (hP s) imaginaryPair_imaginarySymbol (N.isExponent_time δ)
    (c := fun _ => δ) fun k p _ i => N.frameDeriv_time δ _ i
  have h2 := QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_isEndOperator
    isDiracSymbol_imaginarySymbol (N.translated 0).isEndSystem (hF 0) (hF' 0)
      (N.frame.cylinder.isLayered_weightTerm _ _ _) (h1 0) one_pos (hD' 0) hc
  refine MetricBundle.isInvertible_diracOperator h2 hc (fun K u hK hu => ?_) fun K u hK hu => ?_
  · obtain ⟨s, hs⟩ := N.exists_subset_time hu.isCompact 1
    exact (h1 s).mul_norm_jetValue_le (N.translated s).isEndSystem (hF s) one_pos (hD' s) hc.le hK
      hu hs
  · obtain ⟨s, hs⟩ := N.exists_subset_time hu.isCompact 1
    exact (h1 s).mul_norm_jetValue_le_adjoint (N.translated s).isEndSystem (hF s) (hF' s) one_pos
      (hD' s) hc.le hK hu hs QuaternionBundle.isParallelSymbol_imaginarySymbol.inner_diracOperator

/-- The index of the equation with a weight over a cylinder. -/
private theorem isFredholm_index_eq_zero {N : SliceDatum J} {δ : ℝ} (h : N.HasGap δ) :
    (N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol
      (N.frame.cylinder.weightTerm imaginarySymbol (N.isExponent_time δ))).IsFredholm ∧
    (N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol (N.frame.cylinder.weightTerm
      imaginarySymbol (N.isExponent_time δ))).toLinearMap.index = 0 := by
  obtain ⟨e, he⟩ := isInvertible_weightTerm h
  rw [← he]
  exact ⟨FloerAnalysis.isFredholm_equiv e, LinearEquiv.index_eq_zero (e := e.toLinearEquiv)⟩

end SliceDatum

namespace LongNeck

open FurtherProofs.InstantonKnot (imaginaryPair_imaginarySymbol)

open FurtherProofs.InstantonKnot (imaginaryPair_imaginarySymbol_zero imaginarySymbol)

open FurtherProofs.InstantonKnot (isDiracSymbol_imaginarySymbol)

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

omit [I.Boundaryless] in
/-- Weights on the halves give one on the whole. -/
private theorem JoinsEnds.exists_isExponent (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (δ : ℝ) :
    ∃ ψ, T.IsExponent ψ ∧ HasSlope (fun k => (W.toEnd k).toEnd) ψ δ ∧
      (∀ x ∈ X.left.source, ∀ i, T.frameDeriv i ψ (X.left x) = T'.frameDeriv i
        (fun x => δ * signedTime W'.time (fun k => (W'.toEnd k).toEnd) x) x) ∧
      ∀ x ∈ X.right.source, ∀ i, T.frameDeriv i ψ (X.right x) = T''.frameDeriv i
        (fun x => δ * signedTime W''.time (fun k => (W''.toEnd k).toEnd) x) x := by
  have e₁ := W'.isEndSystem
  have e₂ := W''.isEndSystem
  obtain ⟨ψ, hψ, h1, h2⟩ := X.exists_isExponent (e₁.isExponent_signedTime.const_mul δ)
    (e₂.isExponent_signedTime.const_mul δ) (c := δ * (2 * r + 2)) fun x hx y hy hxy => by
      rw [X.isNeckHalf_left.source_eq] at hx
      rw [X.isNeckHalf_right.source_eq] at hy
      have h1 := X.isNeckHalf_left.apply_eq x hx
      have h2 := X.isNeckHalf_right.apply_eq y hy
      rw [← hxy, h1] at h2
      have hx : s x < 2 * r := hx
      have hy : s' y < 2 * r := hy
      rw [e₁.signedTime_eq hX.isEndTime_left (ε := 1) (fun k => rfl) (by linarith),
        e₂.signedTime_eq hX.isEndTime_right (ε := -1) (fun k => rfl) (by linarith)]
      linear_combination (-δ) * h2
  obtain ⟨R₁, g1⟩ := e₁.hasSlope_const_mul_signedTime δ
  obtain ⟨R₂, g2⟩ := e₂.hasSlope_const_mul_signedTime δ
  refine ⟨ψ, hψ, ⟨max (max R₁ R₂) 0, ?_⟩, h1, h2⟩
  have hR : R₁ ≤ max (max R₁ R₂) 0 ∧ R₂ ≤ max (max R₁ R₂) 0 ∧ 0 ≤ max (max R₁ R₂) 0 := by simp
  rintro (k | k) p (hp : _ < _ * p.1) i
  · have h3 : 0 < ε k * p.1 := hR.2.2.trans_lt hp
    refine (congrArg (T.frameDeriv i ψ) (hW.apply_left k p h3)).trans
      ((h1 _ ?_ i).trans (g1 (.inr k) p (hR.1.trans_lt hp) i))
    rw [X.isNeckHalf_left.source_eq]
    exact (hX.isEndTime_left.apply_inr k h3).trans_lt (by linarith [X.pos])
  · have h3 : 0 < ε' k * p.1 := hR.2.2.trans_lt hp
    refine (congrArg (T.frameDeriv i ψ) (hW.apply_right k p h3)).trans
      ((h2 _ ?_ i).trans (g2 (.inr k) p (hR.2.1.trans_lt hp) i))
    rw [X.isNeckHalf_right.source_eq]
    exact (hX.isEndTime_right.apply_inr k h3).trans_lt (by linarith [X.pos])

omit [J.Boundaryless] [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- The ends of both halves run into the neck. -/
theorem JoinsEnds.hasEnds (hX : X.JoinsEnds F W' W'') :
    X.HasEnds (fun k => (K k).frame.cylinder) (fun _ p => 1 * p.1) (fun _ p => -1 * p.1)
      (fun k => W'.isEndSystem.farPart (.inl k) X.pos)
      (fun k => W''.isEndSystem.farPart (.inl k) X.pos)
      (fun k => lateTimeOn W'.time (fun k => (W'.toEnd k).toEnd) {.inl k})
      fun k => lateTimeOn W''.time (fun k => (W''.toEnd k).toEnd) {.inl k} where
  left := W'.isEndSystem.isEndFamily X.pos Sum.inl_injective hX.isEndTime_left
  right := W''.isEndSystem.isEndFamily X.pos Sum.inl_injective hX.isEndTime_right
  height_eq k p := by ring
  apply_eq k p hp := by
    obtain ⟨h2, h3⟩ := abs_lt.1 hp
    have h := hX.apply_neck k (1 * p.1 + (r + 3)) p.2 ⟨by linarith, by linarith⟩
    have h4 : 1 * p.1 + (r + 3) = p.1 + 1 * (r + 3) := by ring
    have h5 : 1 * p.1 + (r + 3) - (2 * r + 6) = p.1 + -1 * (r + 3) := by ring
    rw [h5, h4] at h
    exact (congrArg X.left (W'.isEndSystem.farPart_apply (.inl k) X.pos p)).trans
      (h.trans (congrArg X.right (W''.isEndSystem.farPart_apply (.inl k) X.pos p)).symm)

/-- The derivatives of the weight on the far part of an end. -/
private theorem frameDeriv_farPart {σ : ℝ} (V : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε))
    (hr : 0 < r) (k : η) (δ : ℝ) {p : ℝ × (K k).Slice}
    (hp : p ∈ (V.isEndSystem.farPart (.inl k) hr).source) (i : Fin 4) :
    T'.frameDeriv i (fun x => δ * signedTime V.time (fun k => (V.toEnd k).toEnd) x)
      (V.isEndSystem.farPart (.inl k) hr p) =
    (K k).frame.cylinder.frameDeriv i (fun p => δ * (1 * p.1)) p := by
  have h1 : σ * σ = 1 := V.sign_mul_self (.inl k)
  have h2 : r - σ * p.1 < 2 * r := by
    rw [(V.isEndSystem.isNeckHalf_farPart (.inl k) hr).source_eq] at hp
    exact hp
  have h3 : 3 < σ * (p.1 + σ * (r + 3)) := by
    have h4 : σ * (p.1 + σ * (r + 3)) = σ * p.1 + (r + 3) := by linear_combination (r + 3) * h1
    linarith
  rw [(K k).frameDeriv_time, V.isEndSystem.farPart_apply (.inl k) hr p]
  refine (V.isEndSystem.isExponent_signedTime.frameDeriv_const_mul δ _ i).trans
    ((congrArg (δ * ·) (V.isEndSystem.frameDeriv_signedTime (.inl k)
      (p := (p.1 + σ * (r + 3), p.2)) h3 i)).trans ?_)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]

omit [J.Boundaryless] [I₁.Boundaryless] in
/-- A far part of an end is identified with a part of the cylinder. -/
private theorem isIdentification_farPart {σ : ℝ}
    (V : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)) (hr : 0 < r) (k : η) :
    (K k).bundle.cylinder.imaginaryForms.IsIdentification F'.imaginaryForms
      (V.isEndSystem.farPart (.inl k) hr) :=
  (((K k).bundle.toMetricBundle.isIdentification_translate _).trans
    (V.isEndSystem.isIdentification_neck_right (.inl k) hr
      (fun c => (K k).bundle.toMetricBundle.isIdentification_translate c)
        (V.endAt (.inl k)).isIdentification)).forms.restrict _ _

end Ends

section Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {A : M → FormSpace}
  {a : L → FormSpace}

/-- The charge density of a connection on a half. -/
private theorem chargeDensity_eq {j : OpenPartialHomeomorph L M}
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hA : F.IsConnection A)
    (h : ∀ p ∈ j.source, A (j p) = a p) {p : L} (hp : p ∈ j.source) :
    F.chargeDensity A (j p) = F'.chargeDensity a p :=
  (QuaternionBundle.chargeDensity_comp hj hp (hA.1.isDiffAt _)).symm.trans
    (QuaternionBundle.chargeDensity_congr (by
      filter_upwards [j.open_source.mem_nhds hp] with q hq using h q hq))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E₁]
  [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [SigmaCompactSpace R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {b : R → FormSpace} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

omit [J.Boundaryless] [SigmaCompactSpace L] [SigmaCompactSpace R] in
/-- **The charge of a connection without charge on the neck** is the sum of those of the halves. -/
theorem JoinsEnds.charge_eq_add (hX : X.JoinsEnds F W' W'') (hA : F.IsConnection A)
    (hi : Integrable (F.chargeDensity A) T.volume) (hAa : ∀ p, s p < 2 * r → A (X.left p) = a p)
    (hAb : ∀ p, s' p < 2 * r → A (X.right p) = b p)
    (ha : ∀ p, 1 < W'.time p → F'.chargeDensity a p = 0)
    (hb : ∀ p, 1 < W''.time p → F''.chargeDensity b p = 0) :
    F.charge A = F'.charge a + F''.charge b := by
  have hr := X.pos
  have hl := X.isNeckHalf_left.source_eq
  have hr' := X.isNeckHalf_right.source_eq
  show _ * _ = _ * _ + _ * _
  rw [← mul_add, X.integral_eq_add hi]
  refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine (setIntegral_congr_fun
      (measurableSet_le X.isNeckTime_left.contMDiff.continuous.measurable measurable_const)
      fun p (hp : s p ≤ r) => chargeDensity_eq hX.isIdentification_left hA (hl ▸ hAa)
        (hl ▸ show s p < 2 * r by linarith)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ha p ?_)
    by_contra h
    exact hp (hX.isEndTime_left.lt_of_lt hr (by linarith)).le
  · refine (setIntegral_congr_fun
      (measurableSet_lt X.isNeckTime_right.contMDiff.continuous.measurable measurable_const)
      fun p (hp : s' p < r) => chargeDensity_eq hX.isIdentification_right hA (hr' ▸ hAb)
        (hr' ▸ show s' p < 2 * r by linarith)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hb p ?_)
    by_contra h
    exact hp (hX.isEndTime_right.lt_of_lt hr (by linarith))

end Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} [Finite η] [Finite κ]
  [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [SigmaCompactSpace M] [T2Space L] [T2Space R]
  [Finite η] [Finite κ] [Finite κ'] in
/-- **The charge of the reference connection** is the sum of those on the halves. -/
theorem JoinsEnds.charge_zero_eq_add (hX : X.JoinsEnds F W' W'')
    (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) : F.charge 0 = F'.charge 0 + F''.charge 0 :=
  hX.charge_eq_add QuaternionBundle.isConnection_zero ((QuaternionBundle.continuous_chargeDensity
    QuaternionBundle.isConnection_zero).integrable_of_hasCompactSupport
      (.intro (W.isEndSystem.isCompact_le 1) fun _ hp => W.chargeDensity_zero (not_le.1 hp)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => W'.chargeDensity_zero)
    fun _ => W''.chargeDensity_zero

omit [SigmaCompactSpace M] in
/-- **The parts of the numbers which do not depend on the limits** have sums. -/
theorem JoinsEnds.innerPart_eq_add (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    {δ : ℝ} (hK : ∀ k, (K k).HasGap δ) (hN : ∀ k, (N k).HasGap δ) (hN' : ∀ k, (N' k).HasGap δ) :
    W.innerPart δ = W'.innerPart δ + W''.innerPart δ := by
  cases nonempty_fintype η
  have e₁ := W'.isEndSystem.isExponent_signedTime.const_mul δ
  have e₂ := W''.isEndSystem.isExponent_signedTime.const_mul δ
  obtain ⟨ψ, hψ, hψδ, h1, h2⟩ := hX.exists_isExponent hW δ
  have h3 := hX.hasEnds.index_diracOperator_add_sum (γ := imaginarySymbol)
    (fun k => (K k).isCompact_time _)
    (hX.isIdentification_left.forms.restrict _ _) (hX.isIdentification_right.forms.restrict _ _)
    (isIdentification_farPart W' X.pos) (isIdentification_farPart W'' X.pos)
    (hψ.memLp_symbolAt imaginarySymbol) (e₁.memLp_symbolAt imaginarySymbol)
    (e₂.memLp_symbolAt imaginarySymbol)
    (fun k => ((K k).isExponent_time δ).memLp_symbolAt imaginarySymbol)
    (fun x hx => Finset.sum_congr rfl fun a _ => congrArg (· • imaginarySymbol a) (h1 x hx a))
    (fun x hx => Finset.sum_congr rfl fun a _ => congrArg (· • imaginarySymbol a) (h2 x hx a))
    (fun k p hp => Finset.sum_congr rfl fun a _ => congrArg (· • imaginarySymbol a)
      (frameDeriv_farPart W' X.pos k δ hp a))
    (fun k p hp => Finset.sum_congr rfl fun a _ => congrArg (· • imaginarySymbol a)
      (frameDeriv_farPart W'' X.pos k δ hp a))
    (W.isFredholm_weightTerm (Sum.rec hN hN') hψ hψδ)
    (W'.isFredholm_weightTerm (Sum.rec hK hN) e₁ (W'.isEndSystem.hasSlope_const_mul_signedTime δ))
    (W''.isFredholm_weightTerm (Sum.rec hK hN') e₂
      (W''.isEndSystem.hasSlope_const_mul_signedTime δ))
    fun k => (SliceDatum.isFredholm_index_eq_zero (hK k)).1
  have h5 := congrArg (Int.cast (R := ℝ)) ((add_eq_left.2 (Finset.sum_eq_zero fun k _ =>
    (SliceDatum.isFredholm_index_eq_zero (hK k)).2)).symm.trans h3)
  exact (W.innerPart_eq (Sum.rec hN hN') hψ hψδ).trans ((congrArg₂ (· - ·)
    (h5.trans (Int.cast_add _ _)) ((congrArg (4 * ·) (hX.charge_zero_eq_add W)).trans
      (mul_add _ _ _))).trans (add_sub_add_comm _ _ _ _))

omit [SigmaCompactSpace M] in
/-- **The numbers of the whole** are the sums of those of the halves, for all limits on the
neck. -/
theorem JoinsEnds.eq_add_of_hasIndices (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) {Q : Perturbation F} {Q' : Perturbation F'}
    {Q'' : Perturbation F''} (hQ : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (hQ' : ∃ R, ∀ k, (W'.toEnd k).IsSliceTermAfter Q'.toFun R)
    (hQ'' : ∃ R, ∀ k, (W''.toEnd k).IsSliceTermAfter Q''.toFun R)
    {c : (∀ k, (Sum.elim N N' k).CriticalClass) → ℝ}
    {c' : (∀ k, (Sum.elim K N k).CriticalClass) → ℝ}
    {c'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ℝ} (h : W.HasIndices Q c)
    (h' : W'.HasIndices Q' c') (h'' : W''.HasIndices Q'' c'') (ξ : ∀ k, (K k).CriticalClass)
    (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass) :
    c (Sum.rec x y) = c' (Sum.rec ξ x) + c'' (Sum.rec ξ y) := by
  cases nonempty_fintype η
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  obtain ⟨δ, hKδ, hNδ, hNδ'⟩ := ((eventually_all.2 fun k => (K k).eventually_hasGap).and
    ((eventually_all.2 fun k => (N k).eventually_hasGap).and
      (eventually_all.2 fun k => (N' k).eventually_hasGap))).exists
  rw [h.eq_innerPart_add (Sum.rec hN hN') hQ (Sum.rec hNδ hNδ'),
    hX.innerPart_eq_add hW hKδ hNδ hNδ',
    h'.eq_innerPart_add (Sum.rec hK hN) hQ' (Sum.rec hKδ hNδ),
    h''.eq_innerPart_add (Sum.rec hK hN') hQ'' (Sum.rec hKδ hNδ'), Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  ring

section Stretching

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {c₀' : (∀ k, (Sum.elim K N k).CriticalClass) → ℝ}
  {c₀'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ℝ}
  {c₀ : ι → (∀ k, (Sum.elim N N' k).CriticalClass) → ℝ}

/-- **The numbers of the whole** on longer and longer necks. -/
theorem IsStretching.eventually_eq_add (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) (h' : W'.HasIndices Q'.fixedTerm c₀')
    (h'' : W''.HasIndices Q''.fixedTerm c₀'') (h₀ : ∀ i, (W i).HasIndices (Q i).fixedTerm (c₀ i)) :
    ∀ᶠ i in l, ∀ (ξ : ∀ k, (K k).CriticalClass) (x : ∀ k, (N k).CriticalClass)
      (y : ∀ k, (N' k).CriticalClass),
        c₀ i (Sum.rec x y) = c₀' (Sum.rec ξ x) + c₀'' (Sum.rec ξ y) :=
  .of_forall fun i => (h.joinsEnds i).eq_add_of_hasIndices (h.hasOuterEnds i) hK hN hN'
    (h.isAdapted i) h.isCylindrical_left.isAdapted h.isCylindrical_right.isAdapted (h₀ i) h' h''

omit [∀ (i : ι), SigmaCompactSpace (M i)] in
/-- The numbers of the whole do not change, also if there are no limits on the necks. -/
theorem IsStretching.exists_eventually_eq (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    (h₀ : ∀ i, (W i).HasIndices (Q i).fixedTerm (c₀ i)) (x : ∀ k, (N k).CriticalClass)
    (y : ∀ k, (N' k).CriticalClass) : ∃ C, ∀ᶠ i in l, c₀ i (Sum.rec x y) = C := by
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  obtain ⟨δ, hKδ, hNδ, hNδ'⟩ := ((eventually_all.2 fun k => (K k).eventually_hasGap).and
    ((eventually_all.2 fun k => (N k).eventually_hasGap).and
      (eventually_all.2 fun k => (N' k).eventually_hasGap))).exists
  exact ⟨_, .of_forall fun i => ((h₀ i).eq_innerPart_add (Sum.rec hN hN') (h.isAdapted i)
    (Sum.rec hNδ hNδ') _).trans (congrArg (· + _)
      ((h.joinsEnds i).innerPart_eq_add (h.hasOuterEnds i) hKδ hNδ hNδ'))⟩

end Stretching

end LongNeck

end FurtherProofs.Orbifold
