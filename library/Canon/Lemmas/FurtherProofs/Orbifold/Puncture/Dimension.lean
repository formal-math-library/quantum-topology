/-
Dimensions at solutions on a four-orbifold without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeForms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.DensePairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CovForms
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Gap
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Linearization

/-!
# Dimensions without finitely many points

At a solution the linearised problem on a four-orbifold has the same index as that without finitely
many points, and one is onto exactly if the other is.  For smooth one-forms which vanish near the
points both problems have the same self-dual values.  The other values are taken in the directions
of the gauge group, so it is enough to compare one-forms up to limits of covariant derivatives.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.hasDimension_iff`: **the
  dimension**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.surjective_iff`: **regular
  solutions**.
-/

open scoped ContDiff Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm formMap isFredholm_comp_inr re_apply_of_map_mul
  toForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

include p in
omit [I.Boundaryless] in
/-- **Each part has ends** without the points, too. -/
theorem exists_pos_time (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {U : Set M'} (hU : IsClopen U) (h0 : U.Nonempty) : ∃ y ∈ U, 0 < W'.time y := by
  by_contra! h
  have h1 : IsCompact U := (W'.isEndSystem.isCompact_le 0).of_isClosed_subset hU.isClosed h
  have h2 : IsClopen (j '' U) := ⟨(h1.image p.continuous).isClosed,
    j.isOpen_image_of_subset_source hU.isOpen (p.source_eq ▸ subset_univ U)⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, h3⟩ := hW _ h2 (h0.image j)
  have h4 := p.max_time_eq (y := y) fun h5 => h3.not_ge (p.time_nonpos h5)
  rw [max_eq_left (h y hy), max_eq_right h3.le] at h4
  exact h3.ne h4

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M'] [Finite ι] {A : M → FormSpace}

section Forms

variable {e : Lp (ImaginaryForm 4) 2 T'.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  (he : ∀ f, ∀ᵐ y ∂T'.volume,
    toForm (f y) = formMap (p.matrix y) (p.turn y).symm (toForm (e f (j y))))
include he

/-- **Covariant derivatives without the points** are covariant derivatives. -/
private theorem apply_mem_covForms {f : Lp (ImaginaryForm 4) 2 T'.volume}
    (hf : f ∈ (F'.covForms (p.pull A)).topologicalClosure) :
    e f ∈ (F.covForms A).topologicalClosure := by
  refine map_mem_closure e.continuous hf fun f ⟨φ', hφ', hf⟩ => ?_
  set φ : M → ℍ[ℝ] := j.target.indicator fun x => p.turn (j.symm x) (φ' (j.symm x)) with hφ
  have h1 : F.IsSmooth φ ∧ HasCompactSupport φ :=
    (p.isBundleMap.symm p.isPositive).isFibreMap.isSmooth_indicator_of_tsupport hφ'.isSmooth
      hφ'.hasCompactSupport (by simp [p.source_eq])
  have h2 : (fun y => (p.turn y).symm (φ (j y))) = φ' := funext fun y => by
    rw [hφ, indicator_of_mem (j.map_source (p.source_eq ▸ mem_univ y)), p.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨φ, ⟨h1.1, h1.2, fun x => ?_⟩, (p.ae_iff _).1 ?_⟩
  · by_cases hx : x ∈ j.target
    · rw [hφ, indicator_of_mem hx, re_apply_of_map_mul (p.isBundleMap.map_mul _), hφ'.re_eq_zero]
    · rw [hφ, indicator_of_notMem hx, Quaternion.re_zero]
  · filter_upwards [hf, he f] with y h3 h4
    have h5 := p.isBundleMap.covForm_comp (A := A) (p.source_eq ▸ mem_univ y)
      (h1.1.isSmoothAt (j y)).isDiffAt
    rw [h2] at h5
    exact p.injective_formMap y (h4.symm.trans (h3.trans h5))

/-- Forms which are the same without the points. -/
private theorem apply_jetValue {G' : F'.imaginaryForms.jets} {G : F.imaginaryForms.jets}
    (h : p.IsSameJet G' G) : e (F'.imaginaryForms.jetValue G') = F.imaginaryForms.jetValue G := by
  obtain ⟨w', w, hw', hw, h1⟩ := h
  refine Lp.ext ((p.ae_iff _).1 ?_)
  filter_upwards [he (F'.imaginaryForms.jetValue G'), hw'.fst_ae_eq,
    (p.ae_iff _).2 hw.fst_ae_eq] with y h2 h3 h4
  refine toForm.injective (p.injective_formMap y (h2.symm.trans ?_))
  exact (congrArg toForm h3).trans
    ((h1 y).trans (congrArg (fun a => formMap _ _ (toForm a)) h4.symm))

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ} {P' : Family F' Λ} {f : Λ → Φ} {l : Λ}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
  {L' : Λ × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ}
  {V : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
  (hV : ∀ f, ∀ᵐ y ∂T'.volume, toForm (V f y) = p.value y (toForm (f (j y))))
  (hP : p.IsPulled P' P) (hA : (P.problem fun l _ => f l).IsSolution (l, A))
  (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
  (hL' : (P'.problem fun l _ => f l).IsLinearization (l, p.pull A) L')
include hV hP hA hL hL'

omit he in
/-- The linearised problems agree up to values in the direction of the gauge group. -/
private theorem ae_eq_zero {G' : F'.imaginaryForms.jets} {G : F.imaginaryForms.jets}
    (h : p.IsSameJet G' G) (m : Λ) : (L' (m, G')).2 = (L (m, G)).2 ∧ ∀ᵐ y ∂T'.volume, ∀ i : Fin 3,
      toForm ((V (L (m, G)).1 - (L' (m, G')).1) y) i.succ = 0 := by
  obtain ⟨h1, h2⟩ := hP.linearization_eq hA.isField.1 hL hL' h m
  refine ⟨h1, ?_⟩
  filter_upwards [h2, hV (L (m, G)).1, Lp.coeFn_sub (V (L (m, G)).1) (L' (m, G')).1]
    with y h3 h4 h5 i
  rw [h5, Pi.sub_apply, map_sub, h4, PiLp.sub_apply, h3, sub_self]

variable [J.Boundaryless] [Finite κ]
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hW

/-- The values of the problem without the points. -/
private theorem exists_apply_eq (hF : IsClosed (range fun G => L (0, G)))
    {G' : F'.imaginaryForms.jets} {G : F.imaginaryForms.jets} (h : p.IsSameJet G' G) (m : Λ) :
    ∃ k, (V (L (m, k)).1, (L (m, k)).2) = L' (m, G') ∧
      F.imaginaryForms.jetValue k - e (F'.imaginaryForms.jetValue G') ∈
        (F.covForms A).topologicalClosure := by
  obtain ⟨h1, h2⟩ := ae_eq_zero p hV hP hA hL hL' h m
  obtain ⟨k, hk, hk'⟩ := Family.exists_mem_covForms W hA hL hW hF
    (v := V.symm (V (L (m, G)).1 - (L' (m, G')).1)) <| (p.ae_iff _).1 <| by
      filter_upwards [h2, hV (V.symm (V (L (m, G)).1 - (L' (m, G')).1))] with y h3 h4
      rw [V.apply_symm_apply] at h4
      exact (p.value_succ_eq_zero_iff y _).1 (h4 ▸ h3)
  have h3 : L (m, G - k) = L (m, G) - L (0, k) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  refine ⟨G - k, ?_, ?_⟩
  · rw [h3, hk]
    exact Prod.ext (by simp) (by simp [h1])
  · rw [apply_jetValue p he h, map_sub, sub_sub_cancel_left]
    exact neg_mem hk'

/-- The values of the problem with the points. -/
private theorem exists_apply_eq' [T2Space M']
    (hA' : (P'.problem fun l _ => f l).IsSolution (l, p.pull A))
    (hF : IsClosed (range fun G => L' (0, G))) {G' : F'.imaginaryForms.jets}
    {G : F.imaginaryForms.jets} (h : p.IsSameJet G' G) (m : Λ) :
    ∃ k, L' (m, k) = (V (L (m, G)).1, (L (m, G)).2) ∧
      e (F'.imaginaryForms.jetValue k) - F.imaginaryForms.jetValue G ∈
        (F.covForms A).topologicalClosure := by
  obtain ⟨h1, h2⟩ := ae_eq_zero p hV hP hA hL hL' h m
  obtain ⟨k, hk, hk'⟩ := Family.exists_mem_covForms W' hA' hL' (fun U => p.exists_pos_time hW) hF h2
  have h3 : L' (m, G' + k) = L' (m, G') + L' (0, k) := by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  refine ⟨G' + k, ?_, ?_⟩
  · rw [h3, hk]
    exact Prod.ext (by simp) (by simp [h1])
  · rw [map_add, map_add, apply_jetValue p he h, add_sub_cancel_left]
    exact apply_mem_covForms p he hk'

end Forms

variable [SigmaCompactSpace M] [SigmaCompactSpace M'] [T2Space M'] [J.Boundaryless] [Finite κ]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : Family F Λ}
  {P' : Family F' Λ} {p} (hP : p.IsPulled P' P) (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
  (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ i, (N₀ i).term.IsRegular)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hPc : P.IsCylindrical W)
  (hPc' : P'.IsCylindrical W') {f : Λ → Φ} (hf : ContDiff ℝ ∞ f) {l : Λ}
  (hA : (P.problem fun l _ => f l).IsSolution (l, A)) {s : ∀ k, (N k).CriticalClass}
  (hs : A ∈ W.withLimits s)
include hP h0 hN hN' hW hPc hPc' hf hA hs

private theorem isFredholm_and_index_eq
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    {L' : Λ × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ}
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
    (hL' : (P'.problem fun l _ => f l).IsLinearization (l, p.pull A) L') :
    L.IsFredholm ∧ L'.IsFredholm ∧ (Function.Surjective L' ↔ Function.Surjective L) ∧
      L'.toLinearMap.index = L.toLinearMap.index := by
  obtain ⟨r, hr⟩ := p.exists_pull_mem_withLimits h0
  have hA' := (hP.isSolution_iff hA.isField.1 (f := f) (l := l)).2 hA
  have h1 := Family.isFredholm_linearization hPc.isAdapted hN (F.theory.isCondition_of_contDiff hf)
    hs hA hL
  have h1' := Family.isFredholm_linearization hPc'.isAdapted (Sum.rec hN hN')
    (F'.theory.isCondition_of_contDiff hf) ((hr s A hA.isField.1).1 hs) hA' hL'
  obtain ⟨e, he⟩ := p.exists_formLp
  obtain ⟨V, hV⟩ := p.exists_valueLp
  obtain ⟨C, hC⟩ := p.exists_hasGap h0 hN' hA.isField.1
  refine ⟨h1, h1', index_eq_of_dense h1 h1' (V := V.prodCongr (.refl ℝ Φ))
    (a := (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue)
    (a' := (ContinuousLinearMap.id ℝ Λ).prodMap (e ∘L F'.imaginaryForms.jetValue))
    (S := (⊥ : Submodule ℝ Λ).prod (F.covForms A).topologicalClosure)
    (isClosed_singleton.prod (Submodule.isClosed_topologicalClosure _))
    ((dense_univ.prod p.dense_isSameJet_left).mono ?_)
    ((dense_univ.prod p.dense_isSameJet_right).mono ?_) ?_ ?_⟩
  · rintro ⟨m, G'⟩ ⟨-, G, hG⟩
    obtain ⟨k, h2, h3⟩ := exists_apply_eq p he hV hP hA hL hL' hW
      (isFredholm_comp_inr h1).isClosed_range hG m
    exact ⟨(m, k), h2, sub_self m, h3⟩
  · rintro ⟨m, G⟩ ⟨-, G', hG⟩
    obtain ⟨k, h2, h3⟩ := exists_apply_eq' p he hV hP hA hL hL' hW hA'
      (isFredholm_comp_inr h1').isClosed_range hG m
    exact ⟨(m, k), h2, sub_self m, h3⟩
  · rintro ⟨m, G⟩ h2 ⟨h3, h4⟩
    obtain rfl : m = 0 := h3
    exact Prod.ext rfl (Family.eq_zero_of_mem_covForms W hA hL h2 h4)
  · rintro ⟨m, G⟩ h2 ⟨h3, h4⟩
    obtain rfl : m = 0 := h3
    exact Prod.ext rfl (Family.eq_zero_of_mem_covForms W' hA' hL' h2
      (p.mem_closure_covForms hA.isField.1 hC h4 (he _)))

/-- **The dimension is the same without the points.** -/
theorem IsPulled.hasDimension_iff {d : ℤ} :
    (P'.problem fun l _ => f l).HasDimension (l, p.pull A) d ↔
      (P.problem fun l _ => f l).HasDimension (l, A) d := by
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨S', hS'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := P) (F.theory.isCondition_of_contDiff hf)
    hA.isField (F.imaginaryForms.isEmbedded hS)
  obtain ⟨L', hL'⟩ := Family.exists_isLinearization (P := P') (F'.theory.isCondition_of_contDiff hf)
    ((hP.isSolution_iff hA.isField.1 (f := f) (l := l)).2 hA).isField
      (F'.imaginaryForms.isEmbedded hS')
  obtain ⟨h1, h2, -, h3⟩ := isFredholm_and_index_eq hP h0 hN hN' hW hPc hPc' hf hA hs hL hL'
  refine ⟨fun ⟨K, hK, _, hd⟩ => ⟨L, hL, h1, h3.symm.trans ?_⟩,
    fun ⟨K, hK, _, hd⟩ => ⟨L', hL', h2, h3.trans ?_⟩⟩
  · exact (congrArg (fun L => L.toLinearMap.index) (hL'.eq hK)).trans hd
  · exact (congrArg (fun L => L.toLinearMap.index) (hL.eq hK)).trans hd

/-- **Regular solutions without the points** are regular. -/
theorem IsPulled.surjective_iff {L L'}
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
    (hL' : (P'.problem fun l _ => f l).IsLinearization (l, p.pull A) L') :
    Function.Surjective L' ↔ Function.Surjective L :=
  (isFredholm_and_index_eq hP h0 hN hN' hW hPc hPc' hf hA hs hL hL').2.2.1

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
