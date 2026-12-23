/-
Sums of layers of loops on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Loops
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Sum
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ProductTerm

/-!
# Sums of layers of loops on a product end

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_isEndTerm_sliceTerm`: the term of one layer.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.exists_sum`: finite sums.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  [Fintype G] [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {ρ : ℝ → ℝ}

/-- **The term of a layer of loops on a product end** is a perturbation of the four-manifold. -/
theorem IsProductEnd.exists_isEndTerm_sliceTerm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : F → N} {D K : Set F} {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {W : F → ℝ}
    (h : IsProductEnd G f e τ R j) (hτ : IsNeckTimeFunction G e τ)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hc : IsLoopCoordinates q f c D b k r) (hW : IsLoopWeight G c D (b k) K W)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : tsupport ρ ⊆ Ioi 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ P : Perturbation (I := I) e q,
      P.IsEndTerm ((hc.loopLayer hf ht' hW).sliceTerm ht') τ R j ρ ∧ P.support = {x | 0 < τ x} ∧
        ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0 := by
  obtain ⟨P, hP, hP0⟩ := h.exists_loopTerm hτ he hf ht ht' hc hW (Finsupp.single 1 1) hρ hρ0 hρ1
  refine ⟨P, ⟨hP.isLocalOver, fun i y hA ht => ?_, fun i y hA ha ht => ?_⟩, hP0⟩
  · rw [hP.toFun_eq i y hA ht, LoopLayer.oddTerm_single_toFun, one_smul]
    rfl
  · rw [hP.deriv_eq i y hA ha ht, LoopLayer.oddTerm_single_deriv, one_smul]
    rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold J N]
  [T2Space N] [Fintype G] in
/-- **Finite sums of terms on a product end.** -/
theorem Perturbation.IsEndTerm.exists_sum {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*}
    (s : Finset κ) {S : κ → SliceTerm hf q} (h : ∀ k, ∃ P : Perturbation (I := I) e q,
      P.IsEndTerm (S k) τ R j ρ ∧ P.support ⊆ {x | 0 < τ x} ∧
        ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0) :
    ∃ P : Perturbation (I := I) e q, P.IsEndTerm (.sum s S) τ R j ρ ∧ P.support ⊆ {x | 0 < τ x} ∧
      ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0 := by
  unfold SliceTerm.sum
  induction s.toList with
  | nil =>
    exact ⟨0, ⟨fun f g x _ => rfl, fun i y _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).trans
      (smul_zero _).symm, fun i y _ _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).trans
        (smul_zero _).symm⟩, empty_subset _, fun f x _ => rfl⟩
  | cons k l ih =>
    obtain ⟨P, hP, hP0, hP1⟩ := h k
    obtain ⟨Q, hQ, hQ0, hQ1⟩ := ih
    rw [List.map_cons, List.sum_cons]
    exact ⟨P + Q, hP.add hQ, union_subset hP0 hQ0, fun f x hx =>
      (congrArg₂ (· + ·) (hP1 f x hx) (hQ1 f x hx)).trans (add_zero 0)⟩

end FurtherProofs.PropertyP
