/-
Four-orbifolds with a proper time which are cut along the boundary of a compact part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed

/-!
# Compact parts of four-orbifolds with a proper time

A four-orbifold with a proper time is cut along necks about a part which does not reach far out.

## Main result

* `FurtherProofs.Orbifold.IsTimed.exists_isComposite`
-/

open scoped Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y M : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓡 3) Y 3} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
  {F₀ : QuaternionBundle T₀} {i : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ} {b : ℝ}

/-- **A four-orbifold with a proper time is cut about a part which does not reach far out**, and
this is the second part. -/
theorem IsTimed.exists_isComposite (h : IsTimed F F₀ i t b) (hb : 0 ≤ b)
    (hM : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M) {ι η : Type} [Finite ι] [Nonempty ι]
    [Finite η] {N : ι → 𝒮} {K : η → 𝒮} [∀ j, Nonempty (datum (N j)).Slice]
    {y : ∀ j, (datum (N j)).Slice → Y} {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : IsDivision N F y m) {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M}
    {n : ∀ k, (datum (K k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hc : ∀ k, IsMark F₀ (K k) (c k) fun p => n k p.2)
    (hd : Pairwise (onFun Disjoint fun k => (c k).target))
    (hct : ∀ k, ∀ z ∈ (c k).target, |t z| ≤ b) {U V : Set M} (hUV : IsCut c
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) M) U V)
    (hU : ∀ z, b < |t z| → z ∈ U) (hV : V.Nonempty) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim N K))
      (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice))
      (d : _) (d' : _) (a : _) (a₁ : _) (a₂ : _) (S : _) (S₁ : _) (S₂ : _),
      X.IsComposite L C (a₁.trans a.symm) (a₂.trans a.symm) d d' ∧
        X.IsPart F₀ univ (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => i (p.1 + b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim) a S ∧
        L.IsPart F₀ U (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => i (p.1 + b, y j p.2)) fun k p => c k (-(1 + p.1)⁻¹, p.2))
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun k p => n k p.2) a₁ S₁ ∧
        C.IsPart F₀ V (Sum.rec (fun i => i.elim) fun k p => c k ((1 - p.1)⁻¹, p.2))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun k p => n k p.2)
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₂ S₂ := by
  have : ∀ i, Nonempty (datum (Sum.elim N noSlice i)).Slice :=
    Sum.rec (fun j => (inferInstance : Nonempty (datum (N j)).Slice)) fun i => i.elim
  have hout {s : ℝ} (hs : b < |s|) (x : Y) : i (s, x) ∈ U :=
    hU _ ((congrArg (b < |·|) (h.time_apply _ (h.mem_source (s, x) hs))).mpr hs)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (datum (N j₀)).Slice)
  obtain ⟨e, e', he, he', h1⟩ := h.exists_isMarkedCut hb hM hy.elim_noSlice hy.elim_noSlice hc hd
    hct hUV ⟨_, hout (s := b + 1) ((lt_add_one _).trans_le (le_abs_self _)) (y j₀ x₀)⟩ hV
    (fun _ x s hs => hout (lt_abs.2 (.inr (lt_neg.1 hs))) _) (fun i => i.elim)
    (fun _ x s hs => hout (lt_abs.2 (.inl hs)) _) fun i => i.elim
  obtain ⟨X, L, C, d, d', a, a₁, a₂, S, h4, h5, h6, h7⟩ := h1.exists_isComposite_trans
  exact ⟨X, L, C, d, d', a, a₁, a₂, _, _, _, h4,
    h5.congr rfl (Sum.rec (fun j p _ => he (.inl j) p) fun i => i.elim)
      (Sum.rec (fun j p _ => he' (.inl j) p) fun i => i.elim)
      (Sum.rec (fun _ _ => rfl) fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun i => i.elim),
    h6.congr rfl (Sum.rec (fun j p _ => he (.inl j) p) fun i => i.elim)
      (Sum.rec (fun j p _ => he' (.inl j) p) fun _ _ _ => rfl)
      (Sum.rec (fun _ _ => rfl) fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl),
    h7.congr rfl (Sum.rec (fun i => i.elim) fun _ _ _ => rfl)
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun i => i.elim) fun _ _ => rfl)
      (Sum.rec (fun i => i.elim) fun i => i.elim)⟩

end FurtherProofs.Orbifold
