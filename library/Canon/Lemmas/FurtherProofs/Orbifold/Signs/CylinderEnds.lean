/-
Necks which cut at the same places, and operators which split on all ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedPieces

/-!
# Equal cuts and operators which split

A cylinder can be cut at late times, or far out on one of its two ends.  Both is the same, because
two necks which cut at the same places cut all sections in the same way.  An operator of Dirac type
which splits far out on each end belongs to the operators with these limits.

## Main results

* `FurtherProofs.Orbifold.LongNeck.pieces_eq`: **necks which cut at the same places**.
* `FurtherProofs.Orbifold.IsEndSystem.mem_endClass_of_isSplitting`: **operators which split**
  on all ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (IsSplitting endClass translate)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless] [SigmaCompactSpace L]
  [T2Space L] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R]
  [MeasurableSpace R] [BorelSpace R] [I''.Boundaryless] [SigmaCompactSpace R] [T2Space R]
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {s s₁ : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- **Necks which cut at the same places** cut all sections in the same way. -/
theorem LongNeck.pieces_eq {X : LongNeck T' s T'' s' T r} {X₁ : LongNeck T' s₁ T'' s' T r}
    {hF' : F'.IsIdentification F X.left} {hF'' : F''.IsIdentification F X.right}
    {hF₁' : F'.IsIdentification F X₁.left} {hF₁'' : F''.IsIdentification F X₁.right}
    (hs : ∀ x, neckLeft (s₁ x / r - 1) = neckLeft (s x / r - 1))
    (h' : ∀ x, X₁.left x = X.left x) (h'' : ∀ x, X₁.right x = X.right x) :
    X₁.pieces W hF₁' hF₁'' = X.pieces W hF' hF'' := by
  have h := LongNeck.isCarried_pieces (X := X) (X₁ := X₁) (W := W) (W₁ := W) (hF' := hF')
    (hF'' := hF'') (hF₁' := hF₁') (hF₁'' := hF₁'') (φ := id) (φ' := id) (φ'' := id)
    (A := fun _ => .id ℝ V) (B := fun _ => .id ℝ W) (A' := fun _ => .id ℝ V)
    (B' := fun _ => .id ℝ W) (A'' := fun _ => .id ℝ V) (B'' := fun _ => .id ℝ W)
    (a := .refl ℝ _) (b := .refl ℝ _) (a' := .refl ℝ _) (b' := .refl ℝ _) (a'' := .refl ℝ _)
    (b'' := .refl ℝ _) ⟨tendsto_id, fun _ => .rfl, fun _ => .rfl⟩
    ⟨tendsto_id, fun _ => .rfl, fun _ => .rfl⟩ ⟨tendsto_id, fun _ => .rfl, fun _ => .rfl⟩ hs
    (fun _ => rfl) (fun x _ => ⟨h' x, rfl, rfl⟩) fun x _ => ⟨h'' x, rfl, rfl⟩
  exact h.eq

end Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  [Fintype κ] {τ : M → ℝ} {Φ : κ → T.End J} {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V}
  {γ : Fin (n + 1) → V →L[ℝ] W} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
  {K : ∀ k, (F' k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}

/-- **An operator of Dirac type which splits** far out on each end has these limits. -/
theorem IsEndSystem.mem_endClass_of_isSplitting (h : IsEndSystem τ Φ)
    (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
    (hF : ∀ k, (F' k).IsIdentification F (Φ k).map)
    (hK : ∀ k, IsSplitting atTop (h.pieces k W (hF' k) (hF k)) (fun _ => F.diracOperator γ B)
      ((F.diracOperator γ B).prodMap (K k))) : F.diracOperator γ B ∈
        endClass atTop (fun k => h.pieces k W (hF' k) (hF k)) (F.diracOperator γ 0) K := by
  have h1 : F.diracOperator γ B - F.diracOperator γ 0 = B ∘L F.jetValue :=
    ContinuousLinearMap.ext fun J => sub_eq_of_eq_add' (F.diracOperator_eq_add J)
  refine ⟨.of_forall fun a => ?_, hK⟩
  rw [h1]
  exact h.comp_core_mem hF' hF B a

end FurtherProofs.Orbifold
