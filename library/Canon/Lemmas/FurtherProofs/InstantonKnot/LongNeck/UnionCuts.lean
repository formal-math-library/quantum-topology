/-
The places where four-manifolds with long necks and their halves are cut.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Cuts of long necks and of ends

Some ends of two four-manifolds are joined in longer and longer necks.  Forms on the whole
manifolds are cut in the middle of the neck and far out on the other ends, and forms on the halves
are cut far out on their ends.  Then the pieces do not depend on the order of the cuts.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isIdentification_forms_left`,
  `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isIdentification_forms_right`: forms on the
  halves.
* `FurtherProofs.InstantonKnot.LongNeck.areUnions`: the places of the cuts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

section Necks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {b : ℝ} (hb : 0 < b)

theorem JoinsEnds.isIdentification_forms_left [CompleteSpace E] [CompleteSpace E₁]
    (hX : X.JoinsEnds F W' W'') :
    F'.imaginaryForms.IsIdentification F.imaginaryForms X.left :=
  hX.isIdentification_left.forms.restrict _ _

theorem JoinsEnds.isIdentification_forms_right [CompleteSpace E] [CompleteSpace E₂]
    (hX : X.JoinsEnds F W' W'') :
    F''.imaginaryForms.IsIdentification F.imaginaryForms X.right :=
  hX.isIdentification_right.forms.restrict _ _

/-- The ends of the first half are ends of the whole manifold. -/
private theorem isLater_left (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (k : κ) :
    (W.isEndSystem.neck (.inl k) hb).IsLater X.swap (W'.isEndSystem.neck (.inr k) hb) :=
  W.isEndSystem.isLater_neck_of_half W'.isEndSystem (X := X.swap) (k := Sum.inl k) (f₂ := Sum.inl)
    (k₂ := Sum.inr k) hX.isEndTime_left (by simp) Function.surjective_id rfl (hW.apply_left k) hb
      (D := W'.isEndSystem.neck (.inr k) hb) ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
        fun _ => rfl

/-- The ends of the second half are ends of the whole manifold. -/
private theorem isLater_right (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (k : κ') :
    (W.isEndSystem.neck (.inr k) hb).IsLater X (W''.isEndSystem.neck (.inr k) hb) :=
  W.isEndSystem.isLater_neck_of_half W''.isEndSystem (X := X) (k := Sum.inr k) (f₂ := Sum.inl)
    (k₂ := Sum.inr k) hX.isEndTime_right (by simp) Function.surjective_id rfl (hW.apply_right k) hb
      (D := W''.isEndSystem.neck (.inr k) hb) ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
        fun _ => rfl

/-- Joined ends are the two sides of the neck. -/
private theorem isShared (hX : X.JoinsEnds F W' W'') (k : η) (hbr : 3 * b ≤ r) :
    X.IsShared (W'.isEndSystem.neck (.inl k) hb) (W''.isEndSystem.neck (.inl k) X.pos)
      fun p => translate (K k).Slice b (translate (K k).Slice b p) :=
  W'.isEndSystem.isShared_neck W''.isEndSystem (f₁ := Sum.inl) (f₂ := Sum.inl) hX.isEndTime_left
    hX.isEndTime_right (k := k) (k' := k) (σ := id) rfl (fun p hp => by
      have h1 : 1 * p.1 ∈ Ioo 3 (2 * r + 3) := hp
      rw [one_mul] at h1
      refine (hX.apply_neck k p.1 p.2 h1).trans ?_
      show _ = X.right ((W''.endAt (.inl k)).map (p.1 - 1 * (2 * r + 6), p.2))
      rw [one_mul]) hb hbr
      (D := W''.isEndSystem.neck (.inl k) X.pos) ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
        (fun _ => rfl) fun p => Prod.ext (by
          show p.1 + b + b = p.1 + 1 * (2 * b)
          ring) rfl

end Necks

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R] [J.Boundaryless]

private theorem eventually_isBoundedBy {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F'.Ends N ε) (k : κ) : ∀ᶠ b in atTop, (W.pieces k b).IsBoundedBy 4 :=
  (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun b hb =>
    isBoundedBy_pieces (X := W.isEndSystem.neck k b.2) hb

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}

/-- **The places where the manifolds and their halves are cut** are those of unions. -/
theorem areUnions (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hW : ∀ i, (X i).HasOuterEnds W' W'' (W i)) :
    AreUnions (E₀ := fun N : SliceDatum J => N.bundle.cylinder.imaginaryForms.jets)
      (F₀ := fun N : SliceDatum J => Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) l atTop
      (fun i => (X i).pieces (ImaginaryForm 4) (hX i).isIdentification_forms_left
        (hX i).isIdentification_forms_right) W'.pieces W''.pieces
      (fun i => (W i).pieces) (fun i => ⟨r i, (X i).pos⟩)
      (fun k a => MetricBundle.IsIdentification.jetEquiv (F := (K k).bundle.cylinder.imaginaryForms)
        (((K k).bundle.toMetricBundle.isIdentification_translate a).forms.restrict _ _) rfl rfl)
      fun k a => ((K k).frame.isIdentification_translate a).lpEquiv (ImaginaryForm 4) rfl rfl where
  tendsto := tendsto_Ioi_atTop.2 hr
  exists_isBoundedBy := ⟨4, fun i => eventually_isBoundedBy (W i)⟩
  isTwoCuts_left i k b := by
    rw [← pieces_swap]
    exact (isLater_left b.2 (hX i) (hW i) k).isTwoCuts _ _ _ _ _ _ _
  isTwoCuts_right i k b := (isLater_right b.2 (hX i) (hW i) k).isTwoCuts _ _ _ _ _ _ _
  areJoined k := areJoined (fun i => (hX i).isIdentification_forms_left)
    (fun i => (hX i).isIdentification_forms_right) _ _ _ _ (fun _ _ => rfl) _ _ _ hr fun a =>
      (hr.eventually_ge_atTop (3 * a)).mono fun i hi => isShared a.2 (hX i) k hi

end FurtherProofs.InstantonKnot.LongNeck
