/-
The signs at a long neck in an end of a four-manifold with a spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedSwap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SplitLimits

/-!
# Signs at a neck in an end

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  Coherent signs on the manifold are glued there from those on the two halves.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.fieldParity P z`: the parity of the index of the
  linearised equation.
* `FurtherProofs.MonopoleKnot.SliceDatum.attachedSigns`: the signs on an attached cylinder.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.splitSigns`: the signs with one end first.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.outerSigns`: the signs at the outer ends of the
  neck.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.fieldParity_eq`: the parity at regular solutions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsCoherent.isGlued_endNeck`: coherent signs are
  glued.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The parity of the index of the corner of an invertible operator. -/
private theorem natCast_eq_index {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {D : E →L[ℝ] F} (hD : corner S = D)
    (hS : S.IsInvertible) : ((p + q : ℕ) : ZMod 2) = (D.toLinearMap.index : ZMod 2) := by
  rw [← hD, index_corner hS, finrank_fin_fun, finrank_fin_fun]
  push_cast
  rw [CharTwo.sub_eq_add, add_comm]

/-- The orientations on an attached cylinder. -/
def SliceDatum.attachedSigns (N : SliceDatum) {δ : ℝ} (hδ : δ * δ = 1) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (o : ∀ x, (N.family Λ).Signs (withLimits N.cylinder.toEnd x))
    (x : ∀ i : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) i).CriticalClass) :
    (N.family Λ).Signs (withLimits (N.attached hδ).toEnd x) :=
  Problem.Signs.mono (o _) fun _ hz => ⟨hz.1, ((N.attached_eq hδ).2 x).subset hz.2⟩

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {Λ Λ' Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S.Family Λ}

namespace Family

/-- The orientations of a family in other coordinates of the parameters. -/
def Signs.change {K : Set (M → PairSpace)} (o : P.Signs K) (e : Λ' ≃L[ℝ] Λ) :
    (P.comp e.contDiff).Signs K :=
  Problem.Signs.mono (P := (P.problem fun _ _ => ()).change e (.refl ℝ Unit))
    (Problem.Signs.change e (.refl ℝ Unit) o) fun _ hz =>
      ⟨(Problem.isSolution_change_iff e (.refl ℝ Unit)).1 hz.1, hz.2⟩

variable (P) in
/-- The parity of the index of the linearised equation at `z.2` in the direction of the fields. -/
def fieldParity (z : Λ × (M → PairSpace)) : ZMod 2 :=
  ((P.problem fun _ _ => ()).fieldOperator z).toLinearMap.index

/-- **The parity at regular solutions** belongs to the parameters and the conditions. -/
theorem fieldParity_eq [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {C : Λ → (M → PairSpace) → Φ} {z : Λ × (M → PairSpace)}
    (hz : (P.problem C).IsRegular z) (hf : S.theory.IsField z.2) :
    P.fieldParity z = (finrank ℝ Λ + finrank ℝ Φ : ℕ) := by
  obtain ⟨L, hL, hi⟩ := hz
  exact (natCast_eq_index ((corner_bordered L).trans (fst_comp_eq_fieldOperator hL hf))
    (isInvertible_bordered hi)).symm

end Family

namespace Ends

/-- The orientations, the end `k` first. -/
def splitSigns (W : S.Ends N ε) {k : κ} (o : ∀ x, P.Signs (withLimits W.toEnd x)) (x : ∀ i,
    (Sum.elim (fun _ : Unit => N k) (fun j : {j // j ≠ k} => N j) i).CriticalClass) :
    P.Signs (withLimits (W.split k).toEnd x) :=
  Problem.Signs.mono (o _) fun _ hz => ⟨hz.1, (W.withLimits_split x).subset hz.2⟩

variable {W : S.Ends N ε} {k : κ}

/-- The orientations depend on the limits only. -/
private theorem sign_congr {o : ∀ x, P.Signs (withLimits W.toEnd x)}
    {x y : ∀ k, (N k).CriticalClass} (h : x = y) {z : Λ × (M → PairSpace)}
    (hx : z ∈ P.solutions (withLimits W.toEnd x)) (hy : z ∈ P.solutions (withLimits W.toEnd y))
    {p q : ℕ}
    (A : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)) :
    (o x).sign ⟨z, hx⟩ A = (o y).sign ⟨z, hy⟩ A := by
  subst h
  rfl

variable [Finite κ]

/-- The orientations at the outer ends of the neck in the end `k`. -/
def outerSigns (e : Λ' ≃L[ℝ] Λ) {W₁ : S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j)
      fun _ : Unit => N k) (Sum.elim (fun j => ε j) fun _ => ε k)} (h : (W.split k).swap.IsShift W₁)
    (o : ∀ x, P.Signs (withLimits W.toEnd x)) (x : ∀ i, (Sum.elim (fun j : {j // j ≠ k} => N j)
      (fun _ : Unit => N k) i).CriticalClass) :
    (P.comp e.contDiff).Signs (withLimits W₁.toEnd x) :=
  Problem.Signs.mono (Family.Signs.change
    (W.splitSigns o (Sum.rec (fun i => x (.inr i)) fun j => x (.inl j))) e)
    fun _ hz => ⟨hz.1, (withLimits_swap _ x).subset ((h.withLimits_eq x).subset hz.2)⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

omit [Finite κ] in
/-- The pieces in the other order. -/
private theorem swap_piecesSwap (r : Ioi (0 : ℝ)) : (W.piecesSwap k r).swap = W.pieces k r :=
  (congrArg Pieces.swap (W.isEndSystem.piecesSwap_eq PairSpace _ _ r)).trans (Pieces.swap_swap _)

variable {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, P.Signs (withLimits W.toEnd x)} {ι : Type*} {l : Filter ι} {ρ : ι → ℝ}
  {hρ : ∀ i, 0 < ρ i} {W₁ : ι → S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
    (Sum.elim (fun j => ε j) fun _ => ε k)} (hW₁ : ∀ i, (W.split k).swap.IsShift (W₁ i))
  (h' : ∀ i, S.pairs.IsIdentification S.pairs (W.endNeck k (hρ i)).left)
  (h'' : ∀ i, (N k).spinc.pairs.IsIdentification S.pairs (W.endNeck k (hρ i)).right)
  (hl : Tendsto ρ l atTop)
include hW₁ h' h'' hl

open Classical in
/-- Signs which are glued at the end `k` are so at the neck. -/
private theorem isGlued_endNeck {U : Set Λ} {B : ∀ j, (N j).Monopole} {C : (N k).Monopole}
    {B₀ : ∀ i : Unit ⊕ Unit, (Sum.elim (fun _ => N k) (fun _ => N k) i).Monopole}
    (hB₀ : B₀ = if 0 < ε k then Sum.rec (fun _ => B k) fun _ => C else
      Sum.rec (fun _ => C) fun _ => B k)
    {χ : Λ × (M → PairSpace) → Unit × (ℝ × (N k).Slice → PairSpace) → ℤ} {c : ℤ}
    (hχ : ∀ z z', χ z z' = (if 0 < ε k then
      (-1) ^ (((N k).family Unit).fieldParity z' * P.fieldParity z).val else 1) * c)
    (h : Orientation.IsGlued atTop (W.pieces k) (fun _ z z' => χ z.1 z'.1)
      (fun _ => W.nearSigns o U (update B k C)) (W.nearSigns o U B)
      ((N k).cylinder.nearSigns (o₀ k) univ B₀)) :
    Orientation.IsGlued l (fun i => (W.endNeck k (hρ i)).pieces PairSpace (h' i) (h'' i))
      (fun _ z z' => (if 0 < ε k then
        (-1) ^ (((N k).family Unit).fieldParity z'.1 * P.fieldParity z.1).val else 1) * c)
      (fun i => (W₁ i).nearSigns (outerSigns (.prodUnique ℝ Λ Unit) (hW₁ i) o) (U ×ˢ univ)
        (Sum.rec (fun j => B j) fun _ => C))
      ((W.split k).nearSigns (W.splitSigns o) U (Sum.rec (fun _ => B k) fun j => B j))
      (((N k).attached (W.sign_mul_self k)).nearSigns ((N k).attachedSigns _ (o₀ k)) univ
        (Sum.rec (fun _ => B k) fun _ => C)) := by
  have e2 : (W.split k).near (Sum.rec (fun _ => B k) fun j => B j) = W.near B :=
    (near_split _ _).trans (congrArg W.near (joinAt_eq_self B))
  have e3 (i : ι) : (W₁ i).near (Sum.rec (fun j => B j) fun _ => C) = W.near (update B k C) :=
    ((hW₁ i).near_eq _).trans ((near_swap _ _).trans ((near_split _ _).trans
      (congrArg W.near (joinAt_eq_update (X := fun j => (N j).Monopole) C B))))
  have e4 : ((N k).attached (W.sign_mul_self k)).near (Sum.rec (fun _ => B k) fun _ => C) =
      (N k).cylinder.near B₀ :=
    (((N k).attached_eq _).1 _).trans (congrArg _ hB₀.symm)
  refine h.comap (φ := fun i => ⟨ρ i, hρ i⟩)
    (f := fun i z => ⟨(z.1.1.1, z.1.2), (Problem.isSolution_change_iff (.prodUnique ℝ Λ Unit)
      (.refl ℝ Unit)).1 z.2.1, z.2.2.1.1, (e3 i).subset z.2.2.2⟩)
    (f₁ := fun z => ⟨z.1, z.2.1, z.2.2.1, e2.subset z.2.2.2⟩)
    (f₂ := fun z => ⟨z.1, z.2.1, trivial, e4.subset z.2.2.2⟩)
    (tendsto_Ioi_atTop.2 hl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i => (W.isEndSystem.neck k (hρ i)).pieces_late PairSpace _ _
  · exact fun _ _ _ => (hχ _ _).symm
  · exact fun i z => Problem.fieldOperator_change (P := P.problem fun _ _ => ())
      (.prodUnique ℝ Λ Unit) (.refl ℝ Unit)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · refine fun i z _ _ A => sign_congr ?_ _ _ A
    refine (joinAt_eq_update (X := fun j => (N j).CriticalClass) C.toClass fun j =>
      (B j).toClass).trans ?_
    exact funext fun j => (apply_update (fun _ B => SliceDatum.Monopole.toClass B) B k C j).symm
  · exact fun z _ _ A => sign_congr (joinAt_eq_self fun j => (B j).toClass) _ _ A
  · refine fun z _ _ A => sign_congr (W := (N k).cylinder) ?_ _ _ A
    by_cases h0 : 0 < ε k
    · exact (if_pos h0).trans (funext fun i =>
        congrArg SliceDatum.Monopole.toClass (congrFun (hB₀.trans (if_pos h0)) i).symm)
    · refine (if_neg h0).trans (funext fun i => Eq.trans ?_
        (congrArg SliceDatum.Monopole.toClass (congrFun (hB₀.trans (if_neg h0)) i).symm))
      rcases i with i | i <;> rfl

omit [Finite κ] hW₁ h' h'' hl in
open Classical in
/-- Coherent signs at an outgoing end, the manifold first. -/
private theorem IsCoherent.isGlued_pieces (ho : W.IsCoherent r d o₀ P o) (hk : ε k = 1) (m : Λ)
    (B : ∀ j, (N j).Monopole) (C : (N k).Monopole) : ∃ U ∈ 𝓝 m, Orientation.IsGlued atTop
      (W.pieces k) (fun _ z z' => (-1) ^ (((N k).family Unit).fieldParity z'.1 *
        P.fieldParity z.1).val * W.changeSign r d (fun j => (B j).toClass) k C.toClass)
      (fun _ => W.nearSigns o U (update B k C)) (W.nearSigns o U B)
      ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => B k | .inr _ => C) :=
  (ho.outgoing m B C hk).imp fun _ h => ⟨h.1,
    (h.2.swap (W.isEndSystem.isExhausting_piecesSwap k _ _ _) (fun _ _ _ _ => natCast_eq_index)
      fun _ _ _ _ => natCast_eq_index).of_eq (funext swap_piecesSwap) rfl⟩

open Classical in
/-- **Coherent signs are glued** at a neck in an end.  The limits at the outer ends are `x`. -/
theorem IsCoherent.isGlued_endNeck (ho : W.IsCoherent r d o₀ P o) (m : Λ)
    {x : ∀ j, (N j).CriticalClass} {B : ∀ j, (N j).Monopole} {C : (N k).Monopole}
    (hB : ∀ j ≠ k, (B j).toClass = x j) (hC : C.toClass = x k) : ∃ U ∈ 𝓝 m, Orientation.IsGlued l
      (fun i => (W.endNeck k (hρ i)).pieces PairSpace (h' i) (h'' i))
      (fun _ z z' => (if 0 < ε k then
        (-1) ^ (((N k).family Unit).fieldParity z'.1 * P.fieldParity z.1).val else 1) *
          W.changeSign r d x k (B k).toClass)
      (fun i => (W₁ i).nearSigns (outerSigns (.prodUnique ℝ Λ Unit) (hW₁ i) o) (U ×ˢ univ)
        (Sum.rec (fun j => B j) fun _ => C))
      ((W.split k).nearSigns (W.splitSigns o) U (Sum.rec (fun _ => B k) fun j => B j))
      (((N k).attached (W.sign_mul_self k)).nearSigns ((N k).attachedSigns _ (o₀ k)) univ
        (Sum.rec (fun _ => B k) fun _ => C)) := by
  have hc : W.changeSign r d (fun j => (B j).toClass) k C.toClass =
      W.changeSign r d x k (B k).toClass := by
    have h1 : (∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (B j).toClass) =
        ∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (x j) :=
      finsum_congr fun j => finsum_congr fun hj => by rw [hB j fun h => (h ▸ hj.2).false]
    rw [changeSign, changeSign, h1, hC, add_comm]
  have hB₀ (x y : (N k).Monopole) : (fun | .inl _ => x | .inr _ => y : ∀ i : Unit ⊕ Unit,
      (Sum.elim (fun _ => N k) (fun _ => N k) i).Monopole) = Sum.rec (fun _ => x) fun _ => y := by
    funext i
    rcases i with i | i <;> rfl
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · have h0 : 0 < ε k := hk ▸ one_pos
    exact (ho.isGlued_pieces hk m B C).imp fun U h => ⟨h.1, Ends.isGlued_endNeck hW₁ h' h'' hl
      ((hB₀ _ _).trans (if_pos h0).symm) (χ := fun z z' => (-1) ^ (((N k).family Unit).fieldParity
        z' * P.fieldParity z).val * W.changeSign r d (fun j => (B j).toClass) k C.toClass)
          (fun _ _ => by rw [if_pos h0, hc]) h.2⟩
  · have h0 : ¬0 < ε k := by
      rw [hk]
      norm_num
    exact (ho.incoming m B C hk).imp fun U h => ⟨h.1, Ends.isGlued_endNeck hW₁ h' h'' hl
      ((hB₀ _ _).trans (if_neg h0).symm)
      (χ := fun _ _ => W.changeSign r d (fun j => (B j).toClass) k C.toClass)
        (fun _ _ => by rw [if_neg h0, one_mul, hc]) h.2⟩

end Ends

end SpincBundle

end FurtherProofs.MonopoleKnot
