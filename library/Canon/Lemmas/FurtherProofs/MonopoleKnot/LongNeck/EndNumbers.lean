/-
The numbers of monopoles at a long neck in an end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndSigns

/-!
# Numbers of monopoles at a neck in an end

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  The ends of the manifold are the outer ends of this neck, in another order.  So the
numbers of monopoles there are those on the manifold, up to the sign of the coordinates.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.IsInvariant.number_change`: other
  coordinates.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.number_outerSigns`: the ends of the neck.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ κ' : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {N' : κ' → SliceDatum} {ε' : κ' → ℝ} {W : S.Ends N ε} {W' : S.Ends N' ε'}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ} {U : Set Λ}

namespace Family

/-- **Regular families** are so over other ends where the limits are the same. -/
theorem IsRegularOver.of_withLimits {d d' : ℤ} (h : P.IsRegularOver W C U d) (hd : d' ≤ d)
    (hP : P.HasRegularEnds W' C) (hx : ∀ x, ∃ y, withLimits W'.toEnd x = withLimits W.toEnd y) :
    P.IsRegularOver W' C U d' where
  hasRegularEnds := hP
  isOpen := h.isOpen
  isCompact_closure := h.isCompact_closure
  isRegularTo x := by
    obtain ⟨y, hy⟩ := hx x
    exact fun z hz L hL hF hi => h.isRegularTo y z ⟨hz.1, hy ▸ hz.2.1, hz.2.2⟩ L hL hF (hi.trans hd)
  notMem_frontier x z hz := by
    obtain ⟨y, hy⟩ := hx x
    exact h.notMem_frontier y z ⟨hz.1, hy ▸ hz.2.1, hz.2.2⟩

/-- The number of monopoles for orientations at the same pairs. -/
theorem number_mono {K K' : Set (M → PairSpace)} (hK : K' = K) {o : P.Signs K}
    {h : P.solutions K' ⊆ P.solutions K} [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Φ] {Q : Problem S.theory Λ Φ} :
    Q.number {z | z.2 ∈ K' ∧ z.1 ∈ U} (Problem.Signs.mono o h).sgn =
      Q.number {z | z.2 ∈ K ∧ z.1 ∈ U} o.sgn := by
  subst hK
  rfl

/-- The signs for a part of the orientations. -/
private theorem sgn_mono {Q : Problem S.theory Λ Φ} {K K' : Set (Λ × (M → PairSpace))}
    {o : Q.Signs K} {h : K' ⊆ K} {Ψ : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
    [FiniteDimensional ℝ Ψ] [FiniteDimensional ℝ Λ] {z : Λ × (M → PairSpace)} (hz : z ∈ K')
    (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ) :
    (Problem.Signs.mono o h).sgn z L = o.sgn z L := by
  have h1 : o.sgn z L = o.signOf ⟨z, h hz⟩ L := dif_pos (h hz)
  exact (dif_pos hz).trans h1.symm

variable [BoundarylessManifold I M] [T2Space M] {K K' : Set (M → PairSpace)} {o : P.Signs K}

/-- Gauge transformations keep the signs for a part of the orientations. -/
theorem Signs.IsInvariant.mono (ho : o.IsInvariant) {h : P.solutions K' ⊆ P.solutions K} :
    SpincBundle.Family.Signs.IsInvariant (P := P) (K := K') (Problem.Signs.mono o h) :=
  fun g z z' hz => ho g ⟨z.1, h z.2⟩ ⟨z'.1, h z'.2⟩ hz

/-- Gauge transformations keep the signs in other coordinates of the parameters. -/
theorem Signs.IsInvariant.change (ho : o.IsInvariant) (e : Λ' ≃L[ℝ] Λ) :
    (SpincBundle.Family.Signs.change o e).IsInvariant := by
  intro g z z' hz p q L hL hi
  have h1 (z : T.FieldSpace ((P.comp e.contDiff).solutions K)) :
      (e z.1.1, z.1.2) ∈ P.solutions K :=
    ⟨(Problem.isSolution_change_iff e (.refl ℝ Unit)).1 z.2.1, z.2.2⟩
  have h2 : corner L = (P.problem fun _ _ => ()).fieldOperator (e z.1.1, z.1.2) :=
    hL.trans (Problem.fieldOperator_change (P := P.problem fun _ _ => ()) e (.refl ℝ Unit))
  exact ho g ⟨_, h1 z⟩ ⟨_, h1 z'⟩ (congrArg (fun z : Λ' × (M → PairSpace) => (e z.1, z.2)) hz)
    h2 hi

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ]
  [FiniteDimensional ℝ Φ']

/-- The number of monopoles in other coordinates. -/
theorem Signs.IsInvariant.number_change (ho : o.IsInvariant) (hC : S.theory.IsCondition C)
    (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ') :
    ((P.problem C).change e f).number {z | z.2 ∈ K ∧ e z.1 ∈ U} (Signs.change o e).sgn =
      basisSign e * basisSign f * (P.problem C).number {z | z.2 ∈ K ∧ z.1 ∈ U} o.sgn := by
  have hs {z} (hz : z ∈ (P.problem C).solutions {z | z.2 ∈ K ∧ z.1 ∈ U}) : z ∈ P.solutions K :=
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1⟩
  refine Problem.number_change (P := P.problem C) e f (K := {z | z.2 ∈ K ∧ z.1 ∈ U})
    (fun z hz w hw => ho.sgn_eq hC (hs hz) (hs hw)) fun z hz L hL hi => ?_
  have h3 : z ∈ (P.comp e.contDiff).solutions K :=
    ⟨(Problem.isSolution_change_iff e (.refl ℝ Unit)).2 (hs hz).1, hz.2.1⟩
  exact (sgn_mono h3 _).trans (Problem.Signs.sgn_change e (.refl ℝ Unit) o f (hs hz)
    (fst_comp_eq_fieldOperator hL hz.1.isField) hi)

end Family

namespace Ends

variable {k : κ}

/-- Monopoles of the slices at the halves of a neck in the end `k` which agree on the neck. -/
theorem exists_eq_sumRec {B : ∀ i, (Sum.elim (fun _ : Unit => N k)
      (fun j : {j // j ≠ k} => N j) i).Monopole}
    {B' : ∀ i, (Sum.elim (fun _ : Unit => N k) (fun _ : Unit => N k) i).Monopole}
    (h : ∀ i, B (.inl i) = B' (.inl i)) : ∃ (B₀ : ∀ j, (N j).Monopole) (D : (N k).Monopole),
      B = Sum.rec (fun _ => B₀ k) (fun j => B₀ j) ∧ B' = Sum.rec (fun _ => B₀ k) fun _ => D := by
  let B₀ := joinAt (X := fun j => (N j).Monopole) k (B (.inl ())) fun j => B (.inr j)
  have h1 : B₀ k = B (.inl ()) := joinAt_self _ _
  have h2 (i : {j // j ≠ k}) : B₀ i = B (.inr i) := joinAt_of_ne _ _ i
  exact ⟨B₀, B' (.inr ()), funext (Sum.rec (fun _ => h1.symm) fun i => (h2 i).symm),
    funext (Sum.rec (fun _ => ((h1.trans (h ())).symm)) fun _ => rfl)⟩

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {o : ∀ x, P.Signs (withLimits W.toEnd x)}

/-- The number of monopoles, the end `k` first. -/
theorem number_splitSigns {x : ∀ i, (Sum.elim (fun _ : Unit => N k)
      (fun j : {j // j ≠ k} => N j) i).CriticalClass} {y : ∀ k, (N k).CriticalClass}
    (h : joinAt k (x (.inl ())) (fun j => x (.inr j)) = y) :
    (P.problem C).number {z | z.2 ∈ withLimits (W.split k).toEnd x ∧ z.1 ∈ U}
      (W.splitSigns o x).sgn =
        (P.problem C).number {z | z.2 ∈ withLimits W.toEnd y ∧ z.1 ∈ U} (o y).sgn := by
  subst h
  exact Family.number_mono (W.withLimits_split x)

variable [BoundarylessManifold I M] [T2Space M] [Finite κ] [FiniteDimensional ℝ Λ']
  [FiniteDimensional ℝ Φ']

/-- **The number of monopoles** at the outer ends of a neck in the end `k`. -/
theorem number_outerSigns (hi : ∀ x, (o x).IsInvariant) (hC : S.theory.IsCondition C)
    (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')
    {W₁ : S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
      (Sum.elim (fun j => ε j) fun _ => ε k)} (h : (W.split k).swap.IsShift W₁)
    (x : ∀ k, (N k).CriticalClass) {V : Set Λ'} (hV : V = e ⁻¹' U) :
    ((P.problem C).change e f).number
      {w | w.2 ∈ withLimits W₁.toEnd (Sum.rec (fun j => x j) fun _ => x k) ∧ w.1 ∈ V}
        (outerSigns e h o (Sum.rec (fun j => x j) fun _ => x k)).sgn =
      basisSign e * basisSign f * (P.problem C).number
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} (o x).sgn := by
  subst hV
  let y : ∀ i, (Sum.elim (fun _ : Unit => N k) (fun j : {j // j ≠ k} => N j) i).CriticalClass :=
    Sum.rec (fun _ => x k) fun j => x j
  have h1 := (h.withLimits_eq (Sum.rec (fun j => x j) fun _ => x k)).trans (withLimits_swap _ _)
  have h0 : (W.splitSigns o y).IsInvariant := (hi _).mono
  exact (Family.number_mono (U := e ⁻¹' U) h1).trans ((h0.number_change hC e f).trans
    (congrArg (basisSign e * basisSign f * ·) (number_splitSigns (joinAt_eq_self x))))

end Ends

end FurtherProofs.MonopoleKnot.SpincBundle
