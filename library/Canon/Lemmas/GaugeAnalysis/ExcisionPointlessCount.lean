/-
The count of a cobordism from a manifold with no points respects the relations of its source.
-/
import Canon.TopologicalTheories.Excision.Cobordism

/-!
# Counting from a manifold with no points

All oriented critical points of the manifold with no points have framings without added unknowns or
equations, so one framing, and two of them are related with the sign one alone.  A cobordism
counts the same points from each of them, so its map takes each to the sum that defines it.

## Main results

* `GaugeAnalysis.Excision.countValue_eq_of_samePoint`: the count respects the relations.
* `GaugeAnalysis.Excision.chainMap_point_of_isEmpty`: the map is the count.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff
open Set InstantonWeb
open FarTopology.Excision
open SingularInstanton (Border relSign)

variable {L L' : TwistedLink} [IsEmpty L.Y] {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [IsManifold (𝓡 4) ∞ W] {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
  {φ₄ : AddSubgroup (signClasses W)}

variable (a) in
/-- An atlas of the manifold with no points has no charts. -/
theorem isEmpty_index : IsEmpty a.atlas.Index :=
  ⟨fun i => IsEmpty.false (a.atlas.chart i 0)⟩

/-- A framing over the manifold with no points adds nothing. -/
theorem pointlessFraming_level {P : BifoldBundle a.atlas}
    {D : PairPaths a.atlas → PairPaths a.atlas} {b : Border (PairPaths a.atlas) (PairPaths a.atlas)}
    (h : b.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations a.atlas)) :
    b.m = 0 ∧ b.n = 0 := by
  have := isEmpty_index a
  obtain ⟨-, hQ, -, -, hsol⟩ := h
  have hn : b.n = 0 := by
    by_contra hn
    obtain ⟨-, i, -⟩ := hQ ⟨0, Nat.pos_of_ne_zero hn⟩
    exact isEmptyElim i
  refine ⟨?_, hn⟩
  by_contra hm
  have h0 : ∀ u : PairPaths a.atlas, u ∈ orientingSections P := fun u =>
    ⟨fun t => ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
      ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩⟩, isEmptyElim,
      ⟨1, one_pos, isEmptyElim⟩, fun _ _ i => isEmptyElim i⟩
  obtain ⟨x, -, hu⟩ := hsol 0 (h0 0) 0
  have any : ∀ r : Fin b.m → ℝ, ((0 : PairPaths a.atlas), r) = x := fun r =>
    hu _ ⟨h0 0, Prod.ext (Subsingleton.elim _ _) (funext fun i => (Fin.cast hn i).elim0)⟩
  simpa using congrFun (congrArg Prod.snd ((any 1).trans (any 0).symm)) ⟨0, Nat.pos_of_ne_zero hm⟩

/-- So there is one framing. -/
theorem framing_eq (p p' : a.OrientedPoint) : p.framing = p'.framing := by
  have h := pointlessFraming_level p.isFraming
  have h' := pointlessFraming_level p'.isFraming
  revert h h'
  generalize p.framing = f, p'.framing = g
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  rintro ⟨hm, hn⟩ ⟨hm', hn'⟩
  obtain rfl : m = 0 := hm
  obtain rfl : n = 0 := hn
  obtain rfl : m' = 0 := hm'
  obtain rfl : n' = 0 := hn'
  congr 2
  exact Subsingleton.elim _ _

/-- Two oriented points are related with no sign but one and minus one or zero, here one. -/
theorem sign_eq_one_of_samePoint {p p' : a.OrientedPoint} {ε : ℤ}
    (h : TwistedFloerData.SamePoint p p' ε) (hε : IsUnit ε) : ε = 1 := by
  obtain ⟨τ, -, rfl⟩ := h
  revert hε
  generalize hg : p.framing.transport _ _ = f
  intro hε
  rw [relSign] at hε ⊢
  split_ifs with hc
  · have h1 := pointlessFraming_level hc.1
    have h2 := pointlessFraming_level hc.2.1
    have : IsEmpty (Fin (f.m + p'.framing.m)) := ⟨fun i => by have := i.2; omega⟩
    have : IsEmpty (Fin (f.n + p'.framing.m)) := ⟨fun i => by have := i.2; omega⟩
    rw [Matrix.det_isEmpty]
    simp
  · simp [if_neg hc] at hε

variable (X : CobordismData a b left right S₄ w₄ φ₄)

/-- What a cobordism counts from one oriented point it counts from the other. -/
theorem isCounted_congr (p p' : a.OrientedPoint) {O : Set (MarkedConnection X.atlas univ w₄)}
    {q : b.OrientedPoint} {σ : ℤ} (h : X.IsCounted p O q σ) : X.IsCounted p' O q σ := by
  have := isEmpty_index a
  obtain ⟨c, ⟨-, h1, h2⟩, h3, rfl, h4⟩ := h
  have hasymp : ∀ (c' : MarkedConnection X.atlas univ w₄) (α : MarkedConnection a.atlas univ L.curve),
      X.leftEnd.IsAsymptotic c' α (Iic (-2)) := fun c' α =>
    ⟨fun i => isEmptyElim i, fun p => isEmptyElim p.1, fun p => isEmptyElim p.1, 1, one_pos,
      fun i => isEmptyElim i⟩
  have hp : X.perturb p.connection q.connection c = X.perturb p'.connection q.connection c := by
    funext B
    simp only [CobordismData.perturb]
    iterate 4
      all_goals first
        | exact funext fun t => Subsingleton.elim _ _
        | exact propext (and_congr_left fun _ => iff_of_true (hasymp c _) (hasymp c _))
        | congr 1
  have hl : X.linearised p.connection q.connection c =
      X.linearised p'.connection q.connection c := funext fun u => by
    rw [CobordismData.linearised, CobordismData.linearised, hp]
  have hd : X.deformed p.connection q.connection c = X.deformed p'.connection q.connection c :=
    funext fun s => funext fun u => by simp only [CobordismData.deformed, hl]
  refine ⟨c, ⟨hasymp c _, h1, fun i z hz μ ν => ?_⟩, ?_, ?_, ?_⟩
  · rw [← hp]
    exact h2 i z hz μ ν
  · simpa only [CobordismData.HasIndex, hl] using h3
  · exact Set.ext fun c' => and_congr_left fun _ => iff_of_true (hasymp c' _) (hasymp c' _)
  · simpa only [CobordismData.IsInstantonSign, hd, framing_eq p p'] using h4

/-- The count respects the relations of a source with no points. -/
theorem countValue_eq_of_samePoint {p p' : a.OrientedPoint} {ε : ℤ}
    (h : TwistedFloerData.SamePoint p p' ε) (hε : IsUnit ε) :
    countValue TwistedFloerData.SamePoint X.IsCounted p =
      ε • countValue TwistedFloerData.SamePoint X.IsCounted p' := by
  have e : X.IsCounted p = X.IsCounted p' := funext fun O => funext fun q => funext fun σ =>
    propext ⟨isCounted_congr X p p', isCounted_congr X p' p⟩
  rw [sign_eq_one_of_samePoint h hε, one_zsmul, countValue, countValue, e]

/-- The map of a cobordism from a manifold with no points takes an oriented point to its count. -/
theorem chainMap_point_of_isEmpty (p : a.OrientedPoint) :
    X.chainMap (SignedQuotient.point _ p) =
      countValue TwistedFloerData.SamePoint X.IsCounted p :=
  countHom_point (fun _ _ _ h hε => countValue_eq_of_samePoint X h hε) p

end GaugeAnalysis.Excision

end
