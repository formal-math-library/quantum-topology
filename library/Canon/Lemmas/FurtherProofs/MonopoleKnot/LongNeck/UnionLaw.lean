/-
The union law of signs for the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionCuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns

/-!
# The union law of signs

Some ends of two four-manifolds are joined in longer and longer necks.  The linearised monopole
equations on the halves and on the whole manifolds have coherent signs for all limits at the ends.
Then the signs over the whole manifolds are the products of the signs over the halves, up to one
sign for each neck and a sign which changes with the limits in a known way.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.hasCoherentSigns`: coherent signs for
  one metric.
* `FurtherProofs.MonopoleKnot.exists_multipliesAlong_operators`: **the union law of signs**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}

namespace SpincBundle.Ends

variable (W : S.Ends N ε)

/-- The ends are cut at places which move away. -/
theorem areEndCuts : AreEndCuts atTop W.pieces fun k a =>
    (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)) := by
  exact W.isEndSystem.areEndCuts (W := PairSpace) (F' := fun k => (N k).spinc.pairs)
    (fun k => (N k).isIdentification_pairs)
    (fun k => isIdentification_pairs (W.isIdentification_plus k))

set_option maxSynthPendingDepth 3 in
/-- The operators over the cylinder over an end. -/
theorem hasCylinder (k : κ) (hN : (N k).IsRegular) :
    HasCylinder atTop (W.pieces k) (fun a => (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)))
      SliceDatum.Label.operator
      fun s t => (N k).lines (ε k) (W.sign_mul_self k) s.term t.term := by
  exact W.isEndSystem.hasCylinder (k := k) (F := (N k).pairs) (F' := (N k).spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) (β := SliceDatum.Label.term)
    (N k).isIdentification_pairs (isIdentification_pairs (W.isIdentification_plus k))
    fun s => SliceDatum.isInvertible_line hN.hasRegularLines s

variable {W} [Fintype κ] [DecidableEq κ] {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
    {σ₀ : ∀ k, (N k).Label → (N k).Label →
      BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
    {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}

/-- Coherent signs for one metric. -/
theorem AreCoherent.hasCoherentSigns (h : W.AreCoherent χ σ₀ σ) (hN : ∀ k, (N k).IsRegular)
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hχ : ∀ x k, χ x k (x k) = 1) (G : T.Metric) :
    HasCoherentSigns atTop W.pieces (fun x => W.operators x G) (fun x => σ x G)
      (fun k s t => (N k).lines (ε k) (W.sign_mul_self k) s.term t.term) σ₀ χ :=
  W.areEndCuts.hasCoherentSigns (fun k => W.hasCylinder k (hN k)) ((W.hasEnds_isMoving hN).1 G)
    (fun x => (h.orientsMoving x).orients G) hσ₀ (fun x k t => h.multiplies x k t G) hχ

end SpincBundle.Ends

end Ends

private theorem lines_neg {N : SliceDatum} {ε ε' : ℝ} (h : ε' = -ε) (hε : ε * ε = 1)
    (hε' : ε' * ε' = 1) (β₀ β₁ : N.ZeroTerm) : N.lines ε' hε' β₀ β₁ = N.lines ε hε β₁ β₀ := by
  subst h
  exact MetricBundle.lineOperators_neg hε' β₀ β₁

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] [DecidableEq K] [DecidableEq κ] [DecidableEq κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

set_option maxHeartbeats 800000 in
/-- **The union law of signs** for all labels, with one factor `ρ i` for each neck. -/
theorem exists_multipliesAlong_operators [l.NeBot] (hr : Tendsto r l atTop)
    (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) (hN : ∀ k, (Sum.elim N N₁ k).IsRegular)
    (hN' : ∀ k, (Sum.elim N N₂ k).IsRegular)
    (hg : ∀ x y w, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      IsGlueingAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => (W i).operators w 1) (W'.operators x 1) (W''.operators y 1))
    {χ' σ₀' σ' χ'' σ₀'' σ'' σ₀} {χ : ι → _}
    {σ : ∀ i, (∀ k, (Sum.elim N₁ N₂ k).Label) → (T i).Metric →
      BorderFunction (S i).pairs.jets (Lp PairSpace 2 (T i).volume)}
    (h' : W'.AreCoherent χ' σ₀' σ') (h'' : W''.AreCoherent χ'' σ₀'' σ'')
    (h : ∀ i, (W i).AreCoherent (χ i) σ₀ (σ i))
    (ho' : ∀ k s t, Orients ((Sum.elim N N₁ k).lines (Sum.elim ε ε₁ k) (W'.sign_mul_self k) s.term
      t.term) (σ₀' k s t))
    (ho'' : ∀ k s t, Orients ((Sum.elim N N₂ k).lines (Sum.elim ε' ε₂ k) (W''.sign_mul_self k)
      s.term t.term) (σ₀'' k s t))
    (hχ' : ∀ x k, χ' x k (x k) = 1) (hχ'' : ∀ x k, χ'' x k (x k) = 1)
    (hχ : ∀ i x k, χ i x k (x k) = 1) (hσ' : ∀ k s t, σ₀ (.inl k) s t = σ₀' (.inr k) s t)
    (hσ'' : ∀ k s t, σ₀ (.inr k) s t = σ₀'' (.inr k) s t)
    (hσ : ∀ k s t, σ₀'' (.inl k) t s = σ₀' (.inl k) s t)
    {p' : (∀ k, (Sum.elim N N₁ k).Label) → ZMod 2} {p'' : (∀ k, (Sum.elim N N₂ k).Label) → ZMod 2}
    (hp' : ∀ x, HasParity (W'.operators x 1) (p' x))
    (hp'' : ∀ x, HasParity (W''.operators x 1) (p'' x))
    {e : (∀ k, (Sum.elim N N₁ k).Label) → (∀ k, (Sum.elim N N₂ k).Label) → ℤ}
    (he : ∀ x y, e x y * e x y = 1)
    (he₀ : ∀ x y w k t, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      e (update x (.inl k) t) (update y (.inl k) t) * e x y = χ' x (.inl k) t *
        ((-1) ^ (p'' (update y (.inl k) t) * (p' (update x (.inl k) t) + p' x)).val *
          χ'' (update y (.inl k) t) (.inl k) (y (.inl k))))
    (he₁ : ∀ x y w k t, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w → ∀ᶠ i in l,
      e (update x (.inr k) t) y * e x y = χ i w (.inl k) t *
        ((-1) ^ ((p' (update x (.inr k) t) + p' x) * p'' y).val * χ' x (.inr k) t))
    (he₂ : ∀ x y w k t, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w → ∀ᶠ i in l,
      e x (update y (.inr k) t) * e x y = χ i w (.inr k) t * χ'' y (.inr k) t) :
    ∃ ρ : ι → ℤ, (∀ i, ρ i * ρ i = 1) ∧ ∀ x y w, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      MultipliesAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => ρ i * e x y) (fun i => (W i).operators w 1) (fun i => σ i w 1)
          (W'.operators x 1) (σ' x 1) (W''.operators y 1) (σ'' y 1) := by
  have hN₀ (k) : (Sum.elim N₁ N₂ k).IsRegular := by
    rcases k with k | k
    exacts [hN (.inr k), hN' (.inr k)]
  have c' := h'.hasCoherentSigns hN ho' hχ' 1
  have c'' := h''.hasCoherentSigns hN' ho'' hχ'' 1
  have c (i) := (h i).hasCoherentSigns hN₀ (by
    rintro (k | k) s t
    · exact hσ' k s t ▸ ho' (.inr k) s t
    · exact hσ'' k s t ▸ ho'' (.inr k) s t) (hχ i) 1
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  refine (areUnions hr hX hW).exists_multipliesAlong (𝓛 := SliceDatum.Label) (𝒞 := fun k s t =>
    (Sum.elim N₁ N₂ k).lines (Sum.elim ε₁ ε₂ k) ((W i₀).sign_mul_self k) s.term t.term) c' c'' c
    (fun k s t => ⟨rfl, hσ' k s t⟩) (fun k s t => ⟨rfl, hσ'' k s t⟩)
    (fun k s t => ⟨lines_neg ((hX i₀).sign_eq k) _ _ _ _, hσ k s t⟩)
    (fun k b s t T hT => ?_) hg hp' hp'' he he₀ he₁ he₂
  exact MetricBundle.moveLp_symm_comp_mem_lineOperators (N k).isIdentification_pairs hT _

end FurtherProofs.MonopoleKnot
