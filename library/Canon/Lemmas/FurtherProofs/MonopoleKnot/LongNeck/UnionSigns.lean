/-
The union law of signs for composites and closures of four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GlueingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionLaw

/-!
# Signs over composites and closures

The linearised monopole equations over two four-manifolds with ends and over their unions have
coherent signs, for given orders of the ends and degrees of the limits.  The signs over the unions
are the products of the signs over the halves, up to one sign for each neck and a sign which belongs
to the limits.  For a composite, where the outgoing ends of the first half are joined to the
incoming ends of the second one, the latter is `1` unless both parities are odd.  For a closure,
where an incoming and an outgoing end of the first half are joined to the two ends of the second
one, it is the sign of the degree of the joined limits, if both parities are even.

## Main results

* `FurtherProofs.MonopoleKnot.exists_multipliesAlong_composite`: **composites**.
* `FurtherProofs.MonopoleKnot.exists_multipliesAlong_closure`: **closures**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  {W : S.Ends N ε} [Fintype κ] [DecidableEq κ] {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
    {σ₀ : ∀ k, (N k).Label → (N k).Label →
      BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
    {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}

/-- The parity changes with a limit as its degree. -/
theorem AreCoherent.parity_update_add (h : W.AreCoherent χ σ₀ σ) (hN : ∀ k, (N k).IsRegular)
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hχ : ∀ x k, χ x k (x k) = 1) {a : (∀ k, (N k).Label) → ZMod 2}
    (ha : ∀ x, HasParity (W.operators x 1) (a x)) {d : ∀ k, (N k).Label → ZMod 2}
    (hd : ∀ k s t, HasParity ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (d k s + d k t))
    (x : ∀ k, (N k).Label) (k : κ) (t : (N k).Label) : a (update x k t) + a x = d k (x k) + d k t :=
  have c := h.hasCoherentSigns hN hσ₀ hχ 1
  (c.hasParity ha x k t).unique (hd k (x k) t) (c.multipliesAlong x k t).second

end SpincBundle.Ends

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
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {r₁ : K ⊕ κ → ℕ} {r₂ : K ⊕ κ' → ℕ} {r₃ : κ ⊕ κ' → ℕ}
  {d₁ : ∀ k, (Sum.elim N N₁ k).Label → ZMod 2} {d₂ : ∀ k, (Sum.elim N N₂ k).Label → ZMod 2}
  {d : ∀ k, (Sum.elim N₁ N₂ k).Label → ZMod 2}

section Composite

variable {W' : S'.Ends (Sum.elim N N₁) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim (fun _ => -1) fun _ => 1)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim (fun _ => -1) fun _ => 1)}

set_option maxHeartbeats 800000 in
/-- **The union law of signs for composites.** -/
theorem exists_multipliesAlong_composite [l.NeBot] (hr : Tendsto r l atTop)
    (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) (hN : ∀ k, (Sum.elim N N₁ k).IsRegular)
    (hN' : ∀ k, (Sum.elim N N₂ k).IsRegular)
    (hg : ∀ x y w, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      IsGlueingAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => (W i).operators w 1) (W'.operators x 1) (W''.operators y 1))
    {a' : (∀ k, (Sum.elim N N₁ k).Label) → ZMod 2} {a'' : (∀ k, (Sum.elim N N₂ k).Label) → ZMod 2}
    {a : ι → (∀ k, (Sum.elim N₁ N₂ k).Label) → ZMod 2}
    (ha' : ∀ x, HasParity (W'.operators x 1) (a' x))
    (ha'' : ∀ x, HasParity (W''.operators x 1) (a'' x))
    (ha : ∀ i x, HasParity ((W i).operators x 1) (a i x)) {σ₀' σ' σ₀'' σ'' σ₀}
    {σ : ∀ i, (∀ k, (Sum.elim N₁ N₂ k).Label) → (T i).Metric →
      BorderFunction (S i).pairs.jets (Lp PairSpace 2 (T i).volume)}
    (h' : W'.AreCoherent (endSign (Sum.elim (fun _ => 1) fun _ => -1) r₁ d₁ a') σ₀' σ')
    (h'' : W''.AreCoherent (endSign (Sum.elim (fun _ => -1) fun _ => 1) r₂ d₂ a'') σ₀'' σ'')
    (h : ∀ i, (W i).AreCoherent (endSign (Sum.elim (fun _ => -1) fun _ => 1) r₃ d (a i)) σ₀ (σ i))
    (hr₀ : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hr₁ : ∀ j k, r₃ (.inl j) < r₃ (.inl k) ↔ r₁ (.inr j) < r₁ (.inr k))
    (hr₂ : ∀ j k, r₃ (.inr j) < r₃ (.inr k) ↔ r₂ (.inr j) < r₂ (.inr k))
    (hd₀ : ∀ k s, d₂ (.inl k) s = d₁ (.inl k) s) (hd₁ : ∀ k s, d (.inl k) s = d₁ (.inr k) s)
    (hd₂ : ∀ k s, d (.inr k) s = d₂ (.inr k) s)
    (hd' : ∀ k s t, HasParity ((Sum.elim N N₁ k).lines _ (W'.sign_mul_self k) s.term t.term)
      (d₁ k s + d₁ k t))
    (hd'' : ∀ k s t, HasParity ((Sum.elim N N₂ k).lines _ (W''.sign_mul_self k) s.term t.term)
      (d₂ k s + d₂ k t))
    (ho' : ∀ k s t, Orients ((Sum.elim N N₁ k).lines _ (W'.sign_mul_self k) s.term t.term)
      (σ₀' k s t))
    (ho'' : ∀ k s t, Orients ((Sum.elim N N₂ k).lines _ (W''.sign_mul_self k) s.term t.term)
      (σ₀'' k s t)) (hσ' : ∀ k s t, σ₀ (.inl k) s t = σ₀' (.inr k) s t)
    (hσ'' : ∀ k s t, σ₀ (.inr k) s t = σ₀'' (.inr k) s t)
    (hσ : ∀ k s t, σ₀'' (.inl k) t s = σ₀' (.inl k) s t) :
    ∃ ρ : ι → ℤ, (∀ i, ρ i * ρ i = 1) ∧ ∀ x y w, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      MultipliesAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => ρ i * (-1) ^ (a' x * a'' y).val) (fun i => (W i).operators w 1)
          (fun i => σ i w 1) (W'.operators x 1) (σ' x 1) (W''.operators y 1) (σ'' y 1) := by
  have e' := h'.parity_update_add hN ho' (endSign_self _) ha' hd'
  have e'' := h''.parity_update_add hN' ho'' (endSign_self _) ha'' hd''
  refine exists_multipliesAlong_operators hr hX hW hN hN' hg h' h'' h ho' ho'' (endSign_self _)
    (endSign_self _) (fun i => endSign_self _) hσ' hσ'' hσ ha' ha''
    (e := fun x y => (-1) ^ (a' x * a'' y).val) (fun x y => neg_one_pow_mul_self _)
    (fun x y w k t hw => endSign_composite_joined hw hr₀ hd₀ k t (e' _ _ _) (e'' _ _ _))
    (fun x y w k t hw => .of_forall fun i => endSign_composite_left hw hr₁ hd₁ k t)
    fun x y w k t hw => ?_
  filter_upwards [(hg x y w hw).eventually_hasParity (ha' x) (ha'' y)] with i hi
  exact endSign_composite_right hw hr₂ hd₂ ((ha i w).unique hi ((hg x y w hw).whole i)) k t
    (e'' _ _ _)

end Composite

section Closure

variable {N : Bool → SliceDatum} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {r₁ : Bool ⊕ κ → ℕ}
  {r₂ : Bool ⊕ κ' → ℕ} {d₁ : ∀ k, (Sum.elim N N₁ k).Label → ZMod 2}
  {d₂ : ∀ k, (Sum.elim N N₂ k).Label → ZMod 2}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim (fun b => bif b then 1 else -1) ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim (fun b => bif b then -1 else 1) ε₂)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

set_option maxHeartbeats 800000 in
/-- **The union law of signs for closures.** -/
theorem exists_multipliesAlong_closure [l.NeBot] [IsEmpty κ'] (hr : Tendsto r l atTop)
    (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) (hN : ∀ k, (Sum.elim N N₁ k).IsRegular)
    (hN' : ∀ k, (Sum.elim N N₂ k).IsRegular)
    (hg : ∀ x y w, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      IsGlueingAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => (W i).operators w 1) (W'.operators x 1) (W''.operators y 1))
    {a' : (∀ k, (Sum.elim N N₁ k).Label) → ZMod 2} {a'' : (∀ k, (Sum.elim N N₂ k).Label) → ZMod 2}
    {a : ι → (∀ k, (Sum.elim N₁ N₂ k).Label) → ZMod 2}
    (ha' : ∀ x, HasParity (W'.operators x 1) (a' x))
    (ha'' : ∀ x, HasParity (W''.operators x 1) (a'' x))
    (ha : ∀ i x, HasParity ((W i).operators x 1) (a i x)) {σ₀' σ' σ₀'' σ'' σ₀}
    {σ : ∀ i, (∀ k, (Sum.elim N₁ N₂ k).Label) → (T i).Metric →
      BorderFunction (S i).pairs.jets (Lp PairSpace 2 (T i).volume)}
    (h' : W'.AreCoherent (endSign (Sum.elim (fun b => bif b then 1 else -1) ε₁) r₁ d₁ a') σ₀' σ')
    (h'' : W''.AreCoherent (endSign (Sum.elim (fun b => bif b then -1 else 1) ε₂) r₂ d₂ a'') σ₀''
      σ'') (h : ∀ i, (W i).AreCoherent (endSign (Sum.elim ε₁ ε₂) r₃ d (a i)) σ₀ (σ i))
    (hr₁ : ∀ b k, r₁ (.inl b) < r₁ (.inr k))
    (hr₂ : ∀ j k, r₃ (.inl j) < r₃ (.inl k) ↔ r₁ (.inr j) < r₁ (.inr k))
    (hd₀ : ∀ k s, d₂ (.inl k) s = d₁ (.inl k) s) (hd₁ : ∀ k s, d (.inl k) s = d₁ (.inr k) s)
    (hd' : ∀ k s t, HasParity ((Sum.elim N N₁ k).lines _ (W'.sign_mul_self k) s.term t.term)
      (d₁ k s + d₁ k t))
    (hd'' : ∀ k s t, HasParity ((Sum.elim N N₂ k).lines _ (W''.sign_mul_self k) s.term t.term)
      (d₂ k s + d₂ k t))
    (ho' : ∀ k s t, Orients ((Sum.elim N N₁ k).lines _ (W'.sign_mul_self k) s.term t.term)
      (σ₀' k s t))
    (ho'' : ∀ k s t, Orients ((Sum.elim N N₂ k).lines _ (W''.sign_mul_self k) s.term t.term)
      (σ₀'' k s t)) (hσ' : ∀ k s t, σ₀ (.inl k) s t = σ₀' (.inr k) s t)
    (hσ : ∀ k s t, σ₀'' (.inl k) t s = σ₀' (.inl k) s t) :
    ∃ ρ : ι → ℤ, (∀ i, ρ i * ρ i = 1) ∧ ∀ x y w, AreJoinedLimits (𝓛 := SliceDatum.Label) x y w →
      MultipliesAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => ρ i * (-1) ^ (closureDegree ε₁ d₁ (a' x) (a'' y) x).val)
          (fun i => (W i).operators w 1) (fun i => σ i w 1) (W'.operators x 1) (σ' x 1)
            (W''.operators y 1) (σ'' y 1) := by
  have e' := h'.parity_update_add hN ho' (endSign_self _) ha' hd'
  have e'' := h''.parity_update_add hN' ho'' (endSign_self _) ha'' hd''
  refine exists_multipliesAlong_operators hr hX hW hN hN' hg h' h'' h ho' ho'' (endSign_self _)
    (endSign_self _) (fun i => endSign_self _) hσ' (fun k => isEmptyElim k) hσ ha' ha''
    (e := fun x y => (-1) ^ (closureDegree ε₁ d₁ (a' x) (a'' y) x).val)
    (fun x y => neg_one_pow_mul_self _)
    (fun x y w k t hw => endSign_closure_joined hw hr₁ hd₀ k t (e' _ _ _) (e'' _ _ _))
    (fun x y w k t hw => ?_) fun x y w k => isEmptyElim k
  filter_upwards [(hg x y w hw).eventually_hasParity (ha' x) (ha'' y)] with i hi
  exact endSign_closure_outer hw hr₁ (fun k => W'.sign_mul_self (.inr k)) hr₂ hd₁
    ((ha i w).unique hi ((hg x y w hw).whole i)) k t (e' _ _ _)

end Closure

end FurtherProofs.MonopoleKnot
