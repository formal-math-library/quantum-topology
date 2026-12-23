/-
Antichains of rectangle domains bound the rectangles of one multiplicity.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Pieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLevels

/-!
# Antichains of rectangle domains

On a diagram that is admissible for one `Spinᶜ` structure only, two rectangle classes between its
generators with one index, one multiplicity at the basepoints and comparable domains have one
domain.  So the non-negative ones of one index and one multiplicity are bounded at the marked points
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Lemma
4.12).

## Main definitions

* `Associativity.HasRectangleAntichain`: comparable rectangle domains are equal.

## Main results

* `Associativity.exists_winding_bound_of_antichain`: the bound.
-/

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}

/-- Two rectangle classes with the same corners, index and multiplicities at the basepoints whose
domains are comparable off the circles have one domain there. -/
def HasRectangleAntichain (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) : Prop :=
  ∀ (R R' : D.RectClass x y z v) (μ : ℤ),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R' μ →
    (∀ m k, HasRectangleWinding (D.w m) R k → HasRectangleWinding (D.w m) R' k) →
    (∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', HasRectangleWinding q R k →
      HasRectangleWinding q R' k' → k ≤ k') →
    ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, HasRectangleWinding q R k → HasRectangleWinding q R' k

/-- **The non-negative classes of one index and one multiplicity are bounded** at the marked points
where comparable rectangle domains are equal. -/
theorem exists_winding_bound_of_antichain (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l)
    (hlo : l ≠ o) (hio : i ≠ o) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (hanti : HasRectangleAntichain x y z v) (μ : ℤ) (n : Fin D.k → ℤ) :
    ∃ M : ℕ, ∀ R : D.RectClass x y z v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      (∀ m, HasRectangleWinding (D.w m) R (n m)) →
      (∀ q ∈ Δ.marked, ∀ k, HasRectangleWinding q R k → 0 ≤ k) → WindsUpTo Δ M R := by
  classical
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  choose f hfc _ hf using fun R : D.RectClass x y z v =>
    D.exists_rectangleDomain_of_class hij hjl hlo hio R
  set S := {R : D.RectClass x y z v |
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ ∧
      (∀ m, HasRectangleWinding (D.w m) R (n m)) ∧
      ∀ q ∈ Δ.marked, ∀ k, HasRectangleWinding q R k → 0 ≤ k}
  set e : S → Δ.marked → ℕ := fun R q => (f R.1 q).toNat with he
  have h0 : ∀ (R : S) (q : Δ.marked), ((e R q : ℕ) : ℤ) = f R.1 q := fun R q =>
    Int.toNat_of_nonneg (R.2.2.2 q q.2 _ ((hf _ _ (hoff.2 q q.2) _).2 rfl))
  have hfin : (range e).Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro _ ⟨R, rfl⟩ _ ⟨R', rfl⟩ hne hle
    refine hne (funext fun q => Int.ofNat_inj.1 ?_)
    have hq := hoff.2 q q.2
    rw [h0, h0]
    refine (hf _ _ hq _).1 (hanti R.1 R'.1 μ R.2.1 R'.2.1 (fun m k hk => ?_)
      (fun q hq k k' hk hk' => ?_) q hq _ ((hf _ _ hq _).2 rfl))
    · have hm := D.w_notMem_familySet m
      rw [((hf _ _ hm _).1 hk).trans ((hf _ _ hm _).1 (R.2.2.1 m)).symm]
      exact R'.2.2.1 m
    · obtain ⟨q', hq', hqq⟩ := Δ.meetsEveryRegion q hq
      have hc : ∀ χ, f χ q = f χ q' := fun χ => (isPreconnected_connectedComponentIn).constant
        ((hfc χ).mono (connectedComponentIn_subset _ _))
        (mem_connectedComponentIn hq) hqq
      rw [(hf _ _ hq _).1 hk, (hf _ _ hq _).1 hk', hc, hc, ← h0 R ⟨q', hq'⟩, ← h0 R' ⟨q', hq'⟩]
      exact Int.ofNat_le.2 (hle ⟨q', hq'⟩)
  have := Fintype.ofFinite Δ.marked
  refine ⟨∑ g ∈ hfin.toFinset, ∑ q, g q, fun R hμ hn hnn q hq k hk => ?_⟩
  rw [(hf _ _ (hoff.2 q hq) _).1 hk, ← h0 ⟨R, hμ, hn, hnn⟩ ⟨q, hq⟩]
  exact Int.ofNat_le.2 ((Finset.single_le_sum (f := e ⟨R, hμ, hn, hnn⟩) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨q, hq⟩)).trans
      (Finset.single_le_sum (f := fun g : Δ.marked → ℕ => ∑ q, g q) (fun _ _ => Nat.zero_le _)
        (hfin.mem_toFinset.2 ⟨_, rfl⟩)))

end FurtherTheory.FloerNaturality.Associativity
