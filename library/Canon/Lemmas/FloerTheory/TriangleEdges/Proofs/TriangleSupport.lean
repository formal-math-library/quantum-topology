/-
Lemmas only: finitely many multiplicities of triangles with comparable domains equal.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence

/-!
# Triangles of finitely many multiplicities

Where rigid triangle classes between three corners with comparable domains have one multiplicity
at the basepoint, as on a strongly admissible triple, the holomorphic triangles have finitely many
multiplicities there, so their counts have finite support (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Lemma 4.14).

## Main results

* `FloerTheory.TriangleEdges.finite_setOf_triangleLevelCount_ne_zero`: the finiteness.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.TriangleEdges

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {Ji Jj Jl : D.PathOn} {K : D.FamilyOn} {T : ℝ}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Ji Jj Jl T K) (m : Fin D.k)

include hij hjl hil hfam in
/-- **The rigid triangles between three corners have finitely many multiplicities** at a
basepoint when comparable rigid classes have one multiplicity there. -/
theorem finite_setOf_triangleLevelCount_ne_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    (h : ∀ (ψ ψ' : D.TriClass x y v) (n n' : ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' 0 →
      IsTriangleMultiplicity (D.w m) ψ n → IsTriangleMultiplicity (D.w m) ψ' n' →
      (∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', IsTriangleMultiplicity q ψ k →
        IsTriangleMultiplicity q ψ' k' → k ≤ k') → n = n') :
    {n | triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K
      x.1 y.1 v.1 n ≠ 0}.Finite := by
  classical
  set E := {n | triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    (D.w m) K x.1 y.1 v.1 n ≠ 0}
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  choose f hfc _ hf using fun ψ : D.TriClass x y v =>
    D.exists_triangleDomain_of_class hij hjl hil ψ
  have hψ : ∀ n : E, ∃ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicity (D.w m) ψ n.1 ∧
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k := fun n => by
    have hne := n.2
    simp only [E, mem_ofPred_eq, triangleLevelCount] at hne
    obtain ⟨u, ψ, hμ, hn, hu⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by rw [h0, Nat.cast_zero])
    exact ⟨ψ, (hμ 0).2 rfl, (hn _).2 rfl, fun z hz k hk =>
      (Δ.multiplicity_nonneg_of_triangle hfam hu (hoff.2 z hz) hk).1⟩
  choose ψ hμ hn hnn using hψ
  set g : E → Δ.marked → ℕ := fun n z => (f (ψ n) z).toNat
  have h0 : ∀ (n : E) (z : Δ.marked), ((g n z : ℕ) : ℤ) = f (ψ n) z := fun n z =>
    Int.toNat_of_nonneg (hnn n z z.2 _ ((hf _ _ (hoff.2 z z.2) _).2 rfl))
  have hg : ∀ n n', g n ≤ g n' → n = n' := fun n n' hle => Subtype.ext <|
    h (ψ n) (ψ n') n.1 n'.1 (hμ n) (hμ n') (hn n) (hn n') fun q hq k k' hk hk' => by
      obtain ⟨z, hz, hzq⟩ := Δ.meetsEveryRegion q hq
      have hc : ∀ χ, f χ q = f χ z := fun χ => (isPreconnected_connectedComponentIn).constant
        ((hfc χ).mono (connectedComponentIn_subset _ _)) (mem_connectedComponentIn hq) hzq
      rw [(hf _ _ hq _).1 hk, (hf _ _ hq _).1 hk', hc, hc, ← h0 n ⟨z, hz⟩, ← h0 n' ⟨z, hz⟩]
      exact Int.ofNat_le.2 (hle ⟨z, hz⟩)
  have hfin : (range g).Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩ hne hle
    exact hne (congrArg g (hg n n' hle))
  have := hfin.to_subtype
  have : Finite E := Finite.of_injective (rangeFactorization g) fun n n' e =>
    hg n n' (le_of_eq (congrArg Subtype.val e))
  exact toFinite E

end FloerTheory.TriangleEdges

end
