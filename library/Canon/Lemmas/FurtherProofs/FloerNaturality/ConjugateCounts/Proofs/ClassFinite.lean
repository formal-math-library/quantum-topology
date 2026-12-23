/-
Lemmas only: the triangles of a change of circles at a torsion corner have finitely many
multiplicities.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.StepAntichain

/-!
# Finitely many multiplicities of triangles

Between three corners the non-negative classes of triangles of one index have finitely many
multiplicities at a basepoint when comparable ones have the same multiplicity there.  This is so for
a change of circles at a torsion corner, when the flavour has negative levels.

## Main results

* `FurtherProofs.FloerNaturality.finite_setOf_exists_class`: the general statement.
* `FurtherProofs.FloerNaturality.finite_classes_upper`,
  `FurtherProofs.FloerNaturality.finite_classes_lower`: changes of circles.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.TriangleEdges
  FurtherTheory.TriangleEdges
open FloerAnalysis.HS (exists_isTriangleMultiplicities)
open Manifold3 (circleSet)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Finitely many multiplicities**, when comparable classes of the given index have one
multiplicity at the basepoint. -/
theorem finite_setOf_exists_class {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (m : Fin D.k) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} {μ : ℤ}
    (h : ∀ (ψ ψ' : D.TriClass x y v) (n n' : ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ →
      IsTriangleMultiplicity (D.w m) ψ n → IsTriangleMultiplicity (D.w m) ψ' n' →
      (∀ q ∉ ⋃ a, familySet D.curve a, ∀ k k', IsTriangleMultiplicity q ψ k →
        IsTriangleMultiplicity q ψ' k' → k ≤ k') → n = n') :
    {n | ∃ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}.Finite := by
  classical
  set E := {n | ∃ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  choose f hfc _ hf using fun ψ : D.TriClass x y v =>
    D.exists_triangleDomain_of_class hij hjl hil ψ
  choose ψ hμ hn hnn using fun n : E => n.2
  set g : E → Δ.marked → ℕ := fun n z => (f (ψ n) z).toNat
  have h0 : ∀ (n : E) (z : Δ.marked), ((g n z : ℕ) : ℤ) = f (ψ n) z := fun n z =>
    Int.toNat_of_nonneg (hnn n z (hoff.2 z z.2) _ ((hf _ _ (hoff.2 z z.2) _).2 rfl))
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

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {D' : AnalyticDiagram X.orientation}
  {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1) (hm : (-1 : ℤ) ∈ f.levels)

include hm

/-- **Finitely many multiplicities for a change of the upper circles.** -/
theorem finite_classes_upper (σ : UpperTriangleStep f s D J D' J') (x : D.spinGenerators s)
    {q : (triple σ.toTripleData hd).Generator 1 2}
    (hq : IsTorsionGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint q)
    {v : (triple σ.toTripleData hd).Generator 0 2} {y : D'.spinGenerators s}
    (hy : Carries σ.surfaceEquiv v.1 y.1.1) (μ : ℤ) :
    {n | ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) (l := 2) x.1 q v,
      IsTriangleIndex (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third) ψ μ ∧
      IsTriangleMultiplicity D.basepoint ψ n ∧
      ∀ p ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a, ∀ k,
        IsTriangleMultiplicity p ψ k → 0 ≤ k}.Finite := by
  refine finite_setOf_exists_class (tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) 0 fun ψ ψ' k k' hμ hμ' hk hk' hle => ?_
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities (a := D.lower) (b := D.upper) (c := σ.third) ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities (a := D.lower) (b := D.upper) (c := σ.third)
    ψ'
  have hset : ∀ {w : D.Surface}, w ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet σ.third ↔
      w ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a := by
    intro w
    simp [familySet, circleSet, Fin.forall_fin_succ]
    tauto
  have hz := hset.2 ((triple σ.toTripleData hd).w_notMem_familySet 0)
  obtain ⟨z₁, z₂, z₃⟩ := notMem_range_of_notMem hz
  rw [(existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ).unique hk (hf _ z₁ z₂ z₃),
    (existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ').unique hk' (hf' _ z₁ z₂ z₃)]
  refine eq_of_le_upper σ hd x hq hy hμ hμ' hf hf' (Or.inr hm) (fun w hw => ?_) _ hz
  obtain ⟨w₁, w₂, w₃⟩ := notMem_range_of_notMem hw
  exact hle w (hset.1 hw) _ _ (hf w w₁ w₂ w₃) (hf' w w₁ w₂ w₃)

/-- **Finitely many multiplicities for a change of the lower circles.** -/
theorem finite_classes_lower (σ : LowerTriangleStep f s D J D' J') (x : D.spinGenerators s)
    {q : (triple σ.toTripleData hd).Generator 2 0}
    (hq : IsTorsionGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint q)
    {v : (triple σ.toTripleData hd).Generator 2 1} {y : D'.spinGenerators s}
    (hy : Carries σ.surfaceEquiv v.1 y.1.1) (μ : ℤ) :
    {n | ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 2) (j := 0) (l := 1) q x.1 v,
      IsTriangleIndex (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper) ψ μ ∧
      IsTriangleMultiplicity D.basepoint ψ n ∧
      ∀ p ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a, ∀ k,
        IsTriangleMultiplicity p ψ k → 0 ≤ k}.Finite := by
  refine finite_setOf_exists_class (tripleData σ.toTripleData hd) (i := 2) (j := 0) (l := 1)
    (by decide) (by decide) (by decide) 0 fun ψ ψ' k k' hμ hμ' hk hk' hle => ?_
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities (a := σ.third) (b := D.lower) (c := D.upper) ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities (a := σ.third) (b := D.lower) (c := D.upper)
    ψ'
  have hset : ∀ {w : D.Surface}, w ∉ circleSet σ.third ∪ circleSet D.lower ∪ circleSet D.upper ↔
      w ∉ ⋃ a, familySet (triple σ.toTripleData hd).curve a := by
    intro w
    simp [familySet, circleSet, Fin.forall_fin_succ]
    tauto
  have hz := hset.2 ((triple σ.toTripleData hd).w_notMem_familySet 0)
  obtain ⟨z₁, z₂, z₃⟩ := notMem_range_of_notMem hz
  rw [(existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ).unique hk (hf _ z₁ z₂ z₃),
    (existsUnique_isTriangleMultiplicity z₁ z₂ z₃ ψ').unique hk' (hf' _ z₁ z₂ z₃)]
  refine eq_of_le_lower σ hd x hq hy hμ hμ' hf hf' (Or.inr hm) (fun w hw => ?_) _ hz
  obtain ⟨w₁, w₂, w₃⟩ := notMem_range_of_notMem hw
  exact hle w (hset.1 hw) _ _ (hf w w₁ w₂ w₃) (hf' w w₁ w₂ w₃)

end FurtherProofs.FloerNaturality

end
