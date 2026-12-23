/-
Finitely many discs and triangles are bounded at the marked points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.FiniteUpTo
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Pieces
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# Discs and triangles of bounded domain

At regular data finitely many discs of index one, and finitely many rigid triangles, between given
generators have multiplicities at most `β` at all marked points, whether or not the diagram is
admissible, as they have bounded energy (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Lemma 4.12).

## Main results

* `Associativity.isFiniteUpTo_discs`: the discs.
* `Associativity.isFiniteUpTo_triangles`: the triangles.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include hp hp'

/-- **Finitely many discs of index one are bounded** at the marked points. -/
theorem isFiniteUpTo_discs (hij : i ≠ j) (hk : D.k = 1) {P : D.PathOn}
    (hP : Δ.IsRegularPath p i j hij P) (x x' : D.Generator i j) :
    IsFiniteUpTo Δ.marked fun (t : Disc (D.curve i) (D.curve j) P x x') q =>
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) q t.1.1 := by
  have hoff := Δ.marked_finite_and_off.2
  refine ⟨⟨fun t q hq => CLS.existsUnique_hasClassMultiplicity (D.notMem_circle (hoff q hq) i)
    (D.notMem_circle (hoff q hq) j) t.1.1, ?_⟩, fun β => ?_⟩
  · rintro ⟨⟨φ, hφ⟩, A, u, hu, rfl⟩ q hq r hr
    exact disc_multiplicity_nonneg Δ hij hP.path hu (hoff q hq) hr
  obtain ⟨n, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
  have h := (Δ.pairData i j hij).squareInputs hp hp' hP.path hP.isMinusRegular hk hw
  have hS : {k : Fin n →₀ ℕ | ∀ a, k a ≤ β}.Finite := by
    refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ => β)).subset fun k hk a => ?_
    simpa using hk a
  refine (hS.biUnion fun k _ => finite_coe_iff.1 (h.finite x x' k)).subset fun t ht => ?_
  refine mem_biUnion (x := exponent (D.curve i) (D.curve j) w t.1.1) (fun a => ?_) rfl
  obtain ⟨r, hr, -⟩ := existsUnique_mult t.1.1 (h.off a)
  rw [exponent_apply h.off hr]
  exact Int.toNat_le.2 (ht _ (hw.le (mem_range_self a)) r hr)

/-- **Finitely many rigid triangles are bounded** at the marked points. -/
theorem isFiniteUpTo_triangles (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hk : D.k = 1)
    {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
    (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (x : D.Generator i j)
    (y : D.Generator j l) (v : D.Generator i l) :
    IsFiniteUpTo Δ.marked
      fun (t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) K x.1 y.1 v.1) q => IsTriangleMultiplicity q t.1.1 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have m : Fin D.k := ⟨0, by omega⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle g hJij.path hJjl.path hJil.path hfam
  have h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ :=
    fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij hJjl hJil hne hμ
  have hoff := Δ.marked_finite_and_off.2
  refine ⟨⟨fun t q hq => existsUnique_isTriangleMultiplicity (D.notMem_circle (hoff q hq) i)
      (D.notMem_circle (hoff q hq) j) (D.notMem_circle (hoff q hq) l) t.1.1, fun t q hq r hr =>
      (Δ.multiplicity_nonneg_of_triangle hfam t.2.2 (hoff q hq) hr).1⟩, fun β => finite_coe_iff.1 <|
    Δ.finite_rigidTriangles_of_energy hij hjl hil hJij.path hJjl.path
      hJil.path hfam g he hcharts (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp')
      (hJil.hasPositiveIndex hp hp') h0 zero_le_one x y v
      (fun ψ => ∀ q ∈ Δ.marked, ∀ r, IsTriangleMultiplicity q ψ r → r ≤ (β : ℤ)) β (C * β)
      (fun ψ _ _ h m' => h _ (Δ.w_mem m')) (fun ψ hμ h u hu => ?_) fun ψ hψ =>
        Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path hJil.path
          he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
          (Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) (hindex T hT)
          hreg hψ⟩
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  exact hC x y v ψ u hu (Δ.triangle_energy_ne_top g hij hjl hil hJij.path hJjl.path hJil.path
    hfam hu) β h

end FurtherTheory.FloerNaturality.Associativity
