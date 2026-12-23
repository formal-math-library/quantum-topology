/-
The triangles at good paths and regular families count into the minus complexes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.BoundedCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity

/-!
# The triangles of all classes at good paths and regular families

Let the three pairs of an admissible diagram have Maslov gradings at the basepoints, and let the
index of a triangle class less twice the sum of its multiplicities there depend only on the
corners.  At good paths and a regular family the discs of index one and the rigid triangles are
then finitely many, non-negative at the basepoints, and bubbling is excluded in index one.  So the
configurations over every class of index one are evenly many, whatever the number of basepoints,
and the triangles count into the minus complexes (Ozsváth and Szabó, Theorem 8.12).

## Main results

* `FloerAnalysis.MultiAnalyticData.minusTriangleEnds_of_rigid`: the ends at the basepoints.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The discs of index one at a good path are non-negative at the basepoints. -/
theorem IsGoodPath.nonneg_basepoint {Δ : MultiAnalyticData D} {hij : i ≠ j}
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : Δ.IsGoodPath p i j hij P) {x y : D.Generator i j}
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ).Nonempty) (m : Fin D.k) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      (D.w m) φ n) : 0 ≤ n := by
  obtain ⟨A, u, hu, -⟩ := hne
  exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j hij).toNearlySymmetricData hP.path hu
    ((D.pair i j hij).w_notMem m) hn

/-- **Finitely many discs of index one** at a good path of an admissible pair with a Maslov
grading at the basepoints. -/
theorem IsGoodPath.finite_indexOneDiscs {Δ : MultiAnalyticData D} (hp : 2 < p) (hp' : p ≠ ⊤)
    {hij : i ≠ j}
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : Δ.IsGoodPath p i j hij P) (hadm : D.IsAdmissible)
    (hM : ∃ M : D.Generator i j → ℤ, ∀ (x y : D.Generator i j)
      (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1) (μ : ℤ)
      (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ →
        (∀ m, IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) φ (nw m)) →
          M x - M y = maslovDifference μ nw)
    (x y : D.Generator i j) :
    Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) P x.1 y.1) := by
  obtain ⟨M, hM⟩ := hM
  exact (Δ.pairData i j hij).finite_indexOneDiscs_of_sum hp hp' hP.path hP.isMinusRegular
    (hadm.pair hij) hM x y

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK

/-- **The triangles count into the minus complexes.**  At good paths and a regular family of an
admissible diagram whose pairs have Maslov gradings and whose triangle classes are rigid, the
discs and triangles of all classes have their ends at the basepoints. -/
theorem minusTriangleEnds_of_rigid (hadm : D.IsAdmissible)
    (hM : ∀ a b, (a = i ∧ b = j) ∨ (a = j ∧ b = l) ∨ (a = i ∧ b = l) →
      ∃ M : D.Generator a b → ℤ, ∀ (x y : D.Generator a b)
        (φ : WhitneyClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x.1 y.1) (μ : ℤ)
        (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ →
          (∀ m, IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) φ (nw m)) →
            M x - M y = maslovDifference μ nw)
    (hrigid : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ ψ' : D.TriClass x y v) (μ μ' : ℤ) (n n' : Fin D.k → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ' →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ (n m)) →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ' (n' m)) →
        μ - 2 * ∑ m, n m = μ' - 2 * ∑ m, n' m) :
    MinusTriangle.Ends (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K D.w := by
  classical
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨_, e, he⟩ := Δ.exists_isStripTarget
  have h1ab := hJij.hasPositiveIndex hp hp'
  have h1bc := hJjl.hasPositiveIndex hp hp'
  have h1ac := hJil.hasPositiveIndex hp hp'
  have h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ :=
    fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath hne hμ
  have hcharts : D.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K 1 :=
    Δ.hasBoundedCharts_of_sum_rigid hij hjl hil hJij.path hJjl.path hJil.path hfam he h1ab h1bc
      h1ac h0 G hrigid le_rfl
  have hd₁ := hJij.finite_indexOneDiscs hp hp' hadm (hM i j (Or.inl ⟨rfl, rfl⟩))
  have hd₂ := hJjl.finite_indexOneDiscs hp hp' hadm (hM j l (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hd₃ := hJil.finite_indexOneDiscs hp hp' hadm (hM i l (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have ht := fun x y v => Δ.finite_rigidTriangles_of_charts_of_sum hij hjl hil hJij.path hJjl.path
    hJil.path hfam G he hcharts h1ab h1bc h1ac h0 zero_le_one hadm hrigid x y v
    fun ψ hψ => Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path
      hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T) (hfred T hT) (hindex T hT)
      hreg hψ
  refine
    { finite_ab := (D.pair i j hij).finite_generator
      finite_bc := (D.pair j l hjl).finite_generator
      finite_ac := (D.pair i l hil).finite_generator
      discs_ab := hd₁
      discs_bc := hd₂
      discs_ac := hd₃
      triangles := ht
      nonneg_ab := fun _ _ _ _ hne m _ hn => hJij.nonneg_basepoint hne m hn
      nonneg_bc := fun _ _ _ _ hne m _ hn => hJjl.nonneg_basepoint hne m hn
      nonneg_ac := fun _ _ _ _ hne m _ hn => hJil.nonneg_basepoint hne m hn
      nonneg := fun _ _ _ _ _ ⟨u, hu⟩ m _ hn => (Δ.multiplicity_nonneg_of_triangle hfam hu
        (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) hn).1
      even := fun x y v ψ hψ => ?_ }
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  choose n hn hnu using fun m => existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ
  have hb : ∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ ((∑ m, (n m).toNat : ℕ) : ℤ) :=
    fun m k hk => by
      rw [hnu m k hk]
      exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
        (f := fun m => (n m).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)))
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_triangle_le hij hjl hil hJij.path hJjl.path hJil.path
    hfam G hadm x y v (∑ m, (n m).toNat)
  exact Δ.natCast_card_glue_eq_zero hij hjl hil hp hp' hJij.toIsRegularPath
    hJjl.toIsRegularPath hJil.toIsRegularPath hfred hindex hK he hψ
    fun u hu => hcharts x y v (fun _ => ψ) u _ C hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
      fun a => hC ψ hb (u a) (hu a)

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData
