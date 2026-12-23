/-
The dimension of the hat homology modulo two of admissible based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.RegularPaths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.TriangleSequence
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence

/-!
# The dimension of the hat homology

The hat homology modulo two of an admissible based diagram has one dimension at generic paths of
all data.  So diagrams have the same dimension as soon as, for some data, arbitrary generic sets
of paths contain two with isomorphic homology.  Triangles through a cycle of a middle pair give
such paths near the complex structure when their counts are triangular.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Sections 6, 8 and 9.

## Main definitions

* `FloerTheory.BorderedUniqueness.Extend.HasHatRank`: the dimension.
* `FloerTheory.BorderedUniqueness.Extend.HasSameHatRank`: the relation.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.isMoveRelation_hasSameHatRank`: diffeomorphisms.
* `FloerTheory.BorderedUniqueness.Extend.exists_triangleMatrix`: chain maps near the structure.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function HeegaardFloer FloerAnalysis
open FarFloer.Based hiding MultiDiagram
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

section Algebra

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A differential has the homology of its matrix, which acts on rows. -/
theorem nonempty_homologyEquiv_matrix (d : (A →₀ ZMod 2) →ₗ[ZMod 2] (A →₀ ZMod 2)) :
    Nonempty (differentialHomology d ≃ₗ[ZMod 2] differentialHomology
      (Matrix.toLinearMapRight' (Matrix.of fun a b => d (Finsupp.single a 1) b))) := by
  refine ⟨homologyEquivOfEquiv (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) A) ?_⟩
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (funext fun b => ?_)
  simp [Matrix.toLinearMapRight'_apply]

/-- **Equivalent matrices have isomorphic homology.** -/
theorem nonempty_homologyEquiv_of_isMatrixEquivalence {s : A → ZMod 2} {t : B → ZMod 2}
    {d : (A →₀ ZMod 2) →ₗ[ZMod 2] (A →₀ ZMod 2)} {d' : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    {M : Matrix A B (ZMod 2)} (h : IsMatrixEquivalence s (fun a b => d (Finsupp.single a 1) b) t
      (fun a b => d' (Finsupp.single a 1) b) M) :
    Nonempty (differentialHomology d ≃ₗ[ZMod 2] differentialHomology d') := by
  obtain ⟨e⟩ := nonempty_homologyEquiv_matrix d
  obtain ⟨e'⟩ := nonempty_homologyEquiv_matrix d'
  obtain ⟨-, hM, K, k, k', -, -, -, hK, h₁, h₂⟩ := h
  set dA : Matrix A A (ZMod 2) := Matrix.of fun a b => d (Finsupp.single a 1) b
  set dB : Matrix B B (ZMod 2) := Matrix.of fun a b => d' (Finsupp.single a 1) b
  refine ⟨(e.trans (homologyEquivOfHomotopic (Matrix.toLinearMapRight' M)
    (Matrix.toLinearMapRight' K) ?_ ?_ (Matrix.toLinearMapRight' k) (Matrix.toLinearMapRight' k')
    ?_ ?_)).trans e'.symm⟩
  · rw [← Matrix.toLinearMapRight'_mul, ← Matrix.toLinearMapRight'_mul]
    exact congrArg _ hM
  · rw [← Matrix.toLinearMapRight'_mul, ← Matrix.toLinearMapRight'_mul]
    exact congrArg _ hK
  · rw [← Matrix.toLinearMapRight'_mul, ← Matrix.toLinearMapRight'_mul,
      ← Matrix.toLinearMapRight'_mul, show M * K = 1 + dA * k + k * dA from h₁, map_add, map_add,
      Matrix.toLinearMapRight'_one]
    abel
  · rw [← Matrix.toLinearMapRight'_mul, ← Matrix.toLinearMapRight'_mul,
      ← Matrix.toLinearMapRight'_mul, show K * M = 1 + dB * k' + k' * dB from h₂, map_add, map_add,
      Matrix.toLinearMapRight'_one]
    abel

end Algebra

/-- The hat homology modulo two has dimension `r` at generic paths of all data. -/
def HasHatRank (D : BasedDiagram) (r : ℕ) : Prop :=
  ∀ A : AnalyticData D, A.HoldsForGenericPath fun J =>
    Module.finrank (ZMod 2) (differentialHomology (D.hatDifferential J)) = r

/-- The hat homologies modulo two of the two diagrams have one dimension. -/
def HasSameHatRank (P Q : BasedDiagram) : Prop :=
  ∃ r, HasHatRank P r ∧ HasHatRank Q r

variable {P Q : BasedDiagram}

/-- The dimension is determined. -/
theorem HasHatRank.eq {r r' : ℕ} (h : HasHatRank P r) (h' : HasHatRank P r') : r = r' := by
  obtain ⟨A⟩ := nonempty_analyticData P
  obtain ⟨J, hJ, hJ'⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath (h A) (h' A)
  exact hJ.symm.trans hJ'

/-- Data of diagrams matched by a diffeomorphism have isomorphic hat homology at generic paths. -/
theorem exists_generic_homologyEquiv {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    (he : P.IsPointedDiffeomorphism Q e) (hP : P.IsAdmissible) (A : AnalyticData P)
    (A' : AnalyticData Q) : ∃ X X', A.HoldsForGenericPath X ∧ A'.HoldsForGenericPath X' ∧
      ∀ J J', X J → X' J' → Module.finrank (ZMod 2) (differentialHomology (P.hatDifferential J)) =
        Module.finrank (ZMod 2) (differentialHomology (Q.hatDifferential J')) := by
  obtain ⟨⟨X, X', hX, hX', h⟩, -⟩ := areEquivalentForGenericPaths_of_isPointedDiffeomorphism P Q e
    he hP A A' ∅ fun p hp => absurd hp (Finset.notMem_empty p)
  refine ⟨X, X', hX, hX', fun J J' hJ hJ' => ?_⟩
  obtain ⟨-, -, _, _, -, -, e⟩ := h J J' hJ hJ'
  exact e.nonempty_homologyEquiv.some.finrank_eq

/-- **An admissible diagram has a dimension.** -/
theorem exists_hasHatRank (hP : P.IsAdmissible) : ∃ r, HasHatRank P r := by
  obtain ⟨A₀⟩ := nonempty_analyticData P
  obtain ⟨X, X', hX, hX', h⟩ := exists_generic_homologyEquiv P.isPointedDiffeomorphism_refl hP A₀ A₀
  obtain ⟨J₀, hJ₀, -⟩ := A₀.toNearlySymmetricData.exists_of_holdsForGenericPath hX hX'
  refine ⟨Module.finrank (ZMod 2) (differentialHomology (P.hatDifferential J₀)), fun A => ?_⟩
  obtain ⟨Y, Y', hY, hY', h'⟩ :=
    exists_generic_homologyEquiv P.isPointedDiffeomorphism_refl hP A A₀
  obtain ⟨J', hJ', hJX⟩ := A₀.toNearlySymmetricData.exists_of_holdsForGenericPath hY' hX'
  exact NearlySymmetricData.HoldsForGenericPath.mono hY fun J hJ =>
    (h' J J' hJ hJ').trans (h J₀ J' hJ₀ hJX).symm

/-- Admissible diagrams have one dimension when for some data all generic sets of paths contain
two with homology of one dimension. -/
theorem hasSameHatRank_of_generic (hP : P.IsAdmissible) (hQ : Q.IsAdmissible) (A : AnalyticData P)
    (A' : AnalyticData Q) (h : ∀ X X', A.HoldsForGenericPath X → A'.HoldsForGenericPath X' →
      ∃ J J', X J ∧ X' J' ∧
        Module.finrank (ZMod 2) (differentialHomology (P.hatDifferential J)) =
          Module.finrank (ZMod 2) (differentialHomology (Q.hatDifferential J'))) :
    HasSameHatRank P Q := by
  obtain ⟨r, hr⟩ := exists_hasHatRank hP
  obtain ⟨r', hr'⟩ := exists_hasHatRank hQ
  obtain ⟨J, J', hJ, hJ', e⟩ := h _ _ (hr A) (hr' A')
  obtain rfl : r = r' := hJ.symm.trans (e.trans hJ')
  exact ⟨r, hr, hr'⟩

/-- **The relation can be traced through isotopies.** -/
theorem isMoveRelation_hasSameHatRank : Isotopy.IsMoveRelation HasSameHatRank where
  symm := fun ⟨r, h, h'⟩ => ⟨r, h', h⟩
  trans := fun ⟨r, h, h'⟩ ⟨r', k, k'⟩ => by
    obtain rfl := h'.eq k
    exact ⟨r, h, k'⟩
  diffeomorphism {P Q} e hP hQ he := by
    obtain ⟨A⟩ := nonempty_analyticData P
    obtain ⟨A'⟩ := nonempty_analyticData Q
    obtain ⟨X, X', hX, hX', h⟩ := exists_generic_homologyEquiv he hP A A'
    refine hasSameHatRank_of_generic hP hQ A A' fun Y Y' hY hY' => ?_
    obtain ⟨J, hJ, hJY⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hX hY
    obtain ⟨J', hJ', hJY'⟩ := A'.toNearlySymmetricData.exists_of_holdsForGenericPath hX' hY'
    exact ⟨J, J', hJY, hJY', h J J' hJ hJ'⟩

/-- Paths with a property that holds somewhere near the complex structure tend to it. -/
theorem exists_seq_tendsto_complexStructurePath (A : AnalyticData P)
    {X : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d) → Prop}
    (hX : ∀ O ∈ 𝓝 (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d)),
      ∃ J ∈ O, A.IsPath J ∧ X J) :
    ∃ J : ℕ → EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d),
      (∀ n, A.IsPath (J n)) ∧ (∀ n, X (J n)) ∧
        Tendsto J atTop (𝓝 (complexStructurePath (SymmetricProductSpace P.Surface P.d))) := by
  have := A.isCountablyGenerated_nhdsWithin_isPath A.isPath_complexStructurePath
  obtain ⟨B, hB⟩ := (𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ)
    (SymmetricProductSpace P.Surface P.d) | A.IsPath K}]
      complexStructurePath (SymmetricProductSpace P.Surface P.d)).exists_antitone_basis
  have h : ∀ n, ∃ J ∈ B n, A.IsPath J ∧ X J := fun n => by
    obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hB.mem n)
    obtain ⟨J, hJO, hJ, hJX⟩ := hX O hO
    exact ⟨J, hsub ⟨hJO, hJ⟩, hJ, hJX⟩
  choose J hJB hJ hJX using h
  exact ⟨J, hJ, hJX, tendsto_nhds_of_tendsto_nhdsWithin (hB.tendsto hJB)⟩

/-- **Chain maps near the complex structure.**  Generic properties of paths of the outer pairs of
an admissible triple hold along sequences tending to the complex structure with families whose
triangles through a cycle of the middle pair commute with the differentials. -/
theorem exists_triangleMatrix {N : FarFloer.Based.MultiDiagram 3} (Δ : MultiAnalyticData N)
    (hadm : N.IsAdmissible) (θ : N.Generator 1 2)
    (hθ : ∀ O ∈ 𝓝 (complexStructurePath (d := N.d) (SymmetricProductSpace N.Surface N.d)),
      ∃ J ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J ∧
        IsRegularBothWays (N.pair 1 2 (by decide)) J ∧
        (N.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
    {X X' : (ℝ → ∀ x : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x) → Prop}
    (hX : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath X)
    (hX' : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath X')
    [Fintype (N.Generator 0 1)] [Fintype (N.Generator 0 2)] :
    ∃ (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
      (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) ∧
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)))) ∧
      (∀ n, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n)) ∧
      Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) ∧
      ∀ n, X (J n 0) ∧ X' (J n 2) ∧
        hatMatrix (N.pair 0 1 (by decide)) (J n 0) * triangleMatrix (F n) θ =
          triangleMatrix (F n) θ * hatMatrix (N.pair 0 2 (by decide)) (J n 2) := by
  have hnear : ∀ {i j : Fin 3} (hij : i ≠ j) {X : (ℝ → ∀ x : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x) → Prop},
      (Δ.pairData i j hij).HoldsForGenericPath X →
      ∃ J : ℕ → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d),
        (∀ n, (Δ.pairData i j hij).IsPath (J n)) ∧
        (∀ n, IsRegularBothWays (N.pair i j hij) (J n) ∧ X (J n)) ∧
        Tendsto J atTop (𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d))) :=
    fun {i j} hij {X} h => exists_seq_tendsto_complexStructurePath (Δ.pairData i j hij)
      fun O hO => (Δ.pairData i j hij).toNearlySymmetricData.exists_generic_near_complexStructure
        (NearlySymmetricData.HoldsForGenericPath.and
          (holdsForGenericPath_isRegularBothWays (Δ.pairData i j hij)) h) hO
  obtain ⟨J₀, hp₀, hJ₀, hlim₀⟩ := hnear (show (0 : Fin 3) ≠ 1 by decide) hX
  obtain ⟨J₂, hp₂, hJ₂, hlim₂⟩ := hnear (show (0 : Fin 3) ≠ 2 by decide) hX'
  obtain ⟨J₁, hp₁, hJ₁, hlim₁⟩ :=
    exists_seq_tendsto_complexStructurePath (Δ.pairData 1 2 (by decide)) hθ
  let J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) :=
    fun n => ![J₀ n, J₁ n, J₂ n]
  have hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J n k) := fun n => Fin.forall_fin_succ.2 ⟨hp₀ n, Fin.forall_fin_two.2 ⟨hp₁ n, hp₂ n⟩⟩
  have hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d))) :=
    Fin.forall_fin_succ.2 ⟨hlim₀, Fin.forall_fin_two.2 ⟨hlim₁, hlim₂⟩⟩
  obtain ⟨F, hF, hev⟩ := exists_seq_hatMatrix_mul_triangleMatrix Δ hadm
    (P₀ := fun _ => complexStructurePath (SymmetricProductSpace N.Surface N.d))
    (fun _ => Δ.isNearlySymmetricPathFor_complexStructurePath) le_rfl
    (Δ.isTriangleFamily_complexStructure 0 1 2) hJ hlim (fun n => (hJ₀ n).1) (fun n => (hJ₁ n).1)
    (fun n => (hJ₂ n).1) θ fun n => (hJ₁ n).2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hsh := tendsto_add_atTop_nat n₀
  exact ⟨fun n => J (n + n₀), fun n => F (n + n₀), fun n => hJ _, fun k => (hlim k).comp hsh,
    fun n => (hn₀ _ (n₀.le_add_left n)).1, hF.comp hsh, fun n => ⟨(hJ₀ _).2, (hJ₂ _).2,
      (hn₀ _ (n₀.le_add_left n)).2⟩⟩

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
