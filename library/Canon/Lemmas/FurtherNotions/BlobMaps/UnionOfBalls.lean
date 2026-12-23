import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.StatementNotions.PLBlobChain.UnionIso
import Canon.Lemmas.StatementNotions.PLBlobComplex.Ball
import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# The blob complex of a disjoint union of balls

Over a field, the blob complex of a disjoint union has no homology in positive degrees if those of
the summands have none.

## Main results

* `FurtherNotions.BlobMaps.exactAt_tensor`: tensor products without homology in positive degrees.
* `FurtherNotions.BlobMaps.exactAt_of_isSum`: the blob complex of a disjoint union.
-/

open CategoryTheory MonoidalCategory PLBlob FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherNotions.BlobMaps

section Homology

variable {K : Type w} [Field K] {A B : ChainComplex (ModuleCat.{w} K) ℕ}

/-- A complex of vector spaces without homology in positive degrees contracts to degree `0`. -/
theorem exists_homotopy_of_exactAt (hA : ∀ m, A.ExactAt (m + 1)) :
    ∃ q : A ⟶ A, Nonempty (Homotopy q (𝟙 A)) ∧ ∀ m, q.f (m + 1) = 0 := by
  obtain ⟨s, p, ⟨h⟩, -, hd, hd'⟩ := HomologicalComplex.exists_homotopy_id A
  refine ⟨p ≫ p, ⟨(h.comp h).trans (.ofEq (Category.comp_id _))⟩, fun m => ?_⟩
  have h := hA m
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, hy⟩ := h (p.f (m + 1) x) congr($(hd (m + 1) m) x)
  exact (congrArg (p.f (m + 1)) hy.symm).trans congr($(hd' (m + 2) (m + 1)) y)

/-- Over a field, a tensor product has no homology in positive degrees if the factors have none. -/
theorem exactAt_tensor (hA : ∀ m, A.ExactAt (m + 1)) (hB : ∀ m, B.ExactAt (m + 1)) (m : ℕ) :
    (A ⊗ B).ExactAt (m + 1) := by
  obtain ⟨q, ⟨h⟩, hq⟩ := exists_homotopy_of_exactAt hA
  obtain ⟨r, ⟨h'⟩, hr⟩ := exists_homotopy_of_exactAt hB
  have e : Homotopy (q ⊗ₘ r) (𝟙 (A ⊗ B)) :=
    ((HomologicalComplex.mapBifunctorMapHomotopy₁ h r (curriedTensor _) (.down ℕ)).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 A) h' (curriedTensor _) (.down ℕ))).trans
        (.ofEq (id_tensorHom_id A B))
  have h0 : (q ⊗ₘ r).f (m + 1) = 0 := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij => ?_
    refine (HomologicalComplex.ι_mapBifunctorMap ..).trans ?_
    obtain _ | i := i
    · obtain rfl : j = m + 1 := by simpa using hij
      simp [hr]
    · simp [hq]
  rw [HomologicalComplex.exactAt_iff_isZero_homology, Limits.IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, ← e.homologyMap_eq,
    ← cancel_epi ((A ⊗ B).homologyπ (m + 1)), HomologicalComplex.homologyπ_naturality,
    Limits.comp_zero]
  have : HomologicalComplex.cyclesMap (q ⊗ₘ r) (m + 1) = 0 := by
    rw [← cancel_mono ((A ⊗ B).iCycles (m + 1)), HomologicalComplex.cyclesMap_i, h0,
      Limits.comp_zero, Limits.zero_comp]
  rw [this, Limits.zero_comp]

end Homology

open LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}
  {X Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z}

/-- The blob complex is zero for a boundary value that no field has. -/
theorem subsingleton_chains {c : S.Field X.boundary} (hc : ∀ x, S.bd x ≠ c) (m : ℕ) :
    Subsingleton ((U.blobComplex {c}).X m) :=
  subsingleton_of_forall_eq 0 fun y =>
    congr($(chains_hom_ext (U := U) (C := {c}) (f := .id) (g := 0) fun _ x _ hx =>
      (hc x hx.1.2).elim) y)

/-- Over a field, **the blob complex of a disjoint union** has no homology in positive degrees if
those of the summands have none. -/
theorem exactAt_of_isSum (h : Manifold.IsSum i j)
    (hX : ∀ (a : S.Field X.boundary) m, (U.blobComplex {a}).ExactAt (m + 1))
    (hY : ∀ (b : S.Field Y.boundary) m, (U.blobComplex {b}).ExactAt (m + 1))
    (c : S.Field Z.boundary) (m : ℕ) : (U.blobComplex {c}).ExactAt (m + 1) := by
  by_cases hc : ∃ z, S.bd z = c
  · obtain ⟨z, rfl⟩ := hc
    obtain ⟨x, hx⟩ := S.exists_restricts_summand h z
    obtain ⟨y, hy⟩ := S.exists_restricts_summand (PLTopology.IsSum.symm h) z
    have hC (x' y' z') (hx' : S.Restricts i z' x') (hy' : S.Restricts j z' y') :
        S.bd z' ∈ ({S.bd z} : Set _) ↔
          S.bd x' ∈ ({S.bd x} : Set _) ∧ S.bd y' ∈ ({S.bd y} : Set _) :=
      ⟨fun hz => ⟨S.bd_eq_of_restricts_summand h hx' hx hz,
        S.bd_eq_of_restricts_summand (PLTopology.IsSum.symm h) hy' hy hz⟩,
        fun ⟨h₁, h₂⟩ => S.bd_eq_of_summands h hx' hx hy' hy h₁ h₂⟩
    obtain ⟨f, hf, -⟩ := U.existsUnique_isSumMap h
      fun x' y' z' hx' hy' h₁ h₂ => (hC x' y' z' hx' hy').2 ⟨h₁, h₂⟩
    have := hf.isIso hC
    exact (exactAt_tensor (hX _) (hY _) m).of_iso (asIso f)
  · have := subsingleton_chains (U := U) (fun x hx => hc ⟨x, hx⟩) (m + 1)
    exact ShortComplex.exact_of_isZero_X₂ _
      (ModuleCat.isZero_of_subsingleton ((U.blobComplex {c}).X (m + 1)))

end FurtherNotions.BlobMaps

end
