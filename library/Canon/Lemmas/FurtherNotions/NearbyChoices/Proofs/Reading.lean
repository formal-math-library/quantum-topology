/-
Choices of a complex structure and a path for one embedded diagram, read on the diagram.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Choice
import Canon.Lemmas.FurtherNotions.NearbyChoices.StructureField
import Canon.Lemmas.FurtherNotions.NearbyChoices.Transfer
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths

/-!
# Choices read on the diagram

A complex structure and a path of nearly symmetric almost complex structures for an embedded diagram
`D` are a marked surface of the surface of `D` and a path on its symmetric product.  They are read
on `D` as a field of endomorphisms on the surface and a path on the tuples of distinct points.

## Main definitions

* `FurtherNotions.tupleMap Y`: the tuples of distinct points on the marked surface `Y`.
* `FurtherNotions.Reads p Y L`: the pair `p` reads the marked surface `Y` and the path `L`.

## Main results

* `FurtherNotions.isChoice_iff_reads`: the pair of a choice.
* `FurtherNotions.Reads.contDiffOn`: the pair is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.PathSpace
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}

/-- The tuples of distinct points, read on a marked surface. -/
def tupleMap (Y : MarkedSurface D.Surface) (x : distinctTuples D) :
    SymmetricProductSpace Y.Carrier (D.genus + 1 - 1) :=
  SymmetricProductSpace.map Y.map x.1

/-- The identity of the tuples is a local diffeomorphism at the tuples of distinct points. -/
theorem isLocalDiffeomorphAt_map_coe (Y : MarkedSurface D.Surface) (x : distinctTuples D) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞
      (SymmetricProductSpace.map Y.map) x.1 :=
  isLocalDiffeomorphAt_map Y.map ((coe_distinctTuples D).le x.2)

/-- The tuples of distinct points lie in those of the marked surface as an open set. -/
theorem isLocalDiffeomorph_tupleMap (Y : MarkedSurface D.Surface) (x : distinctTuples D) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞
      (tupleMap Y) x :=
  (Manifold.isLocalDiffeomorph_subtype_val (distinctTuples D) x).comp
    (hg := isLocalDiffeomorphAt_map_coe Y x)

/-- The derivative of this inclusion is that of the identity of the tuples. -/
theorem mfderiv_tupleMap (Y : MarkedSurface D.Surface) (x : distinctTuples D)
    (v : Fin (D.genus + 1 - 1) → ℂ) :
    (show Fin (D.genus + 1 - 1) → ℂ from mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (tupleMap Y) x v) =
    mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace.map Y.map) x.1 v := by
  have h := mfderiv_comp (I := 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ))
    (I' := 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)) (I'' := 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ))
    (f := (Subtype.val : distinctTuples D → D.SymProduct)) (g := SymmetricProductSpace.map Y.map)
    x ((isLocalDiffeomorphAt_map_coe Y x).mdifferentiableAt (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (distinctTuples D) x).mdifferentiableAt
      (n := ∞) (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact DFunLike.congr_fun h v

/-- The pair `p` *reads* the marked surface `Y` and the path `L`: its fields are the complex
structure of `Y` and the path, carried to the surface and the tuples of distinct points of `D`. -/
def Reads (p : StructurePair D) (Y : MarkedSurface D.Surface)
    (L : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1))) : Prop :=
  IsStructure Y p.1 ∧ ∀ (r : ℝ) (x : distinctTuples D) (v : Fin (D.genus + 1 - 1) → ℂ),
    (show Fin (D.genus + 1 - 1) → ℂ from mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (tupleMap Y) x (p.2 r x v)) =
    L r (tupleMap Y x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (tupleMap Y) x v)

/-- The pair that reads a smooth path is smooth. -/
theorem Reads.contDiffOn {p : StructurePair D} {Y : MarkedSurface D.Surface}
    {L : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1))} (h : Reads p Y L)
    (hL : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) L) (x₀ : distinctTuples D) :
    ContDiffOn ℝ ∞ (coefficients p.2 x₀) (chartDomain (Fin (D.genus + 1 - 1) → ℂ) x₀) := by
  refine (contDiffOn_of_intertwines isOpen_univ (fun x _ => isLocalDiffeomorph_tupleMap Y x)
    (fun r _ x _ v => h.2 r x v) (fun x₁ => contDiffOn_coefficients hL.2 x₁) x₀).mono ?_
  exact fun q hq => ⟨hq.1, hq.2, mem_univ _⟩

/-- **The pair of a choice** reads the marked surface and the path on it. -/
theorem isChoice_iff_reads {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}
    (hA : AgreeUpToStructure D E h F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    (p : StructurePair D) :
    IsChoice D p E K ↔ Reads p (markedSurface hA) (markedPath hA K) := by
  have key : (∀ (r : ℝ) (x : distinctTuples D) (v : Fin (D.genus + 1 - 1) → ℂ),
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F x.1 (p.2 r x v) =
          K r (F x.1) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F
            x.1 v)) ↔
      ∀ (r : ℝ) (x : distinctTuples D) (v : Fin (D.genus + 1 - 1) → ℂ),
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (tupleMap (markedSurface hA)) x (p.2 r x v) =
        markedPath hA K r (tupleMap (markedSurface hA) x)
          (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            (tupleMap (markedSurface hA)) x v) := by
    refine Iff.trans ?_ (forall₃_congr fun r x v => iff_of_eq (congrArg₂ Eq
      (mfderiv_tupleMap (markedSurface hA) x (p.2 r x v)).symm (congrArg (markedPath hA K r _)
        (mfderiv_tupleMap (markedSurface hA) x v).symm)))
    obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
    obtain rfl : g = D.genus := hA.1.1
    obtain rfl : F = SymmetricProductSpace.map h :=
      funext fun x => (map_eq_of_carries (hA.2.1 x)).symm
    exact Iff.rfl
  constructor
  · rintro ⟨-, h', F', hA', h1, h2⟩
    obtain rfl := eq_of_isImageDiagram hA.1 hA'.1
    obtain rfl : F = F' := funext fun x => (hA.2.1 x).unique (hA'.2.1 x)
    exact ⟨h1, key.1 h2⟩
  · exact fun H => ⟨hK, h, F, hA, H.1, key.2 H.2⟩

end FurtherNotions
