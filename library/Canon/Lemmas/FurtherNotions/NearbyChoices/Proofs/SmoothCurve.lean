/-
Smooth curves of choices for one embedded diagram, read on the diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.SmoothDependence
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Reading

/-!
# Smooth curves of choices

The pairs of a field of endomorphisms on a surface and a path of such fields on the tuples of
distinct points can depend smoothly on a parameter.

## Main definitions

* `FurtherNotions.AgreePairs p q`: the fields of the pairs agree for the times of the unit interval.
* `FurtherNotions.IsSmoothCurve P`: the pairs `P t` depend smoothly on `t`.
* `FurtherNotions.AreJoined s p q`: a smooth curve of choices with regular discs joins `p` to `q`.

## Main result

* `FurtherNotions.isSmoothCurve_of_reads`: smooth families of marked surfaces and paths on them.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

section Dependence

variable {P E Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
  {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)] [∀ p, NormedSpace ℝ (E' p)]
  [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)] {F : ∀ p, Z → Y p}
  {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
  {T : Set P} {A : Set Z} (hinj : ∀ p ∈ T, ∀ z ∈ A, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z))

include hinj

/-- Fields that immersions carry to smoothly dependent ones depend smoothly on the parameter. -/
theorem dependsSmoothly_id {J : P → ∀ z : Z, TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z}
    (h : DependsSmoothly (E := E) (E' := E') F N T A)
    (hJ : ∀ p ∈ T, ∀ z ∈ A, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z (J p z v) =
      N p (F p z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z v)) :
    DependsSmoothly (E := E) (E' := fun _ => E) (Y := fun _ => Z) (fun _ => id) J T A := by
  obtain ⟨K, hK, hs⟩ := h
  refine ⟨K, fun p hp z hz v => ?_, hs⟩
  rw [mfderiv_id]
  exact hinj p hp z hz ((hK p hp z hz v).trans (hJ p hp z hz v).symm)

end Dependence

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- The pairs `p` and `q` *agree*: so do their fields on the surface and, for the times of the unit
interval, those on the tuples of distinct points. -/
def AgreePairs (p q : StructurePair D) : Prop :=
  p.1 = q.1 ∧ ∀ r ∈ Icc (0 : ℝ) 1, p.2 r = q.2 r

/-- The pairs `P t`, for the times of the unit interval, *depend smoothly* on `t`. -/
def IsSmoothCurve (P : ℝ → StructurePair D) : Prop :=
  DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun _ => D.Surface) (fun _ => id)
    (fun t => (P t).1) (Icc (0 : ℝ) 1) univ ∧
  DependsSmoothly (P := ℝ × ℝ) (E := Fin (D.genus + 1 - 1) → ℂ)
    (E' := fun _ => Fin (D.genus + 1 - 1) → ℂ) (Y := fun _ => distinctTuples D) (fun _ => id)
    (fun q => (P q.1).2 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) univ

/-- **The pairs of a smooth family** of marked surfaces and paths on them form a smooth curve. -/
theorem isSmoothCurve_of_reads {P : ℝ → StructurePair D} {Z : ℝ → MarkedSurface D.Surface}
    {L : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z t).Carrier (D.genus + 1 - 1))}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Reads (P t) (Z t) (L t))
    (hZ : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (Z t).Carrier)
      (fun t => (Z t).map) (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ)
    (hL : DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun _ : ℝ × ℝ => Fin (D.genus + 1 - 1) → ℂ)
      (Y := fun q => SymmetricProductSpace (Z q.1).Carrier (D.genus + 1 - 1))
      (fun q => SymmetricProductSpace.map (Z q.1).map) (fun q => L q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ) :
    IsSmoothCurve P := by
  refine ⟨dependsSmoothly_id (fun t _ z _ => ((Z t).map.mfderivToContinuousLinearEquiv (by simp)
    z).injective) hZ fun t ht z _ v => (h t ht).1 z v, ?_⟩
  refine dependsSmoothly_id ?_ (hL.comp (m := (Subtype.val : distinctTuples D → D.SymProduct))
    (A₁ := univ) (fun x _ => (coe_distinctTuples D).le x.2)
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val (distinctTuples D) x)
    fun q _ z hz => (isLocalDiffeomorphAt_map (Z q.1).map hz).mdifferentiableAt (by simp))
    fun q hq x _ v => (h q.1 hq.1).2 q.2 x v
  exact fun q _ x _ => ((isLocalDiffeomorph_tupleMap (Z q.1) x).mfderivToContinuousLinearEquiv
    (by simp)).injective

/-- The pair `p` is a choice with *regular discs*: those of index at most one between the generators
of `s` are cut out transversally. -/
def IsRegularChoice (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (p : StructurePair D) : Prop :=
  ∃ (E : AnalyticDiagram X.orientation) (K : E.StructurePath), IsChoice D p E K ∧
    HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K

/-- The pairs `p` and `q` are *joined* by a smooth curve of choices with regular discs. -/
def AreJoined (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (p q : StructurePair D) : Prop :=
  ∃ P : ℝ → StructurePair D, IsSmoothCurve P ∧ AgreePairs (P 0) p ∧ AgreePairs (P 1) q ∧
    ∀ t ∈ Icc (0 : ℝ) 1, IsRegularChoice s (P t)

end FurtherNotions
