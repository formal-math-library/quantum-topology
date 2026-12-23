/-
The quotient of the Jacobi diagrams on the circle by the one-term relation.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.DescentSection

/-!
# Jacobi diagrams modulo the one-term relation

Let `2` be invertible in the ring of coefficients. In the quotient `Ā_n` of the Jacobi diagrams of
degree `n` on the circle by the one-term relation the class of a chord diagram with `n` chords has
no relations but the four-term and the one-term relations of chord diagrams.

## Main results

* `Jacobi.exists_linearEquiv_oneTermChordClass`: the space of unframed chord diagrams of order `n`
  is isomorphic to `Ā_n`, the class of each chord diagram going to its class.
* `Jacobi.exists_linearEquiv_unframedWeightSystem`: the functionals on `Ā_n` are the unframed
  weight systems of order `n`.
* `Jacobi.oneTermPart_eq_zero_iff`: a series goes to zero in `Ā_n` exactly when its part of degree
  `n` is a combination of diagrams with an isolated chord.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- A combination of chord diagrams with `n` chords is zero in `Ā_n` exactly when it is zero modulo
the four-term and the one-term relations. -/
theorem mk_ofChordSpace_eq_zero_iff (n : ℕ) (x : ChordDiagram.Space k 1)
    (hx : x ∈ ChordDiagram.Space.degree k 1 n) :
    ClosedSpace.FIQuotient.mk k n ⟨ofChordSpace k x, ofChordSpace_mem_degreePart k n x hx⟩ = 0 ↔
      ChordDiagram.Space.toReduced k 1 x = 0 := by
  refine (Submodule.Quotient.mk_eq_zero (ClosedSpace.isolatedChordSpan k n)).trans
    ⟨fun h => ?_, fun h => ?_⟩
  · set e := LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)
    have key : ClosedSpace.isolatedChordSpan k n ≤ LinearMap.ker
        (((ChordDiagram.Space.toReduced k 1).comp e.symm.toLinearMap).domRestrict
          (degreePart k (fun _ : Unit => SiteKind.circle) n)) := by
      refine Submodule.span_le.2 ?_
      rintro a ⟨D, -, hD, ha⟩
      exact toReduced_eq_zero_of_hasIsolatedChord k hD ((e.apply_symm_apply _).trans ha)
    have h1 : ChordDiagram.Space.toReduced k 1 (e.symm (e x)) = 0 := key h
    rwa [e.symm_apply_apply] at h1
  · have hm := sub_deframe_mem k hx
    rw [← unframedSection_toReduced, h, map_zero, sub_zero] at hm
    rcases n with _ | m
    · rw [if_pos rfl, Submodule.mem_bot] at hm
      subst hm
      exact (congrArg (· ∈ ClosedSpace.isolatedChordSpan k 0)
        (Subtype.ext (map_zero (ofChordSpace k)))).mpr (Submodule.zero_mem _)
    · rw [if_neg m.succ_ne_zero, Nat.succ_sub_one] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      obtain ⟨b, hb, hbe⟩ :=
        theta_mul_mem_isolatedChordSpan k (ofChordSpace_mem_degreePart k m y hy)
      refine (congrArg (· ∈ ClosedSpace.isolatedChordSpan k (m + 1)) (Subtype.ext ?_)).mpr hb
      refine (ofChordSpace_mul k _ y).trans ?_
      rw [← of_strandChord_circle]
      exact hbe.symm

/-- **Unframed chord diagrams as Jacobi diagrams.** The space of chord diagrams with `n` chords on
a circle modulo the four-term and the one-term relations is isomorphic to the quotient `Ā_n` of the
Jacobi diagrams of degree `n` on the circle by the one-term relation, the class of each chord
diagram going to its class `oneTermChordClass` in `Ā_n`. -/
theorem exists_linearEquiv_oneTermChordClass (n : ℕ) :
    ∃ e : ReducedSpace.degree k 1 n ≃ₗ[k] ClosedSpace.FIQuotient k n,
      ∀ D, e (unframedClass k n D) = oneTermChordClass k n D := by
  let f : ChordDiagram.Space.degree k 1 n →ₗ[k] ClosedSpace.FIQuotient k n :=
    ClosedSpace.FIQuotient.mk k n ∘ₗ
      (ofChordSpace k).restrict fun x hx => ofChordSpace_mem_degreePart k n x hx
  let g : ChordDiagram.Space.degree k 1 n →ₗ[k] ReducedSpace.degree k 1 n :=
    (ChordDiagram.Space.toReduced k 1).restrict fun x hx =>
      (ReducedSpace.degree_eq_map 1 n).ge ⟨x, hx, rfl⟩
  have hker : LinearMap.ker g = LinearMap.ker f :=
    Submodule.ext fun x => Subtype.ext_iff.trans (mk_ofChordSpace_eq_zero_iff k n x.1 x.2).symm
  have hf : Function.Surjective f := fun a => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨x, hx, rfl⟩ := exists_mem_degree_ofChordSpace_eq k hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hg : Function.Surjective g := fun ⟨a, ha⟩ => by
    obtain ⟨x, hx, rfl⟩ := (ReducedSpace.degree_eq_map 1 n).le ha
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨(g.quotKerEquivOfSurjective hg).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf)), ?_⟩
  rintro ⟨D, rfl⟩
  set x : ChordDiagram.Space.degree k 1 D.order :=
    ⟨ChordDiagram.Space.of k D, ChordDiagram.Space.of_mem_degree k D⟩
  have hx : (g.quotKerEquivOfSurjective hg).symm (unframedClass k D.order ⟨D, rfl⟩) =
      Submodule.Quotient.mk x := (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearEquiv.trans_apply, hx]
  rfl

/-- **Functionals and weight systems.** The linear functionals on `Ā_n` are the unframed weight
systems of order `n`: a functional gives the weight system of its values at the classes
`oneTermChordClass` of the chord diagrams. -/
theorem exists_linearEquiv_unframedWeightSystem (n : ℕ) :
    ∃ e : Module.Dual k (ClosedSpace.FIQuotient k n) ≃ₗ[k] unframedWeightSystem k n,
      ∀ φ D, (e φ).1 D = φ (oneTermChordClass k n D) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_oneTermChordClass k n
  refine ⟨e.dualMap.trans (weightFunctional k n).symm, fun φ D => ?_⟩
  rw [← Vassiliev.weightFunctional_apply_unframedClass, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, he]

/-- **The kernel of the projection.** The image of a series in `Ā_n` is zero exactly when its part
of degree `n` is a combination of diagrams with an isolated chord. -/
theorem oneTermPart_eq_zero_iff (n : ℕ)
    (x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    oneTermPart k n x = 0 ↔
      GradedCompletion.component _ n x ∈ Submodule.span k {a : ClosedSpace k |
        ∃ D : TangleDiagram Unit, D.degree = n ∧ D.HasIsolatedChord ∧
          a = TangleSpace.of k _ D} := by
  refine (Submodule.Quotient.mk_eq_zero (ClosedSpace.isolatedChordSpan k n)).trans ?_
  rw [ClosedSpace.isolatedChordSpan,
    ← Submodule.apply_mem_span_image_iff_mem_span (Submodule.injective_subtype _)]
  refine iff_of_eq (congrArg (fun S => GradedCompletion.component _ n x ∈ Submodule.span k S) ?_)
  ext a
  constructor
  · rintro ⟨b, ⟨D, hd, hi, hb⟩, rfl⟩
    exact ⟨D, hd, hi, hb⟩
  · rintro ⟨D, hd, hi, rfl⟩
    exact ⟨⟨_, Submodule.subset_span ⟨D, hd, rfl⟩⟩, ⟨D, hd, hi, rfl⟩, rfl⟩

end Jacobi

end
