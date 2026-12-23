/-
Functionals on diagrams with free legs and an extra strand, read on diagrams on strands.
-/
import Canon.Lemmas.Jacobi.Forest.StarIdeal
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# A functional of diagrams with an extra strand, after the symmetrization of the strands

A linear map `Φ` on the space of diagrams with free legs of `m` colours and legs on the extra
strand `*` gives the linear map `Ξ = Φ ∘ σ_m⁻¹` on the space of diagrams on the `m` strands and
`*`, where `σ_m` is the symmetrization map of the strands. If `Φ` kills the diagrams that have a
cycle or a component with two legs on `*`, then

* `Ξ` kills these diagrams on the strands (`Jacobi.Forest.xi_eq_zero_of_mem_starPart`);
* the value of `Ξ` on the commutator of the symmetrization of a diagram `D` with free legs with
  the chord from the strand `j` to `*` is the value of `Φ` on the sum, over the legs of `D` of
  the colour `j`, of the diagrams with a new leg on `*` attached (`Jacobi.Forest.xi_strut_sub`);
* the value of `Ξ` on the chords of a word from the strands to `*` is the value of `Φ` on the
  same diagram (`Jacobi.Forest.xi_top`).
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace Forest

variable {k : Type*} [Field k] [CharZero k] {m : ℕ} {N : Type*} [AddCommGroup N] [Module k N]

/-- The linear map on the diagrams on the `m` strands and `*` given by a linear map `Φ` on the
diagrams with free legs of `m` colours and legs on `*`: the inverse of the symmetrization map of
the strands followed by `Φ`. -/
def xi (Φ : TangleSpace k (starMixedKinds m) →ₗ[k] N) : TangleSpace k (starKinds m) →ₗ[k] N :=
  Φ ∘ₗ (starSymm k m).symm.toLinearMap

/-- The value of `Φ ∘ σ_m⁻¹` on an element is the value of `Φ` on its image under `σ_m⁻¹`. -/
theorem xi_apply (Φ : TangleSpace k (starMixedKinds m) →ₗ[k] N)
    (x : TangleSpace k (starKinds m)) : xi Φ x = Φ ((starSymm k m).symm x) :=
  rfl

variable {Φ : TangleSpace k (starMixedKinds m) →ₗ[k] N}

/-- If `Φ` kills the diagrams that have a cycle or a component with two legs on `*`, so does
`Φ ∘ σ_m⁻¹`. -/
theorem xi_eq_zero_of_mem_starPart (hΦ : ∀ x ∈ starPart k (starMixedKinds m), Φ x = 0)
    {x : TangleSpace k (starKinds m)} (hx : x ∈ starPart k (starKinds m)) : xi Φ x = 0 :=
  hΦ _ (starSymm_symm_mem_starPart hx)

/-- The value of `Φ ∘ σ_m⁻¹` on the commutator with the chord `τ_j` of the symmetrization of an
element `b` of the space of diagrams with free legs: it is `F b` for every linear map `F` whose
value on a diagram `D` is the value of `Φ` on the sum, over the legs `l` of `D` of the colour
`j`, of the diagrams in which a new leg on `*` is attached to the edge at `l`. -/
theorem xi_strut_sub {j : Fin m}
    {F : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k] N}
    (h : ∀ D : TangleDiagram (Fin m),
      Φ (((D.legs j).map fun l => of k (starMixedKinds m) (D.attachStar j l)).sum)
        = F (of k _ D))
    (b : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) :
    xi Φ (TangleSpace.stack k (starKinds m) (starKinds_free m) (emb k m (strandSymm k m b))
        (strutClass k m j)
      - TangleSpace.stack k (starKinds m) (starKinds_free m) (strutClass k m j)
        (emb k m (strandSymm k m b))) = F b := by
  have key : xi Φ ∘ₗ strutCommutator k j ∘ₗ emb k m ∘ₗ (strandSymm k m).toLinearMap = F := by
    refine hom_ext fun D => ?_
    change Φ ((starSymm k m).symm
      (strutCommutator k j (emb k m (strandSymm k m (of k _ D))))) = _
    rw [starSymm_symm_strutCommutator, h]
  exact LinearMap.congr_fun key b

/-- The value of `Φ ∘ σ_m⁻¹` on the chords of the words of an element `u` of the free algebra on
the strands: it is `f u` for every linear map `f` whose value on a word is the value of `Φ` on
the diagram of the chords of the word, when `Φ` kills the diagrams that have a cycle or a
component with two legs on `*`. -/
theorem xi_top (hΦ : ∀ x ∈ starPart k (starMixedKinds m), Φ x = 0)
    {f : FreeAlgebra k (Fin m) →ₗ[k] N}
    (h : ∀ w : List (Fin m),
      Φ (of k (starMixedKinds m) (topDiagram w)) = f (w.map (FreeAlgebra.ι k)).prod)
    (u : FreeAlgebra k (Fin m)) : xi Φ (top k m u) = f u := by
  have key : xi Φ ∘ₗ top k m = f := by
    refine (FreeAlgebra.basisFreeMonoid k (Fin m)).ext fun w => ?_
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, LinearMap.comp_apply,
      top_prod_ι, xi_apply, ← h]
    have h1 := hΦ _ (starSymm_symm_topDiagram_sub_mem_starPart (k := k) (FreeMonoid.toList w))
    rwa [map_sub, sub_eq_zero] at h1
  exact LinearMap.congr_fun key u

end Forest

end Jacobi

end
