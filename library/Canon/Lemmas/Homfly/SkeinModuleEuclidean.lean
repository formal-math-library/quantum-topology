/-
The HOMFLYPT skein module of Euclidean 3-space is the skein module of the 3-sphere.
-/
import Canon.Lemmas.Homfly.SkeinModule
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The HOMFLYPT skein module of Euclidean 3-space

The inverse stereographic projection `ℝ³ → S³` carries oriented links to oriented links, skein
triples to skein triples and trivial knots to trivial knots, and every link, skein triple and
trivial knot of the 3-sphere is, up to isotopy, the image of one of `ℝ³`.  Hence it induces an
isomorphism from the skein module of `ℝ³` onto the skein module of the 3-sphere, for every
commutative ring, every unit `v` and every `z`.

## Main results

* `Homfly.SkeinModule.Over.exists_linearMap_toSphere`: the linear map induced by the inverse
  stereographic projection.
* `Homfly.SkeinModule.Over.exists_linearEquiv_toSphere`: it is a linear equivalence.
* `Homfly.SkeinModule.Over.mk_eq_smul_mk_unknot_euclidean`,
  `Homfly.SkeinModule.Over.exists_basis_euclidean`: the skein module of `ℝ³` is free of rank one
  on the class of the empty link, and the class of a link is its HOMFLY polynomial times the class
  of the unknot.
* `Homfly.SkeinModule.exists_linearEquiv_toSphere`,
  `Homfly.SkeinModule.mk_eq_smul_mk_unknot_euclidean`, `Homfly.SkeinModule.exists_basis_euclidean`:
  the same for the module over `ℤ[v, v⁻¹, z, z⁻¹]`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Homfly

namespace SkeinModule.Over

variable (R : Type*) [CommRing R] (v : Rˣ) (z : R)

/-- The inverse stereographic projection induces a linear map from the skein module of `ℝ³` to
the skein module of the 3-sphere. -/
theorem exists_linearMap_toSphere :
    ∃ f : SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z →ₗ[R]
        SkeinModule.Over (Manifold.sphereOrientation 3) R v z,
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        f (mk (Manifold.Orientation.euclidean 3) R v z K) =
          mk (Manifold.sphereOrientation 3) R v z K.toSphere :=
  exists_lift (Manifold.Orientation.euclidean 3) R v z
    (fun _ K => mk (Manifold.sphereOrientation 3) R v z K.toSphere)
    (fun _ _ _ h => mk_eq_of_equivalent _ R v z (Knot.Link.equivalent_toSphere_iff.2 h))
    (fun _ _ _ _ _ h => mk_skein _ R v z h.toSphere)
    (fun K _ h => mk_trivialKnot _ R v z K.toSphere h.toSphere)

/-- Every oriented link of the 3-sphere is isotopic to the image of a link of `ℝ³`, unique up to
equivalence; this induces a linear map from the skein module of the 3-sphere to the skein module
of `ℝ³` which sends the class of the image of a link of `ℝ³` to the class of that link. -/
theorem exists_linearMap_ofSphere :
    ∃ g : SkeinModule.Over (Manifold.sphereOrientation 3) R v z →ₗ[R]
        SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z,
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        g (mk (Manifold.sphereOrientation 3) R v z K.toSphere) =
          mk (Manifold.Orientation.euclidean 3) R v z K := by
  classical
  -- a link of `ℝ³` for every link of the sphere
  let rep : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n →
      Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    fun _ K => Classical.choose (Knot.Link.exists_isotopic_toSphere K)
  have hrep : ∀ (n : ℕ)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      K.IsotopicB (rep n K).toSphere :=
    fun _ K => Classical.choose_spec (Knot.Link.exists_isotopic_toSphere K)
  -- its class does not depend on the choice
  have key : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), K.Equivalent L.toSphere →
      mk (Manifold.Orientation.euclidean 3) R v z (rep n K) =
        mk (Manifold.Orientation.euclidean 3) R v z L := by
    intro n K L hKL
    exact mk_eq_of_equivalent _ R v z
      (Knot.Link.equivalent_toSphere_iff.1 ((hrep n K).equivalent.symm.trans hKL))
  obtain ⟨g, hg⟩ := exists_lift (Manifold.sphereOrientation 3) R v z
    (fun n K => mk (Manifold.Orientation.euclidean 3) R v z (rep n K))
    (fun n K K' h => key n K (rep n K') (h.trans (hrep n K').equivalent))
    (fun n m Kp Km K0 h => by
      obtain ⟨Lp, Lm, L0, hL, hp, hm, h0⟩ := h.exists_toSphere
      rw [key n Kp Lp hp.equivalent, key n Km Lm hm.equivalent, key m K0 L0 h0.equivalent]
      exact mk_skein _ R v z hL)
    (fun K T h => by
      obtain ⟨L, hL, hT⟩ := h.exists_toSphere
      rw [key 1 T L hT.equivalent]
      exact mk_trivialKnot _ R v z (rep 0 K) hL)
  exact ⟨g, fun n K => by
    rw [hg]
    exact key n K.toSphere K (Knot.Link.Equivalent.refl _)⟩

/-- **The skein module of `ℝ³` is the skein module of the 3-sphere.**  The inverse stereographic
projection induces a linear equivalence of the skein module of `ℝ³` with the skein module of the
3-sphere, sending the class of a link to the class of its image. -/
theorem exists_linearEquiv_toSphere :
    ∃ e : SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z ≃ₗ[R]
        SkeinModule.Over (Manifold.sphereOrientation 3) R v z,
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        e (mk (Manifold.Orientation.euclidean 3) R v z K) =
          mk (Manifold.sphereOrientation 3) R v z K.toSphere := by
  obtain ⟨f, hf⟩ := exists_linearMap_toSphere R v z
  obtain ⟨g, hg⟩ := exists_linearMap_ofSphere R v z
  have hgf : g.comp f = LinearMap.id := by
    refine LinearMap.ext_on (span_range_mk (Manifold.Orientation.euclidean 3) R v z) ?_
    rintro x ⟨n, K, rfl⟩
    rw [LinearMap.comp_apply, hf, hg, LinearMap.id_apply]
  have hfg : f.comp g = LinearMap.id := by
    refine LinearMap.ext_on (span_range_mk (Manifold.sphereOrientation 3) R v z) ?_
    rintro x ⟨n, K, rfl⟩
    obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
    rw [mk_eq_of_equivalent _ R v z hL.equivalent, LinearMap.comp_apply, hg, hf,
      LinearMap.id_apply]
  exact ⟨LinearEquiv.ofLinearMap f g hfg hgf, hf⟩

variable {R v z}

/-- **The class of a link of `ℝ³` is its HOMFLY polynomial times the class of the trivial
knot.**  If `z` is invertible and `P` is a HOMFLY polynomial for the relation
`v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, then every oriented link `K` of `ℝ³` with at least one component
satisfies `K = P(K) T₁` in the skein module of `ℝ³`, where `T₁` is the standard unknot and `P(K)`
is the value of `P` on the image of `K` in the 3-sphere. -/
theorem mk_eq_smul_mk_unknot_euclidean (hz : IsUnit z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) (n : ℕ)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) :
    mk (Manifold.Orientation.euclidean 3) R v z K =
      P n K.toSphere • mk (Manifold.Orientation.euclidean 3) R v z Knot.unknot := by
  obtain ⟨e, he⟩ := exists_linearEquiv_toSphere R v z
  apply e.injective
  rw [map_smul, he, he]
  exact mk_eq_smul_mk_unknot hz hP n K.toSphere

/-- **The skein module of `ℝ³` is free of rank one.**  If `z` is invertible and there is a HOMFLY
polynomial for the relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, then the skein module of `ℝ³` has a
basis whose only element is the class of the empty link. -/
theorem exists_basis_euclidean (z' : R) (hz' : z * z' = 1)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) :
    ∃ b : Module.Basis (Fin 1) R (SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z),
      b 0 = mk (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_toSphere R v z
  obtain ⟨b, hb⟩ := exists_basis z' hz' hP
  refine ⟨b.map e.symm, ?_⟩
  rw [Module.Basis.map_apply, hb, ← he, e.symm_apply_apply]

end SkeinModule.Over

/-! ### The module over `ℤ[v, v⁻¹, z, z⁻¹]` -/

namespace SkeinModule

open LaurentPolynomial

/-- **The HOMFLYPT skein module of `ℝ³` is the HOMFLYPT skein module of the 3-sphere**: the
inverse stereographic projection induces a linear equivalence over `ℤ[v, v⁻¹, z, z⁻¹]`, sending
the class of a link to the class of its image. -/
theorem exists_linearEquiv_toSphere :
    ∃ e : SkeinModule (Manifold.Orientation.euclidean 3) ≃ₗ[LaurentPolynomial (LaurentPolynomial ℤ)]
        SkeinModule (Manifold.sphereOrientation 3),
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        e (mk (Manifold.Orientation.euclidean 3) K) =
          mk (Manifold.sphereOrientation 3) K.toSphere :=
  SkeinModule.Over.exists_linearEquiv_toSphere _ _ _

/-- **The class of a link of `ℝ³` is its HOMFLY polynomial times the class of the trivial knot**,
in the HOMFLYPT skein module of `ℝ³` over `ℤ[v, v⁻¹, z, z⁻¹]`. -/
theorem mk_eq_smul_mk_unknot_euclidean
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial laurentV⁻¹ (T 1) P) (n : ℕ)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) :
    mk (Manifold.Orientation.euclidean 3) K =
      P n K.toSphere • mk (Manifold.Orientation.euclidean 3) Knot.unknot :=
  SkeinModule.Over.mk_eq_smul_mk_unknot_euclidean
    (IsUnit.of_mul_eq_one _ T_one_mul_T_neg_one) hP n K

/-- **The HOMFLYPT skein module of `ℝ³` is free of rank one**: given a HOMFLY polynomial for the
relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` over `ℤ[v, v⁻¹, z, z⁻¹]`, the module has a basis whose
only element is the class of the empty link. -/
theorem exists_basis_euclidean
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial laurentV⁻¹ (T 1) P) :
    ∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (SkeinModule (Manifold.Orientation.euclidean 3)),
      b 0 = mk (Manifold.Orientation.euclidean 3) (Knot.unlink 0) :=
  SkeinModule.Over.exists_basis_euclidean (T (-1)) T_one_mul_T_neg_one hP

end SkeinModule

end Homfly
