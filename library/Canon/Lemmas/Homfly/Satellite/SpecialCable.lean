/-
Combinations of braids in the cables of a cabled braid under homomorphisms of the coefficients.
-/
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute

/-!
# Combinations of braids in cables under specialisation

A homomorphism of the coefficients takes the element of Aiston and Morton to the one of the images
of the parameters, and combinations placed in the cables of a cabled braid to the images so
placed.  Over a field the class of such a product is the product of the classes moved to the
cables.

## Main results

* `Homfly.mapRingHom_aistonMortonSum`, `Homfly.mapRingHom_cableProd`,
  `Homfly.braidSkeinClass_cableProd`.
-/

open scoped Classical

noncomputable section

namespace Homfly

open Braid

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- A homomorphism of the coefficients takes the element of Aiston and Morton to the element of
the images of the parameters. -/
theorem mapRingHom_aistonMortonSum (x s : Rˣ) (μ : YoungDiagram) :
    MonoidAlgebra.mapRingHom _ f (aistonMortonSum x s μ) =
      aistonMortonSum (Units.map (f : R →* S) x) (Units.map (f : R →* S) s) μ := by
  have h1 : f (↑(x⁻¹ * s) : R) =
      ↑((Units.map (f : R →* S) x)⁻¹ * Units.map (f : R →* S) s) := by
    rw [← map_inv, ← map_mul]; rfl
  have h2 : f (↑(x * s)⁻¹ : R) =
      ↑(Units.map (f : R →* S) x * Units.map (f : R →* S) s)⁻¹ := by
    rw [← map_mul, ← map_inv]; rfl
  simp only [aistonMortonSum, rowSum, map_mul (MonoidAlgebra.mapRingHom _ f), map_sum,
    MonoidAlgebra.mapRingHom_single, map_one, map_pow, map_neg, h1, h2]

/-- A homomorphism of the coefficients maps combinations in cables factor by factor. -/
theorem mapRingHom_cableProd {p M : ℕ} {m : Fin p → ℕ}
    (g : ∀ c, BraidGroup (m c) →* BraidGroup M) (a : ∀ c, MonoidAlgebra R (BraidGroup (m c)))
    (T : BraidGroup M) :
    MonoidAlgebra.mapRingHom _ f
        ((List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom R R (g c) (a c)).prod *
          MonoidAlgebra.single T 1) =
      (List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom S S (g c)
          (MonoidAlgebra.mapRingHom _ f (a c))).prod * MonoidAlgebra.single T 1 := by
  rw [map_mul, map_list_prod, List.map_ofFn, MonoidAlgebra.mapRingHom_single, map_one]
  congr 3
  funext c
  exact RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom f (g c)) (a c)

variable {K : Type*} [Field K] (t z : K)

/-- The class of combinations in cables is the product of the classes moved to the cables. -/
theorem braidSkeinClass_cableProd {p M : ℕ} {m : Fin p → ℕ} (o : Fin p → ℕ) (h : ∀ c, o c + m c ≤ M)
    (a : ∀ c, MonoidAlgebra K (BraidGroup (m c))) (T : BraidGroup M) :
    braidSkeinClass t z M
        ((List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom K K
            (BraidGroup.shiftHom (o c) (h c)) (a c)).prod * MonoidAlgebra.single T 1) =
      (List.ofFn fun c => SkeinAlgebra.shiftAlg t z (o c) (h c) (braidSkeinClass t z _ (a c))).prod *
        SkeinAlgebra.ofBraid t z T := by
  rw [map_mul, map_list_prod, List.map_ofFn, braidSkeinClass_single, one_smul]
  congr 3
  funext c
  have e : (braidSkeinClass t z M).comp
        (MonoidAlgebra.mapDomainAlgHom K K (BraidGroup.shiftHom (o c) (h c))) =
      (SkeinAlgebra.shiftAlg t z (o c) (h c)).comp (braidSkeinClass t z (m c)) :=
    MonoidAlgebra.algHom_ext (fun β => by
      simp [braidSkeinClass_single, SkeinAlgebra.shiftAlg_ofBraid]) (by ext)
  exact AlgHom.congr_fun e (a c)

end Homfly
