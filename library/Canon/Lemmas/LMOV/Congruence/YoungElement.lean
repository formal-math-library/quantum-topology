/-
The normalised elements of Aiston and Morton in the Hecke algebra of single crossings.
-/
import Canon.Lemmas.Hecke.Seminormal.RevTrace
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.LMOV.Congruence.Characteristic

/-!
# The elements of Aiston and Morton under traces

`LMOV.Congruence.crossClass s n` takes a combination of braids to the Hecke algebra of single
crossings, an Artin generator going to `s⁻¹ T`.  If the element `e` of Aiston and Morton of a
diagram `A` at `x = 1` has `e e = α e` in the skein algebra, then `α⁻¹` times its image has the
block traces of a primitive idempotent of shape `A`, so every trace takes on it the value at
`LMOV.Congruence.shapeIdem`.

## Main results

* `LMOV.Congruence.trace_crossClass_aistonMortonSum`: the value of every trace.
* `LMOV.Congruence.blockTrace_crossClass_aistonMortonSum`: the block traces.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Homfly

/-- The class of a combination of braids in the Hecke algebra of single crossings. -/
def crossClass {R : Type*} [CommRing R] (s : Rˣ) (n : ℕ) :
    MonoidAlgebra R (Braid.BraidGroup n) →ₐ[R] Hk s n :=
  MonoidAlgebra.lift R (Hk s n) (Braid.BraidGroup n)
    ((Units.coeHom (Hk s n)).comp (crossHom s n))

/-- The class of a braid. -/
theorem crossClass_single {R : Type*} [CommRing R] (s : Rˣ) {n : ℕ} (g : Braid.BraidGroup n)
    (r : R) : crossClass s n (MonoidAlgebra.single g r) = r • (crossHom s n g : Hk s n) :=
  MonoidAlgebra.lift_single _ _ _

/-- The class of an Artin generator. -/
theorem crossClass_of_σ {R : Type*} [CommRing R] (s : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    crossClass s n (MonoidAlgebra.of R _ (Braid.BraidGroup.σ i)) =
      ((s⁻¹ : Rˣ) : R) • T _ _ i := by
  rw [MonoidAlgebra.of_apply, crossClass_single, one_smul, crossHom,
    Braid.BraidGroup.lift_σ]
  rfl

/-- Algebra maps on combinations of braids agree when they agree on the Artin generators. -/
theorem braidAlgebra_hom_ext {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {n : ℕ}
    {f g : MonoidAlgebra R (Braid.BraidGroup n) →ₐ[R] A}
    (h : ∀ i : Fin (n - 1), f (MonoidAlgebra.of R _ (Braid.BraidGroup.σ i)) =
      g (MonoidAlgebra.of R _ (Braid.BraidGroup.σ i))) : f = g := by
  have h1 : (f.toMonoidHom.comp (MonoidAlgebra.of R _)).toHomUnits =
      (g.toMonoidHom.comp (MonoidAlgebra.of R _)).toHomUnits :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (h i)
  refine MonoidAlgebra.algHom_ext (fun b => ?_) (by ext)
  exact congrArg (fun F : Braid.BraidGroup n →* Aˣ => ((F b : Aˣ) : A)) h1

variable {K : Type*} [Field K] [CharZero K]

/-- The value of a trace at the class of the element of Aiston and Morton, for any name `t` of
`s * s` and any homomorphism that sends the generators to `s⁻¹ T`. -/
theorem trace_lift_aistonMortonSum (s : Kˣ) (hs : Transcendental ℤ (s : K)) {t : Kˣ}
    (h : t = s * s) (ht : Admissible t) (μ : YoungDiagram)
    (ψ : MonoidAlgebra K (Braid.BraidGroup μ.cells.card) →ₐ[K]
      HeckeAlgebraB K ((t : K) - 1) (t : K) μ.cells.card)
    (hψ : ∀ i, ψ (MonoidAlgebra.of K _ (Braid.BraidGroup.σ i)) = ((s⁻¹ : Kˣ) : K) • T _ _ i)
    {α : K}
    (hα : braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ) *
        braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ) =
      α • braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ))
    {V : Type*} [AddCommGroup V] [Module K V]
    (φ : HeckeAlgebraB K ((t : K) - 1) (t : K) μ.cells.card →ₗ[K] V)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    α ≠ 0 ∧ φ (α⁻¹ • ψ (aistonMortonSum 1 s μ)) = φ (shapeIdem ht μ.cells.card μ) := by
  subst h
  obtain ⟨P, β, E, hP, hβ, hE, hEE, he, hτ⟩ :=
    exists_quasiIdempotent (1 : Kˣ) s rfl hs ht μ (rfl : μ.cells.card = μ.cells.card)
  set η := heckeToSkein (1 : Kˣ) s (z := (s : K) - ((s⁻¹ : Kˣ) : K)) rfl μ.cells.card
  set c := braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
  have hψ' : ψ = η.symm.toAlgHom.comp c := braidAlgebra_hom_ext fun i => by
    rw [hψ, AlgHom.comp_apply]
    refine (AlgEquiv.eq_symm_apply η).2 ?_
    rw [map_smul, heckeToSkein_T, smul_smul, ← Units.val_mul,
      show s⁻¹ * ((1 : Kˣ)⁻¹ * s) = 1 by rw [inv_one, one_mul, inv_mul_cancel], Units.val_one,
      one_smul]
    exact (one_smul K _).symm.trans (braidSkeinClass_single _ _ _ _).symm
  have himg : ψ (aistonMortonSum 1 s μ) = rev _ _ E := by
    rw [hψ', AlgHom.comp_apply, ← aistonMortonAt_self, ← he]
    exact η.symm_apply_apply _
  have hαβ : α = β := by
    rw [← aistonMortonAt_self, ← he] at hα
    rw [← map_mul, ← rev_mul, hEE, map_smul, map_smul] at hα
    have hne : η (rev _ _ E) ≠ 0 := fun e0 => hE (by
      rw [← rev_rev _ _ E, (map_eq_zero_iff _ η.injective).1 e0, map_zero])
    exact (smul_left_injective K hne hα).symm
  refine ⟨hαβ ▸ hβ, ?_⟩
  have hrev : φ (rev _ _ E) = α • φ (matUnit ht P P) := by
    have h1 := hτ (φ.comp (rev _ _)) fun u w => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rev_mul, rev_mul, hφ]
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, rev_matUnit_self, ← hαβ] at h1
  rw [map_smul, himg, hrev, smul_smul, inv_mul_cancel₀ (hαβ ▸ hβ), one_smul,
    trace_matUnit_self ht φ hφ, hP]

/-- **Every trace takes on the normalised element of Aiston and Morton the value at the primitive
idempotent of its shape.** -/
theorem trace_crossClass_aistonMortonSum (s : Kˣ) (hs : Transcendental ℤ (s : K))
    (ht : Admissible (s ^ 2)) (μ : YoungDiagram) {α : K}
    (hα : braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ) *
        braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ) =
      α • braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ))
    {V : Type*} [AddCommGroup V] [Module K V] (φ : Hk s μ.cells.card →ₗ[K] V)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    φ (α⁻¹ • crossClass s μ.cells.card (aistonMortonSum 1 s μ)) =
      φ (shapeIdem ht μ.cells.card μ) :=
  (trace_lift_aistonMortonSum s hs (pow_two s) ht μ _ (crossClass_of_σ s) hα φ hφ).2

/-- **The block traces of the normalised element of Aiston and Morton** are those of a primitive
idempotent of its shape. -/
theorem blockTrace_crossClass_aistonMortonSum [DecidableEq YoungDiagram] (s : Kˣ)
    (hs : Transcendental ℤ (s : K)) (ht : Admissible (s ^ 2)) (μ : YoungDiagram) {α : K}
    (hα : braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ) *
        braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ) =
      α • braidSkeinClass (((1 : Kˣ)⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
          (aistonMortonSum 1 s μ))
    (A : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht μ.cells.card
        (α⁻¹ • crossClass s μ.cells.card (aistonMortonSum 1 s μ))) Std.shape A =
      if μ = A then 1 else 0 := by
  rw [← blockTraceMap_apply, trace_crossClass_aistonMortonSum s hs ht μ hα _ fun x y => by
    rw [blockTraceMap_apply, blockTraceMap_apply, blockTrace_seminormalRep_mul_comm]]
  obtain ⟨U, hU, e⟩ := exists_shapeIdem_eq ht (m := μ.cells.card) (A := μ) rfl
  rw [blockTraceMap_apply, e, seminormalRep_matUnit ht rfl, Matrix.blockTrace]
  split_ifs with hA
  · subst hA
    rw [Finset.sum_eq_single_of_mem U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)
      fun W _ hW => Matrix.single_apply_of_ne _ _ _ _ _ fun hc => hW hc.1.symm,
      Matrix.single_apply_same]
  · exact Finset.sum_eq_zero fun W hW => Matrix.single_apply_of_ne _ _ _ _ _
      fun hc => hA (by rw [← hU, hc.1]; exact (Finset.mem_filter.1 hW).2)

end LMOV.Congruence
