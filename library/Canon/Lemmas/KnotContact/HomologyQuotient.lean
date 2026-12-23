import Canon.KnotContact.StableTameIsomorphism
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Homology as cycles modulo boundaries

The homology algebra of a semifree differential graded algebra is the quotient of the module of
cycles by the submodule of boundaries.

## Main results

* `KnotContact.Homology.mk_eq_mk_iff`: two cycles have the same class if and only if they differ by
  a boundary.
* `KnotContact.Homology.exists_linearEquiv_cycles_quotient`: the homology is the module of cycles
  modulo the boundaries.
-/

noncomputable section

namespace KnotContact.Homology

open NgDGA

variable {R X : Type*} [CommRing R] {deg : X → ℕ} {d : X → FreeAlgebra R X}

/-- Two cycles have the same class if and only if they differ by a boundary. -/
theorem mk_eq_mk_iff (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0)
    {a b : cycles deg d} :
    Homology.mk deg d a = Homology.mk deg d b ↔ ∃ p, signedDer deg d p = a - b := by
  have hp (x : X) : parity R deg (d x) = -((-1 : R) ^ deg x • d x) := by
    rcases h : deg x with _ | j
    · simp [hd0 x h]
    · have hx := parity_of_mem_homog (hd x)
      rw [h] at hx
      simpa [pow_succ] using hx
  let c : RingCon (cycles deg d) :=
    { r := Homologous deg d
      iseqv := ⟨fun a => ⟨0, by simp⟩, fun ⟨p, hp⟩ => ⟨-p, by simp [hp]⟩,
        fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by simp [hp, hq]⟩⟩
      add' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by simp [hp, hq]; abel⟩
      mul' := fun {a b a' b'} ⟨p, hpa⟩ ⟨q, hqa⟩ => ⟨p * a' + parity R deg (b : FreeAlgebra R X) * q, by
        have ha : signedDer deg d (a' : FreeAlgebra R X) = 0 := a'.2
        have hb : signedDer deg d (b : FreeAlgebra R X) = 0 := b.2
        have hbb : parity R deg (parity R deg (b : FreeAlgebra R X)) = b :=
          DFunLike.congr_fun (parity_comp_parity deg) _
        simp only [map_add, signedDer_mul, signedDer_parity hp, ha, hb, hbb, hpa, hqa, map_zero]
        push_cast
        noncomm_ring⟩ }
  refine ⟨fun h => ?_, fun h => RingQuot.mkAlgHom_rel R h⟩
  have h' := congrArg (RingQuot.lift ⟨c.mk', fun x y h => c.eq.2 h⟩)
    (show RingQuot.mkRingHom (Homologous deg d) a = RingQuot.mkRingHom (Homologous deg d) b by
      rw [← RingQuot.mkAlgHom_coe R]; exact h)
  exact c.eq.1 ((RingQuot.lift_mkRingHom_apply _ _ _).symm.trans
    (h'.trans (RingQuot.lift_mkRingHom_apply _ _ _)))

/-- **Homology is the cycles modulo the boundaries**, for a differential that lowers the degree by
one. -/
theorem exists_linearEquiv_cycles_quotient (hd : ∀ x, d x ∈ homog R deg (deg x - 1))
    (hd0 : ∀ x, deg x = 0 → d x = 0) :
    ∃ e : ((cycles deg d).toSubmodule ⧸
        (LinearMap.range (signedDer deg d)).comap (cycles deg d).toSubmodule.subtype) ≃ₗ[R]
          Homology deg d,
      ∀ a : cycles deg d, e (Submodule.Quotient.mk a) = Homology.mk deg d a := by
  let f : (cycles deg d).toSubmodule →ₗ[R] Homology deg d := (Homology.mk deg d).toLinearMap
  have hf : (LinearMap.range (signedDer deg d)).comap (cycles deg d).toSubmodule.subtype =
      LinearMap.ker f := by
    ext a
    refine Iff.trans ?_ ((mk_eq_mk_iff hd hd0 (a := a) (b := 0)).symm.trans ?_)
    · simp
    · rw [map_zero]; rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hf).trans
    (f.quotKerEquivOfSurjective fun y => RingQuot.mkAlgHom_surjective R (Homologous deg d) y),
    fun a => rfl⟩

end KnotContact.Homology

end
