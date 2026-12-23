/-
On a rigid moduli space the projective Hitchin connection is unique up to scalars.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Flat

/-!
# Uniqueness of the projective Hitchin connection

Two projective Hitchin connections of the same level have the same symbol, so the difference of
their operators has order at most one, and it keeps sections holomorphic.  Where the moduli space is
rigid it is a scalar.

## Main result

* `FurtherTheory.Faithful.IsRigid.isUniqueUpToScalars`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- On a rigid moduli space the operators of the projective connection are determined up to scalars
on holomorphic sections. -/
theorem IsRigid.isUniqueUpToScalars (hQ : IsRigid Q k) : IsUniqueUpToScalars Q k := by
  intro u u' hu hu' c hc t
  set D := u' (c t) (markingVelocity c t) - u (c t) (markingVelocity c t) with hD
  have hhol : ∀ U, IsOpen U → ∀ s ∈ holomorphicOn Q k (c t) (hc.1 t) U,
      D s ∈ holomorphicOn Q k (c t) (hc.1 t) U := fun U hU s hs =>
    have h := hu.mem_smoothSections c hc t s hs.1
    have h' := hu'.mem_smoothSections c hc t s hs.1
    ⟨sub_mem h' h, fun p hp => isHolomorphicAt_sub_of_deformation h' h
      (hu'.solves_locally c hc t s hs.1 U hU hs.2 p hp)
      (hu.solves_locally c hc t s hs.1 U hU hs.2 p hp)⟩
  refine (hQ (c t) (hc.1 t) D (fun s hs => ?_) hhol (fun χ Ψ s hs => funext fun q => ?_)
    fun s hs f hf p X h0 hX => ?_).imp fun a ha s hs p => ?_
  · obtain ⟨F, hF, hFu⟩ := hu'.continuous_extension c hc t s hs
    obtain ⟨F', hF', hFu'⟩ := hu.continuous_extension c hc t s hs
    have h := hhol Set.univ isOpen_univ s ⟨hs.1, fun p _ => hs.2.1 p⟩
    exact ⟨h.1, fun p => h.2 p trivial, F - F', hF.sub hF', fun p =>
      congrArg₂ (· - ·) (hFu p) (hFu' p)⟩
  · exact congrArg₂ (· - ·) (congrFun (hu'.commutesWithTwists c hc t χ Ψ s hs) q)
      (congrFun (hu.commutesWithTwists c hc t χ Ψ s hs) q)
  · exact (congrArg₂ (· - ·) ((hu'.symbol c hc t).2 s hs f hf p X h0 hX)
      ((hu.symbol c hc t).2 s hs f hf p X h0 hX)).trans (sub_self _)
  · have e : u' (c t) (markingVelocity c t) s p - u (c t) (markingVelocity c t) s p = a * s p :=
      congrFun (ha s hs) p
    rw [← e, add_sub_cancel]

end FurtherTheory.Faithful

end
