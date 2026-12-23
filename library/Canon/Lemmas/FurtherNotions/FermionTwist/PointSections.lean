import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Products
import Canon.Lemmas.Supergeometry.Line.OverPoint

/-!
# Local systems over a point

## Main definitions

* `FurtherNotions.LocalSystem.global L hS s`: the functions with values in a local system over a point
  are the vectors in its fibre.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {S T : Supermanifold.{u}} {L L₁ L₂ : LocalSystem S} {M : LocalSystem T}

theorem top_le_near [Subsingleton S.space] (s : S.space) : ⊤ ≤ L.near s :=
  fun t _ => Subsingleton.elim s t ▸ L.mem_near s

/-- Flat sections over a point are determined by their value. -/
theorem flatSection_ext [Subsingleton S.space] {U : Opens S.space} (s : U) {e e' : L.FlatSection U}
    (h : e.1 s = e'.1 s) : e = e' :=
  Subtype.ext (funext fun t => Subsingleton.elim s t ▸ h)

variable (L)

/-- The vectors in the fibre over the only point as functions with values in the local system. -/
def global (hS : S.IsPoint) (s : S.space) : L.fibre s ≃ₗ[ℝ] L.sheaf.sections ⊤ :=
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  .ofBijective (L.flat.comp ((FlatSection.restrict (top_le_near s)).comp (L.extend s))) <| by
    let b := Module.finBasis ℝ (L.fibre s)
    refine ⟨fun x y h => b.repr.injective (Finsupp.ext fun i => ?_), fun x => ?_⟩
    · have e := congrArg (coefficient b (top_le_near s) i) h
      have e' := (coefficient_extend b (top_le_near s) i x).symm.trans
        (e.trans (coefficient_extend b (top_le_near s) i y))
      have := congrArg (S.evalAt (U := ⊤) ⟨s, trivial⟩) e'
      rwa [AlgHom.commutes, AlgHom.commutes] at this
    · choose r hr using fun i =>
        exists_eq_algebraMap hS.2.1 (coefficient b (top_le_near s) i x)
      refine ⟨∑ i, r i • b i, ?_⟩
      rw [eq_sum_flat b (top_le_near s) x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr, map_smul]
      exact (algebraMap_smul (S.functions ⊤) (r i) _).symm

variable {L} (hS : S.IsPoint) (s : S.space)

/-- Over a point a flat section belongs to its value. -/
theorem flat_eq_global (e : L.FlatSection ⊤) :
    L.flat e = L.global hS s (e.1 ⟨s, trivial⟩) := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  exact congrArg L.flat (flatSection_ext (U := ⊤) ⟨s, trivial⟩ (L.move_self s _).symm)

theorem parity_global (x : L.fibre s) :
    L.sheaf.parity ⊤ (L.global hS s x) = L.global hS s (L.parity s x) := by
  refine (parity_flat _).trans ((flat_eq_global hS s _).trans ?_)
  exact congrArg (fun x => L.global hS s (L.parity s x)) (L.move_self s x)

theorem bilinear_global (m : Mul L₂ L₁ L) (x : L₂.fibre s) (y : L₁.fibre s) :
    m.bilinear.app ⊤ (L₂.global hS s x) (L₁.global hS s y) = L.global hS s (m.app s x y) := by
  refine (m.bilinear_flat _ _).trans ((flat_eq_global hS s _).trans ?_)
  exact congrArg₂ (fun x y => L.global hS s (m.app s x y)) (L₂.move_self s x) (L₁.move_self s y)

theorem pullback_global {f : Supermanifold.Hom T S} (φ : Map f L M) (hT : T.IsPoint) (t : T.space)
    (x : L.fibre (f t)) :
    φ.pullback.app ⊤ (L.global hS (f t) x) = M.global hT t (φ.app t x) := by
  refine (φ.pullback_flat _).trans ((flat_eq_global hT t _).trans ?_)
  exact congrArg (fun x => M.global hT t (φ.app t x)) (L.move_self (f t) x)

end FurtherNotions.LocalSystem

end
