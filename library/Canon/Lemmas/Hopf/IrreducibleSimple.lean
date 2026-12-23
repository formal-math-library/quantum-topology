/-
Irreducible representations and simple modules.
-/
import Mathlib.RingTheory.SimpleModule.Basic
import Canon.Hopf.Irreducible

/-!
# Irreducible representations are simple modules

## Main result

* `Hopf.isIrreducibleRep_iff_isSimpleModule`
-/

namespace Hopf

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- **Irreducible representations are simple modules:** a representation is irreducible if and only
if it makes the module simple over the algebra, in Mathlib's sense. -/
theorem isIrreducibleRep_iff_isSimpleModule (ρ : A →ₐ[k] Module.End k V) :
    IsIrreducibleRep ρ ↔ @IsSimpleModule A _ V _ (.compHom V ρ.toRingHom) := by
  let _ : Module A V := .compHom V ρ.toRingHom
  -- the invariant submodules are the submodules over the algebra
  have hc (N : Submodule A V) (c : k) {v : V} (hv : v ∈ N) : c • v ∈ N := by
    have h := N.smul_mem (algebraMap k A c) hv
    rwa [show algebraMap k A c • v = ρ (algebraMap k A c) v from rfl, ρ.commutes] at h
  let e (N : Submodule A V) : Submodule k V := { N with smul_mem' := fun c _ => hc N c }
  have he (N v) : v ∈ e N ↔ v ∈ N := .rfl
  rw [isSimpleModule_iff, isSimpleOrder_iff, Submodule.nontrivial_iff]
  refine and_congr_right fun _ => ⟨fun h N => ?_, fun h W hW => ?_⟩
  · refine (h (e N) fun a _ hv => N.smul_mem a hv).imp (fun h => ?_) fun h => ?_
    · exact (Submodule.eq_bot_iff N).2 fun v hv => (Submodule.mem_bot k).1 (h ▸ (he N v).2 hv)
    · exact Submodule.eq_top_iff'.2 fun v => (he N v).1 (h ▸ Submodule.mem_top)
  · refine (h { W with smul_mem' := hW }).imp (fun h => ?_) fun h => ?_
    · exact Submodule.ext fun v => SetLike.ext_iff.1 h v
    · exact Submodule.ext fun v => SetLike.ext_iff.1 h v

end Hopf
