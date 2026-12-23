/-
Surgery and diffeomorphisms that are isotopic to the identity.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClassLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts

/-!
# Isotopic to the identity after surgery

A diffeomorphism of a surface that is isotopic to the identity and keeps a circle is isotopic to the
identity after surgery on the circle as well.

Route: a homomorphism of the fundamental group that comes from the identity of the capped surface is
kept by the diffeomorphism, so the diffeomorphism after surgery acts on loops as the identity.
-/

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- **A diffeomorphism that is isotopic to the identity before surgery is so afterwards.** -/
theorem Cut.Induces.isTrivial {g : Diffeo F F} {h : Diffeo K.base K.base} (hK : K.Induces K g h)
    (hg : g.IsTrivial) : h.IsTrivial := by
  obtain ⟨e⟩ := K.nonempty_dual
  obtain ⟨ρ, hρ, -⟩ := e.exists_lifts (MonoidHom.id _)
  have h1 : K.Lifts h.symm.loops ρ := hK.lifts (by
    rwa [h.loops_symm_comp, Diffeo.loops_of_isTrivial hg, MonoidHom.comp_id])
  refine h.isTrivial_of_loops_eq ?_
  rw [← h.loops_comp_symm, h1.unique hρ, MonoidHom.comp_id]

end FurtherProofs.FloerNaturality

end
