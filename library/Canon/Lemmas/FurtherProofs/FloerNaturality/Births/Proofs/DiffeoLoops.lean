/-
Diffeomorphisms of based surfaces on the fundamental groups.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TrivialOnLoops

/-!
# Diffeomorphisms on loops

Diffeomorphisms of based surfaces act on the fundamental groups by isomorphisms. Two of them are
isotopic if and only if they act in the same way.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.loops_of_isTrivial`;
* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.isTrivial_symm_trans`.
-/

noncomputable section

open Set Function Canon FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality.BasedSurface

variable {F F' F'' : BasedSurface}

namespace Diffeo

/-- The image of the class of a loop. -/
theorem loops_mk (g : Diffeo F F') (p : Path F.point F.point) :
    g.loops (fromPath (.mk p)) = fromPath (.mk
      ((p.map g.toDiffeomorph.continuous).cast g.map_point.symm g.map_point.symm)) :=
  mapOfEq_apply ..

/-- The image of a loop under a diffeomorphism, as a loop. -/
theorem loops_eq (g : Diffeo F F') {p : Path F.point F.point} {p' : Path F'.point F'.point}
    (h : ∀ t, p' t = g (p t)) : g.loops (fromPath (.mk p)) = fromPath (.mk p') :=
  (g.loops_mk p).trans
    (congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => (h t).symm)))

/-- One diffeomorphism after another. -/
theorem loops_trans (g : Diffeo F F') (g' : Diffeo F' F'') :
    (g.trans g').loops = g'.loops.comp g.loops := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  rw [MonoidHom.comp_apply]
  erw [loops_mk, loops_mk, loops_mk]
  rfl

/-- Diffeomorphisms that are isotopic to the identity do nothing on loops. -/
theorem loops_of_isTrivial {g : Diffeo F F} (hg : g.IsTrivial) : g.loops = MonoidHom.id _ := by
  obtain ⟨Φ, -, hΦ, -, -, -, hw, h0, h1⟩ := hg
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  erw [loops_mk]
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨⟨⟨⟨fun z => Φ (z.1, p z.2),
    hΦ.continuous.comp (by fun_prop)⟩, fun t => h0 _, fun t => ?_⟩, fun t x hx => ?_⟩⟩)
  · exact h1 _
  · rcases hx with rfl | rfl
    · simpa using hw t F.point rfl
    · simpa using hw t F.point rfl

/-- The identity does nothing on loops. -/
theorem loops_refl : (Diffeo.refl F).loops = MonoidHom.id _ :=
  loops_of_isTrivial (.id _)

/-- A diffeomorphism and its inverse on loops. -/
theorem loops_symm_comp (g : Diffeo F F') : g.symm.loops.comp g.loops = MonoidHom.id _ := by
  rw [← loops_trans]
  refine loops_of_isTrivial ?_
  have h : ⇑(g.trans g.symm).toDiffeomorph = id := funext g.toDiffeomorph.symm_apply_apply
  rw [IsTrivial, h]
  exact .id _

/-- A diffeomorphism after its inverse on loops. -/
theorem loops_comp_symm (g : Diffeo F F') : g.loops.comp g.symm.loops = MonoidHom.id _ := by
  rw [← loops_trans]
  refine loops_of_isTrivial ?_
  have h : ⇑(g.symm.trans g).toDiffeomorph = id := funext g.toDiffeomorph.apply_symm_apply
  rw [IsTrivial, h]
  exact .id _

/-- Diffeomorphisms are surjective on loops. -/
theorem loops_surjective (g : Diffeo F F') : Surjective g.loops :=
  fun x => ⟨g.symm.loops x, DFunLike.congr_fun g.loops_comp_symm x⟩

/-- Diffeomorphisms that agree on loops are isotopic. -/
theorem isTrivial_symm_trans {g g' : Diffeo F F'} (h : g.loops = g'.loops) :
    (g.symm.trans g').IsTrivial := by
  refine isTrivial_of_loops_eq _ ?_
  rw [loops_trans, ← h, loops_comp_symm]

end Diffeo

end FurtherProofs.FloerNaturality.BasedSurface

end
