/-
The mapping classes carry flat sections of the projectivised Verlinde bundle to flat sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.QuantumRep.HitchinOperator

/-!
# The translates of flat sections

A lift of a mapping class to the prequantum bundle carries the holomorphic sections at one point
of Teichmüller space to those at the moved point. Where Hitchin's operators at the two points
correspond up to a scalar, it carries flat sections of the projectivised bundle to flat sections.

## Main results

* `FurtherTheory.Faithful.isFlatSection_translate`
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **The translates of flat sections are flat**, where the operators at a point and at the moved
point correspond up to a scalar. -/
theorem isFlatSection_translate
    {α : SurfaceGroupExtension.centreAut g} (Ψ : Q.BundleLift fun m m' => m' = α • m)
    (hnat : ∀ c, IsSmoothMarkingCurve c →
      ∀ hc' : IsSmoothMarkingCurve fun τ => (c τ).comp α.1.toMonoidHom, ∀ t, ∃ b : ℂ,
        ∀ s ∈ Q.verlindeFibre k ((c t).comp α.1.toMonoidHom) (hc'.1 t), ∀ p,
          u ((c t).comp α.1.toMonoidHom)
              (markingVelocity (fun τ => (c τ).comp α.1.toMonoidHom) t) s (Ψ.restrict.symm p) =
            u (c t) (markingVelocity c t) (s ∘ Ψ.restrict.symm) p +
              b * s (Ψ.restrict.symm p))
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsFlatSection k u T) :
    Q.IsFlatSection k u (Q.translate α Ψ T) := by
  have hα : ∀ h, IsTeichmullerPoint h → IsTeichmullerPoint (h.comp α.1.toMonoidHom) :=
    fun h hh => isTeichmullerPoint_comp hh α
  refine ⟨fun h hh => ⟨(comp_symm_mem_verlindeFibre_iff hh (hα h hh) Ψ).2 (hT.1 _ (hα h hh)).1,
      fun h0 => (hT.1 _ (hα h hh)).2 (funext fun p => ?_)⟩,
    fun h h' hh hh' ⟨_, _, A, hA⟩ => ?_, fun c hc t => ?_⟩
  · rw [← Ψ.restrict.symm_apply_apply p]
    exact congrFun h0 (Ψ.restrict p)
  · obtain ⟨a, ha⟩ := hT.2.1 _ _ (hα h hh) (hα h' hh')
      ⟨hα h hh, hα h' hh', A, fun x => hA (α.1 x)⟩
    exact ⟨a, congrArg (· ∘ Ψ.restrict.symm) ha⟩
  · have hc' := isSmoothMarkingCurve_comp hc α
    obtain ⟨a, ha⟩ := hT.2.2 _ hc' t
    obtain ⟨b, hb⟩ := hnat c hc hc' t
    refine ⟨a + b, fun p => (ha (Ψ.restrict.symm p)).congr_deriv ?_⟩
    rw [hb _ (hT.1 _ (hc'.1 t)).1, add_assoc, ← add_mul, add_comm b]
    rfl

end FurtherTheory.Faithful

end
