/-
The gluing map of a numbered graph is continuous.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveGluing
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices
import Canon.Lemmas.GromovWitten.VirtualClass.AssemblyFibres
import Canon.Lemmas.GromovWitten.VirtualClass.FibreUnique
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingContinuity

/-!
# Fixed maps depend continuously on the curves at their vertices

The topology of the space of stable maps is that of the spaces of stable curves, when the domain of
a map is marked by three fibres.  For the maps that are put together along one numbered graph these
fibres lie on the covers and do not change, and the marked domain is glued from the curves at the
vertices and from fixed spheres.

## Main results

* `GromovWitten.FixedMaps.continuous_glueMap`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- **The gluing map is continuous.** -/
theorem continuous_glueMap (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) :
    Continuous fun x => (glueMap hpt x : StableMap.Moduli g (h + n) d) := by
  have hN (v) (hv : ¬ IsPoint Γ m v) : (slots Γ m v).length = numPoints Γ m v := (if_neg hv).symm
  refine continuous_generateFrom_iff.2 fun S ⟨q, O, hq, hO, hS⟩ => ?_
  subst hS
  refine isOpen_iff_forall_mem_open.2 fun x₀ ⟨f₀, D₀, hf₀, hE₀, hD₀⟩ => ?_
  obtain ⟨C₀, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v),
      (fun v => Moduli.mk (C v)) = x₀ := ⟨fun v => (x₀ v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly hN hpt C₀
  obtain ⟨E₀, hE₀⟩ := StableMap.isFibreCurve_iff.1
    (hE₀.of_toModuli_eq (hf₀.trans (glueMap_mk hpt hA)))
  obtain ⟨N', B, β, joins, leg, ⟨I₀, hG⟩, hglue⟩ := hA.exists_isPartGluing hq hE₀
  replace hG := hG.isGluing
  have hpat := ComplementaryLemmas.CurveGluing.isGluingPattern_of_isGluing hG
  let Φ : C(∀ v, Moduli (Γ.genus v) (numPoints Γ m v), Moduli g (h + n + 3 * d)) :=
    (StableMappingClass.Moduli.glueMap hpat).comp ⟨fun x p => Sum.rec
      (motive := fun p => Moduli (partGenus Γ m p) (partMarks Γ m (numPoints Γ m) N' p))
      (fun v => x v) (fun k => .mk (B k)) p, continuous_pi fun p => by
        rcases p with v | k
        exacts [continuous_apply _, continuous_const]⟩
  have hΦ {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {D}
      (hD : D.IsGluing (parts C B) joins leg) : Φ (fun v => .mk (C v)) = .mk D :=
    (congrArg (StableMappingClass.Moduli.glueMap hpat) (funext fun p => by cases p <;> rfl)).trans
      (StableMappingClass.Moduli.glueMap_eq hpat hD)
  refine ⟨Φ ⁻¹' O, fun x hx => ?_, hO.preimage Φ.continuous, by rwa [mem_preimage, hΦ hG]⟩
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v),
      (fun v => Moduli.mk (C v)) = x := ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
  obtain ⟨f, i, j, hA⟩ := exists_isAssembly hN hpt C
  obtain ⟨D, E, hE, I, hI⟩ := hglue hA
  refine ⟨f, D, (glueMap_mk hpt hA).symm, StableMap.isFibreCurve_iff.2 ⟨E, hE⟩, ?_⟩
  rwa [← hΦ hI.isGluing]

end GromovWitten.FixedMaps
