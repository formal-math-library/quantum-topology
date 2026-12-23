/-
The residues of differentials at the ends of covers, paired with vectors there.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.CoverDuality
import Canon.Lemmas.GromovWitten.ToricMaps.RegularForms
import Canon.Lemmas.GromovWitten.ToricMaps.SphereFormAction

/-!
# Residues and values at the ends of covers

A stable map to a toric threefold `X` that the torus fixes covers an invariant curve on the sphere
of every edge.  The differentials on these spheres with values in the pulled back cotangent bundle
have residues at the ends, which are linear forms on the tangent spaces of `X` there.  They include
all those that vanish on the values of the sections of the tangent bundle.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.residuePairing`: the residues as linear forms.
* `GromovWitten.ToricTriangulation.MapGraph.toSphereForms`: the regular differentials on the
  spheres.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.range_toSphereForms`: the differentials without
  residues.
* `GromovWitten.ToricTriangulation.MapGraph.residuePairing_sphereFormAction`: the torus.
* `GromovWitten.ToricTriangulation.MapGraph.dualAnnihilator_endDifference_le`: the linear forms that
  vanish on the differences at the ends are residues.
* `GromovWitten.ToricTriangulation.MapGraph.mem_coverForms_iff_residuePairing`: the residues at
  every vertex add up to zero if and only if they vanish on the differences at the ends.
-/

open Function Set Canon.Models.RiemannSphereOnePoint RiemannSurface
open scoped OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (Γ : X.MapGraph V E n)

/-- The **regular differentials on the spheres**, as differentials with simple poles at the ends. -/
def toSphereForms : (∀ k, tangentForms (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ)
    (Γ.coverMap k)) →ₗ[ℂ] ∀ k, Γ.sphereForms k :=
  .pi fun k => toPoleForms _ (mdifferentiable_coverMap k).continuous (toFinite _) ∘ₗ .proj k

theorem toSphereForms_injective : Injective Γ.toSphereForms := fun _ _ h => funext fun k =>
  toPoleForms_injective (mdifferentiable_coverMap k).continuous (toFinite _) (congrFun h k)

/-- The torus on the regular differentials. -/
theorem pi_sphereFormAction_toSphereForms (u : Fin 3 → ℂ) (θ : ∀ k, tangentForms
    (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ) (Γ.coverMap k)) :
    LinearMap.pi (fun k => Γ.sphereFormAction u k ∘ₗ .proj k) (Γ.toSphereForms θ) =
      Γ.toSphereForms (LinearMap.pi (fun k => tangentFormAction (mdifferentiable_coverMap k)
        isEmptyElim (isTorusField_coverMap u k) ∘ₗ .proj k) θ) :=
  funext fun k => tangentPoleAction_toPoleForms (mdifferentiable_coverMap k) (toFinite _)
    isEmptyElim (isTorusField_coverMap u k)
      (fun e _ => apply_eq_zero_of_mem (FixedMaps.sphereField_mem_vectorFieldsVanishing _) e) (θ k)

variable [Fintype E]

/-- The **residues** of differentials on the spheres, as linear forms on the vectors at their
ends. -/
def residuePairing : (∀ k, Γ.sphereForms k) →ₗ[ℂ] Module.Dual ℂ (E × Bool → Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun η w => ∑ s, ∑ l, Γ.endResidue s l (η s.1) * w s l)
    (fun η θ w => by simp [add_mul, Finset.sum_add_distrib])
    (fun c η w => by simp [mul_assoc, Finset.mul_sum])
    (fun η w v => by simp [mul_add, Finset.sum_add_distrib])
    (fun c η w => by simp [mul_left_comm, Finset.mul_sum])

theorem residuePairing_apply (η : ∀ k, Γ.sphereForms k) (w : E × Bool → Fin 3 → ℂ) :
    Γ.residuePairing η w = ∑ s, ∑ l, Γ.endResidue s l (η s.1) * w s l :=
  rfl

/-- **The residues respect the torus.** -/
theorem residuePairing_sphereFormAction (u : Fin 3 → ℂ) (η : ∀ k, Γ.sphereForms k) :
    Γ.residuePairing (-(LinearMap.pi fun k => Γ.sphereFormAction u k ∘ₗ .proj k) η) =
      (Γ.endAction u).dualMap (Γ.residuePairing η) := by
  refine LinearMap.ext fun w => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
  change Γ.endResidue s l (-Γ.sphereFormAction u s.1 (η s.1)) * w s l =
    Γ.endResidue s l (η s.1) * (X.torusWeight u _ (l + 1) * w s l)
  rw [map_neg, endResidue_sphereFormAction]
  ring

/-- The regular differentials on the spheres are those without residues at the ends. -/
theorem range_toSphereForms :
    LinearMap.range Γ.toSphereForms = LinearMap.ker Γ.residuePairing := by
  classical
  ext η
  have h1 : η ∈ LinearMap.ker Γ.residuePairing ↔ ∀ s l, Γ.endResidue s l (η s.1) = 0 := by
    refine ⟨fun h s l => ?_, fun h => LinearMap.ext fun w => by simp [residuePairing_apply, h]⟩
    have h2 := congr($h (Pi.single s (Pi.single l 1)))
    rw [residuePairing_apply, Finset.sum_eq_single s (fun t _ ht => by simp [ht]) (by simp)] at h2
    simpa [Pi.single_apply] using h2
  have h2 : η ∈ LinearMap.range Γ.toSphereForms ↔ ∀ k, η k ∈ LinearMap.range (toPoleForms
      (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ) (mdifferentiable_coverMap k).continuous
        (toFinite {((0 : ℂ) : OnePoint ℂ), ∞})) :=
    ⟨fun ⟨θ, h⟩ k => ⟨θ k, congrFun h k⟩, fun h => ⟨fun k => (h k).choose,
      funext fun k => (h k).choose_spec⟩⟩
  rw [h1, h2, forall_congr' fun k =>
    mem_range_toPoleForms (mdifferentiable_coverMap k) (toFinite _)]
  refine ⟨fun h s l => (Γ.hasSimpleResidue_endResidue s l _).unique (h s.1 _ (endPoint_mem s.2) _
    (Γ.coverMap_endPoint_mem_source s) l), fun h k x hx σ hσ i => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, FixedMaps.endPoint b = x := hx.elim (fun h => ⟨false, h.symm⟩)
    fun h => ⟨true, h.symm⟩
  rw [coverMap_endPoint, fixedPoint_mem_source] at hσ
  subst hσ
  have h3 := Γ.hasSimpleResidue_endResidue (k, b) i (η k)
  rwa [h (k, b) i] at h3

/-- **The linear forms that vanish on the differences at the ends are residues.** -/
theorem dualAnnihilator_endDifference_le :
    (LinearMap.range Γ.endDifference).dualAnnihilator ≤ LinearMap.range Γ.residuePairing := by
  classical
  intro φ hφ
  let b (s : E × Bool) (l : Fin 3) : ℂ := φ (Pi.single s fun j => if l = j then 1 else 0)
  have hb (w) : φ w = ∑ s, ∑ l, b s l * w s l := by
    rw [← Finset.univ_sum_single w, map_sum, Finset.univ_sum_single]
    refine Finset.sum_congr rfl fun s _ =>
      ((φ ∘ₗ LinearMap.single ℂ _ s).pi_apply_eq_sum_univ (w s)).trans ?_
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h (k : E) := (Γ.exists_endResidue_eq_iff k fun s => b (k, s)).2 fun v => by
    have h1 := (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨(0, Pi.single k v), rfl⟩
    rw [hb, Fintype.sum_prod_type, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)] at h1
    · simpa [endDifference] using h1
    · simp [endDifference, hj]
  choose η hη using h
  exact ⟨η, LinearMap.ext fun w => by simp [residuePairing_apply, hb, hη]⟩

variable [DecidableEq V]

/-- **The residues at every vertex add up to zero** if and only if they vanish on the differences at
the ends. -/
theorem mem_coverForms_iff_residuePairing {η : ∀ k, Γ.sphereForms k} :
    η ∈ Γ.coverForms ↔ ∀ x, Γ.residuePairing η (Γ.endDifference x) = 0 := by
  have h (x) : Γ.residuePairing η (Γ.endDifference x) =
      -∑ s, ∑ l, Γ.endResidue s l (η s.1) * x.1 (Γ.ends s.1 s.2) l := by
    have h1 : ∑ s, ∑ l, Γ.endResidue s l (η s.1) * Γ.endValue s (x.2 s.1) l = 0 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun k _ => (Γ.exists_endResidue_eq_iff k _).1
        ⟨η k, fun _ _ => rfl⟩ (x.2 k)
    simp only [residuePairing_apply, endDifference, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      mul_sub, Finset.sum_sub_distrib, h1, zero_sub]
  simp only [mem_coverForms, h, neg_eq_zero]
  refine ⟨fun h x => ?_, fun h v l => ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => Γ.ends s.1 s.2) fun s _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ s)]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], ← Finset.sum_mul]
    exact mul_eq_zero_of_left (h v l) _
  · rw [CurveGraph.edgeEnds, Finset.sum_filter]
    refine .trans (Finset.sum_congr rfl fun s _ => ?_) (h (Pi.single v (Pi.single l 1), 0))
    by_cases hs : Γ.ends s.1 s.2 = v
    · subst hs
      simp [CurveGraph.slotVertex, Pi.single_apply]
    · simp [CurveGraph.slotVertex, hs]

end GromovWitten.ToricTriangulation.MapGraph
