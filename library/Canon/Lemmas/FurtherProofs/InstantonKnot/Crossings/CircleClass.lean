/-
Classes of maps to the circle along the orbits of a free action.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FreeAction
import Canon.Lemmas.Topology.CircleDegree

/-!
# Classes of maps to the circle along orbits

Two maps of the circle to itself are in one class exactly if they have the same degree, so a map to
the circle has one class along all orbits of a free action of the circle on a connected part.

## Main results

* `FurtherProofs.InstantonKnot.sameClassOn_circle_iff`: classes and degrees.
* `FurtherProofs.InstantonKnot.IsFreeCircleAction.sameClassOn_orbit`: the class along orbits.
-/

open scoped Manifold ContDiff unitInterval
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Two maps of the circle to itself are in one class exactly if they have the same degree. -/
theorem sameClassOn_circle_iff {f g : C(Circle, Circle)} :
    SameClassOn univ (fun c => (f c : ℂ)) (fun c => (g c : ℂ)) ↔
      Circle.degree f = Circle.degree g := by
  constructor
  · rintro ⟨h, hh, e⟩
    let φ : C(Circle, ℝ) := ⟨h, continuousOn_univ.1 hh⟩
    have h0 : Circle.degree (Circle.exp.comp φ) = 0 := Circle.degree_eq_zero_iff_nullhomotopic.2
      ((show φ.Nullhomotopic by simpa using (id_nullhomotopic ℝ).comp_left φ).comp_right _)
    have h1 := Circle.degree_zpow_mul_zpow f (Circle.exp.comp φ) 1 1
    rw [h0, mul_zero, add_zero, one_mul] at h1
    rw [← h1]
    congr 1
    refine ContinuousMap.ext fun c => Circle.ext ?_
    have e' : (g c : ℂ) = f c * Complex.exp (h c * Complex.I) := e c (mem_univ c)
    show ((f c ^ (1 : ℤ) * Circle.exp (h c) ^ (1 : ℤ) : Circle) : ℂ) = g c
    rw [zpow_one, zpow_one, Circle.coe_mul, Circle.coe_exp, e']
  · intro h
    have h1 := Circle.degree_zpow_mul_zpow f g (-1) 1
    rw [h, neg_one_mul, one_mul, neg_add_cancel] at h1
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h1
    refine ⟨φ, φ.continuous.continuousOn, fun c _ => ?_⟩
    have e : g c = f c * Circle.exp (φ c) := by
      rw [← hφ]
      simp
    exact (congrArg Subtype.val e).trans (by rw [← Circle.coe_exp]; rfl)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- **A map to the circle has one class along all orbits on a connected part.** -/
theorem IsFreeCircleAction.sameClassOn_orbit {rot : Circle → Y → Y} {D : Set Y}
    (h : IsFreeCircleAction rot D) (hD : IsOpen D) (hDc : IsConnected D) {θ : Y → ℂ}
    (hθ : ContinuousOn θ D) (hθ1 : ∀ y ∈ D, ‖θ y‖ = 1) {y y' : Y} (hy : y ∈ D) (hy' : y' ∈ D) :
    SameClassOn univ (fun c => θ (rot c y)) fun c => θ (rot c y') := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨γ, hγ⟩ := (hD.isConnected_iff_isPathConnected.1 hDc).joinedIn y hy y' hy'
  have hmem : ∀ (s : I) (c : Circle), rot c (γ s) ∈ D := fun s c => h.mapsTo c (hγ s)
  have hcont : Continuous fun p : I × Circle => θ (rot p.2 (γ p.1)) :=
    continuousOn_univ.1 <| hθ.comp
      (h.contMDiffOn.continuousOn.comp (f := fun p : I × Circle => (p.2, γ p.1))
        (continuous_snd.prodMk (γ.continuous.comp continuous_fst)).continuousOn
        fun p _ => ⟨mem_univ _, hγ p.1⟩) fun p _ => hmem p.1 p.2
  let F : C(I × Circle, Circle) := ⟨fun p => ⟨θ (rot p.2 (γ p.1)),
    mem_sphere_zero_iff_norm.2 (hθ1 _ (hmem p.1 p.2))⟩, hcont.subtype_mk _⟩
  have hhom : (F.comp ⟨fun c => (0, c), by fun_prop⟩).Homotopic
      (F.comp ⟨fun c => (1, c), by fun_prop⟩) :=
    ⟨{ toFun := F, continuous_toFun := F.continuous, map_zero_left := fun _ => rfl,
       map_one_left := fun _ => rfl }⟩
  have hs : SameClassOn univ (fun c => θ (rot c (γ 0))) fun c => θ (rot c (γ 1)) :=
    sameClassOn_circle_iff.2 (Circle.degree_eq_of_homotopic hhom)
  rwa [γ.source, γ.target] at hs

end FurtherProofs.InstantonKnot
