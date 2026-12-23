/-
A criterion for the stable maps that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Components

/-!
# A criterion for fixed stable maps

Let a stable map to the sphere be unramified off `0` and `∞`, and let its special points and the
components that it contracts lie over `0` and `∞`.  Then the circle fixes it: on every other
component it is `z ↦ z ^ k`, and there the rotations of the sphere lift to rotations.

## Main results

* `GromovWitten.FixedMaps.exists_biholomorph_turn`: the lifts of the rotations.
* `GromovWitten.FixedMaps.StableMap.toModuli_mem_fixedLocus_of_coordinate`: the criterion.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → OnePoint ℂ}

/-- The rotations fix `0` and `∞`. -/
theorem turn_eq_self (c : Circle) {q : OnePoint ℂ} (hq : coordinate q = 0) : turn c q = q := by
  induction q using OnePoint.rec with
  | infty => exact turn_infty c
  | coe z => rw [turn_coe, show z = 0 from hq, mul_zero]

/-- A rotation of the sphere lifts to every component of a surface on which a map to the sphere is
unramified off `0` and `∞`, and constant only over these points. -/
theorem exists_lift_turn [CompactSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hu : ∀ x, coordinate (f x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U)
    (hc : ∀ x, (∀ y ∈ connectedComponent x, f y = f x) → coordinate (f x) = 0) (c : Circle)
    (x : Y) : ∃ φ : Y → Y, BijOn φ (connectedComponent x) (connectedComponent x) ∧
      ∀ y ∈ connectedComponent x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y ∧ f (φ y) = turn c (f y) ∧
        (coordinate (f y) = 0 → φ y = y) := by
  by_cases hx : ∃ y ∈ connectedComponent x, f y ≠ f x
  · obtain ⟨k, hk, j, hjd, hje, hjr, hj⟩ := exists_cover hf hu hx
    obtain ⟨r, hr⟩ : ∃ r : Circle, r ^ k = c := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) hk
      refine ⟨⟨z, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg z)
        hk.ne').1 ?_)⟩, Subtype.ext hz⟩
      rw [← norm_pow, hz, Circle.norm_coe]
    let φ : Y → Y := fun y => j (turn r (invFun j y))
    have hφ (q : OnePoint ℂ) : φ (j q) = j (turn r q) :=
      congrArg (j ∘ turn r) (leftInverse_invFun hje.injective q)
    refine ⟨φ, ?_, ?_⟩
    · rw [← hjr]
      refine ⟨fun y _ => mem_range_self _, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
        rw [hφ, hφ] at h
        exact congrArg j ((bijective_turn r).1 (hje.injective h))
      · rintro _ ⟨q, rfl⟩
        obtain ⟨p, rfl⟩ := (bijective_turn r).2 q
        exact ⟨j p, mem_range_self _, hφ p⟩
    · rw [← hjr]
      rintro _ ⟨q, rfl⟩
      refine ⟨(hjd _).comp _ ((mdifferentiable_turn r _).comp _
        ((mdifferentiableOn_invFun hjd hje _ (mem_range_self q)).mdifferentiableAt
          (hje.isOpen_range.mem_nhds (mem_range_self q)))), ?_, fun h => ?_⟩
      · rw [hφ, hj, hj]
        induction q using OnePoint.rec with
        | infty => simp
        | coe z => simp [mul_pow, ← hr]
      · rw [hφ]
        refine congrArg j (turn_eq_self r ?_)
        rw [hj] at h
        induction q using OnePoint.rec with
        | infty => exact coordinate_infty
        | coe z => exact eq_zero_of_pow_eq_zero h
  · push Not at hx
    have h (y : Y) (hy : y ∈ connectedComponent x) : coordinate (f y) = 0 := by
      rw [hx y hy]
      exact hc x hx
    exact ⟨id, bijOn_id _, fun y hy => ⟨mdifferentiableAt_id, (turn_eq_self c (h y hy)).symm,
      fun _ => rfl⟩⟩

/-- **The lifts of the rotations** to a compact surface on which a map to the sphere is unramified
off `0` and `∞`, and constant on a component only over these points.  They fix the points over `0`
and `∞`. -/
theorem exists_biholomorph_turn [CompactSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hu : ∀ x, coordinate (f x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U)
    (hc : ∀ x, (∀ y ∈ connectedComponent x, f y = f x) → coordinate (f x) = 0) (c : Circle) :
    ∃ e : RiemannSurface.Biholomorph Y Y, (∀ y, f (e.toEquiv y) = turn c (f y)) ∧
      ∀ y, coordinate (f y) = 0 → e.toEquiv y = y := by
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  obtain ⟨φ, hφ⟩ : ∃ φ : Set Y → Y → Y, ∀ x,
      BijOn (φ (connectedComponent x)) (connectedComponent x) (connectedComponent x) ∧
        ∀ y ∈ connectedComponent x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ (connectedComponent x)) y ∧
          f (φ (connectedComponent x) y) = turn c (f y) ∧
            (coordinate (f y) = 0 → φ (connectedComponent x) y = y) := by
    choose φ hφ using exists_lift_turn hf hu hc c
    classical
    refine ⟨fun S => if h : ∃ x, connectedComponent x = S then φ h.choose else id, fun x => ?_⟩
    have h : ∃ y, connectedComponent y = connectedComponent x := ⟨x, rfl⟩
    beta_reduce
    rw [dif_pos h]
    have h1 := hφ h.choose
    rwa [h.choose_spec] at h1
  have hcc (y : Y) : connectedComponent (φ (connectedComponent y) y) = connectedComponent y :=
    (connectedComponent_eq ((hφ y).1.mapsTo mem_connectedComponent)).symm
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y => φ (connectedComponent y) y := fun y =>
    ((hφ y).2 y mem_connectedComponent).1.congr_of_eventuallyEq <| eventually_of_mem
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun z hz => by
        dsimp only
        rw [connectedComponent_eq hz]
  have hb : Bijective fun y => φ (connectedComponent y) y := by
    refine ⟨fun y z h => ?_, fun z => ?_⟩
    · dsimp only at h
      have h1 : connectedComponent y = connectedComponent z := by rw [← hcc y, h, hcc z]
      refine (hφ y).1.injOn mem_connectedComponent (h1 ▸ mem_connectedComponent) ?_
      rw [h, h1]
    · obtain ⟨y, hy, h⟩ := (hφ z).1.surjOn (mem_connectedComponent (x := z))
      exact ⟨y, by dsimp only; rw [← connectedComponent_eq hy, h]⟩
  obtain ⟨e, he⟩ := exists_biholomorph_of_bijective hd
    (isHomeomorph_iff_continuous_bijective.2 ⟨hd.continuous, hb⟩).isOpenEmbedding hb
  exact ⟨e, fun y => by rw [he]; exact ((hφ y).2 y mem_connectedComponent).2.1,
    fun y hy => by rw [he]; exact ((hφ y).2 y mem_connectedComponent).2.2 hy⟩

/-- **The circle fixes a stable map** that is unramified off `0` and `∞` if its special points and
the components that it contracts lie over `0` and `∞`. -/
theorem StableMap.toModuli_mem_fixedLocus_of_coordinate {g n d : ℕ} {f : StableMap g n d}
    (hu : ∀ x, coordinate (f.toFun x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f.toFun U)
    (hs : ∀ x ∈ f.curve.specialSet, coordinate (f.toFun x) = 0)
    (hc : ∀ x, (∀ y ∈ connectedComponent x, f.toFun y = f.toFun x) →
      coordinate (f.toFun x) = 0) : f.toModuli ∈ fixedLocus g n d := by
  refine toModuli_mem_fixedLocus.2 fun c => ?_
  obtain ⟨e, he, h0⟩ := exists_biholomorph_turn f.mdifferentiable hu hc c
  refine ⟨e, ?_, fun i => h0 _ (hs _ (Or.inr ⟨i, rfl⟩)), he⟩
  refine (image_congr ?_).trans (image_id _)
  rintro _ ⟨k, rfl⟩
  exact congrArg₂ (fun x y => s(x, y)) (h0 _ (hs _ (Or.inl ⟨(k, false), rfl⟩)))
    (h0 _ (hs _ (Or.inl ⟨(k, true), rfl⟩)))

end GromovWitten.FixedMaps
