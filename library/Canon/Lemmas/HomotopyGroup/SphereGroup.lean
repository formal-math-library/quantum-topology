/-
Maps from a sphere into a topological group that is a sphere.
-/
import Canon.Lemmas.HomotopyGroup.TopologicalGroup
import Canon.Lemmas.HomotopyGroup.CollapseOrder

/-!
# Maps from a sphere to itself, when it is a topological group

Let `G` be a path-connected topological group, `X` a space and `e : X ≃ₜ G`, and suppose that
`X` is homeomorphic to the round sphere `S^k`, `k ≥ 1`.  Every map `X → G` is homotopic to
exactly one pointwise power `x ↦ e x ^ n`: this is the isomorphism `[S^k, S^k] ≅ ℤ` of the
degree, read through the collapse loop of the sphere.

## Main results

* `SphereCollapse.exists_homotopic_zpow`: existence of the exponent.
* `SphereCollapse.eq_of_homotopic_zpow`: its uniqueness.
-/

open Metric Set
open scoped unitInterval Topology Topology.Homotopy

namespace SphereCollapse

/-- The collapse loop sends the boundary of the cube to the north pole. -/
theorem collapse_of_mem_boundary {k : ℕ} {u : Fin k → I} (hu : u ∈ Cube.boundary (Fin k)) :
    collapse k u = northPole k :=
  (collapse k).2 u hu

variable {k : ℕ} {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [PathConnectedSpace G] {X : Type*} [TopologicalSpace X]

/-- In a path-connected group a map is homotopic to each of its translates. -/
theorem homotopic_mul_right (F : C(X, G)) (c : G) :
    F.Homotopic (F * ContinuousMap.const X c) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : G) c
  exact ⟨{ toFun := fun x => F x.2 * γ x.1
           continuous_toFun := (F.continuous.comp continuous_snd).mul
             (γ.continuous.comp continuous_fst)
           map_zero_left := fun x => by simp
           map_one_left := fun x => by simp }⟩

omit [PathConnectedSpace G] in
/-- Homotopic maps into a group, translated to take the value `1` at a point, give homotopic
generalized loops along the collapse map of the round sphere. -/
theorem genLoop_homotopic_of_homotopic
    {F F' : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, G)} (h : F.Homotopic F')
    {f f' : Ω^ (Fin k) G (1 : G)}
    (hf : ∀ u, f u = F (collapse k u) * (F (northPole k))⁻¹)
    (hf' : ∀ u, f' u = F' (collapse k u) * (F' (northPole k))⁻¹) : GenLoop.Homotopic f f' := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun x => H (x.1, collapse k x.2) * (H (x.1, northPole k))⁻¹
           continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
              ((collapse k).1.continuous.comp continuous_snd))).mul
                (H.continuous.comp (continuous_fst.prodMk continuous_const)).inv
           map_zero_left := fun u => by simp [hf]
           map_one_left := fun u => by simp [hf']
           prop' := fun t u hu => by
             simp only [ContinuousMap.coe_mk]
             rw [collapse_of_mem_boundary hu, mul_inv_cancel]
             exact (f.2 u hu).symm }⟩

variable [T2Space G]

omit [T2Space G] [PathConnectedSpace G] in
/-- The collapse loop of a homeomorphism of the round sphere onto the group, translated to be
based at `1`, with the facts that make it generate the homotopy group. -/
private theorem exists_collapseLoop (hk : 0 < k)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ G) :
    ∃ ℓ : Ω^ (Fin k) G (1 : G), (∀ u, ℓ u = e (collapse k u) * (e (northPole k))⁻¹) ∧
      Function.Surjective ℓ ∧ ∀ u u', ℓ u = ℓ u' →
        (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u' := by
  refine ⟨⟨⟨fun u => e (collapse k u) * (e (northPole k))⁻¹,
    (e.continuous.comp (collapse k).1.continuous).mul continuous_const⟩, fun u hu => ?_⟩,
    fun u => rfl, fun y => ?_, fun u u' h => ?_⟩
  · simp only [ContinuousMap.coe_mk]
    rw [collapse_of_mem_boundary hu, mul_inv_cancel]
  · obtain ⟨u, hu⟩ := collapse_surjective hk (e.symm (y * e (northPole k)))
    refine ⟨u, ?_⟩
    show e (collapse k u) * (e (northPole k))⁻¹ = y
    rw [hu, e.apply_symm_apply, mul_inv_cancel_right]
  · exact eq_of_collapse_eq (e.injective (mul_right_cancel h))

/-- **Every map of a sphere into itself is homotopic to a pointwise power**, when the sphere is a
topological group. -/
theorem exists_homotopic_zpow (hk : 0 < k) (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ X)
    (e : X ≃ₜ G) (F : C(X, G)) : ∃ n : ℤ, F.Homotopic ((e : C(X, G)) ^ n) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set e' : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ G := e₀.trans e
  obtain ⟨ℓ, hℓ, hsurj, hinj⟩ := exists_collapseLoop hk e'
  -- the loop of the map
  set c : G := (F (e₀ (northPole k)))⁻¹
  let f : Ω^ (Fin k) G (1 : G) :=
    ⟨⟨fun u => F (e₀ (collapse k u)) * c, (F.continuous.comp
      (e₀.continuous.comp (collapse k).1.continuous)).mul continuous_const⟩, fun u hu => by
      simp only [ContinuousMap.coe_mk]
      rw [collapse_of_mem_boundary hu, mul_inv_cancel]⟩
  obtain ⟨n, hn⟩ := GenLoop.homotopyClass_mem_zpowers_of_collapse ℓ hsurj hinj f
  -- the loop of the power
  set d : G := (e' (northPole k))⁻¹
  let g : Ω^ (Fin k) G (1 : G) :=
    ⟨⟨fun u => ℓ u ^ n, ℓ.1.continuous.zpow n⟩,
      fun u hu => (congrArg (· ^ n) (ℓ.2 u hu)).trans (one_zpow n)⟩
  have hg : GenLoop.homotopyClass g = GenLoop.homotopyClass ℓ ^ n :=
    GenLoop.homotopyClass_eq_zpow_of_forall_eq n fun _ => rfl
  have h1 := homotopic_of_genLoop_homotopic hk
    (g := ⟨fun z => F (e₀ z) * c, (F.continuous.comp e₀.continuous).mul continuous_const⟩)
    (g' := ⟨fun z => (e' z * d) ^ n, (e'.continuous.mul continuous_const).zpow n⟩)
    (f := f) (f' := g) (fun _ => rfl) (fun u => congrArg (· ^ n) (hℓ u))
    (GenLoop.homotopyClass_eq_iff.1 (hn.symm.trans hg.symm))
  have h2 := h1.comp (ContinuousMap.Homotopic.refl (e₀.symm : C(X, _)))
  have h3 : F.Homotopic
      ((⟨fun z => F (e₀ z) * c, (F.continuous.comp e₀.continuous).mul continuous_const⟩ :
        C(_, G)).comp (e₀.symm : C(X, _))) := by
    refine (homotopic_mul_right F c).trans ?_
    rw [show F * ContinuousMap.const X c = (⟨fun z => F (e₀ z) * c,
      (F.continuous.comp e₀.continuous).mul continuous_const⟩ : C(_, G)).comp
        (e₀.symm : C(X, _)) from ContinuousMap.ext fun x => by simp]
  -- the translation disappears inside the power
  refine ⟨n, h3.trans (h2.trans ?_)⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined d 1
  exact ⟨{ toFun := fun x => (e x.2 * γ x.1) ^ n
           continuous_toFun := ((e.continuous.comp continuous_snd).mul
             (γ.continuous.comp continuous_fst)).zpow n
           map_zero_left := fun x => by simp [e']
           map_one_left := fun x => by simp }⟩

omit [PathConnectedSpace G] in
/-- **The exponent is unique**: homotopic pointwise powers of a homeomorphism of a sphere onto a
topological group have equal exponents. -/
theorem eq_of_homotopic_zpow (hk : 0 < k) (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ X)
    (e : X ≃ₜ G) {m n : ℤ} (h : ((e : C(X, G)) ^ m).Homotopic ((e : C(X, G)) ^ n)) : m = n := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set e' : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ G := e₀.trans e
  obtain ⟨ℓ, hℓ, hsurj, hinj⟩ := exists_collapseLoop hk e'
  -- precompose with a translation that makes the homeomorphism based
  set d : G := (e' (northPole k))⁻¹
  let τ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
    ⟨fun z => e.symm (e' z * d), e.symm.continuous.comp (e'.continuous.mul continuous_const)⟩
  have h1 := h.comp (ContinuousMap.Homotopic.refl τ)
  let g : ℤ → Ω^ (Fin k) G (1 : G) := fun j =>
    ⟨⟨fun u => ℓ u ^ j, ℓ.1.continuous.zpow j⟩,
      fun u hu => (congrArg (· ^ j) (ℓ.2 u hu)).trans (one_zpow j)⟩
  have hg : ∀ j u, g j u =
      (((e : C(X, G)) ^ j).comp τ) (collapse k u) *
        ((((e : C(X, G)) ^ j).comp τ) (northPole k))⁻¹ := by
    intro j u
    show ℓ u ^ j = _
    simp [τ, hℓ, d]
  have h2 := (genLoop_homotopic_of_homotopic h1 (hg m) (hg n)).homotopyClass_eq
  rw [GenLoop.homotopyClass_eq_zpow_of_forall_eq (r := g m) m fun _ => rfl,
    GenLoop.homotopyClass_eq_zpow_of_forall_eq (r := g n) n fun _ => rfl] at h2
  exact GenLoop.injective_zpow_homotopyClass_of_collapse ℓ hsurj hinj h2

end SphereCollapse
