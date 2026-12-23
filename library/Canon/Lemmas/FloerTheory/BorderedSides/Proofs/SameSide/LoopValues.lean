/-
Values of local cocycles on loops, and loops pushed off a disc of the capped surface.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.CappedLoops

/-!
# Values on loops

The holonomy of a local cocycle along a loop is the quotient of the last and first value carried
along it; it is natural in the space and changes by conjugation when the cocycle changes by a
potential along the loop.  So a cocycle killed by the circles of a capping takes equal values on
loops that are homotopic in the capped surface, and a loop off the circles can be pushed off a
disc of the capped surface without changing such values.

## Main results

* `IsLocalCocycle.holonomy_eq_of_follows`, `IsLocalCocycle.holonomy_map`,
  `IsLocalCocycle.holonomy_map'_of_gauge`.
* `FloerTheory.BorderedSides.exists_loop_off_disc`.
-/

open Set Filter Topology Metric Canon FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace IsLocalCocycle

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] {φ : X → X → G}

/-- The holonomy along a loop from values carried along it. -/
theorem holonomy_eq_of_follows (hφ : IsLocalCocycle φ) {x : X} {c : Path x x} {ν : I → G}
    (h : Follows φ c ν) : hφ.holonomy x (Path.Homotopic.Quotient.mk c) = ν 1 * (ν 0)⁻¹ := by
  rw [hφ.holonomy_eq c (fun t => (ν t)⁻¹) fun t => (h t).mono fun s hs => ?_, inv_inv]
  simp only [hs, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- The holonomy of a pulled back cocycle. -/
theorem holonomy_map (hφ : IsLocalCocycle φ) {f : Y → X} (hf : Continuous f) {y : Y}
    (c : Path y y) : hφ.holonomy (f y) (Path.Homotopic.Quotient.mk (c.map hf)) =
      (isLocalCocycle_comap hφ hf).holonomy y (Path.Homotopic.Quotient.mk c) := by
  obtain ⟨ν, hν, -⟩ :=
    (isLocalCocycle_comap hφ hf).exists_follows c.continuous (1 : G)
  rw [(isLocalCocycle_comap hφ hf).holonomy_eq_of_follows hν]
  exact hφ.holonomy_eq_of_follows (c := c.map hf) hν

/-- A change of the cocycle by a potential conjugates the holonomy. -/
theorem holonomy_map'_of_gauge {ψ : Y → Y → G} (hψ : IsLocalCocycle ψ) (hφ : IsLocalCocycle φ)
    {f : X → Y} {u : X → G} {x : X} {c : Path x x} (hf : ContinuousOn f (range c))
    (h : ∀ t, ∀ᶠ z in 𝓝 (c t), ψ (f (c t)) (f z) = (u (c t))⁻¹ * φ (c t) z * u z) :
    hψ.holonomy (f x) (Path.Homotopic.Quotient.mk (c.map' hf)) =
      (u x)⁻¹ * hφ.holonomy x (Path.Homotopic.Quotient.mk c) * u x := by
  obtain ⟨ν, hν, -⟩ := hφ.exists_follows c.continuous (1 : G)
  rw [hφ.holonomy_eq_of_follows hν,
    hψ.holonomy_eq_of_follows (c := c.map' hf) (ν := fun t => (u (c t))⁻¹ * ν t) fun t => ?_]
  · simp [mul_assoc]
  · filter_upwards [hν t, (c.continuous.tendsto t).eventually (h t)] with s hs hs'
    show (u (c t))⁻¹ * ν t = ψ (f (c t)) (f (c s)) * ((u (c s))⁻¹ * ν s)
    rw [hs, hs', smul_eq_mul]
    simp [mul_assoc]

end IsLocalCocycle

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  [RegularSpace X] {n : ℕ} {γ : Fin n → Circle → X}

/-- A loop off the circles of a capping, based outside a disc of the capped surface, can be pushed
off the rim without changing its value for the cocycles that the circles kill. -/
theorem exists_loop_off_disc (C : Capping γ)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcd : range c ⊆ (⋃ i, range (γ i))ᶜ)
    {g : ℂ → C.Surface} (hg : IsDiscMap g) (hbd : g '' sphere 0 1 = range (C.incl ∘ c)) {w : X}
    (hw : w ∉ ⋃ i, range (γ i)) (hwg : C.incl w ∉ g '' closedBall 0 1) (l : Path w w)
    (hl : ∀ t, l t ∉ ⋃ i, range (γ i)) :
    ∃ l' : Path w w, (∀ t, l' t ∉ (⋃ i, range (γ i)) ∪ range c) ∧
      ∀ (G : Type) [Group G] (φ : X → X → G) (hφ : IsLocalCocycle φ),
        (∀ i, Killed φ (range (γ i))) →
          hφ.holonomy w (Path.Homotopic.Quotient.mk l) =
            hφ.holonomy w (Path.Homotopic.Quotient.mk l') := by
  have : Nonempty X := ⟨w⟩
  set U := (⋃ i, range (γ i))ᶜ
  have hUo : IsOpen U := C.isClosed_circles.isOpen_compl
  have hcU : ∀ u, c u ∈ U := fun u => hcd (mem_range_self u)
  obtain ⟨J, hJU, hJi, hiJ, hJs, -⟩ := C.exists_inverse
  have hincl : ∀ x ∈ U, C.incl x ∈ (range C.centre)ᶜ := fun x hx =>
    C.image_incl.subset (mem_image_of_mem _ hx)
  have hce : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C.incl ∘ c) := by
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (fun u => (C.contMDiffOn_incl.contMDiffAt (hUo.mem_nhds (hcU u))).comp u
        hc.contMDiff.contMDiffAt)
      (fun u v h => hc.isEmbedding.injective (C.injOn_incl (hcU u) (hcU v) h)) fun u => ?_
    rw [mfderiv_comp u ((C.contMDiffOn_incl.contMDiffAt
      (hUo.mem_nhds (hcU u))).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))]
    exact (C.injective_mfderiv_incl _ (hcU u)).comp (hc.isImmersion.injective_mfderiv (by simp) u)
  have hli : ContinuousOn C.incl (range l) :=
    C.contMDiffOn_incl.continuousOn.mono (range_subset_iff.2 hl)
  obtain ⟨q, hq, hq'⟩ := exists_homotopic_off_disc hg hce hbd (finite_range C.centre)
    (disjoint_right.2 fun _ ⟨u, hu⟩ h => hincl _ (hcU u) (by rw [← hu] at h; exact h)) (l.map' hli)
    (fun h => h.elim hwg (hincl w hw)) (fun h => h.elim hwg (hincl w hw))
  have hqc : ∀ t, q t ∈ (range C.centre)ᶜ := fun t h => hq' t (Or.inr h)
  have hJq : ContinuousOn J (range q) := hJs.continuousOn.mono (range_subset_iff.2 hqc)
  set l' : Path w w := (q.map' hJq).cast (hJi w hw).symm (hJi w hw).symm
  have hl' : ∀ t, l' t ∈ U := fun t => hJU (hqc t)
  refine ⟨l', fun t h => h.elim (hl' t) fun ⟨u, hu⟩ => hq' t (Or.inl ?_), fun G _ φ hφ hk => ?_⟩
  · obtain ⟨z, hz, e⟩ := hbd.symm.subset (mem_range_self (f := C.incl ∘ c) u)
    refine ⟨z, sphere_subset_closedBall hz, e.trans ?_⟩
    show C.incl (c u) = q t
    rw [hu]
    exact hiJ _ (hqc t)
  · obtain ⟨φ', v, hφ', hv⟩ := C.exists_descended hd hφ hk
    have hli' : ContinuousOn C.incl (range l') :=
      C.contMDiffOn_incl.continuousOn.mono (range_subset_iff.2 hl')
    have key : l'.map' hli' = q := Path.ext (funext fun t => hiJ _ (hqc t))
    have h₁ := hφ'.holonomy_map'_of_gauge hφ hli fun t => hv _ (hl t)
    have h₂ := hφ'.holonomy_map'_of_gauge hφ hli' fun t => hv _ (hl' t)
    rw [key] at h₂
    rw [show Path.Homotopic.Quotient.mk (l.map' hli) = Path.Homotopic.Quotient.mk q from
      Quotient.sound hq, h₂] at h₁
    exact (mul_left_cancel (mul_right_cancel h₁)).symm

end FloerTheory.BorderedSides

end
