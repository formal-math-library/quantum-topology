/-
The pairing of a periodic domain with a Spin^c structure, in homology and cohomology.
-/
import Canon.Lemmas.HeegaardFloer.DomainClass.Proofs.Exists
import Canon.Lemmas.HeegaardFloer.DomainClass.Proofs.PlaneBundle
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SmoothMember
import Canon.Lemmas.SeibergWitten.PlaneField.FirstChernClass

/-!
# The value of the first Chern class on the class of a periodic domain

Let `φ` be a periodic domain of a pointed Heegaard diagram of a closed oriented three-manifold and
let `s` be a `Spin^c` structure.  The number `⟨c₁(s), H(φ)⟩` of Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, is the one of
`HeegaardFloer.HasChernPairing`.

## Main results

* `HeegaardFloer.hasChernPairing_iff_firstChernClass`: it is the value of the first Chern class of
  `s` on the class of `φ` in homology.
* `HeegaardFloer.existsUnique_hasChernPairing`: there is exactly one such number.
-/

open AlgebraicTopology Manifold3 Manifold Set SeibergWitten
open scoped ContDiff

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {g : ℕ} {H₁ H₂ : Set M}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β : Fin g → Circle → M} {w : Fin 1 → M} {φ : M → ℤ}

/-- Let `c` be the first Chern class of the `Spin^c` structure `s` of a smooth vector field, and `h`
the class in homology of a periodic domain closed by attaching discs.  Their pairing in
`HeegaardFloer.HasChernPairing` is the value of `c` on `h`. -/
theorem hasChernPairing_iff_kronecker_eq (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) (range w) φ)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    {c : singularCohomologyB ℤ M ℤ 2} (hc : IsFirstChernClass o u c) {h}
    (hh : IsDomainClass o H₁ H₂ α β φ h) {k : ℤ} :
    HasChernPairing o H₁ H₂ α β φ (.mk u hu) k ↔
      singularCohomologyB.kronecker ℤ M ℤ 2 c h = k := by
  obtain ⟨V, _, _, _, _, _, _, J, hJ, hV, hc⟩ := hc
  obtain ⟨F₁, F₂, m₁, m₂, b, d₁, d₂, hF₁, hF₂, hm₁, hm₂, hm, hb, hbφ, hd₁, hd₂, h₀, rfl⟩ := hh
  obtain ⟨C, rfl⟩ := singularCohomologyB.exists_mk_eq c
  refine (hasChernPairing_iff_isChernClass hD hφ hm₁ hm₂ hm hb (fun p hp => ?_) hF₁ hF₂ hd₁ hd₂ h₀
    hu hus (Module.finrank_self ℂ) hJ hV hc).trans ?_
  · obtain ⟨v, hv, r, hr, h⟩ := hbφ p hp
    exact ⟨v, hv, r, hr, by rw [h]; abel⟩
  · rw [kronecker_mk_cycleClass_symm _ _ h₀, eq_comm]

/-- A smooth vector field without zeros on a closed connected oriented three-manifold has a first
Chern class. -/
theorem exists_isFirstChernClass [ConnectedSpace M] {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ∀ x, u x ≠ 0)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) :
    ∃ c, IsFirstChernClass o u c := by
  obtain ⟨e, he, ho⟩ := FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨μ, hμ⟩ := FurtherNotions.DirectionClass.exists_isSphereGenerator
  exact ⟨_, (isFirstChernClass_iff he ho
    (n := FurtherNotions.DirectionClass.directionMap he hus.continuous hu)
    (fun x => PlaneField.exists_eq_smul_direction he (hu x)) hμ).2 rfl⟩

/-- **The pairing is the value of the first Chern class on the class of the domain.**  Let `s` be
the `Spin^c` structure of a smooth vector field `u` without zeros; every `Spin^c` structure is one
(`FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq`).  Then `⟨c₁(s), H(φ)⟩ = k` holds exactly
when `k` is the value of the first Chern class of `s`, that of the planes complementary to `u`, on
the class in `H₂(M; ℤ)` of the periodic domain `φ` closed by attaching discs. -/
theorem hasChernPairing_iff_firstChernClass (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) (range w) φ)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) {k : ℤ} :
    HasChernPairing o H₁ H₂ α β φ (.mk u hu) k ↔ ∃ c h, IsFirstChernClass o u c ∧
      IsDomainClass o H₁ H₂ α β φ h ∧ singularCohomologyB.kronecker ℤ M ℤ 2 c h = k := by
  refine ⟨fun hk => ?_, fun ⟨c, h, hc, hh, hk⟩ =>
    (hasChernPairing_iff_kronecker_eq hD hφ hu hus hc hh).2 hk⟩
  have := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨c, hc⟩ := exists_isFirstChernClass (o := o) hu.2.1 hus
  obtain ⟨h, hh⟩ := exists_isDomainClass o hD hφ
  exact ⟨c, h, hc, hh, (hasChernPairing_iff_kronecker_eq hD hφ hu hus hc hh).1 hk⟩

/-- **The pairing is well defined.**  Each `Spin^c` structure `s` and each periodic domain `φ` of a
pointed Heegaard diagram have exactly one value `⟨c₁(s), H(φ)⟩`. -/
theorem existsUnique_hasChernPairing (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) (range w) φ)
    (s : VectorFieldClass (𝓡 3) M) : ∃! k : ℤ, HasChernPairing o H₁ H₂ α β φ s k := by
  have := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he, -⟩ := FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨u, hu, hus, rfl⟩ := FurtherProofs.MonopoleKnot.exists_contMDiff_mk_eq he s
  obtain ⟨c, hc⟩ := exists_isFirstChernClass (o := o) hu.2.1 hus
  obtain ⟨h, hh⟩ := exists_isDomainClass o hD hφ
  exact ⟨_, (hasChernPairing_iff_kronecker_eq hD hφ hu hus hc hh).2 rfl,
    fun k hk => ((hasChernPairing_iff_kronecker_eq hD hφ hu hus hc hh).1 hk).symm⟩

end HeegaardFloer
