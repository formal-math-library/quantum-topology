/-
Heegaard moves induce a homotopy equivalence between the two models of `CF⁺`.
-/
import Canon.Lemmas.Manifold.IsotopyAlongPath
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Basic
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Degrees
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.SphereUniqueness

/-!
# The maps that Heegaard moves induce

## Main results

* `FurtherNotions.KnotFloer.exists_isHeegaardFlip`: there is such a map for every diagram with two
  basepoints.
* `FurtherNotions.KnotFloer.IsHeegaardFlip.exists_isHomotopyInverse`: it is a homotopy equivalence.
* `FurtherNotions.KnotFloer.IsHeegaardFlip.isHomotopicToHomogeneous`: it is homotopic to a homogeneous
  map.
-/

open FloerAnalysis HeegaardFloer StatementNotions FurtherProofs.FloerNaturality
  FloerTheory.ConjugationDegree
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {X : BasedThreeManifold} {s : X.SpinClass} {p : X.carrier}
  {m : FloerVertex { X with basepoint := p } .plus s} {n : FloerVertex X .plus s}
  {φ ψ : m.Chains →ₗ[ZMod 2] n.Chains}

/-- An isotopy of a based manifold carries any point to the basepoint. -/
theorem exists_isotopy_basepoint (X : BasedThreeManifold) (p : X.carrier) :
    ∃ ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 p = X.basepoint := by
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨ψ, hψ, -, -, h0, ⟨C, hC, hid⟩, δ, hδ, -⟩ := Manifold.exists_isotopy_track_homotopic
    X.orientation (PathConnectedSpace.somePath p X.basepoint)
  exact ⟨ψ, ⟨hψ, Diffeomorph.ext h0, C, hC, hid⟩, by simpa using (hδ 1).symm⟩

section Isotopy

variable {ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
  (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)

/-- The end of an isotopy is a based diffeomorphism when it carries one basepoint to the other. -/
def isotopyEnd (h : ψ 1 p = X.basepoint) : BasedDiffeomorphism { X with basepoint := p } X where
  toDiffeomorph := ψ 1
  preserves := X.orientation.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1
  map_basepoint := h

/-- It carries every `Spin^c` structure to itself. -/
theorem pushesForward_isotopyEnd (h : ψ 1 p = X.basepoint) (s : X.SpinClass) :
    (isotopyEnd hψ h).PushesForward s s := by
  exact isCarriedBy_self_of_isSmoothlyIsotopicRefl
    (.of_family hψ.1 (fun x => by rw [hψ.2.1]; rfl) fun _ => rfl) s

end Isotopy

/-- **Heegaard moves induce a map** for every diagram with two basepoints. -/
theorem exists_isHeegaardFlip (h : IsSecondReading m n) : ∃ φ, IsHeegaardFlip m n φ := by
  obtain ⟨ψ, hψ, h1⟩ := exists_isotopy_basepoint X p
  have hs := pushesForward_isotopyEnd hψ h1 s
  obtain ⟨a, ha⟩ := m.isImage_push (d := isotopyEnd hψ h1) hs
  obtain ⟨Φ, _, hΦ, hi⟩ := isVertexRelation_areJoined.rel (m.push (isotopyEnd hψ h1) hs) n
  exact ⟨_, h, ψ, _, a, Φ, hψ, ha, hΦ, (hi.1.comp
    (isEquivariantChainMap_matchingMap hs ha)).homotopic⟩

/-- A map homotopic to one that Heegaard moves induce is induced by them. -/
theorem IsHeegaardFlip.of_homotopic (h : IsHeegaardFlip m n φ) (e : m.AreHomotopic n ψ φ) :
    IsHeegaardFlip m n ψ := by
  obtain ⟨h, χ, k, a, Φ, hχ, ha, hΦ, e'⟩ := h
  exact ⟨h, χ, k, a, Φ, hχ, ha, hΦ, e.trans e'⟩

/-- The map induced by Heegaard moves is that of a based diffeomorphism that ends an isotopy. -/
theorem IsHeegaardFlip.exists_diffeomorphism (h : IsHeegaardFlip m n φ) :
    ∃ (d : BasedDiffeomorphism { X with basepoint := p } X) (k : FloerVertex X .plus s)
      (a : m.diagram.Surface ≃ₜ k.diagram.Surface) (Φ : k.Chains →ₗ[ZMod 2] n.Chains),
      (∀ t : X.SpinClass, d.PushesForward t t) ∧
        IsTransport d.toDiffeomorph m.diagram m.path k.diagram k.path a ∧
          IsNaturalityMap k n Φ ∧ m.AreHomotopic n φ (Φ ∘ₗ matchingMap m k a) := by
  obtain ⟨-, ψ, k, a, Φ, hψ, ha, hΦ, e⟩ := h
  have h1 : ψ 1 p = X.basepoint := by
    have h2 := congrFun ha.1.2.2.2.1 m.diagram.basepoint
    rw [Function.comp_apply, Function.comp_apply, m.inclusion_basepoint, ha.1.2.2.2.2.2.2,
      k.inclusion_basepoint] at h2
    exact h2.symm
  exact ⟨isotopyEnd hψ h1, k, a, Φ, pushesForward_isotopyEnd hψ h1, ha, hΦ, e⟩

/-- **The map induced by Heegaard moves is a homotopy equivalence** for a torsion structure. -/
theorem IsHeegaardFlip.exists_isHomotopyInverse (ht : HasTorsionChernClass X.orientation s)
    (h : IsHeegaardFlip m n φ) : ∃ g, m.IsHomotopyInverse n φ g := by
  obtain ⟨d, k, a, Φ, hd, ha, hΦ, e⟩ := h.exists_diffeomorphism
  obtain ⟨g, hg⟩ := exists_isHomotopyInverse_of_isNaturalityMap ht hΦ
  obtain ⟨E, hE, hc⟩ := exists_equiv_matchingMap (hd s) ha
  have h2 := isEquivariantHomotopyInverse_of_equiv hc
  rw [hE] at h2
  exact HasHomotopyInverse.of_homotopic ⟨_, h2.comp hg⟩ e.symm

section Degree

variable {M : m.diagram.Generator → ℤ} {N : n.diagram.Generator → ℤ}
  (ht : HasTorsionChernClass X.orientation s)
  (hM : m.diagram.IsRelativeGrading (m.diagram.spinGenerators s) M)
  (hN : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) N)
include ht hM hN

/-- The matching of the generators of a vertex with those of its image is homogeneous. -/
theorem isHomotopicToHomogeneous_matchingMap (d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier)
    {a : m.diagram.Surface ≃ₜ n.diagram.Surface}
    (hT : IsTransport (X := { X with basepoint := p }) d m.diagram m.path n.diagram n.path a)
    (hc : IsEquivariantChainMap m.chainU m.chainDifferential n.chainU n.chainDifferential
      (matchingMap m n a)) :
    IsHomotopicToHomogeneous (levelDegree fun x : m.diagram.spinGenerators s => M x)
      (levelDegree fun y : n.diagram.spinGenerators s => N y) m.chainU m.chainDifferential
      n.chainU n.chainDifferential (matchingMap m n a) := by
  obtain ⟨hI, hh, hh', -⟩ := hT
  obtain ⟨E, hE, hEh⟩ := exists_diffeomorph_of_holomorphic a hh hh'
  obtain ⟨hl, hu⟩ := range_eq_of_isImageDiagram (X := X) (D := m.diagram) hI
  obtain ⟨k, hk⟩ := exists_shiftsBy (M := fun x : m.diagram.spinGenerators s => M x.1)
    (M' := fun y : n.diagram.spinGenerators s => N y.1)
    (c := pointCoefficient fun x y => Carries a x.1.1 y.1.1) fun x y i x' y' i' h₁ h₂ => by
      simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
        at h₁ h₂
      have h3 := sub_eq_of_diffeomorph ht ht E hE hI.1 (hEh ▸ hl) (hEh ▸ hu)
        (hEh ▸ hI.2.2.2.2.2.2) hM hN x.2 x'.2 y.2 y'.2 (hEh ▸ h₁.2) (hEh ▸ h₂.2)
      omega
  exact .of_isHomogeneous hc hk.isHomogeneous

/-- **The map that Heegaard moves induce is homotopic to a homogeneous one** for a torsion
structure. -/
theorem IsHeegaardFlip.isHomotopicToHomogeneous (h : IsHeegaardFlip m n φ) :
    IsHomotopicToHomogeneous (levelDegree fun x : m.diagram.spinGenerators s => M x)
      (levelDegree fun y : n.diagram.spinGenerators s => N y) m.chainU m.chainDifferential
      n.chainU n.chainDifferential φ := by
  obtain ⟨d, k, a, Φ, hd, ha, hΦ, e⟩ := h.exists_diffeomorphism
  obtain ⟨L, hL⟩ := FurtherNotions.RelativeGradings.exists_isRelativeGrading k.diagram
  exact .of_homotopic e ((isHomogeneousUpToHomotopy_of_isNaturalityMap ht hΦ (hL _) hN).comp
    (isHomotopicToHomogeneous_matchingMap ht hM (hL _) d.toDiffeomorph ha
      (isEquivariantChainMap_matchingMap (hd s) ha)))

end Degree

end FurtherNotions.KnotFloer

end
