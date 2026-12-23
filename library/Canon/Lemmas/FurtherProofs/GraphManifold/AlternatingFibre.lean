/-
Nodes whose fibre alternates on the leaves of a foliation.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FacingLeaves
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAlternating
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeFunctions

/-!
# Nodes with alternating fibre

The fibre of a node alternates if it moves every leaf of a taut foliation in the universal cover to
a leaf that is not comparable with it.  Then the centraliser of the fibre has a homomorphism to the
integers whose kernel fixes two leaves that face each other.  Functions on the whole group that
change along half lines in this kernel cannot tell its ends apart.  At a node with a torus that
carries no solid torus there are functions that do, unless the other two tori carry solid tori around
which the fibre winds twice.

## Main results

* `GraphManifold.IsNodeGroup.eq_two_of_alternates`: the nodes with alternating fibre.
-/

namespace FurtherProofs.GraphManifold

universe u

open LeafOrder

variable {A : Fin 3 → Gluing} {c : Fin 3 → Option Code} {G : Type u} [Group G] {p : PantsGroup →* G}
  {E : Type*} [TopologicalSpace E] [MulAction G E] {L : Type u} [PartialOrder L] [IsLeafOrder L]
  {ρ : G →* (L ≃o L)} {ℓ : E → L}

/-- **Nodes with alternating fibre.**  If the fibre of a node alternates on the leaves and the torus
`i` carries no solid torus, then the other two tori carry solid tori, and the fibre winds twice
around the cores of both. -/
theorem IsNodeGroup.eq_two_of_alternates [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [ConnectedSpace E] [ContinuousConstSMul G E]
    [ProperlyDiscontinuousSMul G E] (hℓ : IsLeafAction ρ ℓ) (h : IsNodeGroup A c G p)
    (hc : IsReducedAt A c) (ha : Alternates (ρ (p (1, .ofAdd 1)))) {i : Fin 3}
    (hi : i ∉ solidSlots c) : ∀ j ≠ i, j ∈ solidSlots c ∧ |(A j).1 0 0| = 2 := by
  by_contra h2
  have ht (g : PantsGroup) : Commute g (1, .ofAdd 1) := Prod.ext (by simp) (mul_comm _ _)
  obtain ⟨φ, hφ, -, l, m, hlm, hK, hh⟩ :=
    exists_hom_of_alternates (ρ.comp p) ht ha (ℓ (Classical.arbitrary E))
  obtain ⟨x, y, γ, χ, hxy, hy, hχ, hv⟩ := h.exists_functions hc hi h2 hφ
  obtain ⟨ε, hε⟩ := hℓ.exists_sign hlm (h := p (1, .ofAdd 1))
    (by simpa only [MonoidHom.comp_apply, map_zpow] using hh) (c := fun k => p (x k))
    (d := fun k => p (y k)) (fun k => (ht _).map p) (fun k => hK _ (hxy k).1)
    (fun k => hK _ (hxy k).2) (fun k l n j m => hy k l n j m) hχ
  simpa using hε 0 1 (γ 0) (γ 1) _ _ (hv ε 0) (hv ε 1)

end FurtherProofs.GraphManifold
