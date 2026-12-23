import Canon.Lemmas.Braid.Homological.Transfer

/-!
# Maps of configuration spaces for two sets of marked points

A homeomorphism `φ` of the disc that fixes the boundary circle and carries the marked points `P`
to the marked points `Q` acts on unordered pairs of unmarked points. The proof that the
homological representation of the braid group is faithful calls this action
`Braid.IsPunctureMap.configMap`. The official notion `Braid.PairConfig.map` is the action of a
homeomorphism that preserves one set of marked points.

## Main results

* `Published3.Links.PunctureMap.configMap_eq_map`: for `Q = P` the two actions are equal.
* `Published3.Links.PunctureMap.configMap_configMap`: for two sets `P` and `Q`, going to `Q` by `φ`
  and back by `ψ` is the official action of `ψ * φ`.
* `Published3.Links.PunctureMap.configMap_mk`: the unordered pair `{x, y}` goes to `{φ x, φ y}`.
-/

open Metric

namespace Published3.Links.PunctureMap

variable {P Q : Finset (ball (0 : ℂ) 1)} {φ ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- The action on unordered pairs of a homeomorphism that carries the marked points `P` to
themselves, which is to say of a member of the group of the disc with marked points `P`, is the
official action of that member. -/
theorem configMap_eq_map (hφ : Braid.IsPunctureMap P P φ) :
    hφ.configMap = Braid.PairConfig.map P ⟨φ, hφ⟩ :=
  rfl

/-- If `φ` carries the marked points `P` to `Q` and `ψ` carries them back, then `ψ * φ` is a member
of the group of the disc with marked points `P`. -/
theorem mul_mem_discHomeoGroup (hψ : Braid.IsPunctureMap Q P ψ) (hφ : Braid.IsPunctureMap P Q φ) :
    ψ * φ ∈ Braid.discHomeoGroup P :=
  ⟨fun z hz => by rw [Homeomorph.mul_apply, hφ.1 z hz, hψ.1 z hz],
    fun z => (hψ.2 (φ z)).trans (hφ.2 z)⟩

/-- Let `φ` carry the marked points `P` to `Q` and let `ψ` carry them back. Then the action of `φ`
on unordered pairs, followed by that of `ψ`, is the official action of `ψ * φ`. -/
theorem configMap_configMap (hψ : Braid.IsPunctureMap Q P ψ) (hφ : Braid.IsPunctureMap P Q φ)
    (c : Braid.PairConfig P) :
    hψ.configMap (hφ.configMap c) =
      Braid.PairConfig.map P ⟨ψ * φ, mul_mem_discHomeoGroup hψ hφ⟩ c := by
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- A homeomorphism `φ` that carries the marked points `P` to `Q` maps the unordered pair `{x, y}`
to `{φ x, φ y}`. -/
theorem configMap_mk (hφ : Braid.IsPunctureMap P Q φ) {x y : closedBall (0 : ℂ) 1}
    (hx : (x : ℂ) ∉ Braid.punctures P) (hy : (y : ℂ) ∉ Braid.punctures P) (hxy : x ≠ y) :
    hφ.configMap (Braid.PairConfig.mk P x y hx hy hxy) =
      Braid.PairConfig.mk Q (φ x) (φ y) ((hφ.2 x).not.2 hx) ((hφ.2 y).not.2 hy)
        (φ.injective.ne hxy) :=
  rfl

end Published3.Links.PunctureMap
