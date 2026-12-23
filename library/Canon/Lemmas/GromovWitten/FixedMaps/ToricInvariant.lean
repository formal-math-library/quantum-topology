/-
The descendant invariants of the resolved conifold as integrals over the fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.OpenIntegral
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ToricInvariant

/-!
# Descendant invariants of the resolved conifold as integrals over the fixed maps

Let `F` be the space of the stable maps to the resolved conifold that a circle fixes.  At the
weights of the circle, the equivariant descendant invariants are the integrals over the virtual
class of `F` of the cotangent line classes and the pullbacks along the evaluation maps, divided by
the Euler class of the virtual normal bundle of `F`.

## Main result

* `GromovWitten.FixedMaps.hasValue_descendantInvariant_integral`
-/

open FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

/-- **Virtual localisation for the resolved conifold**: at the weights of the circle, the
equivariant descendant invariant `⟨τ_(a₁)(δ₁) ⋯ τ_(aₙ)(δₙ)⟩_(g,d)` is the integral of
`∏ ψ_k^(a_k) ev_k^* γ_k` over the virtual class of the space of the stable maps of genus `g` and
degree `d` that the circle fixes, over the Euler class of the virtual normal bundle of this space.
Here `γ` is the value of `δ`. -/
theorem hasValue_descendantInvariant_integral {P Q g d n : ℕ} (hP : 0 < P) (hQ : 0 < Q) {v : ℂ}
    (hv : v ≠ 0) (hgd : 0 < d ∨ 2 < 2 * g + n) (a : Fin n → ℕ) {γ : Fin n → Fin 2 → ℂ}
    {δ : Fin n → Fin resolvedConifold.numTriangles → EquivariantField}
    (hδ : ∀ k i, HasValue (circlePoint P Q v) (δ k (triangle i)) (γ k i)) :
    HasValue (circlePoint P Q v) (resolvedConifold.descendantInvariant g (conifoldClass d) a δ)
      (@FixedSpace.integral g 0 n d
        (FixedSpace.virtualClass (-(P + Q) * v) (braneWeights P Q v) *
          Ring.inverse (FixedSpace.normalClass ![] (-(P + Q) * v) (braneWeights P Q v)) *
          (List.ofFn fun k =>
            FixedSpace.psi (-(P + Q) * v) k ^ a k * FixedSpace.ev k (γ k)).prod)) := by
  obtain ⟨L, hL, hn, hk⟩ : ∃ L : List (ℕ × (Fin 2 → ℂ)), List.ofFn (fun k => (a k, γ k)) = L ∧
      ∃ hn : L.length = n, ∀ k, (a k, γ k) = L.get (k.cast hn.symm) :=
    ⟨_, rfl, List.length_ofFn, fun k => by simp⟩
  have h1 := fixedIntegral_eq_integral_virtualClass (g := g) (d := d) hP hQ hv (μ := ![])
    (fun i => i.elim0) a γ (by simpa using hgd)
  rw [hL, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Subsingleton.elim (fun i => v / ((![] i : ℕ) : ℂ)) ![]] at h1
  clear hL
  subst hn
  have h2 (i) (j) : HasValue (circlePoint P Q v) (δ i (triangle j)) ((L.get i).2 j) :=
    congrFun (congrArg Prod.snd (hk i)) j ▸ hδ i j
  obtain rfl : a = fun i => (L.get i).1 := funext fun i => congrArg Prod.fst (hk i)
  exact (congrArg (HasValue _ _) h1).mp (hasValue_descendantInvariant hP hQ hv g d h2)

end GromovWitten.FixedMaps
