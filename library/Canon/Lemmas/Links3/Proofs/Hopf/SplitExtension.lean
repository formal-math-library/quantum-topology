import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.GroupSmash
import Canon.Lemmas.Links3.Proofs.Hopf.SmashProduct
import Canon.Published3.Hopf.SplitExtension

/-!
# Group algebras of split extensions

The proof of finite generation presents the group algebra of a split extension of a finite group `Q`
by `N` as a smash product. It takes any maps `N → N` that describe the conjugation with elements of
`Q`; they are an action of `Q` on `N` by automorphisms, and for this action the official smash
product is the same one.

## Main result

* `Published3.Links.SmashProduct.exists_ofSplit_eq`
-/

universe u

open GarsideBaxter.FiniteGeneration

namespace Published3.Links.SmashProduct

variable {k N G Q : Type u} [Field k] [Group N] [Group G] [Group Q] [Fintype Q]

/-- **Group algebras of split extensions.** The smash product that the proofs attach to a split
extension of a finite group, with maps `α q` describing the conjugation by `q`, is the official one
for an action `φ` of the group by automorphisms, where `φ q` is the map `α q`. -/
theorem exists_ofSplit_eq (i : N →* G) (s : Q →* G) (α : Q → (N →* N))
    (hα : ∀ q n, s q * i n = i (α q n) * s q)
    (hbij : Function.Bijective fun p : N × Q => i p.1 * s p.2) :
    ∃ (φ : Q →* MulAut N) (h : ∀ q n, s q * i n = i (φ q n) * s q)
      (hb : Function.Bijective fun p : Q × N => i p.2 * s p.1), (∀ q n, φ q n = α q n) ∧
        equiv (.ofSplit i s α hα hbij) = Published3.SmashProduct.ofSplit k φ i s h hb := by
  have hi : Function.Injective i := fun m n h => by
    have := @hbij.1 (m, 1) (n, 1) (by simp [h])
    exact congrArg Prod.fst this
  have h1 (n : N) : α 1 n = n := hi (by simpa using (hα 1 n).symm)
  have h2 (p q : Q) (n : N) : α (p * q) n = α p (α q n) := hi <| by
    have := hα (p * q) n
    rw [map_mul, mul_assoc, hα q, ← mul_assoc, hα p, mul_assoc] at this
    exact (mul_right_cancel this).symm
  let φ : Q →* MulAut N :=
    { toFun q :=
        { toFun := α q
          invFun := α q⁻¹
          left_inv := fun n => by rw [← h2, inv_mul_cancel, h1]
          right_inv := fun n => by rw [← h2, mul_inv_cancel, h1]
          map_mul' := map_mul _ }
      map_one' := MulEquiv.ext h1
      map_mul' := fun p q => MulEquiv.ext (h2 p q) }
  exact ⟨φ, hα, hbij.comp (Equiv.prodComm Q N).bijective, fun _ _ => rfl, rfl⟩

end Published3.Links.SmashProduct
