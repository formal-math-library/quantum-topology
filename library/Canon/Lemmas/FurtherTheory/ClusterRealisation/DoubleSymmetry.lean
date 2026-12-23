import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck

/-!
# Symmetries of the relations of `D_q(𝔟)`

The relations are unchanged by the exchange of the `E i` with the `F i` and of the `K i` with the
`K' i`, and by the reversal of the numbering of the nodes.

## Main results

* `FurtherTheory.ClusterRealisation.lift_exchangeGen`: the relations after the exchange.
* `FurtherTheory.ClusterRealisation.lift_reverseGen`: the relations after the reversal.
* `FurtherTheory.ClusterRealisation.injective_exchangeGen`,
  `FurtherTheory.ClusterRealisation.injective_reverseGen`: an algebra map that has the values of an
  injective one on the permuted generators is injective.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra k A]

/-- The exchange of `E i` with `F i` and of `K i` with `K' i` on the names of generators. -/
def exchangeGen : BorelDouble.Gen n → BorelDouble.Gen n
  | .E i => .F i
  | .F i => .E i
  | .K i => .K' i
  | .Kinv i => .K'inv i
  | .K' i => .K i
  | .K'inv i => .Kinv i

/-- The exchange is an involution. -/
theorem exchangeGen_exchangeGen (x : BorelDouble.Gen n) : exchangeGen (exchangeGen x) = x := by
  cases x <;> rfl

/-- The reversal of the numbering of the nodes on the names of generators. -/
def reverseGen : BorelDouble.Gen n → BorelDouble.Gen n
  | .E i => .E i.rev
  | .F i => .F i.rev
  | .K i => .K i.rev
  | .Kinv i => .Kinv i.rev
  | .K' i => .K' i.rev
  | .K'inv i => .K'inv i.rev

/-- The reversal is an involution. -/
theorem reverseGen_reverseGen (x : BorelDouble.Gen n) : reverseGen (reverseGen x) = x := by
  cases x <;> simp [reverseGen]

/-- Values that satisfy the relations of `D_q(𝔟)` still do so after the exchange. -/
theorem lift_exchangeGen {g : BorelDouble.Gen n → A}
    (hg : ∀ ⦃x y⦄, BorelDouble.Rel k q n x y → FreeAlgebra.lift k g x = FreeAlgebra.lift k g y)
    ⦃x y : FreeAlgebra k (BorelDouble.Gen n)⦄ (h : BorelDouble.Rel k q n x y) :
    FreeAlgebra.lift k (g ∘ exchangeGen) x = FreeAlgebra.lift k (g ∘ exchangeGen) y := by
  cases h with
  | K_Kinv i => simpa [exchangeGen] using hg (.K'_K'inv i)
  | Kinv_K i => simpa [exchangeGen] using hg (.K'inv_K' i)
  | K'_K'inv i => simpa [exchangeGen] using hg (.K_Kinv i)
  | K'inv_K' i => simpa [exchangeGen] using hg (.Kinv_K i)
  | K_K i j => simpa [exchangeGen] using hg (.K'_K' i j)
  | K'_K' i j => simpa [exchangeGen] using hg (.K_K i j)
  | K_K' i j => simpa [exchangeGen] using (hg (.K_K' j i)).symm
  | K_E i j => simpa [exchangeGen] using hg (.K'_F i j)
  | K_F i j => simpa [exchangeGen] using hg (.K'_E i j)
  | K'_E i j => simpa [exchangeGen] using hg (.K_F i j)
  | K'_F i j => simpa [exchangeGen] using hg (.K_E i j)
  | E_F i => simpa [exchangeGen, ← smul_neg] using congrArg (- ·) (hg (.E_F i))
  | E_F_ne i j h => simpa [exchangeGen] using (hg (.E_F_ne j i h.symm)).symm
  | serre_E i j h => simpa [exchangeGen] using hg (.serre_F i j h)
  | serre_F i j h => simpa [exchangeGen] using hg (.serre_E i j h)
  | comm_E i j h => simpa [exchangeGen] using hg (.comm_F i j h)
  | comm_F i j h => simpa [exchangeGen] using hg (.comm_E i j h)

/-- Values that satisfy the relations of `D_q(𝔟)` still do so after the reversal. -/
theorem lift_reverseGen {g : BorelDouble.Gen n → A}
    (hg : ∀ ⦃x y⦄, BorelDouble.Rel k q n x y → FreeAlgebra.lift k g x = FreeAlgebra.lift k g y)
    ⦃x y : FreeAlgebra k (BorelDouble.Gen n)⦄ (h : BorelDouble.Rel k q n x y) :
    FreeAlgebra.lift k (g ∘ reverseGen) x = FreeAlgebra.lift k (g ∘ reverseGen) y := by
  cases h with
  | K_Kinv i => simpa [reverseGen] using hg (.K_Kinv i.rev)
  | Kinv_K i => simpa [reverseGen] using hg (.Kinv_K i.rev)
  | K'_K'inv i => simpa [reverseGen] using hg (.K'_K'inv i.rev)
  | K'inv_K' i => simpa [reverseGen] using hg (.K'inv_K' i.rev)
  | K_K i j => simpa [reverseGen] using hg (.K_K i.rev j.rev)
  | K'_K' i j => simpa [reverseGen] using hg (.K'_K' i.rev j.rev)
  | K_K' i j => simpa [reverseGen] using hg (.K_K' i.rev j.rev)
  | K_E i j => simpa [reverseGen, cartanA_rev] using hg (.K_E i.rev j.rev)
  | K_F i j => simpa [reverseGen, cartanA_rev] using hg (.K_F i.rev j.rev)
  | K'_E i j => simpa [reverseGen, cartanA_rev] using hg (.K'_E i.rev j.rev)
  | K'_F i j => simpa [reverseGen, cartanA_rev] using hg (.K'_F i.rev j.rev)
  | E_F i => simpa [reverseGen] using hg (.E_F i.rev)
  | E_F_ne i j h => simpa [reverseGen] using hg (.E_F_ne i.rev j.rev (by simpa using h))
  | serre_E i j h => simpa [reverseGen] using hg (.serre_E i.rev j.rev (by rwa [cartanA_rev]))
  | serre_F i j h => simpa [reverseGen] using hg (.serre_F i.rev j.rev (by rwa [cartanA_rev]))
  | comm_E i j h => simpa [reverseGen] using hg (.comm_E i.rev j.rev (by rwa [cartanA_rev]))
  | comm_F i j h => simpa [reverseGen] using hg (.comm_F i.rev j.rev (by rwa [cartanA_rev]))

/-- Algebra maps on `D_q(𝔟)` that agree on the generators are equal. -/
theorem borelDouble_hom_ext {f f' : BorelDouble k q n →ₐ[k] A}
    (h : ∀ x, f (BorelDouble.mk k q n (FreeAlgebra.ι k x)) =
      f' (BorelDouble.mk k q n (FreeAlgebra.ι k x))) : f = f' :=
  RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext h))

/-- The generators of `D_q(𝔟)` satisfy its relations. -/
theorem lift_mk_rel ⦃x y : FreeAlgebra k (BorelDouble.Gen n)⦄ (h : BorelDouble.Rel k q n x y) :
    FreeAlgebra.lift k (fun z => BorelDouble.mk k q n (FreeAlgebra.ι k z)) x =
      FreeAlgebra.lift k (fun z => BorelDouble.mk k q n (FreeAlgebra.ι k z)) y := by
  rw [show FreeAlgebra.lift k (fun z => BorelDouble.mk k q n (FreeAlgebra.ι k z)) =
    BorelDouble.mk k q n from FreeAlgebra.hom_ext (funext fun z => FreeAlgebra.lift_ι_apply _ z)]
  exact RingQuot.mkAlgHom_rel k h

/-- An algebra map that has the values of an injective one on generators permuted by an involution
which respects the relations is injective. -/
theorem injective_of_involution {σ : BorelDouble.Gen n → BorelDouble.Gen n} (hσ : ∀ x, σ (σ x) = x)
    (hs : ∀ ⦃x y⦄, BorelDouble.Rel k q n x y →
      FreeAlgebra.lift k ((fun z => BorelDouble.mk k q n (FreeAlgebra.ι k z)) ∘ σ) x =
        FreeAlgebra.lift k ((fun z => BorelDouble.mk k q n (FreeAlgebra.ι k z)) ∘ σ) y)
    {ι ι' : BorelDouble k q n →ₐ[k] A} (h : Function.Injective ι)
    (h' : ∀ x, ι' (BorelDouble.mk k q n (FreeAlgebra.ι k x)) =
      ι (BorelDouble.mk k q n (FreeAlgebra.ι k (σ x)))) :
    Function.Injective ι' := by
  let s : BorelDouble k q n →ₐ[k] BorelDouble k q n := RingQuot.liftAlgHom k ⟨_, hs⟩
  have hv : ∀ x, s (BorelDouble.mk k q n (FreeAlgebra.ι k x)) =
      BorelDouble.mk k q n (FreeAlgebra.ι k (σ x)) := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hs _).trans (FreeAlgebra.lift_ι_apply _ x)
  have hss : s.comp s = AlgHom.id k _ := borelDouble_hom_ext fun x => by
    rw [AlgHom.comp_apply, hv, hv, hσ, AlgHom.id_apply]
  have hι : ι' = ι.comp s := borelDouble_hom_ext fun x => by rw [h', AlgHom.comp_apply, hv]
  rw [hι]
  exact h.comp (Function.LeftInverse.injective (g := s) fun x => DFunLike.congr_fun hss x)

/-- The exchange of the values of an injective algebra map gives an injective one. -/
theorem injective_exchangeGen {ι ι' : BorelDouble k q n →ₐ[k] A} (h : Function.Injective ι)
    (h' : ∀ x, ι' (BorelDouble.mk k q n (FreeAlgebra.ι k x)) =
      ι (BorelDouble.mk k q n (FreeAlgebra.ι k (exchangeGen x)))) : Function.Injective ι' :=
  injective_of_involution exchangeGen_exchangeGen (lift_exchangeGen lift_mk_rel) h h'

/-- The reversal of the values of an injective algebra map gives an injective one. -/
theorem injective_reverseGen {ι ι' : BorelDouble k q n →ₐ[k] A} (h : Function.Injective ι)
    (h' : ∀ x, ι' (BorelDouble.mk k q n (FreeAlgebra.ι k x)) =
      ι (BorelDouble.mk k q n (FreeAlgebra.ι k (reverseGen x)))) : Function.Injective ι' :=
  injective_of_involution reverseGen_reverseGen (lift_reverseGen lift_mk_rel) h h'

end FurtherTheory.ClusterRealisation
