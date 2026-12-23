/-
Group algebras of split extensions as smash products.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Coinduction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.SmashData
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Group algebras of split extensions

If a finite group `G` is the product of the images of injective homomorphisms `i : N → G` and
`s : Q → G`, the second normalising the first, then `k[G]` is the smash product `k[N] # kQ`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.SmashData.ofSplit`: the smash data of a split extension.
* `GarsideBaxter.FiniteGeneration.SmashData.prod`,
  `GarsideBaxter.FiniteGeneration.SmashData.wreath`: direct and regular wreath products.

## Main results

* `GarsideBaxter.FiniteGeneration.HasFiniteCohomology.monoidAlgebra_of_injective`: finite
  cohomology passes to subgroups, and along isomorphisms.
-/

noncomputable section

universe u

open scoped RegularWreathProduct

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k]

/-- Finite cohomology of the group algebra passes to subgroups. -/
theorem HasFiniteCohomology.monoidAlgebra_of_injective {G G' : Type u} [Group G] [Group G']
    [Finite G'] (f : G →* G') (hf : Function.Injective f)
    (h : HasFiniteCohomology k (MonoidAlgebra k G')) :
    HasFiniteCohomology k (MonoidAlgebra k G) := by
  have : Finite G := Finite.of_injective f hf
  exact h.of_injective (MonoidAlgebra.mapDomainBialgHom k f)
    (MonoidAlgebra.mapDomain_injective hf)

/-- Finite cohomology of the group algebra is invariant under isomorphisms. -/
theorem HasFiniteCohomology.monoidAlgebra_of_mulEquiv {G G' : Type u} [Group G] [Group G']
    [Finite G'] (e : G ≃* G') (h : HasFiniteCohomology k (MonoidAlgebra k G')) :
    HasFiniteCohomology k (MonoidAlgebra k G) :=
  h.monoidAlgebra_of_injective e.toMonoidHom e.injective

variable {N G Q : Type u} [Group N] [Group G] [Group Q] [Fintype Q]

/-- The smash data of a split extension. -/
def SmashData.ofSplit (i : N →* G) (s : Q →* G) (α : Q → (N →* N))
    (hα : ∀ q n, s q * i n = i (α q n) * s q)
    (hbij : Function.Bijective fun p : N × Q => i p.1 * s p.2) :
    SmashData k (MonoidAlgebra k N) (MonoidAlgebra k G) Q where
  incl := MonoidAlgebra.mapDomainBialgHom k i
  point := (MonoidAlgebra.of k G).comp s
  isGroupLikeElem_point q := MonoidAlgebra.isGroupLikeElem_of (s q)
  act q := MonoidAlgebra.mapDomainBialgHom k (α q)
  point_mul_incl q a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | single n r => simp [hα]
  bijective := by
    classical
    refine ⟨fun f f' h => ?_, fun x => ?_⟩
    · have coeff : ∀ (y : MonoidAlgebra k N) (q q₀ : Q) (n₀ : N),
          (MonoidAlgebra.mapDomainBialgHom k i y * MonoidAlgebra.of k G (s q)).coeff
              (i n₀ * s q₀) = if q = q₀ then y.coeff n₀ else 0 := by
        intro y q q₀ n₀
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
          split <;> simp
        | single n r =>
          have key : i n * s q = i n₀ * s q₀ ↔ n = n₀ ∧ q = q₀ :=
            ⟨fun e => Prod.mk.inj (hbij.1 (a₁ := (n, q)) (a₂ := (n₀, q₀)) e), fun e => by
              rw [e.1, e.2]⟩
          simp only [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.of_apply,
            MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, key]
          split_ifs <;> simp_all
      funext q₀
      ext n₀
      have hc := congrArg (fun z : MonoidAlgebra k G => z.coeff (i n₀ * s q₀)) h
      simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidHom.comp_apply, coeff,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc
      exact hc
    · induction x using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨a, rfl⟩ := ha
        obtain ⟨b, rfl⟩ := hb
        exact ⟨a + b, by simp [add_mul, Finset.sum_add_distrib]⟩
      | single g r =>
        obtain ⟨⟨n, q⟩, rfl⟩ := hbij.2 g
        refine ⟨Pi.single q (MonoidAlgebra.single n r), ?_⟩
        show ∑ q', _ = _
        rw [Finset.sum_eq_single q (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
          (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same]
        simp

variable (k) in
/-- The smash data of a direct product. -/
def SmashData.prod (N Q : Type u) [Group N] [Group Q] [Fintype Q] :
    SmashData k (MonoidAlgebra k N) (MonoidAlgebra k (N × Q)) Q :=
  .ofSplit (MonoidHom.inl N Q) (MonoidHom.inr N Q) (fun _ => MonoidHom.id N)
    (fun q n => by simp) (by
      convert Function.bijective_id using 1
      funext p
      simp)

/-- The base group of a regular wreath product. -/
def wreathBase (D Q : Type u) [Group D] [Group Q] : (Q → D) →* D ≀ᵣ Q where
  toFun v := ⟨v, 1⟩
  map_one' := rfl
  map_mul' v w := by
    ext
    · simp
    · simp

variable (k) in
/-- The smash data of a regular wreath product. -/
def SmashData.wreath (D Q : Type u) [Group D] [Group Q] [Fintype Q] :
    SmashData k (MonoidAlgebra k (Q → D)) (MonoidAlgebra k (D ≀ᵣ Q)) Q :=
  .ofSplit (wreathBase D Q) RegularWreathProduct.inl
    (fun q =>
      { toFun := fun v x => v (q⁻¹ * x)
        map_one' := rfl
        map_mul' := fun _ _ => rfl })
    (fun q v => by
      ext
      · simp [wreathBase]
      · simp [wreathBase])
    (by
      convert (RegularWreathProduct.equivProd D Q).symm.bijective using 1
      funext p
      ext
      · simp [wreathBase, RegularWreathProduct.equivProd]
      · simp [wreathBase, RegularWreathProduct.equivProd])

end GarsideBaxter.FiniteGeneration

end
