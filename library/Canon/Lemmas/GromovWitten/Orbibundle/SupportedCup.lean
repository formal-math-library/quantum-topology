/-
Products of relative cocycles of two pairs.
-/
import Canon.AlgebraicTopology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.CrossEvaluation
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Supported

/-!
# Products of relative cocycles

The cup product of a cocycle that vanishes on `S` and one that vanishes on `T` is, up to the
coboundary of a cochain that vanishes on both, a cocycle that vanishes on the union.  This is the
relative product of their classes.

## Main definitions

* `GromovWitten.IsCup`: a cocycle of the relative product.

## Main results

* `GromovWitten.exists_isCup`, `GromovWitten.IsCup.sub_mem`: existence and uniqueness.
* `GromovWitten.IsCup.mul`: products with even classes of the space.
-/

open AlgebraicTopology Set

noncomputable section

namespace GromovWitten

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S T U : Set X} {p q k l N : ℕ}
  {φ φ' : singularCochain X ℂ p} {ψ ψ' : singularCochain X ℂ q} {χ χ' : singularCochain X ℂ N}

/-- The relative class of `χ` is **the product** of those of `φ` and `ψ`. -/
def IsCup (S T : Set X) (φ : singularCochain X ℂ p) (ψ : singularCochain X ℂ q)
    (χ : singularCochain X ℂ N) : Prop :=
  χ - cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ ∈ triadCoboundaries ℂ X ℂ S T N

/-- Pull-backs around a commutative square. -/
theorem singularCochainMap_comm {X' Z : Type} [TopologicalSpace X'] [TopologicalSpace Z]
    {f : C(Z, X)} {g : C(X, Y)} {f' : C(Z, X')} {g' : C(X', Y)} (h : g.comp f = g'.comp f')
    (φ : singularCochain Y ℂ N) : singularCochainMap ℂ ℂ N f (singularCochainMap ℂ ℂ N g φ) =
      singularCochainMap ℂ ℂ N f' (singularCochainMap ℂ ℂ N g' φ) := by
  have h1 := congrArg (fun p => singularCochainMap ℂ ℂ N p φ) h
  rwa [singularCochainMap_comp, singularCochainMap_comp] at h1

/-- Relative cocycles pull back to relative cocycles. -/
theorem map_mem_relativeCocycles {f : C(Y, X)} {S' : Set Y} (hf : MapsTo f S' S)
    (hφ : φ ∈ relativeCocycles ℂ X ℂ S p) :
    singularCochainMap ℂ ℂ p f φ ∈ relativeCocycles ℂ Y ℂ S' p :=
  (relativeCocycleMap ℂ ℂ p f hf ⟨φ, hφ⟩).2

/-- The product of a relative coboundary and a relative cocycle. -/
theorem cup_mem_triadCoboundaries_left (hφ : φ ∈ relativeCoboundaries ℂ X ℂ S p)
    (hψ : ψ ∈ relativeCocycles ℂ X ℂ T q) (hN : p + q = N) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ ∈ triadCoboundaries ℂ X ℂ S T N := by
  subst hN
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul ℂ ℂ) hφ hψ
  refine mem_triadCoboundaries_iff.2 ⟨θ, hθ, Eq.trans ?_ h⟩
  clear h hθ
  revert θ
  generalize p + q = N
  intro θ
  cases N <;> rfl

/-- The product of a relative cocycle and a relative coboundary. -/
theorem cup_mem_triadCoboundaries_right (hφ : φ ∈ relativeCocycles ℂ X ℂ S p)
    (hψ : ψ ∈ relativeCoboundaries ℂ X ℂ T q) (hN : p + q = N) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ ∈ triadCoboundaries ℂ X ℂ S T N := by
  subst hN
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_right (LinearMap.mul ℂ ℂ) hφ hψ
  refine mem_triadCoboundaries_iff.2 ⟨θ, hθ, Eq.trans ?_ h⟩
  clear h hθ
  revert θ
  generalize p + q = N
  intro θ
  cases N <;> rfl

/-- The product with a cocycle of the space. -/
theorem cup_mem_triadCoboundaries (hφ : φ ∈ singularCocyclesB ℂ X ℂ p)
    (hψ : ψ ∈ triadCoboundaries ℂ X ℂ S T q) (hN : p + q = N) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ ∈ triadCoboundaries ℂ X ℂ S T N := by
  subst hN
  cases q with
  | zero =>
    rw [show ψ = 0 from hψ, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨η, hη, rfl⟩ := hψ
    refine ⟨(-1 : ℤ) ^ p • cochainCupAux (LinearMap.mul ℂ ℂ) p q (p + q) φ η,
      Submodule.smul_of_tower_mem _ _ ⟨cochainCup_mem_relativeCochains_right _ p φ hη.1,
        cochainCup_mem_relativeCochains_right _ p φ hη.2⟩, ?_⟩
    rw [map_zsmul]
    refine (congrArg ((-1 : ℤ) ^ p • ·) (singularCoboundary_cochainCupAux ..)).trans ?_
    change (-1 : ℤ) ^ p • (_ + (-1 : ℤ) ^ p • _) = _
    rw [mem_singularCocycles_iff.1 hφ, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    rfl

/-- The coboundaries for a pair of equal sets. -/
theorem triadCoboundaries_self (S : Set X) : ∀ n : ℕ,
    triadCoboundaries ℂ X ℂ S S n = relativeCoboundaries ℂ X ℂ S n
  | 0 => rfl
  | _ + 1 => congrArg (Submodule.map _) (inf_idem _)

/-- The product of a cocycle of the space and a relative coboundary. -/
theorem cup_mem_relativeCoboundaries (hφ : φ ∈ singularCocyclesB ℂ X ℂ p)
    (hψ : ψ ∈ relativeCoboundaries ℂ X ℂ S q) (hN : p + q = N) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ ∈ relativeCoboundaries ℂ X ℂ S N := by
  rw [← triadCoboundaries_self] at hψ ⊢
  exact cup_mem_triadCoboundaries hφ hψ hN

/-- The product of a cocycle of the space and a relative cocycle. -/
theorem cup_mem_relativeCocycles (hφ : φ ∈ singularCocyclesB ℂ X ℂ p)
    (hψ : ψ ∈ relativeCocycles ℂ X ℂ S q) (hN : p + q = N) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ ∈ relativeCocycles ℂ X ℂ S N := by
  subst hN
  exact ⟨cochainCup_mem_relativeCochains_right _ p φ hψ.1,
    cochainCup_mem_singularCocycles _ hφ hψ.2⟩

/-- **The relative product exists.** -/
theorem exists_isCup (hS : IsOpen S) (hT : IsOpen T) (hU : S ∪ T = U)
    (hφ : φ ∈ relativeCocycles ℂ X ℂ S p) (hψ : ψ ∈ relativeCocycles ℂ X ℂ T q) (hN : p + q = N) :
    ∃ χ ∈ relativeCocycles ℂ X ℂ U N, IsCup S T φ ψ χ := by
  subst hN hU
  obtain ⟨χ, hχ, θ, hθ, h⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo
    (isOpen_preimage_val_of_isOpen hS _) (isOpen_preimage_val_of_isOpen hT _)
    (cochainCup_mem_relativeCochains_inf (LinearMap.mul ℂ ℂ) hφ.1 hψ.1)
    (cochainCup_mem_singularCocycles (LinearMap.mul ℂ ℂ) hφ.2 hψ.2)
  refine ⟨χ, hχ, mem_triadCoboundaries_iff.2 ⟨θ, hθ, Eq.trans ?_ h⟩⟩
  clear h hθ
  revert θ
  generalize p + q = N
  intro θ
  cases N <;> rfl

namespace IsCup

/-- **The relative product is unique.** -/
theorem sub_mem (h : IsCup S T φ ψ χ) (h' : IsCup S T φ ψ χ') (hS : IsOpen S) (hT : IsOpen T)
    (hU : S ∪ T = U) (hχ : χ ∈ relativeCochains ℂ X ℂ U N) (hχ' : χ' ∈ relativeCochains ℂ X ℂ U N) :
    χ - χ' ∈ relativeCoboundaries ℂ X ℂ U N := by
  subst hU
  have h1 := Submodule.sub_mem _ h h'
  rw [sub_sub_sub_cancel_right] at h1
  obtain ⟨θ, hθ, h2⟩ := mem_triadCoboundaries_iff.1 h1
  exact mem_relativeCoboundaries_union_of_coboundaryTo (isOpen_preimage_val_of_isOpen hS _)
    (isOpen_preimage_val_of_isOpen hT _) (Submodule.sub_mem _ hχ hχ') hθ
    (Eq.trans (by cases N <;> rfl) h2)

/-- The product depends only on the classes of the factors. -/
theorem congr (h : IsCup S T φ ψ χ) (hφ : φ - φ' ∈ relativeCoboundaries ℂ X ℂ S p)
    (hψ : ψ - ψ' ∈ relativeCoboundaries ℂ X ℂ T q) (hφ' : φ' ∈ relativeCocycles ℂ X ℂ S p)
    (hψ' : ψ ∈ relativeCocycles ℂ X ℂ T q) (hN : p + q = N) : IsCup S T φ' ψ' χ := by
  have h1 := Submodule.add_mem _ h (Submodule.add_mem _ (cup_mem_triadCoboundaries_left hφ hψ' hN)
    (cup_mem_triadCoboundaries_right hφ' hψ hN))
  rw [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel, sub_add_sub_cancel] at h1
  exact h1

/-- The product depends only on its class. -/
theorem congr_right (h : IsCup S T φ ψ χ) (hχ : χ - χ' ∈ relativeCoboundaries ℂ X ℂ U N)
    (hS : S ⊆ U) (hT : T ⊆ U) : IsCup S T φ ψ χ' := by
  have h1 : χ - χ' ∈ triadCoboundaries ℂ X ℂ S T N := by
    cases N with
    | zero => exact hχ
    | succ n => exact Submodule.map_mono (le_inf (relativeCochains_le_of_subset hS n)
        (relativeCochains_le_of_subset hT n)) hχ
  have h2 := Submodule.sub_mem _ h h1
  rwa [sub_sub_sub_cancel_left] at h2

/-- The product is natural. -/
theorem map (h : IsCup S T φ ψ χ) (f : C(Y, X)) {S' T' : Set Y} (hS : MapsTo f S' S)
    (hT : MapsTo f T' T) : IsCup S' T' (singularCochainMap ℂ ℂ p f φ)
      (singularCochainMap ℂ ℂ q f ψ) (singularCochainMap ℂ ℂ N f χ) := by
  have h1 : singularCochainMap ℂ ℂ N f (χ - cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ) ∈
      triadCoboundaries ℂ Y ℂ S' T' N := by
    cases N with
    | zero =>
      rw [show _ = (0 : singularCochain X ℂ 0) from h, map_zero]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨η, hη, h2⟩ := h
      exact ⟨singularCochainMap ℂ ℂ n f η,
        ⟨singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ n f hS hη.1,
          singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ n f hT hη.2⟩,
        (singularCochainMap_singularCoboundary ..).symm.trans (congrArg _ h2)⟩
  rwa [map_sub, singularCochainMap_cochainCupAux] at h1

/-- **Products with classes of the space** of even degree. -/
theorem mul (h : IsCup S T φ ψ χ) (hφ : φ ∈ relativeCocycles ℂ X ℂ S p)
    (hψ : ψ ∈ relativeCocycles ℂ X ℂ T q) {c : singularCochain X ℂ k} {d : singularCochain X ℂ l}
    (hc : c ∈ singularCocyclesB ℂ X ℂ k) (hd : d ∈ singularCocyclesB ℂ X ℂ l) (hl : Even l)
    (hN : p + q = N) {p' q' m M : ℕ} (hp : k + p = p') (hq : l + q = q') (hm : k + l = m)
    (hM : m + N = M) : IsCup S T (cochainCupAux (LinearMap.mul ℂ ℂ) k p p' c φ)
      (cochainCupAux (LinearMap.mul ℂ ℂ) l q q' d ψ)
      (cochainCupAux (LinearMap.mul ℂ ℂ) m N M
        (cochainCupAux (LinearMap.mul ℂ ℂ) k l m c d) χ) := by
  subst hp hq hm
  have hcd : cochainCupAux (LinearMap.mul ℂ ℂ) k l (k + l) c d ∈ singularCocyclesB ℂ X ℂ (k + l) :=
    cochainCup_mem_singularCocycles (LinearMap.mul ℂ ℂ) hc hd
  have h1 := cup_mem_triadCoboundaries hcd h hM
  have h2 := StableMappingClass.cochainCupAux_sub_mem_relativeCoboundaries_of_left
    (LinearMap.mul ℂ ℂ) hφ hd
  rw [(hl.mul_left p).neg_one_pow, one_smul, show (LinearMap.mul ℂ ℂ).flip = LinearMap.mul ℂ ℂ from
    LinearMap.ext₂ fun a b => mul_comm b a] at h2
  have h3 := Submodule.sub_mem _ h1 (cup_mem_triadCoboundaries (N := M) hc
    (cup_mem_triadCoboundaries_left (N := p + l + q) h2 hψ rfl) (by omega))
  have e1 := (cochainCupAux_mul_assoc rfl (by omega) (by omega) c d
    (cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ) (N := M) (l := p + l + q)).trans (congrArg _
      (cochainCupAux_mul_assoc (k := p + l) (by omega) hN (by omega) d φ ψ).symm)
  have e2 := (cochainCupAux_mul_assoc rfl (by omega) (by omega) c φ
    (cochainCupAux (LinearMap.mul ℂ ℂ) l q (l + q) d ψ) (N := M) (l := p + l + q)).trans (congrArg _
      (cochainCupAux_mul_assoc rfl rfl (by omega) φ d ψ).symm)
  rw [map_sub, map_sub, LinearMap.sub_apply, map_sub, e1, sub_sub_sub_cancel_right] at h3
  rwa [IsCup, e2]

end IsCup

end GromovWitten
