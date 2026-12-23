/-
Automorphisms of the vectors of an external sum of orbibundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Pi
import Canon.Lemmas.GromovWitten.Orbibundle.Product

/-!
# Automorphisms in external sums

The automorphisms of a family of vectors, one over each factor of a product of orbifolds, are the
families of automorphisms.

## Main results

* `GromovWitten.Orbibundle.stabilizerCard_eq`: any coordinates of a vector give its automorphisms.
* `GromovWitten.Orbibundle.stabilizerCard_prod`, `GromovWitten.Orbibundle.stabilizerCard_pi`
-/

open StableMappingClass.Moduli

universe u

namespace GromovWitten.Orbibundle

variable {B : Type u} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w)

/-- Any coordinates of a vector in the chart at its point give its automorphisms. -/
theorem stabilizerCard_eq {x : E.Total} {y : Fin v → ℂ}
    (hy : (E.chartAt (E.proj x)).toFun (0, y) = x) : E.stabilizerCard x =
      Nat.card {γ : (chart (E.proj x)).G // (E.chartAt (E.proj x)).rep γ y = y} := by
  obtain ⟨γ, -, rfl⟩ := ((E.chartAt (E.proj x)).eq_iff 0 (E.chartAt _).zero_mem 0
    (E.chartAt _).zero_mem (E.exists_eq x).choose y).1 ((E.exists_eq x).choose_spec.trans hy.symm)
  have h (a b : (chart (E.proj x)).G) (z) : (E.chartAt (E.proj x)).rep (a * b) z =
      (E.chartAt (E.proj x)).rep a ((E.chartAt (E.proj x)).rep b z) := by
    rw [map_mul]
    rfl
  refine Nat.card_congr ((MulAut.conj γ).toEquiv.subtypeEquiv fun δ => ?_)
  change _ ↔ (E.chartAt (E.proj x)).rep (γ * δ * γ⁻¹) _ = _
  rw [← h, inv_mul_cancel_right, h]
  exact ((E.chartAt (E.proj x)).rep γ).injective.eq_iff.symm

/-- The automorphisms of a pair of vectors are the pairs of automorphisms. -/
theorem stabilizerCard_prod {B' : Type u} [TopologicalSpace B'] {D' v' : ℕ}
    {chart' : B' → OrbifoldChart D' B'} {w' : Fin v' → ℕ} (E' : Orbibundle chart' w')
    (x : (E.prod E').Total) :
    (E.prod E').stabilizerCard x = E.stabilizerCard x.1 * E'.stabilizerCard x.2 := by
  obtain ⟨y, hy⟩ := (E.prod E').exists_eq x
  have h := congrArg (fun u => (E.chartAt (E.proj x.1)).toFun (u, (splitCoord v v' y).1))
    (congrArg Prod.fst (map_zero (splitCoord D D')))
  have h' := congrArg (fun u => (E'.chartAt (E'.proj x.2)).toFun (u, (splitCoord v v' y).2))
    (congrArg Prod.snd (map_zero (splitCoord D D')))
  rw [(E.prod E').stabilizerCard_eq hy, E.stabilizerCard_eq (h.symm.trans (congrArg Prod.fst hy)),
    E'.stabilizerCard_eq (h'.symm.trans (congrArg Prod.snd hy)), ← Nat.card_prod]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun γ => ?_)
    Equiv.subtypeProdEquivProd)
  exact (ContinuousLinearEquiv.symm_apply_eq _).trans Prod.ext_iff

/-- The automorphisms of a family of vectors are the families of automorphisms. -/
theorem stabilizerCard_pi {N : ℕ} {D r : Fin N → ℕ} {B : Fin N → Type u}
    [∀ i, TopologicalSpace (B i)] {chart : ∀ i, B i → OrbifoldChart (D i) (B i)}
    {w : ∀ i, Fin (r i) → ℕ} (E : ∀ i, Orbibundle (chart i) (w i)) (x : (pi E).Total) :
    (pi E).stabilizerCard x = ∏ i, (E i).stabilizerCard (x i) := by
  obtain ⟨y, hy⟩ := (pi E).exists_eq x
  have h (i) := congrArg (fun u => ((E i).chartAt ((E i).proj (x i))).toFun (u, piCoord r y i))
    (congrFun (map_zero (piCoord D)) i)
  rw [(pi E).stabilizerCard_eq hy]
  simp only [(E _).stabilizerCard_eq ((h _).symm.trans (congrFun hy _))]
  rw [← Nat.card_pi]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun γ => ?_)
    (Equiv.subtypePiEquivPi (p := fun i γ =>
      ((E i).chartAt ((E i).proj (x i))).rep γ (piCoord r y i) = piCoord r y i)))
  exact (ContinuousLinearEquiv.symm_apply_eq _).trans funext_iff

end GromovWitten.Orbibundle
