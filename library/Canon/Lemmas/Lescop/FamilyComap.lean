/-
Potential families of parts of a link.
-/
import Canon.Lemmas.Lescop.PotentialFamily
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Renumbering the components of a potential family

An injection of index types carries exponential sums to exponential sums without change to
Lescop's `ζ`, and a potential family of a link gives one of each part of it, numbered at will.

## Main results

* `Lescop.linkZeta_mapDomain_comp`, `Lescop.linkZeta_mapDomain_extend`
* `Lescop.PotentialFamily.exists_comap`
-/

noncomputable section

open AddMonoidAlgebra Finset Function

namespace Lescop

variable {ι κ : Type*} (g : κ ↪ ι)

/-- Composing the exponents with a map, as a homomorphism. -/
def compExponent (g : κ → ι) : (ι → ℚ) →+ (κ → ℚ) :=
  AddMonoidHom.mk' (fun v => v ∘ g) fun _ _ => rfl

@[simp]
theorem compExponent_apply (g : κ → ι) (v : ι → ℚ) : compExponent g v = v ∘ g :=
  rfl

/-- The change of exponents `f` does not change the coefficient when it does not change the
products of powers. -/
theorem expCoeff_mapDomain [Fintype ι] [Fintype κ] {f : (ι → ℚ) → (κ → ℚ)} {α : κ → ℕ}
    {β : ι → ℕ} (h : ∀ v, ∏ i, f v i ^ α i / ((α i).factorial : ℚ) =
      ∏ j, v j ^ β j / ((β j).factorial : ℚ)) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    expCoeff (mapDomain f p) α = expCoeff p β := by
  simp only [expCoeff, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
  rw [Finsupp.sum_mapDomain_index (by simp) fun v a b => by push_cast; ring]
  exact Finsupp.sum_congr fun v _ => by rw [h]

/-- The products of powers over a set are those over its image. -/
theorem prod_pow_indicator [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (J : Finset κ)
    (k : ℕ) (v : ι → ℚ) (w : κ → ℚ) (h : ∀ i, w i = v (g i)) :
    ∏ i, w i ^ (if i ∈ J then k else 0) / ((if i ∈ J then k else 0).factorial : ℚ) =
      ∏ j, v j ^ (if j ∈ J.map g then k else 0) /
        ((if j ∈ J.map g then k else 0).factorial : ℚ) := by
  refine Fintype.prod_of_injective g g.injective _ _ (fun j hj => ?_) fun i => ?_
  · have : j ∉ J.map g := fun hm => hj (by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hm
      exact ⟨i, rfl⟩)
    simp [this]
  · simp only [h, mem_map']

/-- Composing with an injection does not change `ζ`. -/
theorem linkZeta_mapDomain_comp [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (J : Finset κ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    linkZeta J (mapDomain (compExponent g) p) = linkZeta (J.map g) p := by
  unfold linkZeta
  rw [card_map,
    expCoeff_mapDomain (f := compExponent g)
      (fun v => prod_pow_indicator g J 2 v _ fun i => rfl) p,
    expCoeff_mapDomain (f := compExponent g)
      (fun v => prod_pow_indicator g J 1 v _ fun i => rfl) p]

/-- Extending by zero along an injection does not change `ζ`. -/
theorem linkZeta_mapDomain_extend [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (J : Finset κ) (p : AddMonoidAlgebra ℤ (κ → ℚ)) :
    linkZeta (J.map g) (mapDomain (fun v => extend g v 0) p) = linkZeta J p := by
  unfold linkZeta
  rw [card_map,
    expCoeff_mapDomain (fun v => (prod_pow_indicator g J 2 (extend g v 0) v fun i =>
      (g.injective.extend_apply v 0 i).symm).symm) p,
    expCoeff_mapDomain (fun v => (prod_pow_indicator g J 1 (extend g v 0) v fun i =>
      (g.injective.extend_apply v 0 i).symm).symm) p]

variable [DecidableEq ι] [DecidableEq κ]

/-- Composing the exponents commutes with setting a variable to zero. -/
theorem mapDomain_compExponent_setZero (k : κ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    mapDomain (compExponent g) (setZero (g k) p) = setZero k (mapDomain (compExponent g) p) := by
  simp only [setZero, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    ← Finsupp.mapDomain_comp]
  exact congrArg (fun f => AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain f p.coeff))
    (funext fun v => update_comp_eq_of_injective v g.injective k 0)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Composing the exponents in a bracket. -/
theorem mapDomain_compExponent_bracket (v : ι → ℚ) :
    mapDomain (compExponent g) (bracket v) = bracket (v ∘ g) := by
  rw [bracket, bracket, ← mapDomainRingHom_apply ℤ (compExponent g), map_sub,
    mapDomainRingHom_apply, mapDomainRingHom_apply, mapDomain_single, mapDomain_single]
  rfl

/-- Composing the exponents in a denominator. -/
theorem mapDomain_compExponent_denominator (J : Finset κ) :
    mapDomain (compExponent g) (denominator (J.map g)) = denominator J := by
  rw [denominator, denominator, card_map]
  split_ifs
  · rw [mapDomain_compExponent_bracket]
    exact congrArg bracket (funext fun i => by simp [indicatorVector])
  · exact mapDomain_one _

/-- A potential family gives one of each part, numbered by an injection. -/
theorem PotentialFamily.exists_comap {e : Matrix ι ι ℤ} (F : PotentialFamily e)
    (e' : Matrix κ κ ℤ) (he : ∀ i j, i ≠ j → e' i j = e (g i) (g j)) :
    ∃ G : PotentialFamily e',
      ∀ J, G.poly J = mapDomain (compExponent g) (F.poly (J.map g)) := by
  refine ⟨⟨fun J => mapDomain (compExponent g) (F.poly (J.map g)), fun J v hv i hi => ?_,
    fun i => ?_, fun i => ?_, fun J i hi hJ => ?_⟩, fun J => rfl⟩
  · classical
    rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
    exact F.supported _ w hw (g i) (mt (mem_map' g).1 hi)
  · rw [map_singleton, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, F.total]
  · rw [map_singleton]
    conv_rhs => rw [← F.symmetric]
    simp only [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff, ← Finsupp.mapDomain_comp]
    rfl
  · have h := congrArg (mapDomainRingHom ℤ (compExponent g))
      (F.torres (J.map g) (g i) (mt (mem_map' g).1 hi) (hJ.map))
    simp only [map_mul, mapDomainRingHom_apply, ← map_insert, mapDomain_compExponent_setZero,
      mapDomain_compExponent_denominator, mapDomain_compExponent_bracket] at h
    have hv : linkVector e (g i) (J.map g) ∘ g = linkVector e' i J := funext fun j => by
      by_cases hj : j ∈ J
      · simp [linkVector, hj, he i j fun e => hi (e ▸ hj)]
      · simp [linkVector, hj]
    rwa [hv] at h

end Lescop
