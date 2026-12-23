/-
Lemmas only: bijective homogeneous chain maps over another ring.
-/
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension

/-!
# Bijective chain maps over another ring

A bijective chain map between free modules that adds one number to the degrees of the basis elements
gives isomorphisms in the homology of every degree, also when the entries of the differentials are
read in an algebra.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_bijective`.
-/

open Function Grid Finsupp

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι k α β : Type*} [AddCommGroup ι] [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

variable (R) in
/-- A linear map between free modules with its entries read in an algebra. -/
def extendedMap (f : (α →₀ k) →ₗ[k] (β →₀ k)) : (α →₀ R) →ₗ[R] (β →₀ R) :=
  linearCombination R fun x => mapRange.linearMap (Algebra.linearMap k R) (f (single x 1))

theorem extendedMap_single_apply (f : (α →₀ k) →ₗ[k] (β →₀ k)) (x : α) (y : β) :
    extendedMap R f (single x 1) y = algebraMap k R (f (single x 1) y) := by
  simp [extendedMap]

/-- A map with the entries of a map from below is the extended map. -/
theorem eq_extendedMap {f : (α →₀ k) →ₗ[k] (β →₀ k)} {g : (α →₀ R) →ₗ[R] (β →₀ R)}
    (h : ∀ x y, g (single x 1) y = algebraMap k R (f (single x 1) y)) : g = extendedMap R f :=
  lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y =>
    (h x y).trans (extendedMap_single_apply f x y).symm

/-- The extended map of a vector from below. -/
theorem extendedMap_mapRange (f : (α →₀ k) →ₗ[k] (β →₀ k)) (v : α →₀ k) :
    extendedMap R f (mapRange.linearMap (Algebra.linearMap k R) v) =
      mapRange.linearMap (Algebra.linearMap k R) (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a =>
    have h₁ : mapRange.linearMap (Algebra.linearMap k R) (single x a) =
        algebraMap k R a • single x (1 : R) := by
      rw [smul_single, smul_eq_mul, mul_one]
      exact mapRange_single (hf := map_zero _)
    have h₂ : single x a = a • single x (1 : k) := by simp
    rw [h₁, map_smul, h₂, map_smul, map_smul]
    ext y
    simp [extendedMap_single_apply, Algebra.smul_def]

theorem extendedMap_comp {γ : Type*} (g : (β →₀ k) →ₗ[k] (γ →₀ k)) (f : (α →₀ k) →ₗ[k] (β →₀ k)) :
    extendedMap R (g ∘ₗ f) = extendedMap R g ∘ₗ extendedMap R f :=
  lhom_ext' fun x => LinearMap.ext_ring <| by
    have h : single x (1 : R) = mapRange.linearMap (Algebra.linearMap k R) (single x 1) := by simp
    change extendedMap R (g ∘ₗ f) (single x 1) = extendedMap R g (extendedMap R f (single x 1))
    rw [h, extendedMap_mapRange, extendedMap_mapRange, extendedMap_mapRange]
    rfl

theorem extendedMap_id : extendedMap R (LinearMap.id : (α →₀ k) →ₗ[k] (α →₀ k)) = LinearMap.id :=
  (eq_extendedMap fun x y => by
    classical
    simp only [LinearMap.id_apply, single_apply]
    split_ifs <;> simp).symm

/-- The extended map of a bijective map is bijective. -/
theorem bijective_extendedMap {f : (α →₀ k) →ₗ[k] (β →₀ k)} (hf : Bijective f) :
    Bijective (extendedMap R f) := by
  let e := LinearEquiv.ofBijective f hf
  have h₁ : extendedMap R e.symm.toLinearMap ∘ₗ extendedMap R f = LinearMap.id := by
    rw [← extendedMap_comp, ← extendedMap_id (k := k)]
    exact congrArg _ (LinearMap.ext e.symm_apply_apply)
  have h₂ : extendedMap R f ∘ₗ extendedMap R e.symm.toLinearMap = LinearMap.id := by
    rw [← extendedMap_comp, ← extendedMap_id (k := k)]
    exact congrArg _ (LinearMap.ext e.apply_symm_apply)
  exact bijective_iff_has_inverse.2 ⟨extendedMap R e.symm.toLinearMap,
    fun v => LinearMap.congr_fun h₁ v, fun v => LinearMap.congr_fun h₂ v⟩

/-- Where a map sends a basis element, the extended map sends it. -/
theorem extendedMap_single_mem {f : (α →₀ k) →ₗ[k] (β →₀ k)} {x : α} {s : Set β}
    (h : f (single x 1) ∈ supported k k s) : extendedMap R f (single x 1) ∈ supported R R s :=
  fun y hy => h (mem_support_iff.2 fun h' => mem_support_iff.1 hy (by
    rw [extendedMap_single_apply, h', map_zero]))

/-- **Bijective homogeneous chain maps** give isomorphisms in every degree over every algebra. -/
theorem nonempty_supportedHomology_linearEquiv_of_bijective {N : α → ι} {N' : β → ι} {c e : ι}
    {d : (α →₀ k) →ₗ[k] (α →₀ k)} {d' : (β →₀ k) →ₗ[k] (β →₀ k)} {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    {δ : (α →₀ R) →ₗ[R] (α →₀ R)} {δ' : (β →₀ R) →ₗ[R] (β →₀ R)}
    (hd : ∀ x, d (single x 1) ∈ supported k k {y | N y = N x - e})
    (hd' : ∀ x, d' (single x 1) ∈ supported k k {y | N' y = N' x - e})
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | N' y = N x + c}) (hcomm : f ∘ₗ d = d' ∘ₗ f)
    (hbij : Bijective f) (hδ : ∀ x y, δ (single x 1) y = algebraMap k R (d (single x 1) y))
    (hδ' : ∀ x y, δ' (single x 1) y = algebraMap k R (d' (single x 1) y)) (b : ι) :
    Nonempty (supportedHomology δ {x | N x = b} {x | N x = b + e} ≃ₗ[R]
      supportedHomology δ' {y | N' y = b + c} {y | N' y = b + c + e}) := by
  obtain rfl := eq_extendedMap hδ
  obtain rfl := eq_extendedMap hδ'
  have hc : extendedMap R f ∘ₗ extendedMap R d = extendedMap R d' ∘ₗ extendedMap R f := by
    rw [← extendedMap_comp, ← extendedMap_comp, hcomm]
  have hb := bijective_extendedMap (R := R) hbij
  refine nonempty_supportedHomology_linearEquiv_of_homogeneous
    (fun x => extendedMap_single_mem (hd x)) (fun x => extendedMap_single_mem (hd' x))
    (fun x => extendedMap_single_mem (hf x)) hc (fun a _ h => ?_) (fun v hv => ?_) b
  · obtain ⟨w, hw⟩ := h
    obtain ⟨u, rfl⟩ := hb.2 w
    exact ⟨u, hb.1 ((LinearMap.congr_fun hc u).trans hw)⟩
  · obtain ⟨a, rfl⟩ := hb.2 v
    exact ⟨a, hb.1 ((LinearMap.congr_fun hc a).trans (hv.trans (map_zero _).symm)), 0, by simp⟩

end FurtherNotions.SignedKnotFloer

end
