/-
Averaging operators for two maps of algebras and the closed sets that they respect.
-/
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Averaging operators

Let `s t : A → E` be two maps of algebras over `S`, for example the projection and the action of
a group scheme on an affine scheme, with `S` the invariants.  An averaging operator is a map
`E → A`, linear over `A` for `s`, that takes the image of `t` to `S`, and `1` to `1`.

With such an operator `S` is the equaliser of `s` and `t`, also after every base change, the map
of spectra `Spec A → Spec S` is onto, and it takes closed invariant sets to closed sets, and sets
without a common point to sets without a common point.

## Main results

* `BundleQuotient.IsAveraging.algebraMap_eq`: the equaliser of `s` and `t` is `S`.
* `BundleQuotient.IsAveraging.baseChange`: base change.
* `BundleQuotient.IsAveraging.comap_surjective`: the map of spectra is onto.
* `BundleQuotient.IsAveraging.image_zeroLocus`: images of closed invariant sets.
* `BundleQuotient.IsAveraging.iSup_comap_eq_top`: closed invariant sets without a common point
  have images without a common point.
-/

open PrimeSpectrum TensorProduct

namespace BundleQuotient

variable {S A E : Type*} [CommRing S] [CommRing A] [CommRing E] [Algebra S A] [Algebra S E]

/-- An averaging operator `ρ : E → A` for two maps of algebras `s t : A → E` over `S`, with its
values `r : A → S` on the image of `t`. -/
structure IsAveraging (s t : A →ₐ[S] E) (ρ : E →ₗ[S] A) (r : A →ₗ[S] S) : Prop where
  /-- The average of one is one. -/
  apply_one : r 1 = 1
  /-- The operator is linear over `A` for the first map. -/
  apply_mul : ∀ a e, ρ (s a * e) = a * ρ e
  /-- The average of the second map lies in the base. -/
  apply_snd : ∀ a, ρ (t a) = algebraMap S A (r a)

namespace IsAveraging

variable {s t : A →ₐ[S] E} {ρ : E →ₗ[S] A} {r : A →ₗ[S] S}

/-- The average of an element of the base is the element. -/
theorem apply_algebraMap (h : IsAveraging s t ρ r) (x : S) : r (algebraMap S A x) = x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.apply_one, smul_eq_mul, mul_one]

/-- The base embeds. -/
theorem algebraMap_injective (h : IsAveraging s t ρ r) :
    Function.Injective (algebraMap S A) :=
  Function.LeftInverse.injective h.apply_algebraMap

/-- An element at which the two maps agree is its own average. -/
theorem algebraMap_eq (h : IsAveraging s t ρ r) {a : A} (ha : s a = t a) :
    algebraMap S A (r a) = a := by
  have h₁ : ρ 1 = 1 := by rw [← map_one t, h.apply_snd, h.apply_one, map_one]
  rw [← h.apply_snd, ← ha, ← mul_one (s a), h.apply_mul, h₁, mul_one]

/-- A map of rings whose values the two maps do not distinguish comes from the base. -/
theorem exists_ringHom (h : IsAveraging s t ρ r) {R : Type*} [CommRing R] (φ : R →+* A)
    (hφ : ∀ x, s (φ x) = t (φ x)) : ∃ ψ : R →+* S, (algebraMap S A).comp ψ = φ :=
  ⟨{ toFun x := r (φ x)
     map_zero' := by simp
     map_one' := by rw [map_one, h.apply_one]
     map_add' := by simp
     map_mul' x y := h.algebraMap_injective <| by
       rw [map_mul (algebraMap S A), h.algebraMap_eq (hφ _), h.algebraMap_eq (hφ _),
         h.algebraMap_eq (hφ _), map_mul] },
   RingHom.ext fun x ↦ h.algebraMap_eq (hφ x)⟩

/-- Averaging operators survive every base change. -/
theorem baseChange (h : IsAveraging s t ρ r) (R : Type*) [CommRing R] [Algebra S R] :
    IsAveraging (Algebra.TensorProduct.map (AlgHom.id R R) s)
      (Algebra.TensorProduct.map (AlgHom.id R R) t) (ρ.baseChange R)
      ((AlgebraTensorModule.rid S R R).toLinearMap ∘ₗ r.baseChange R) where
  apply_one := by simp [Algebra.TensorProduct.one_def, h.apply_one]
  apply_mul a e := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul x a =>
      induction e using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, mul_add, hu, hv]
      | tmul y e => simp [h.apply_mul]
  apply_snd a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      simp [h.apply_snd, Algebra.algebraMap_eq_smul_one (r a), TensorProduct.smul_tmul]

/-- An averaging operator takes an extended ideal to the ideal. -/
theorem apply_mem {I : Ideal S} {a : A} (ha : a ∈ I.map (algebraMap S A)) : r a ∈ I := by
  rw [← Submodule.restrictScalars_mem S, ← Ideal.smul_top_eq_map] at ha
  refine Submodule.smul_induction_on ha (fun x hx b _ ↦ ?_) fun x y hx hy ↦ ?_
  · rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right _ hx
  · rw [map_add]
    exact add_mem hx hy

/-- An ideal of the base is the contraction of its extension. -/
theorem comap_map (h : IsAveraging s t ρ r) (I : Ideal S) :
    (I.map (algebraMap S A)).comap (algebraMap S A) = I :=
  le_antisymm (fun x hx ↦ h.apply_algebraMap x ▸ apply_mem hx) Ideal.le_comap_map

/-- The map of spectra is onto. -/
theorem comap_surjective (h : IsAveraging s t ρ r) :
    Function.Surjective (comap (algebraMap S A)) := fun p ↦
  (mem_range_comap_iff _).mpr (h.comap_map p.asIdeal)

/-- The average of an element lies in an ideal when the second map takes the element to the
extension of the ideal by the first map. -/
theorem apply_mem_comap (h : IsAveraging s t ρ r) {I : Ideal A} {a : A} (ha : t a ∈ I.map s) :
    r a ∈ I.comap (algebraMap S A) := by
  have key : ∀ x ∈ I.map s, ∀ e, ρ (e * x) ∈ I := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro e
      rw [mul_comm, h.apply_mul]
      exact I.mul_mem_right _ hb
    | zero => simp
    | add x y _ _ hx hy =>
      intro e
      rw [mul_add, map_add]
      exact add_mem (hx e) (hy e)
    | smul c x _ hx =>
      intro e
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  rw [Ideal.mem_comap, ← h.apply_snd]
  simpa using key _ ha 1

/-- Let the zeros of `I` be invariant: the second map takes `I` to functions that vanish on the
zeros of the extension of `I` by the first map.  If an ideal `p` of the base contains the elements
of `I` from the base, a power of every element of the base in the sum of `I` and `p` lies in `p`. -/
theorem pow_mem_of_mem_sup (h : IsAveraging s t ρ r) {I : Ideal A}
    (hI : I.map t ≤ (I.map s).radical) {p : Ideal S} (hp : I.comap (algebraMap S A) ≤ p) {x : S}
    (hx : algebraMap S A x ∈ I ⊔ p.map (algebraMap S A)) : x ∈ p.radical := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  obtain ⟨n, hn⟩ := hI (Ideal.mem_map_of_mem t hy)
  rw [← map_pow] at hn
  refine ⟨n, ?_⟩
  rw [← h.apply_algebraMap (x ^ n), map_pow, ← hyz]
  have h₁ : (y + z) ^ n - y ^ n ∈ p.map (algebraMap S A) :=
    Ideal.mem_of_dvd _ (by simpa using sub_dvd_pow_sub_pow (y + z) y n) hz
  rw [← sub_add_cancel ((y + z) ^ n) (y ^ n), map_add]
  exact add_mem (apply_mem h₁) (hp (h.apply_mem_comap hn))

/-- The image of a closed invariant set is closed. -/
theorem image_zeroLocus (h : IsAveraging s t ρ r) {I : Ideal A}
    (hI : I.map t ≤ (I.map s).radical) :
    comap (algebraMap S A) '' zeroLocus I = zeroLocus (I.comap (algebraMap S A)) := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact fun x hx ↦ hq hx
  · have h₁ : p ∈ Set.range (comap (algebraMap S (A ⧸ I))) := by
      refine (mem_range_comap_iff _).mpr (le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map)
      rw [← p.2.radical]
      refine h.pow_mem_of_mem_sup hI hp ?_
      rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_map]
      exact hx
    obtain ⟨q, rfl⟩ := h₁
    refine ⟨comap (Ideal.Quotient.mk I) q, fun x hx ↦ ?_, rfl⟩
    rw [comap_asIdeal, SetLike.mem_coe, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _

/-- The average of an element of a sum of ideals that define invariant closed sets. -/
theorem apply_mem_iSup (h : IsAveraging s t ρ r) {ι : Type*} {I : ι → Ideal A} {a : A}
    (ha : a ∈ ⨆ i, ((I i).map s).comap t) : r a ∈ ⨆ i, (I i).comap (algebraMap S A) := by
  refine Submodule.iSup_induction _ (motive := fun a ↦ r a ∈ ⨆ i, (I i).comap (algebraMap S A))
    ha (fun i a ha ↦ ?_) (by simp) fun a b ha hb ↦ ?_
  · exact le_iSup (fun i ↦ (I i).comap (algebraMap S A)) i (h.apply_mem_comap ha)
  · rw [map_add]
    exact add_mem ha hb

/-- Contraction to the base commutes with sums of invariant ideals. -/
theorem comap_iSup (h : IsAveraging s t ρ r) {ι : Type*} {I : ι → Ideal A}
    (hI : ∀ i, (I i).map t ≤ (I i).map s) :
    (⨆ i, I i).comap (algebraMap S A) = ⨆ i, (I i).comap (algebraMap S A) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun i ↦ Ideal.comap_mono (le_iSup I i))
  rw [← h.apply_algebraMap x]
  exact h.apply_mem_iSup (iSup_mono (fun i ↦ Ideal.map_le_iff_le_comap.mp (hI i)) hx)

/-- The functions of the base that vanish on an intersection of closed invariant sets. -/
theorem comap_iSup_le (h : IsAveraging s t ρ r) {ι : Type*} {I : ι → Ideal A}
    (hI : ∀ i, (I i).map t ≤ ((I i).map s).radical) :
    (⨆ i, I i).comap (algebraMap S A) ≤ (⨆ i, (I i).comap (algebraMap S A)).radical := by
  intro x hx
  have h₁ : ⨆ i, I i ≤ (⨆ i, ((I i).map s).comap t).radical := iSup_le fun i y hy ↦ by
    obtain ⟨n, hn⟩ := hI i (Ideal.mem_map_of_mem t hy)
    exact ⟨n, le_iSup (fun i ↦ ((I i).map s).comap t) i (by rwa [Ideal.mem_comap, map_pow])⟩
  obtain ⟨n, hn⟩ := h₁ hx
  refine ⟨n, ?_⟩
  rw [← h.apply_algebraMap (x ^ n), map_pow]
  exact h.apply_mem_iSup hn

/-- Closed invariant sets without a common point have images without a common point. -/
theorem iSup_comap_eq_top (h : IsAveraging s t ρ r) {ι : Type*} {I : ι → Ideal A}
    (hI : ∀ i, (I i).map t ≤ ((I i).map s).radical) (htop : ⨆ i, I i = ⊤) :
    ⨆ i, (I i).comap (algebraMap S A) = ⊤ := by
  rw [← Ideal.radical_eq_top, eq_top_iff]
  exact (htop ▸ h.comap_iSup_le hI : (⊤ : Ideal A).comap (algebraMap S A) ≤ _)

end IsAveraging

end BundleQuotient
