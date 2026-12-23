/-
Cumulants of moments that are linear in a decoration of each element.
-/
import Canon.Lemmas.LMOV.Cumulant.Recursion
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Cumulants are multilinear in the decorations

When the moments of the sets of elements depend on a decoration of each element, linearly on the
decorations of the elements of the set and not at all on the others, so do the cumulants; the
cumulant of combinations of decorations is the combination of the cumulants.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Cumulant.IsMultilinearMoments.cumulant_update`: linearity in one decoration.
* `LMOV.Cumulant.IsMultilinearMoments.cumulant_sum`: the expansion of combinations of decorations.
* `LMOV.Cumulant.IsMultilinearMoments.cumulant_smul`: a scalar on each decoration.
-/

namespace LMOV.Cumulant

open Finset Function

variable {ι K : Type*} [DecidableEq ι] [CommRing K] {M : ι → Type*} [∀ c, AddCommGroup (M c)]
  [∀ c, Module K (M c)]

/-- Moments that depend linearly on the decorations of the elements of a set and only on these. -/
structure IsMultilinearMoments (V : (∀ c, M c) → Finset ι → K) (A : Finset ι) : Prop where
  /-- The empty set has moment `1`. -/
  empty : ∀ d, V d ∅ = 1
  /-- A moment depends only on the decorations of the set. -/
  congr : ∀ d d' S, S ⊆ A → (∀ c ∈ S, d c = d' c) → V d S = V d' S
  /-- A moment is linear in each decoration of the set. -/
  linear : ∀ d S, S ⊆ A → ∀ c ∈ S, ∀ (r₁ r₂ : K) (x₁ x₂ : M c),
    V (update d c (r₁ • x₁ + r₂ • x₂)) S =
      r₁ * V (update d c x₁) S + r₂ * V (update d c x₂) S

namespace IsMultilinearMoments

variable {V : (∀ c, M c) → Finset ι → K} {A : Finset ι}

/-- The cumulant depends only on the decorations of the set. -/
theorem cumulant_congr (hV : IsMultilinearMoments V A) {S : Finset ι} (hS : S ⊆ A)
    {d d' : ∀ c, M c} (h : ∀ c ∈ S, d c = d' c) : cumulant (V d) S = cumulant (V d') S :=
  Cumulant.cumulant_congr fun B hB _ => hV.congr d d' B (hB.trans hS) fun c hc => h c (hB hc)

/-- The cumulant is linear in one decoration of the set. -/
theorem cumulant_update (hV : IsMultilinearMoments V A) {S : Finset ι} (hS : S ⊆ A) {c : ι}
    (hc : c ∈ S) (d : ∀ c, M c) (r₁ r₂ : K) (x₁ x₂ : M c) :
    cumulant (V (update d c (r₁ • x₁ + r₂ • x₂))) S =
      r₁ * cumulant (V (update d c x₁)) S + r₂ * cumulant (V (update d c x₂)) S := by
  have hS' : S.erase c ⊆ A := (erase_subset c S).trans hS
  conv_lhs => rw [← insert_erase hc]
  conv_rhs => rw [← insert_erase hc]
  refine cumulant_insert_linear (hV.empty _) (notMem_erase c S) r₁ r₂ ?_ ?_ fun T hT => ?_
  · exact fun T hT => hV.congr _ _ T (hT.trans hS') fun e he => by
      rw [update_of_ne (ne_of_mem_erase (hT he)), update_of_ne (ne_of_mem_erase (hT he))]
  · exact fun T hT => hV.congr _ _ T (hT.trans hS') fun e he => by
      rw [update_of_ne (ne_of_mem_erase (hT he)), update_of_ne (ne_of_mem_erase (hT he))]
  · exact hV.linear d _ (insert_subset (hS hc) (hT.trans hS')) c (mem_insert_self c T) r₁ r₂ x₁ x₂

/-- The cumulant is additive in one decoration of the set. -/
theorem cumulant_update_add (hV : IsMultilinearMoments V A) {S : Finset ι} (hS : S ⊆ A) {c : ι}
    (hc : c ∈ S) (d : ∀ c, M c) (x₁ x₂ : M c) :
    cumulant (V (update d c (x₁ + x₂))) S =
      cumulant (V (update d c x₁)) S + cumulant (V (update d c x₂)) S := by
  simpa using hV.cumulant_update hS hc d 1 1 x₁ x₂

/-- A scalar passes through one decoration of the set. -/
theorem cumulant_update_smul (hV : IsMultilinearMoments V A) {S : Finset ι} (hS : S ⊆ A) {c : ι}
    (hc : c ∈ S) (d : ∀ c, M c) (r : K) (x : M c) :
    cumulant (V (update d c (r • x))) S = r * cumulant (V (update d c x)) S := by
  simpa using hV.cumulant_update hS hc d r 0 x 0

/-- The decorations on the elements of a set, completed by zeros. -/
private def extend (S : Finset ι) (x : ∀ c : S, M c) (c : ι) : M c :=
  if h : c ∈ S then x ⟨c, h⟩ else 0

/-- The completion of one changed decoration. -/
private theorem extend_update {S : Finset ι} {_ : DecidableEq S} (x : ∀ c : S, M c) (i : S)
    (y : M i) : extend S (update x i y) = update (extend S x) (i : ι) y := by
  funext c
  rcases eq_or_ne c (i : ι) with rfl | hne
  · rw [extend, dif_pos i.2, update_self, update_self]
  · rw [update_of_ne hne, extend, extend]
    split_ifs with h
    · exact update_of_ne (fun e => hne (congrArg Subtype.val e)) _ _
    · rfl

/-- The cumulant of combinations of decorations is the combination of the cumulants. -/
theorem cumulant_sum (hV : IsMultilinearMoments V A) {S : Finset ι} (hS : S ⊆ A) {κ : ι → Type*}
    [∀ c : S, Fintype (κ c)] (r : ∀ c, κ c → K) (E : ∀ c, κ c → M c) (d : ∀ c, M c)
    (hd : ∀ c : S, d c = ∑ j, r c j • E c j) (D : (∀ c : S, κ c) → ∀ c, M c)
    (hD : ∀ φ (c : S), D φ c = E c (φ c)) :
    cumulant (V d) S = ∑ φ : ∀ c : S, κ c, (∏ c : S, r c (φ c)) * cumulant (V (D φ)) S := by
  classical
  let F : MultilinearMap K (fun c : S => M c) K :=
    { toFun := fun x => cumulant (V (extend S x)) S
      map_update_add' := fun {_} x i a b => by
        rw [extend_update, extend_update, extend_update]
        exact hV.cumulant_update_add hS i.2 _ a b
      map_update_smul' := fun {_} x i a b => by
        rw [extend_update, extend_update]
        exact hV.cumulant_update_smul hS i.2 _ a b }
  calc cumulant (V d) S = F fun c : S => ∑ j, r c j • E c j :=
        hV.cumulant_congr hS fun c hc => by rw [extend, dif_pos hc]; exact hd ⟨c, hc⟩
    _ = ∑ φ : ∀ c : S, κ c, F fun c => r c (φ c) • E c (φ c) :=
        F.map_sum fun (c : S) j => r c j • E c j
    _ = _ := sum_congr rfl fun φ _ => by
        rw [F.map_smul_univ, smul_eq_mul]
        exact congrArg _ (hV.cumulant_congr hS fun c hc => by
          rw [extend, dif_pos hc, hD φ ⟨c, hc⟩])

/-- A scalar on each decoration multiplies the cumulant. -/
theorem cumulant_smul (hV : IsMultilinearMoments V A) {S : Finset ι} (hS : S ⊆ A) (r : ι → K)
    (d d' : ∀ c, M c) (hd : ∀ c ∈ S, d c = r c • d' c) :
    cumulant (V d) S = (∏ c ∈ S, r c) * cumulant (V d') S := by
  rw [hV.cumulant_sum hS (κ := fun _ => Unit) (fun c _ => r c) (fun c _ => d' c) d
    (fun c => by simp [hd c c.2]) (fun _ => d') fun _ _ => rfl]
  simp [prod_attach S r]

end IsMultilinearMoments

end LMOV.Cumulant
