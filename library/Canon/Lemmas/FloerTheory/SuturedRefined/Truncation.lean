/-
Chain maps cut down to unions of summands of the two complexes.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Chain maps cut down to summands

Let the differentials of two complexes on bases keep a set `S` of the first basis and a set `S'`
of the second apart from their complements.  Then a chain map stays one when its entries between
`S` and the complement of `S'`, and between the complement of `S` and `S'`, are dropped.  If the
map so cut down is bijective in homology, then so is its part from `S` to `S'`.

## Main results

* `FarFloer.Sutured.exists_truncation`: the map cut down, and its part between the sets.
-/

open Finsupp

noncomputable section

namespace FarFloer.Sutured

variable {R : Type*} [CommRing R]

/-- A map bijective in homology is so on retracts that it and the differentials respect. -/
theorem bijective_homology_of_retract {M N A B : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {F : M →ₗ[R] N}
    {G : A →ₗ[R] B} {i : A →ₗ[R] M} {p : M →ₗ[R] A} {j : B →ₗ[R] N} {q : N →ₗ[R] B}
    (hpi : ∀ a, p (i a) = a) (hqj : ∀ b, q (j b) = b) (hi : ∀ a, dM (i a) = i (dA a))
    (hp : ∀ v, p (dM v) = dA (p v)) (hj : ∀ b, dN (j b) = j (dB b))
    (hq : ∀ v, q (dN v) = dB (q v)) (hFi : ∀ a, F (i a) = j (G a))
    (hqF : ∀ v, q (F v) = G (p v))
    (hinj : ∀ v, dM v = 0 → F v ∈ LinearMap.range dN → v ∈ LinearMap.range dM)
    (hsurj : ∀ b, dN b = 0 → ∃ v, dM v = 0 ∧ b - F v ∈ LinearMap.range dN) :
    (∀ a, dA a = 0 → G a ∈ LinearMap.range dB → a ∈ LinearMap.range dA) ∧
      ∀ b, dB b = 0 → ∃ a, dA a = 0 ∧ b - G a ∈ LinearMap.range dB := by
  refine ⟨fun a ha ⟨b, hb⟩ => ?_, fun b hb => ?_⟩
  · obtain ⟨v, hv⟩ := hinj (i a) (by rw [hi, ha, map_zero]) ⟨j b, by rw [hj, hb, hFi]⟩
    exact ⟨p v, by rw [← hp, hv, hpi]⟩
  · obtain ⟨v, hv, w, hw⟩ := hsurj (j b) (by rw [hj, hb, map_zero])
    refine ⟨p v, by rw [← hp, hv, map_zero], q w, ?_⟩
    rw [← hq, hw, map_sub, hqj, hqF]

variable {X Y : Type*}

/-- The vectors on a set, as vectors on the basis. -/
private def inject (S : Set X) : (↥S →₀ R) →ₗ[R] (X →₀ R) :=
  lmapDomain R R Subtype.val

/-- The part of a vector on a set. -/
private def restrict (S : Set X) : (X →₀ R) →ₗ[R] (↥S →₀ R) :=
  lcomapDomain Subtype.val Subtype.val_injective

private theorem restrict_apply (S : Set X) (v : X →₀ R) (x : ↥S) : restrict S v x = v x.1 := by
  simp [restrict, lcomapDomain]

private theorem restrict_inject (S : Set X) (a : ↥S →₀ R) : restrict S (inject S a) = a := by
  ext x
  simp [restrict_apply, inject, mapDomain_apply Subtype.val_injective]

/-- The projection to the vectors on a set. -/
private def proj (S : Set X) : (X →₀ R) →ₗ[R] (X →₀ R) :=
  inject S ∘ₗ restrict S

private theorem proj_apply (S : Set X) [DecidablePred (· ∈ S)] (v : X →₀ R) (x : X) :
    proj S v x = if x ∈ S then v x else 0 := by
  split_ifs with hx
  · have := mapDomain_apply Subtype.val_injective (restrict S v) ⟨x, hx⟩
    simpa [proj, inject, restrict_apply] using this
  · exact mapDomain_of_notMem_range _ x (by simpa using hx)

/-- A differential that keeps `S` from its complement commutes with the projection, and on `S`
is the one with the same entries. -/
private theorem differential_split {d : (X →₀ R) →ₗ[R] (X →₀ R)} {S : Set X}
    {e : (↥S →₀ R) →ₗ[R] (↥S →₀ R)}
    (hd : ∀ x x', d (single x 1) x' ≠ 0 → (x ∈ S ↔ x' ∈ S))
    (he : ∀ x x' : ↥S, e (single x 1) x' = d (single x.1 1) x'.1) :
    (∀ a, d (inject S a) = inject S (e a)) ∧ (∀ v, restrict S (d v) = e (restrict S v)) ∧
      ∀ v, proj S (d v) = d (proj S v) := by
  classical
  have h1 : d ∘ₗ inject S = inject S ∘ₗ e := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    ext y
    simp only [LinearMap.comp_apply, lsingle_apply, inject, lmapDomain_apply, mapDomain_single]
    by_cases hy : y ∈ S
    · rw [show y = Subtype.val (⟨y, hy⟩ : ↥S) from rfl,
        mapDomain_apply Subtype.val_injective, he]
    · rw [mapDomain_of_notMem_range _ y (by simpa using hy)]
      by_contra h
      exact hy ((hd _ _ h).1 x.2)
  have h2 : restrict S ∘ₗ d = e ∘ₗ restrict S := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply]
    by_cases hx : x ∈ S
    · have hs : restrict S (single x (1 : R)) = single (⟨x, hx⟩ : ↥S) 1 := by
        rw [← restrict_inject S (single (⟨x, hx⟩ : ↥S) 1)]
        simp [inject]
      rw [hs]
      ext y
      simp [restrict_apply, he]
    · have hs : restrict S (single x (1 : R)) = 0 := by
        ext y
        simp [restrict_apply, show x ≠ y.1 from fun h => hx (h ▸ y.2)]
      rw [hs, map_zero]
      ext y
      by_contra h
      exact hx ((hd x y.1 (by simpa [restrict_apply] using h)).2 y.2)
  refine ⟨LinearMap.congr_fun h1, LinearMap.congr_fun h2, fun v => ?_⟩
  simp only [proj, LinearMap.comp_apply]
  rw [show restrict S (d v) = e (restrict S v) from LinearMap.congr_fun h2 v,
    show d (inject S (restrict S v)) = inject S (e (restrict S v)) from
      LinearMap.congr_fun h1 _]

/-- **A chain map cut down to summands.**  It is a chain map, keeps the entries within `S, S'` and
within their complements, has no others, and, when it is bijective in homology, it gives a chain
map from `S` to `S'` that is. -/
theorem exists_truncation {dX : (X →₀ R) →ₗ[R] (X →₀ R)} {dY : (Y →₀ R) →ₗ[R] (Y →₀ R)}
    {F : (X →₀ R) →ₗ[R] (Y →₀ R)} (hF : F ∘ₗ dX = dY ∘ₗ F) {S : Set X} {S' : Set Y}
    {dS : (↥S →₀ R) →ₗ[R] (↥S →₀ R)} {dS' : (↥S' →₀ R) →ₗ[R] (↥S' →₀ R)}
    (hX : ∀ x x', dX (single x 1) x' ≠ 0 → (x ∈ S ↔ x' ∈ S))
    (hY : ∀ y y', dY (single y 1) y' ≠ 0 → (y ∈ S' ↔ y' ∈ S'))
    (hdS : ∀ x x' : ↥S, dS (single x 1) x' = dX (single x.1 1) x'.1)
    (hdS' : ∀ y y' : ↥S', dS' (single y 1) y' = dY (single y.1 1) y'.1) :
    ∃ F' : (X →₀ R) →ₗ[R] (Y →₀ R), F' ∘ₗ dX = dY ∘ₗ F' ∧
      (∀ x y, (x ∈ S ↔ y ∈ S') → F' (single x 1) y = F (single x 1) y) ∧
      (∀ x y, F' (single x 1) y ≠ 0 → F (single x 1) y ≠ 0) ∧
      (((∀ v, dX v = 0 → F' v ∈ LinearMap.range dY → v ∈ LinearMap.range dX) ∧
          ∀ w, dY w = 0 → ∃ v, dX v = 0 ∧ w - F' v ∈ LinearMap.range dY) →
        ∃ G : (↥S →₀ R) →ₗ[R] (↥S' →₀ R), G ∘ₗ dS = dS' ∘ₗ G ∧
          (∀ a, dS a = 0 → G a ∈ LinearMap.range dS' → a ∈ LinearMap.range dS) ∧
          ∀ b, dS' b = 0 → ∃ a, dS a = 0 ∧ b - G a ∈ LinearMap.range dS') := by
  classical
  obtain ⟨hiX, hpX, hPX⟩ := differential_split hX hdS
  obtain ⟨hiY, hpY, hPY⟩ := differential_split hY hdS'
  have hFd : ∀ v, F (dX v) = dY (F v) := LinearMap.congr_fun hF
  let F' : (X →₀ R) →ₗ[R] (Y →₀ R) :=
    proj S' ∘ₗ F ∘ₗ proj S +
      (LinearMap.id - proj S') ∘ₗ F ∘ₗ (LinearMap.id - proj S)
  have hent : ∀ x y, F' (single x 1) y = if x ∈ S ↔ y ∈ S' then F (single x 1) y else 0 := by
    intro x y
    have hs : proj S (single x (1 : R)) = if x ∈ S then single x 1 else 0 := by
      ext z
      rw [proj_apply]
      rcases eq_or_ne x z with rfl | hxz
      · split_ifs <;> simp
      · split_ifs <;> simp [hxz]
    simp only [F', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Finsupp.add_apply, Finsupp.sub_apply, proj_apply, hs]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S' <;> simp [hx, hy]
  have hcomm : ∀ v, F' (dX v) = dY (F' v) := fun v => by
    simp only [F', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, map_sub, hPX, hFd, hPY]
  refine ⟨F', LinearMap.ext hcomm, fun x y h => by rw [hent, if_pos h],
    fun x y h => ?_, fun hbij => ?_⟩
  · rw [hent] at h
    split_ifs at h with hxy
    · exact h
    · exact absurd rfl h
  let G := restrict S' ∘ₗ F ∘ₗ inject S
  have hFi : ∀ a, F' (inject S a) = inject S' (G a) := fun a => by
    simp [F', G, proj, restrict_inject]
  have hqF : ∀ v, restrict S' (F' v) = G (restrict S v) := fun v => by
    simp [F', G, proj, restrict_inject]
  obtain ⟨hi, hs⟩ := bijective_homology_of_retract (restrict_inject S) (restrict_inject S')
    hiX hpX hiY hpY hFi hqF hbij.1 hbij.2
  refine ⟨G, LinearMap.ext fun a => ?_, hi, hs⟩
  simp only [G, LinearMap.comp_apply]
  rw [← hiX, hFd, hpY]

end FarFloer.Sutured
