/-
The surgery cones of a knot complex with one generator in gradings zero.
-/
import Canon.KnotFloer.MappingCone

/-!
# Knot complexes with one generator in gradings zero

The complex `CFK^∞` of the unknot on a diagram with one generator has both gradings and the
differential zero.  Its only flip equivalence is the identification of the two models of `CF⁺` of
the three-sphere, so the differential of its surgery cones is explicit for all labels and steps.

## Main results

* `Supplements.SurgeryCone.flip_single_of_isHomotopyEquiv`: every chain homotopy equivalence from
  `C{j ≥ 0}` to `C{i ≥ 0}`.
* `FurtherTheory.SurgeryCone.flip_single_of_unique`: the flip equivalence.
* `FurtherTheory.SurgeryCone.coneDifferential_inl_of_unique`: the differential of `[x, a]` in the
  copy of `A⁺` with the label `n`.
* `FurtherTheory.SurgeryCone.coneDifferential_apply_inr_of_unique`: its coordinates. -/

noncomputable section

open Finsupp KnotFloer

namespace FurtherTheory.SurgeryCone

variable {G : Type*} [Unique G] {C : KnotComplex G} (hδ : C.differential = 0)
  (hM : C.maslov = 0) (hA : C.alexander = 0) (e : FlipEquivalence C) (s : ℤ → ℤ) (step : ℤ)

omit [Unique G] in
include hA in
/-- The place of a basis element decides whether it lies in a region. -/
theorem mem_regionBasis_of_unique {S : Set (ℤ × ℤ)} {x : G} {a : ℤ} :
    (x, a) ∈ regionBasis C.alexander S ↔ (a, a) ∈ S := by
  simp [regionBasis, hA]

omit [Unique G] in
include hδ in
/-- The complexes of the regions have no differential. -/
theorem projection_infinityDifferential_of_unique (P Q : Set (G × ℤ)) :
    projection (infinityDifferential C.differential) P Q = 0 := by
  have : infinityDifferential C.differential = 0 :=
    Finsupp.lhom_ext fun p c => by simp [infinityDifferential, hδ]
  simp [this, projection]

omit e in
include hδ hM in
/-- Every chain homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}` is the identification of the two
models. -/
theorem _root_.Supplements.SurgeryCone.flip_single_of_isHomotopyEquiv
    {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsHomotopyEquiv (bComplex' C) (bComplex C) e)
    (p : (bComplex' C).basis) (h : p.1 ∈ (bComplex C).basis) :
    e (single p 1) = single ⟨p.1, h⟩ 1 := by
  obtain ⟨he, e', -, -, H, -, -, hH⟩ := he
  have hH' : e' ∘ₗ e + LinearMap.id = 0 := by
    have hd : (bComplex' C).differential = 0 := projection_infinityDifferential_of_unique hδ _ _
    rw [hH, hd, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
  have hne : e (single p 1) ≠ 0 := fun h0 => by
    have h' := LinearMap.congr_fun hH' (single p 1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, h0, map_zero, zero_add,
      LinearMap.id_apply, LinearMap.zero_apply] at h'
    exact one_ne_zero (single_eq_zero.1 h')
  have hsupp : ∀ q, e (single p 1) q ≠ 0 → q = ⟨p.1, h⟩ := fun q hq => by
    have hd := he.2.2 p q (mem_support_iff.2 hq)
    refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)
    simpa [infinityGrading, hM] using hd
  have h1 : e (single p 1) ⟨p.1, h⟩ ≠ 0 := fun h0 => hne <| Finsupp.ext fun q => by
    by_contra hq
    exact hq (hsupp q hq ▸ h0)
  refine Finsupp.ext fun q => ?_
  by_cases hq : q = ⟨p.1, h⟩
  · rw [hq, single_eq_same]
    exact (show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide) _ h1
  · rw [single_eq_of_ne hq]
    by_contra h0
    exact hq (hsupp q h0)

include hδ hM in
/-- The only flip equivalence is the identification of the two models. -/
theorem flip_single_of_unique (p : (bComplex' C).basis) (h : p.1 ∈ (bComplex C).basis) :
    e.1 (single p 1) = single ⟨p.1, h⟩ 1 :=
  Supplements.SurgeryCone.flip_single_of_isHomotopyEquiv hδ hM e.2.1 p h

/-- The basis element `[x, a]` of the copy of `B⁺` with the label `n`, or zero for negative `a`. -/
def target (hA : C.alexander = 0) (n a : ℤ) : ConeBasis C s →₀ ZMod 2 :=
  if ha : 0 ≤ a then single (Sum.inr (n, ⟨(default, a), (mem_regionBasis_of_unique hA).2 ha⟩)) 1
  else 0

include hδ hM in
/-- In a cone the element `[x, a]` of the copy of `A⁺` with the label `n` goes by `v` to `[x, a]` in
the copy of `B⁺` with the same label and by `h` to `[x, a - s n]` in that with the label `n + step`,
where these places are not negative. -/
theorem coneDifferential_inl_of_unique (n : ℤ) (p : regionBasis C.alexander (aRegion (s n))) :
    coneDifferential C e s step (single (Sum.inl ⟨n, p⟩) 1) =
      target s hA n p.1.2 + target s hA (n + step) (p.1.2 - s n) := by
  classical
  have hproj : ∀ (t : ℤ) (P Q : Set (G × ℤ)) (p : P),
      projection (infinityShift G t) P Q (single p 1) =
        if h : (p.1.1, p.1.2 - t) ∈ Q then single ⟨_, h⟩ 1 else 0 := fun t P Q p => by
    refine Finsupp.ext fun q => ?_
    rw [projection_apply_single]
    simp only [infinityShift, lmapDomain_apply, mapDomain_single]
    split_ifs with h
    · exact single_apply_left Subtype.val_injective ⟨_, h⟩ q 1
    · exact single_eq_of_ne fun e => h (e ▸ q.2)
  have hid : (LinearMap.id : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _) = infinityShift G 0 :=
    Finsupp.lhom_ext fun p c => by simp [infinityShift]
  obtain ⟨⟨x, a⟩, hp⟩ := p
  obtain rfl := Subsingleton.elim x default
  simp only [coneDifferential, linearCombination_single, one_smul, Sum.elim_inl]
  rw [projection_infinityDifferential_of_unique hδ, LinearMap.zero_apply, map_zero, zero_add]
  congr 1
  · show coneInclB C s n (projection LinearMap.id _ _ (single _ 1)) = _
    rw [hid, hproj, target]
    simp only [sub_zero]
    by_cases ha : 0 ≤ a
    · rw [dif_pos ((mem_regionBasis_of_unique hA).2 ha), dif_pos ha]
      simp [coneInclB]
    · rw [dif_neg fun h => ha ((mem_regionBasis_of_unique hA).1 h), dif_neg ha, map_zero]
  · show coneInclB C s (n + step) (e.1 (projection (infinityShift G (s n)) _ _ (single _ 1))) = _
    rw [hproj, target]
    by_cases ha : 0 ≤ a - s n
    · have hb : ((default : G), a - s n) ∈ (bComplex C).basis :=
        (mem_regionBasis_of_unique hA).2 ha
      rw [dif_pos ((mem_regionBasis_of_unique hA).2 ha), dif_pos ha,
        flip_single_of_unique hδ hM _ _ hb]
      simp [coneInclB]
    · rw [dif_neg fun h => ha ((mem_regionBasis_of_unique hA).1 h), dif_neg ha, map_zero, map_zero]

include hδ hM hA in
open Classical in
/-- The coordinates of the differential of an element of a copy of `A⁺`. -/
theorem coneDifferential_apply_inr_of_unique (n : ℤ) (p : regionBasis C.alexander (aRegion (s n)))
    (m : ℤ) (q : regionBasis C.alexander bRegion) :
    coneDifferential C e s step (single (Sum.inl ⟨n, p⟩) 1) (Sum.inr (m, q)) =
      (if n = m ∧ p.1.2 = q.1.2 then 1 else 0) +
        if n + step = m ∧ p.1.2 - s n = q.1.2 then 1 else 0 := by
  have key : ∀ n a : ℤ, target s hA n a (Sum.inr (m, q)) = if n = m ∧ a = q.1.2 then 1 else 0 := by
    intro n a
    have hq : 0 ≤ q.1.2 := (mem_regionBasis_of_unique hA).1 q.2
    by_cases h : n = m ∧ a = q.1.2
    · obtain ⟨rfl, rfl⟩ := h
      have e : q = ⟨(default, q.1.2), (mem_regionBasis_of_unique hA).2 hq⟩ :=
        Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      rw [if_pos ⟨rfl, rfl⟩, target, dif_pos hq]
      exact (congrArg (fun r => single _ 1 (Sum.inr (n, r))) e).trans single_eq_same
    · rw [if_neg h, target]
      split_ifs with ha
      · exact single_eq_of_ne fun e => h (by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at e
          exact ⟨e.1.symm, (congrArg (fun r => r.1.2) e.2).symm⟩)
      · rfl
  rw [coneDifferential_inl_of_unique hδ hM hA, Finsupp.add_apply, key, key]

omit [Unique G] in
include hδ in
/-- In a cone the elements of the copies of `B⁺` are cycles. -/
theorem coneDifferential_inr_of_unique (q : ℤ × regionBasis C.alexander bRegion) :
    coneDifferential C e s step (single (Sum.inr q) 1) = 0 := by
  simp only [coneDifferential, linearCombination_single, one_smul, Sum.elim_inr]
  rw [projection_infinityDifferential_of_unique hδ, LinearMap.zero_apply, map_zero]

end FurtherTheory.SurgeryCone
