/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.Glued
import Canon.Lemmas.CharacterVariety.QuadraticWord.RegularSequence

/-!
# Three squares are a square and a commutator

The connected sum of a torus and a projective plane is the connected sum of three projective
planes.  For the words of the surfaces: an automorphism of the free group carries `r² [p, q]` to
`p² q² r²` and fixes the other generators.  So the group of every quadratic word on at least three
generators is the group of a quadratic word with a commutator.

## Main results

* `FurtherNotions.SurfaceCharacters.exists_dyck`: the automorphism.
* `FurtherNotions.SurfaceCharacters.exists_comm_of_isQuadraticSystem`: the groups.
-/

open CharacterVariety

namespace FurtherNotions.SurfaceCharacters

variable {α : Type*}

/-- The generators of Dyck's substitution: `r ↦ p q r`, `p ↦ r⁻¹ q⁻¹ p⁻¹ r`, `q ↦ r⁻² q⁻¹ r`. -/
def dyckSubst [DecidableEq α] (p q r : α) (a : α) : FreeGroup α :=
  if a = r then .of p * .of q * .of r
  else if a = p then (.of r)⁻¹ * (.of q)⁻¹ * (.of p)⁻¹ * .of r
  else if a = q then (.of r)⁻¹ * (.of r)⁻¹ * (.of q)⁻¹ * .of r
  else .of a

/-- The inverse of Dyck's substitution. -/
def dyckSubstInv [DecidableEq α] (p q r : α) (a : α) : FreeGroup α :=
  if a = r then .of r * .of p
  else if a = p then .of r * .of r * .of p * .of q * (.of p)⁻¹ * (.of r)⁻¹
  else if a = q then .of r * .of p * (.of q)⁻¹ * (.of p)⁻¹ * (.of r)⁻¹ * (.of p)⁻¹ * (.of r)⁻¹
  else .of a

/-- **Dyck's theorem, for words.**  An automorphism of the free group which fixes the generators
other than `p`, `q` and `r` carries `r² [p, q]` to `p² q² r²`. -/
theorem exists_dyck [DecidableEq α] {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ θ : FreeGroup α ≃* FreeGroup α,
      θ (quadraticWord [.sq r, .comm p q]) = quadraticWord [.sq p, .sq q, .sq r] ∧
        ∀ a, a ≠ p → a ≠ q → a ≠ r → θ (.of a) = .of a := by
  have hr : dyckSubst p q r r = .of p * .of q * .of r := by simp [dyckSubst]
  have hp : dyckSubst p q r p = (.of r)⁻¹ * (.of q)⁻¹ * (.of p)⁻¹ * .of r := by
    simp [dyckSubst, hpr]
  have hq : dyckSubst p q r q = (.of r)⁻¹ * (.of r)⁻¹ * (.of q)⁻¹ * .of r := by
    simp [dyckSubst, hqr, hpq.symm]
  have hr' : dyckSubstInv p q r r = .of r * .of p := by simp [dyckSubstInv]
  have hp' : dyckSubstInv p q r p =
      .of r * .of r * .of p * .of q * (.of p)⁻¹ * (.of r)⁻¹ := by
    simp [dyckSubstInv, hpr]
  have hq' : dyckSubstInv p q r q =
      .of r * .of p * (.of q)⁻¹ * (.of p)⁻¹ * (.of r)⁻¹ * (.of p)⁻¹ * (.of r)⁻¹ := by
    simp [dyckSubstInv, hqr, hpq.symm]
  have ho : ∀ a, a ≠ p → a ≠ q → a ≠ r → dyckSubst p q r a = .of a ∧
      dyckSubstInv p q r a = .of a := fun a h1 h2 h3 => by
    simp [dyckSubst, dyckSubstInv, h1, h2, h3]
  refine ⟨FreeGroup.substEquiv (dyckSubst p q r) (dyckSubstInv p q r) (fun a => ?_) fun a => ?_,
    ?_, fun a h1 h2 h3 => ?_⟩
  · by_cases har : a = r
    · rw [har, hr']
      simp only [map_mul, FreeGroup.lift_apply_of, hr, hp]
      group
    by_cases hap : a = p
    · rw [hap, hp']
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hr, hp, hq]
      group
    by_cases haq : a = q
    · rw [haq, hq']
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hr, hp, hq]
      group
    rw [(ho a hap haq har).2, FreeGroup.lift_apply_of, (ho a hap haq har).1]
  · by_cases har : a = r
    · rw [har, hr]
      simp only [map_mul, FreeGroup.lift_apply_of, hr', hp', hq']
      group
    by_cases hap : a = p
    · rw [hap, hp]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hr', hp', hq']
      group
    by_cases haq : a = q
    · rw [haq, hq]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hr', hq']
      group
    rw [(ho a hap haq har).1, FreeGroup.lift_apply_of, (ho a hap haq har).2]
  · simp only [quadraticWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      QuadraticFactor.word, map_mul, map_inv, FreeGroup.substEquiv_of, hr, hp, hq, mul_one,
      mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  · rw [FreeGroup.substEquiv_of, (ho a h1 h2 h3).1]

/-- An automorphism which fixes the generators of a list of factors fixes its quadratic word. -/
theorem apply_quadraticWord_eq {θ : FreeGroup α ≃* FreeGroup α} {fs : List (QuadraticFactor α)}
    (h : ∀ a ∈ fs.flatMap QuadraticFactor.support, θ (.of a) = .of a) :
    θ (quadraticWord fs) = quadraticWord fs := by
  rw [quadraticWord, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
  have h1 : ∀ a ∈ f.support, θ (.of a) = .of a := fun a ha => h a (List.mem_flatMap.2 ⟨f, hf, ha⟩)
  cases f with
  | comm a b =>
    have ha := h1 a (by simp [QuadraticFactor.support])
    have hb := h1 b (by simp [QuadraticFactor.support])
    simp [QuadraticFactor.word, ha, hb]
  | sq c =>
    have hc := h1 c (by simp [QuadraticFactor.support])
    simp [QuadraticFactor.word, hc]

/-- **Dyck's theorem, for groups.**  The group of a quadratic word on at least three generators is
the group of a quadratic word with a commutator. -/
theorem exists_comm_of_isQuadraticSystem [Fintype α] {fs : List (QuadraticFactor α)}
    (hfs : IsQuadraticSystem fs) (h3 : 3 ≤ Fintype.card α) :
    ∃ gs : List (QuadraticFactor α), IsQuadraticSystem gs ∧ (∃ a b, .comm a b ∈ gs) ∧
      Nonempty (PresentedGroup {quadraticWord fs} ≃* PresentedGroup {quadraticWord gs}) := by
  classical
  by_cases hcomm : ∃ a b, QuadraticFactor.comm a b ∈ fs
  · exact ⟨fs, hfs, hcomm, ⟨MulEquiv.refl _⟩⟩
  push Not at hcomm
  have hsq : ∀ f ∈ fs, ∃ c, f = .sq c := fun f hf => by
    cases f with
    | comm a b => exact absurd hf (hcomm a b)
    | sq c => exact ⟨c, rfl⟩
  have hlen : fs.length = Fintype.card α := by
    rw [← hfs.length_flatMap_support, List.length_flatMap,
      List.map_congr_left (g := fun _ => 1) fun f hf => ?_]
    · simp
    · obtain ⟨c, rfl⟩ := hsq f hf
      rfl
  obtain ⟨f₁, f₂, f₃, rest, rfl⟩ : ∃ f₁ f₂ f₃ rest, fs = f₁ :: f₂ :: f₃ :: rest := by
    match fs, hlen ▸ h3 with
    | f₁ :: f₂ :: f₃ :: rest, _ => exact ⟨f₁, f₂, f₃, rest, rfl⟩
  obtain ⟨p, rfl⟩ := hsq f₁ (by simp)
  obtain ⟨q, rfl⟩ := hsq f₂ (by simp)
  obtain ⟨r, rfl⟩ := hsq f₃ (by simp)
  obtain ⟨hnd, hmem⟩ := hfs
  simp only [List.flatMap_cons, QuadraticFactor.support, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, not_or] at hnd hmem
  obtain ⟨⟨hpq, hpr, hp⟩, ⟨hqr, hq⟩, hr, hrest⟩ := hnd
  obtain ⟨θ, hθ, hfix⟩ := exists_dyck hpq hpr hqr
  refine ⟨.sq r :: .comm p q :: rest, ⟨?_, fun a => ?_⟩, ⟨p, q, by simp⟩, ?_⟩
  · simp only [List.flatMap_cons, QuadraticFactor.support, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hpr, Ne.symm hqr, hr⟩, ⟨hpq, hp⟩, hq, hrest⟩
  · simp only [List.flatMap_cons, QuadraticFactor.support, List.cons_append, List.nil_append,
      List.mem_cons]
    rcases hmem a with h | h | h | h <;> simp [h]
  · obtain ⟨e⟩ := PresentedGroup.nonempty_mulEquiv_image θ
      {quadraticWord (.sq r :: .comm p q :: rest)}
    have h1 : θ (quadraticWord (.sq r :: .comm p q :: rest)) =
        quadraticWord (.sq p :: .sq q :: .sq r :: rest) := by
      have e1 := quadraticWord_append [.sq r, .comm p q] rest
      have e2 := quadraticWord_append [.sq p, .sq q, .sq r] rest
      simp only [List.cons_append, List.nil_append] at e1 e2
      rw [e1, e2, map_mul, hθ, apply_quadraticWord_eq fun a ha => hfix a (fun h => hp (h ▸ ha))
        (fun h => hq (h ▸ ha)) fun h => hr (h ▸ ha)]
    rw [Set.image_singleton, h1] at e
    exact ⟨e.symm⟩

end FurtherNotions.SurfaceCharacters
