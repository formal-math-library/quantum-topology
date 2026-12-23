/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Chain
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CoordinateExtension

/-!
# The zeros of several coordinates, one at a time

Coordinates that the group multiplies by characters, each where those of larger rank vanish, are put
to zero one at a time, the largest rank first.  So the inclusion of their common zeros has twisted
adjoints.

## Main definitions

* `FurtherTheory.IsEntryFamily`: the coordinates, with translations and characters.
* `FurtherTheory.IsEntryFamily.locus`: the points where some of the coordinates vanish.

## Main results

* `FurtherTheory.IsEntryFamily.hasTwistedAdjoints`
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherNotions.OblomkovRozansky (IsWeightedTranslation)

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {ι : Type*}

/-- Coordinates `x a` with translations `k a`.  The group multiplies each of them by a character
`w a`, where those of larger rank vanish. -/
structure IsEntryFamily (S : BorelSpace G R₀ n ℓ) (rank : ι → ℕ) (x : ι → S.Point → ℂ)
    (k : ι → S.Point → ℂ → S.Point) (w : ι → EquivGroup G n ℓ →* ℂˣ) : Prop where
  translation : ∀ a, IsWeightedTranslation S (x a) (k a) fun s => w a (strongIncl G n ℓ s)
  apply_of_ne : ∀ a b, a ≠ b → ∀ z t, x a (k b z t) = x a z
  character_mem : ∀ a, (fun h => (w a h : ℂ)) ∈ equivGroupRing R₀ n ℓ
  apply_smul : ∀ a h z, (∀ b, rank a < rank b → x b z = 0) → x a (h • z) = w a h * x a z

namespace IsEntryFamily

variable {rank : ι → ℕ} {x : ι → S.Point → ℂ} {k : ι → S.Point → ℂ → S.Point}
  {w : ι → EquivGroup G n ℓ →* ℂˣ} (h : IsEntryFamily S rank x k w)

/-- The points where the coordinates of a set vanish that contains those of larger rank. -/
def locus (A : Finset ι) (hA : ∀ a ∈ A, ∀ b, rank a < rank b → b ∈ A) :
    SubMulAction (EquivGroup G n ℓ) S.Point where
  carrier := {z | ∀ a ∈ A, x a z = 0}
  smul_mem' g z hz a ha := by
    rw [h.apply_smul a g z fun b hb => hz b (hA a ha b hb), hz a ha, mul_zero]

instance (A : Finset ι) (hA : ∀ a ∈ A, ∀ b, rank a < rank b → b ∈ A) :
    Fact (S.IsClosedLocus (h.locus A hA)) :=
  ⟨fun _ hz a ha => hz _ (h.translation a).isTranslation.mem fun _ hy => hy a ha⟩

section Step

variable {A B : Finset ι} {hA : ∀ a ∈ A, ∀ b, rank a < rank b → b ∈ A}
  {hB : ∀ a ∈ B, ∀ b, rank a < rank b → b ∈ B} {a : ι}

include h in
theorem translate_mem (ha : a ∉ B) {z : S.Point} (hz : ∀ b ∈ B, x b z = 0) (t : ℂ) :
    ∀ b ∈ B, x b (k a z t) = 0 := fun b hb =>
  (h.apply_of_ne b a (fun e => ha (e ▸ hb)) z t).trans (hz b hb)

theorem isTranslation_locus (ha : a ∉ B) :
    IsTranslation (S.restrictSpace (h.locus B hB)).ring (fun z => x a z.1)
      fun z t => ⟨k a z.1 t, h.translate_mem ha z.2 t⟩ where
  mem := ⟨x a, (h.translation a).isTranslation.mem, rfl⟩
  zero z := Subtype.ext ((h.translation a).isTranslation.zero z.1)
  add z t := (h.translation a).isTranslation.add z.1 t
  affine := by
    rintro _ ⟨b, hb, rfl⟩
    replace hb := (h.translation a).isTranslation.affine hb
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨hy, c, hc⟩ := hy
      exact Algebra.subset_adjoin ⟨⟨y, hy, rfl⟩, c, fun z t => hc z.1 t⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add y y' _ _ hy hy' => exact add_mem hy hy'
    | mul y y' _ _ hy hy' => exact mul_mem hy hy'

variable [DecidableEq ι]

/-- The projection of the points where one coordinate less vanishes. -/
def drop (hB : ∀ b ∈ A.erase a, ∀ c, rank b < rank c → c ∈ A.erase a)
    (z : (S.restrictSpace (h.locus (A.erase a) hB)).Point) :
    (S.restrictSpace (h.locus A hA)).Point :=
  ⟨k a z.1 (-x a z.1), fun b hb => by
    by_cases e : b = a
    · rw [e, (h.translation a).isTranslation.add, add_neg_cancel]
    · exact h.translate_mem (Finset.notMem_erase a A) z.2 _ b (Finset.mem_erase.2 ⟨e, hb⟩)⟩

/-- One more coordinate vanishes. -/
def step (ha : a ∈ A) (hB : ∀ b ∈ A.erase a, ∀ c, rank b < rank c → c ∈ A.erase a) :
    SplitEquation (S.restrictSpace (h.locus A hA))
      (S.restrictSpace (h.locus (A.erase a) hB)) where
  toFun z := ⟨z.1, fun b hb => z.2 b (Finset.mem_of_mem_erase hb)⟩
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  map_smul _ _ := rfl
  eqn z := x a z.1
  eqn_mem := ⟨x a, (h.translation a).isTranslation.mem, rfl⟩
  character := w a
  character_mem := h.character_mem a
  eqn_smul g z := h.apply_smul a g z.1 fun b hb =>
    z.2 b (Finset.mem_erase.2 ⟨fun e => hb.ne (e ▸ rfl), hA a ha b hb⟩)
  eqn_toFun z := z.2 a ha
  retract := h.drop hB
  lift := liftAlong (h.drop hB) <| by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, FurtherNotions.OblomkovRozansky.IsTranslation.comp_mem (h.translation a).isTranslation
      (f := id) (fun _ => id) (neg_mem (h.translation a).isTranslation.mem) hb, rfl⟩
  lift_smul s b c e z := (e _).trans (congrArg b.1 (Subtype.ext (by
    show strongIncl G n ℓ s • k a z.1 (-x a z.1) =
      k a (strongIncl G n ℓ s • z.1) (-x a (strongIncl G n ℓ s • z.1))
    rw [(h.translation a).coordinate_smul, ← mul_neg, (h.translation a).translate_smul])))
  lift_toFun b z := congrArg b.1 (Subtype.ext (by
    show k a z.1 (-x a z.1) = z.1
    rw [z.2 a ha, neg_zero, (h.translation a).isTranslation.zero]))
  lift_eq _ _ := rfl
  exists_eq_mul b hb e := by
    obtain ⟨g, hg, e'⟩ := (h.isTranslation_locus (hB := hB)
      (Finset.notMem_erase a A)).exists_eq_smul (regularMaps_complex.2 hb) fun z hz =>
        e ⟨z.1, fun b hb => by
          by_cases hba : b = a
          · exact hba ▸ hz
          · exact z.2 b (Finset.mem_erase.2 ⟨hba, hb⟩)⟩
    exact ⟨g, regularMaps_complex.1 hg, e'⟩
  eq_zero b hb := (h.isTranslation_locus (hB := hB)
    (Finset.notMem_erase a A)).eq_zero_of_smul_eq_zero (regularMaps_complex.2 hb)

end Step

theorem hasTwistedAdjoints_locus (A : Finset ι)
    (hA : ∀ a ∈ A, ∀ b, rank a < rank b → b ∈ A) :
    HasTwistedAdjoints (S.inclusion (h.locus A hA)) (∏ a ∈ A, w a * ((MonoidHom.snd ℂˣ ℂˣ).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹) A.card := by
  classical
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact hasTwistedAdjoints_inclusion _ fun z a ha => absurd ha (Finset.notMem_empty a)
    · obtain ⟨a, ha, hr⟩ := A.exists_min_image rank hne
      have hB : ∀ b ∈ A.erase a, ∀ c, rank b < rank c → c ∈ A.erase a := fun b hb c hc =>
        have hb := Finset.mem_of_mem_erase hb
        Finset.mem_erase.2 ⟨fun e => ((hr b hb).trans_lt hc).ne (e ▸ rfl), hA b hb c hc⟩
      rw [← Finset.mul_prod_erase A _ ha, ← Finset.card_erase_add_one ha, add_comm]
      exact (h.step (hA := hA) ha hB).hasTwistedAdjoints.comp (ih _ (Finset.erase_ssubset ha) hB)

include h in
/-- The inclusion of the zeros of all coordinates has twisted adjoints. -/
theorem hasTwistedAdjoints [Fintype ι] {V : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus V)] (hV : ∀ z, z ∈ V ↔ ∀ a, x a z = 0) :
    HasTwistedAdjoints (S.inclusion V) (∏ a, w a * ((MonoidHom.snd ℂˣ ℂˣ).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹) (Fintype.card ι) :=
  (h.hasTwistedAdjoints_locus Finset.univ fun _ _ b _ => Finset.mem_univ b).of_eq
    (SetLike.ext fun z => ⟨fun hz => (hV z).2 fun a => hz a (Finset.mem_univ a),
      fun hz a _ => (hV z).1 hz a⟩)

end IsEntryFamily

end FurtherTheory
