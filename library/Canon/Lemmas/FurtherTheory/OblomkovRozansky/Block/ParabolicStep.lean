/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.KoszulUniversal

/-!
# From one parabolic subgroup to another

The points with `g` in a parabolic subgroup are given, among those of a larger one, by the entries
of `g` below the smaller diagonal blocks, which are a regular sequence.

## Main definitions

* `FurtherTheory.locusMorphism`: the inclusion of a locus in a larger one.

## Main results

* `FurtherTheory.isLowerStep`: operators extend, and the entries are a regular sequence.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The inclusion of a locus in a larger one. -/
def locusMorphism {V V' : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)]
    [Fact (S.IsClosedLocus V')] (h : V ≤ V') :
    Morphism (S.restrictSpace V) (S.restrictSpace V') where
  toFun z := ⟨z.1, h z.2⟩
  copies := RelEmbedding.refl _
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  map_smul _ _ := rfl

section Lower

variable {n : ℕ} {A B R : Finset (Root n 1)}

/-- Without one of the narrowest positions outside a smaller set, a set closed under widening stays
closed. -/
theorem exists_isWideClosed_erase_of_ssubset (hA : IsWideClosed A) (hB : IsWideClosed B)
    (h : B ⊂ A) : ∃ a ∈ A, a ∉ B ∧ IsWideClosed (A.erase a) := by
  obtain ⟨a, ha, hmin⟩ := (A \ B).exists_min_image (fun a => (a.col : ℕ) - a.row)
    (Finset.sdiff_nonempty.2 h.2)
  obtain ⟨ha, haB⟩ := Finset.mem_sdiff.1 ha
  refine ⟨a, ha, haB, fun b hb d h₁ h₂ => ?_⟩
  obtain ⟨hba, hbA⟩ := Finset.mem_erase.1 hb
  refine Finset.mem_erase.2 ⟨fun e => hba ?_, hA b hbA d h₁ h₂⟩
  subst e
  have := hmin b (Finset.mem_sdiff.2 ⟨hbA, fun h => haB (hB b h d h₁ h₂)⟩)
  have := Fin.le_iff_val_le_val.1 h₁
  have := Fin.le_iff_val_le_val.1 h₂
  have := Fin.lt_def.1 b.row_lt_col
  exact Root.ext' (Subsingleton.elim _ _) (Fin.ext (by omega)) (Fin.ext (by omega))

theorem lowerLocus_mono (hA : IsWideClosed A) (hB : IsWideClosed B) (h : B ⊆ A) :
    lowerLocus A hA ≤ lowerLocus B hB :=
  fun _ hz b hb => hz b (h hb)

/-- The inclusion of the points where more entries vanish: operators extend, and the additional
entries are a regular sequence. -/
def IsLowerStep (hR : IsWideClosed R) (hA : IsWideClosed A) (h : A ⊆ R) : Prop :=
  ExtendsOperators (locusMorphism (lowerLocus_mono hR hA h)) ∧
    ∀ {ι : Type} [Fintype ι] {e : ι → Root n 1}, Function.Injective e →
      (∀ b, b ∈ Set.range e ↔ b ∈ R ∧ b ∉ A) →
        IsKoszulExact (S := lowerSpace A hA) (locusMorphism (lowerLocus_mono hR hA h)).toFun
          (fun k => ⟨fun z => lowerG (e k) z.1, lowerG (e k), g_mem_reducedRing _ _, rfl⟩)
          fun k s => lowerTwist (e k) (strongIncl Unit n 2 s)

theorem isLowerStep_self (hR : IsWideClosed R) : IsLowerStep hR hR subset_rfl := by
  refine ⟨fun W Y _ _ _ _ ρ σ ρ' σ' _ _ p A hA => ⟨A, hA, fun m => rfl⟩, fun {ι} _ e _ he => ?_⟩
  have : IsEmpty ι := ⟨fun k => by simpa using (he (e k)).1 ⟨k, rfl⟩⟩
  exact isKoszulExact_of_isEmpty (fun z => ⟨z, rfl⟩) _ _

theorem IsLowerStep.erase {hR : IsWideClosed R} {hA : IsWideClosed A} {h : A ⊆ R}
    (H : IsLowerStep hR hA h) {a : Root n 1} (ha : a ∈ A) (hB : IsWideClosed (A.erase a)) :
    IsLowerStep hR hB ((Finset.erase_subset a A).trans h) := by
  obtain ⟨lift, h₁, h₂, -⟩ := exists_equivariantLift (lowerIncl A hA hB)
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩)
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) (fun k : Empty => k.elim)
    (fun k => k.elim) linearIndependent_empty_type
  let E := lowerStep ha hB lift h₁ h₂
  refine ⟨fun W Y _ _ _ _ ρ σ ρ' σ' hρ hρ' p C hC => ?_, fun {κ} _ f hf hf' => ?_⟩
  · obtain ⟨D, hD, eD⟩ := H.1 hρ hρ' hC
    obtain ⟨D', hD', eD'⟩ := E.exists_lift hρ hρ' hD
    refine ⟨D', hD', fun m => ?_⟩
    have e : ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
        (m : (lowerSpace (A.erase a) hB).cochains W), pullC (locusMorphism
          (lowerLocus_mono hR hB ((Finset.erase_subset a A).trans h))) m =
            pullC (locusMorphism (lowerLocus_mono hR hA h)) (E.res m) := fun m =>
      Subtype.ext (funext fun T => funext fun z =>
        (E.coe_res m T (locusMorphism (lowerLocus_mono hR hA h) |>.toFun z)).symm)
    rw [e, e, eD', eD]
  · classical
    obtain ⟨k, hk⟩ := (hf' a).2 ⟨h ha, Finset.notMem_erase a A⟩
    refine IsKoszulExact.of_equation E (i := (locusMorphism (lowerLocus_mono hR hA h)).toFun)
      (g := fun k => ⟨fun z => lowerG (f k) z.1, lowerG (f k), g_mem_reducedRing _ _, rfl⟩)
      (χ := fun k s => lowerTwist (f k) (strongIncl Unit n 2 s)) (fun l s z => ?_) (a := k)
      (Subtype.ext (funext fun z => congrArg (lowerG · z.1) hk))
      (H.2 (hf.comp Subtype.val_injective) fun b => ?_)
    · refine (hasWeight_lowerG (f l) s z.1).trans (congrArg (· * lowerG (f l) z.1) ?_)
      exact (Units.inv_mul_cancel_right _ s.2.2.2).symm
    · refine ⟨?_, fun hb => ?_⟩
      · rintro ⟨⟨l, hl⟩, rfl⟩
        obtain ⟨h₁, h₂⟩ := (hf' (f l)).1 ⟨l, rfl⟩
        exact ⟨h₁, fun h => h₂ (Finset.mem_erase.2 ⟨fun e => hl (hf (e.trans hk.symm)), h⟩)⟩
      · obtain ⟨l, rfl⟩ := (hf' b).2 ⟨hb.1, fun h => hb.2 (Finset.mem_of_mem_erase h)⟩
        exact ⟨⟨l, fun e => hb.2 (e ▸ hk ▸ ha)⟩, rfl⟩

theorem isLowerStep (hR : IsWideClosed R) (hB : IsWideClosed B) (h : B ⊆ R) :
    IsLowerStep hR hB h := by
  suffices ∀ (A : Finset (Root n 1)) (hA : IsWideClosed A) (hBA : B ⊆ A) (hAR : A ⊆ R),
      IsLowerStep hR hA hAR → IsLowerStep hR hB h from this R hR h subset_rfl (isLowerStep_self hR)
  intro A
  induction A using Finset.strongInduction with
  | _ A ih =>
    intro hA hBA hAR H
    rcases hBA.eq_or_ssubset with rfl | hlt
    · exact H
    · obtain ⟨a, ha, haB, hE⟩ := exists_isWideClosed_erase_of_ssubset hA hB hlt
      exact ih _ (Finset.erase_ssubset ha) hE (fun b hb => Finset.mem_erase.2
        ⟨fun e => haB (e ▸ hb), hBA hb⟩) _ (H.erase ha hE)

/-- The inclusion of the points with `g` in a smaller parabolic subgroup: operators extend, and the
entries that vanish there are a regular sequence. -/
theorem isParabolicStep {b c : Fin n → ℕ} (hb : Monotone b) (hc : Monotone c)
    (h : outerRoots b ⊆ outerRoots c) (h' : parabolicLocus c hc ≤ parabolicLocus b hb) :
    ExtendsOperators (locusMorphism h') ∧
      ∀ {ι : Type} [Fintype ι] {e : ι → Root n 1}, Function.Injective e →
        (∀ k, k ∈ Set.range e ↔ k ∈ outerRoots c ∧ k ∉ outerRoots b) →
          IsKoszulExact (S := parabolicSpace b hb) (locusMorphism h').toFun
            (fun k => ⟨fun z => lowerG (e k) z.1, lowerG (e k), g_mem_reducedRing _ _, rfl⟩)
            fun k s => lowerTwist (e k) (strongIncl Unit n 2 s) := by
  have H := isLowerStep (isWideClosed_outerRoots hc) (isWideClosed_outerRoots hb) h
  suffices ∀ {V V' : SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point}
      [Fact ((reducedSpace n).IsClosedLocus V)] [Fact ((reducedSpace n).IsClosedLocus V')],
      lowerLocus _ (isWideClosed_outerRoots hc) = V →
      lowerLocus _ (isWideClosed_outerRoots hb) = V' → ∀ h' : V ≤ V',
        ExtendsOperators (locusMorphism h') ∧
          ∀ {ι : Type} [Fintype ι] {e : ι → Root n 1}, Function.Injective e →
            (∀ k, k ∈ Set.range e ↔ k ∈ outerRoots c ∧ k ∉ outerRoots b) →
              IsKoszulExact (S := (reducedSpace n).restrictSpace V') (locusMorphism h').toFun
                (fun k => ⟨fun z => lowerG (e k) z.1, lowerG (e k), g_mem_reducedRing _ _, rfl⟩)
                fun k s => lowerTwist (e k) (strongIncl Unit n 2 s) from
    this (lowerLocus_outerRoots hc) (lowerLocus_outerRoots hb) h'
  rintro V V' _ _ rfl rfl h'
  exact H

end Lower

end FurtherTheory
