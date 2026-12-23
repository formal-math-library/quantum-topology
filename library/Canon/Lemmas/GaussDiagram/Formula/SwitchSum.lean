/-
The alternating sum over the switches of crossings of a finite type invariant of long virtual knots.
-/
import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.Lemmas.GaussDiagram.Long.Moves
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Switched arrows and invariants of finite type

Switching an arrow of a family reverses it and changes its sign, as a crossing change does to a
classical diagram.  A diagram and the diagram with an arrow switched agree once this arrow is
deleted, so an invariant that vanishes on more than `n` dashed arrows also has vanishing
alternating sum over the switches of any more than `n` arrows.

## Main results

* `Virtual.VirtualLongKnot.IsFiniteTypeLE.sum_switch_eq_zero`.
-/

open Finset

namespace Virtual.VirtualLongKnot

variable {A : Type*} [AddCommGroup A] {κ : Type*} [DecidableEq κ]

/-- If `g T W` does not see the elements of `W` in `T` and every `g T` has vanishing alternating
sum over the subsets of `U`, then so has `T ↦ g T ∅`. -/
theorem sum_powerset_eq_zero_of_invisible (U : Finset κ) (g : Finset κ → Finset κ → A)
    (h : ∀ T ⊆ U, ∑ W ∈ U.powerset, (-1 : ℤ) ^ W.card • g T W = 0)
    (hg : ∀ W ⊆ U, ∀ a ∈ W, ∀ T ⊆ U, a ∉ T → g (insert a T) W = g T W) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card • g T ∅ = 0 := by
  have hz : ∀ W ∈ U.powerset, W ≠ ∅ → ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card • g T W = 0 := by
    intro W hW hne
    rw [mem_powerset] at hW
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hne
    have haU : a ∉ U.erase a := notMem_erase a U
    rw [← insert_erase (hW ha), sum_powerset_insert haU, ← sum_add_distrib]
    refine sum_eq_zero fun T hT => ?_
    rw [mem_powerset] at hT
    have haT : a ∉ T := fun hc => haU (hT hc)
    rw [hg W hW a ha T (hT.trans (erase_subset _ _)) haT, card_insert_of_notMem haT, ← add_smul,
      pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
  have h0 : ∑ W ∈ U.powerset, (-1 : ℤ) ^ W.card •
      ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card • g T W = 0 := by
    simp only [smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun T hT => ?_
    simp only [smul_comm _ ((-1 : ℤ) ^ T.card), ← smul_sum]
    rw [h T (mem_powerset.1 hT), smul_zero]
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset U)
    fun W hW hne => by rw [hz W hW hne, smul_zero]] at h0
  simpa using h0

variable [Fintype κ]

/-- **Switches and finite type.**  Let `D T` be the diagram of a family of arrows with the arrows
of `T` switched, reversed with the opposite sign.  An invariant of long virtual knots of finite
type of order at most `n` has vanishing alternating sum over the subsets `T` of any set of more
than `n` arrows. -/
theorem IsFiniteTypeLE.sum_switch_eq_zero {n : ℕ} {v : VirtualLongKnot → A}
    (hv : IsFiniteTypeLE n v) (w : κ × Bool → ℝ) (ε : κ → ℤˣ) (U : Finset κ) (hU : n < U.card)
    (D : Finset κ → BasedGaussDiagram)
    (hD : ∀ T ⊆ U, (D T).IsCodeOf (fun x => if x.1 ∈ T then w (x.1, !x.2) else w x)
      fun c => if c ∈ T then -ε c else ε c) :
    ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card • v (ofDiagram (D T)) = 0 := by
  classical
  let wT : Finset κ → κ × Bool → ℝ := fun T x => if x.1 ∈ T then w (x.1, !x.2) else w x
  let εT : Finset κ → κ → ℤˣ := fun T c => if c ∈ T then -ε c else ε c
  have hw : Function.Injective w := by
    have h := (hD ∅ (empty_subset U)).injective
    simpa using h
  have hwT : ∀ T, Function.Injective (wT T) := by
    rintro T ⟨c, b⟩ ⟨c', b'⟩ he
    simp only [wT] at he
    split_ifs at he with h h' h'
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (hw he)
      exact Prod.ext h1 (Bool.not_inj h2)
    · exact absurd ((Prod.mk.inj (hw he)).1 ▸ h) h'
    · exact absurd ((Prod.mk.inj (hw he)).1 ▸ h') h
    · exact hw he
  choose E hE using fun T W : Finset κ => BasedGaussDiagram.exists_isCodeOf
    (w := fun x : {c // c ∉ W} × Bool => wT T (x.1.1, x.2))
    (fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hwT T hxy)
      exact Prod.ext (Subtype.ext h1) h2)
    (fun c : {c // c ∉ W} => εT T c.1)
  have hcongr : ∀ W, ∀ a ∈ W, ∀ T, E (insert a T) W = E T W := by
    intro W a ha T
    refine (hE (insert a T) W).unique ?_
    have e1 : ∀ c : {c // c ∉ W}, (c.1 ∈ insert a T ↔ c.1 ∈ T) := fun c =>
      mem_insert.trans (or_iff_right fun hc => c.2 (hc ▸ ha))
    convert hE T W using 1
    · funext x
      simp [wT, e1]
    · funext c
      simp [εT, e1]
  have hrestrict : ∀ T ⊆ U, ∀ W ⊆ U, ∀ f : Fin (2 * (D T).arrows) ≃ κ × Bool,
      StrictMono (wT T ∘ f) →
      (∀ i, (f i).2 = (D T).isHead i ∧ f ((D T).partner i) = ((f i).1, !(f i).2) ∧
        εT T (f i).1 = (D T).sign i) →
      E T W = (D T).restrict ((D T).heads \ W.image fun c => f.symm (c, true)) := by
    intro T hT W hW f hf hfD
    refine BasedGaussDiagram.eq_restrict_of_isCodeOf hf hfD Subtype.val_injective (hE T W)
      fun i => ?_
    simp only [mem_sdiff, BasedGaussDiagram.heads, mem_filter, mem_univ, true_and, mem_image,
      Subtype.exists, exists_prop, exists_eq_right, not_exists, not_and]
    refine and_congr_right fun hi => ⟨fun h hc => h _ hc ?_, fun h c hc he => h ?_⟩
    · rw [Equiv.symm_apply_eq]
      exact Prod.ext rfl ((hfD i).1.trans hi).symm
    · rw [← he, Equiv.apply_symm_apply]
      exact hc
  let g : Finset κ → Finset κ → A := fun T W => v (ofDiagram (E T W))
  have hft : ∀ T ⊆ U, ∑ W ∈ U.powerset, (-1 : ℤ) ^ W.card • g T W = 0 := by
    intro T hT
    obtain ⟨f, hf, hfD⟩ := hD T hT
    have hφ : Function.Injective fun c : κ => f.symm (c, true) := fun c c' hc =>
      congrArg Prod.fst (f.symm.injective hc)
    have hS : U.image (fun c => f.symm (c, true)) ⊆ (D T).heads := by
      intro i hi
      obtain ⟨c, -, rfl⟩ := mem_image.1 hi
      rw [BasedGaussDiagram.heads, mem_filter, ← (hfD _).1]
      simp
    have h := hv (D T) _ hS (by rwa [card_image_of_injective _ hφ])
    rw [powerset_image, sum_image (fun a _ b _ hab => image_injective hφ hab)] at h
    refine (sum_congr rfl fun W hW => ?_).trans h
    rw [card_image_of_injective _ hφ, ← hrestrict T hT W (mem_powerset.1 hW) f hf hfD]
  have hg : ∀ W ⊆ U, ∀ a ∈ W, ∀ T ⊆ U, a ∉ T → g (insert a T) W = g T W :=
    fun W _ a ha T _ _ => congrArg (fun X => v (ofDiagram X)) (hcongr W a ha T)
  have hempty : ∀ T ⊆ U, E T ∅ = D T := fun T hT =>
    (hE T ∅).unique ((hD T hT).comp_equiv (Equiv.subtypeUnivEquiv fun c => notMem_empty c))
  refine (sum_congr rfl fun T hT => ?_).trans (sum_powerset_eq_zero_of_invisible U g hft hg)
  show _ = (-1 : ℤ) ^ T.card • v (ofDiagram (E T ∅))
  rw [hempty T (mem_powerset.1 hT)]

end Virtual.VirtualLongKnot
