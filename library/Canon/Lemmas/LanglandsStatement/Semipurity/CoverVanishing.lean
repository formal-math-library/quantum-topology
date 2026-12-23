import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Vanishing of extensions with supports on the members of a cover

If a finite family of opens covers a locally closed subset and the extensions out of the
extensions by zero from its traces on all their intersections vanish below a degree, so do those
from the subset itself.

## Main results

* `Semipurity.subsingleton_ext_of_openCover`.
-/

universe u

open CategoryTheory Limits Abelian TopologicalSpace LanglandsStatement

noncomputable section

namespace Semipurity

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] (M N : SheafOfModules.{u} R)

/-- No extensions below `b` out of the extension by zero from a subset. -/
def VanishBelow (b : ℕ) (Z : Set X) : Prop :=
  ∀ hZ : IsLocallyClosed Z, ∀ q < b, Subsingleton (Ext.{u} ((extendByZero hZ).obj M) N q)

variable {M N} {b : ℕ}

theorem vanishBelow_empty : VanishBelow M N b (∅ : Set X) := fun h₀ q _ =>
  subsingleton_of_forall_eq 0 fun α => by
    rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_empty h₀ rfl M).eq_of_src (𝟙 _) 0,
      Ext.mk₀_zero, Ext.zero_comp]

/-- Vanishing on an open part and on its complement gives it on the whole. -/
theorem VanishBelow.of_open_closed {Z O : Set X} (hO : IsOpen O) (h : VanishBelow M N b (O ∩ Z))
    (h' : VanishBelow M N b (Z \ O)) : VanishBelow M N b Z := fun hZ q hq => by
  have hY : IsLocallyClosed (O ∩ Z) := hO.isLocallyClosed.inter hZ
  have hR : IsLocallyClosed (Z \ O) := hZ.inter hO.isClosed_compl.isLocallyClosed
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY hZ Set.inter_subset_right hO rfl M
  obtain ⟨g, hg⟩ :=
    exists_isCanonical_of_closed hZ hR Set.sdiff_subset hO.isClosed_compl (Set.inter_comm _ _) M
  have hS := shortExact_of_isCanonical hf hg (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1)
    (by rw [Set.inter_comm]; exact Set.inter_union_sdiff Z O)
  have := h hY q hq
  have := h' hR q hq
  refine subsingleton_of_forall_eq 0 fun α => ?_
  obtain ⟨α', rfl⟩ := Ext.contravariant_sequence_exact₂ hS N α (Subsingleton.elim _ _)
  rw [Subsingleton.elim α' 0, Ext.comp_zero]

/-- Vanishing on a subset and on an open part gives it on the complement. -/
theorem VanishBelow.sdiff {Z O : Set X} (hZ : IsLocallyClosed Z) (hO : IsOpen O)
    (h : VanishBelow M N b Z) (h' : VanishBelow M N b (O ∩ Z)) :
    VanishBelow M N b (Z \ O) := fun hR q hq => by
  have hY : IsLocallyClosed (O ∩ Z) := hO.isLocallyClosed.inter hZ
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY hZ Set.inter_subset_right hO rfl M
  obtain ⟨g, hg⟩ :=
    exists_isCanonical_of_closed hZ hR Set.sdiff_subset hO.isClosed_compl (Set.inter_comm _ _) M
  have hS := shortExact_of_isCanonical hf hg (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1)
    (by rw [Set.inter_comm]; exact Set.inter_union_sdiff Z O)
  have := h hZ q hq
  refine subsingleton_of_forall_eq 0 fun α => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · have : Epi g := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi N g (Subsingleton.elim _ _)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hq'
    have := h' hY p (by omega)
    obtain ⟨α', rfl⟩ := Ext.contravariant_sequence_exact₃ hS N α (Subsingleton.elim _ _)
      rfl
    rw [Subsingleton.elim α' 0, Ext.comp_zero]

/-- **Vanishing on a cover.** -/
theorem subsingleton_ext_of_openCover {ι : Type*} [Fintype ι] (O : ι → Opens X) {Y : Set X}
    (hY : IsLocallyClosed Y) (hcov : Y ⊆ ⋃ i, (O i : Set X))
    (h : ∀ t : Finset ι, t.Nonempty → VanishBelow M N b ((↑(t.inf O) : Set X) ∩ Y)) :
    VanishBelow M N b Y := by
  classical
  have key : ∀ s t : Finset ι, VanishBelow M N b ((⋃ i ∈ s, (O i : Set X)) ∩ (↑(t.inf O) ∩ Y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro t; simpa using vanishBelow_empty
    | insert a s ha ih =>
      intro t
      let T := (⋃ i ∈ insert a s, (O i : Set X)) ∩ (↑(t.inf O) ∩ Y)
      let B' := (⋃ i ∈ s, (O i : Set X)) ∩ (↑(t.inf O) ∩ Y)
      have hA : (O a : Set X) ∩ T = ↑((insert a t).inf O) ∩ Y := by
        ext x
        simp only [T, Finset.inf_insert, Opens.coe_inf, Set.mem_inter_iff, Set.mem_iUnion,
          Finset.mem_insert, exists_prop]
        exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩,
          fun h => ⟨h.1.1, ⟨a, .inl rfl, h.1.1⟩, h.1.2, h.2⟩⟩
      have hB : T \ O a = B' \ O a := by
        ext x
        simp only [T, B', Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert,
          exists_prop]
        constructor
        · rintro ⟨⟨⟨i, rfl | hi, hx⟩, hY'⟩, hn⟩
          · exact absurd hx hn
          · exact ⟨⟨⟨i, hi, hx⟩, hY'⟩, hn⟩
        · rintro ⟨⟨⟨i, hi, hx⟩, hY'⟩, hn⟩
          exact ⟨⟨⟨i, .inr hi, hx⟩, hY'⟩, hn⟩
      have hAB : (O a : Set X) ∩ B' =
          (⋃ i ∈ s, (O i : Set X)) ∩ (↑((insert a t).inf O) ∩ Y) := by
        simp only [B', Finset.inf_insert, Opens.coe_inf]
        ac_rfl
      refine VanishBelow.of_open_closed (O := O a) (O a).isOpen
        (hA ▸ h _ (Finset.insert_nonempty a t)) (hB ▸ ?_)
      exact (ih t).sdiff ((isOpen_biUnion fun i _ => (O i).isOpen).isLocallyClosed.inter
        ((t.inf O).isOpen.isLocallyClosed.inter hY)) (O a).isOpen (hAB ▸ ih (insert a t))
  have := key Finset.univ ∅
  rwa [Finset.inf_empty, Opens.coe_top, Set.univ_inter,
    Set.inter_eq_right.2 (by simpa using hcov)] at this

end Semipurity
