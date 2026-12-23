/-
Diagrams on some of the strands.
-/
import Canon.Lemmas.FurtherTheory.LogTreeChange
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.StrandAction
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.Jacobi.Wheeling.WheeledEmbed

/-!
# Diagrams on some of the strands

Deleting strands, or colours, sends a Jacobi diagram with a leg on one of them to zero and keeps the
other diagrams. This is a map of algebras for stacking, it commutes with the symmetrization map, and
it keeps the diagrams with a cycle.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.keepSites`: the deletion of the sites that are not kept.
* `FurtherTheory.StringLinkIntegral.keepSites_mul`: it is multiplicative.
* `FurtherTheory.StringLinkIntegral.keepSites_symmEquiv`: it commutes with symmetrization.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Jacobi Jacobi.TangleDiagram Kontsevich Kontsevich.stringLinkIntegral

variable {m n : ℕ}

/-- The deletion of all sites but the sites `e i`: a diagram with a leg at another site goes to
zero, and a diagram without such a leg is kept. -/
def keepSites (K : SiteKind) (e : Fin n ↪o Fin m) :
    TangleSpace ℂ (fun _ : Fin m => K) →ₗ[ℂ] TangleSpace ℂ (fun _ : Fin n => K) :=
  TangleSpace.restrictSites ℂ (fun _ => K) (fun _ => K) e.injective fun _ => rfl

variable {K : SiteKind} {e : Fin n ↪o Fin m}

/-- All legs lie at sites that are kept exactly if there is no leg at the other sites. -/
theorem forall_exists_mem_legs_iff {D : TangleDiagram (Fin m)} :
    (∀ l, ∃ t, l ∈ D.legs (e t)) ↔ ∀ s ∉ Set.range e, D.numLegs s = 0 := by
  constructor
  · intro h s hs
    by_contra h0
    obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h0)
    exact D.not_forall_exists_mem_legs_of_mem (fun t ht => hs ⟨t, ht⟩) hl h
  · intro h l
    obtain ⟨s, hs⟩ := D.legs_cover l
    by_cases hr : s ∈ Set.range e
    · obtain ⟨t, rfl⟩ := hr
      exact ⟨t, hs⟩
    · exact absurd (List.length_pos_of_mem hs) (by rw [← numLegs, h s hr]; exact lt_irrefl 0)

/-- A diagram with a leg at a site that is not kept goes to zero. -/
theorem keepSites_of_eq_zero {D : TangleDiagram (Fin m)} (h : ¬ ∀ l, ∃ t, l ∈ D.legs (e t)) :
    keepSites K e (TangleSpace.of ℂ _ D) = 0 := by
  rw [keepSites, TangleSpace.restrictSites_of, dif_neg h]

/-- A diagram without legs at the sites that are not kept is kept. -/
theorem keepSites_of {D : TangleDiagram (Fin m)} (hD : ∀ l, ∃ t, l ∈ D.legs (e t)) :
    keepSites K e (TangleSpace.of ℂ _ D) = TangleSpace.of ℂ _ (D.restrictSites e.injective hD) := by
  rw [keepSites, TangleSpace.restrictSites_of, dif_pos hD]

/-- The deletion keeps the degree. -/
theorem keepSites_mem_degreePart (d : ℕ) (x : TangleSpace ℂ (fun _ : Fin m => K))
    (hx : x ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => K) d) :
    keepSites K e x ∈ TangleSpace.degreePart ℂ (fun _ : Fin n => K) d := by
  refine (Submodule.span_le (p := (TangleSpace.degreePart ℂ (fun _ : Fin n => K) d).comap
    (keepSites K e))).mpr ?_ hx
  rintro _ ⟨D, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
  · rw [keepSites_of hD]
    exact TangleSpace.of_mem_degreePart ℂ _ (D.restrictSites e.injective hD)
  · rw [keepSites_of_eq_zero hD]
    exact Submodule.zero_mem _

/-- The deletion keeps the diagrams with a cycle. -/
theorem keepSites_mem_cyclePart {x : TangleSpace ℂ (fun _ : Fin m => K)}
    (hx : x ∈ TangleSpace.cyclePart ℂ (fun _ : Fin m => K)) :
    keepSites K e x ∈ TangleSpace.cyclePart ℂ (fun _ : Fin n => K) := by
  refine (Submodule.span_le (p := (TangleSpace.cyclePart ℂ (fun _ : Fin n => K)).comap
    (keepSites K e))).mpr ?_ hx
  rintro _ ⟨D, hc, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
  · rw [keepSites_of hD]
    exact Submodule.subset_span ⟨D.restrictSites e.injective hD, hc, rfl⟩
  · rw [keepSites_of_eq_zero hD]
    exact Submodule.zero_mem _

/-- **The deletion of strands is multiplicative** for stacking. -/
theorem keepSites_mul (x y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    keepSites SiteKind.interval e (x * y) =
      keepSites SiteKind.interval e x * keepSites SiteKind.interval e y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      have hst : (∀ l, ∃ t, l ∈ (D.stack E).legs (e t)) ↔
          (∀ l, ∃ t, l ∈ D.legs (e t)) ∧ ∀ l, ∃ t, l ∈ E.legs (e t) := by
        simp only [forall_exists_mem_legs_iff, ← forall_and]
        refine forall₂_congr fun s _ => ?_
        change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).length = 0 ↔ _
        simp [numLegs]
      rw [TangleSpace.of_mul_of_eq_of_stack]
      by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
      · by_cases hE : ∀ l, ∃ t, l ∈ E.legs (e t)
        · rw [keepSites_of hD, keepSites_of hE, keepSites_of (hst.mpr ⟨hD, hE⟩),
            TangleSpace.of_mul_of_eq_of_stack]
          rfl
        · rw [keepSites_of_eq_zero hE, mul_zero, keepSites_of_eq_zero fun h => hE (hst.mp h).2]
      · rw [keepSites_of_eq_zero hD, zero_mul, keepSites_of_eq_zero fun h => hD (hst.mp h).1]
    | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
  | hadd x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

/-- The deletion of strands keeps the empty diagram. -/
theorem keepSites_one : keepSites SiteKind.interval e 1 = 1 := by
  refine (keepSites_of (D := TangleDiagram.empty (Fin m)) fun l => l.elim).trans ?_
  rfl

/-- A closed diagram on a strand that is kept is kept. -/
theorem keepSites_onStrand (i : Fin n) (a : ClosedSpace ℂ) :
    keepSites SiteKind.interval e (onStrand (e i) a) = onStrand i a := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof C =>
    have hC : ∀ l, ∃ t, l ∈ (C.placeAt (e i)).legs (e t) := fun l => ⟨i, by
      rw [placeAt_legs_self]
      exact C.mem_legs_unit l⟩
    rw [onStrand_of, onStrand_of, keepSites_of hC]
    refine TangleSpace.of_iso (Iso.of_same (V := C.V) (L := C.L) rfl (fun t => ?_) ..)
    change (C.placeAt (e i)).legs (e t) = (C.placeAt i).legs t
    by_cases ht : t = i
    · rw [ht, placeAt_legs_self, placeAt_legs_self]
    · rw [placeAt_legs_of_ne i C ht, placeAt_legs_of_ne (e i) C fun h => ht (e.injective h)]
      rfl
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- A closed diagram of positive degree on a strand that is deleted goes to zero. -/
theorem keepSites_onStrand_eq_zero {i : Fin m} (hi : i ∉ Set.range e) {d : ℕ} (hd : d ≠ 0)
    {a : ClosedSpace ℂ} (ha : a ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle) d) :
    keepSites SiteKind.interval e (onStrand i a) = 0 := by
  refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ha
  · rintro _ ⟨C, rfl, rfl⟩
    rw [onStrand_of]
    refine keepSites_of_eq_zero fun h => hd ?_
    rw [forall_exists_mem_legs_iff] at h
    have h0 := h i hi
    rw [numLegs, placeAt_legs_self] at h0
    have hL : IsEmpty C.L := ⟨fun l => by
      have hl := C.mem_legs_unit l
      rw [List.length_eq_zero_iff.mp h0] at hl
      exact List.not_mem_nil hl⟩
    have hV : IsEmpty C.V := ⟨fun v => hL.elim (C.linked_leg v).choose⟩
    change (Fintype.card C.V + Fintype.card C.L) / 2 = 0
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  · simp
  · simp only [map_add, hx, hy, add_zero]
  · simp only [map_smul, hx, smul_zero]

/-- The sites of a finite ordinal are those that are not kept and those that are kept. -/
theorem perm_finRange {r : Fin m → Option (Fin n)} (h : Function.IsPartialInv e r) :
    (List.finRange m).Perm
      (((List.finRange m).filter fun s => (r s).isNone) ++ (List.finRange n).map e) := by
  refine (List.filter_append_perm (fun s => (r s).isNone) (List.finRange m)).symm.trans
    (List.Perm.append_left _ ?_)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _)
    ((List.nodup_finRange n).map h.injective)).mpr fun s => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map]
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (fun hn : r s = none => by simp [hn] at hs)
    exact ⟨t, (h t s).mp ht⟩
  · rintro ⟨t, rfl⟩
    simp [(h t (e t)).mpr rfl]

/-- **The deletion commutes with the symmetrization map.** -/
theorem keepSites_symmEquiv (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    keepSites SiteKind.interval e (LogTree.symmEquiv m x) =
      LogTree.symmEquiv n (keepSites SiteKind.asterisk e x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
    · have h := e.injective.isPartialInv
      have hemb : TangleSpace.of ℂ (fun _ : Fin m => SiteKind.asterisk) D =
          TangleSpace.embedSites ℂ (fun _ => SiteKind.asterisk) (fun _ => SiteKind.asterisk) h
            (fun _ => rfl) (TangleSpace.of ℂ _ (D.restrictSites e.injective hD)) := by
        rw [TangleSpace.embedSites_of]
        refine TangleSpace.of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
        change D.legs s = (Function.partialInv e s).elim [] fun t => D.legs (e t)
        cases hr : Function.partialInv e s with
        | none =>
          refine List.eq_nil_iff_forall_not_mem.mpr fun l hl => ?_
          obtain ⟨t, ht⟩ := hD l
          refine D.legs_disjoint (e t) s (fun hs => ?_) ht hl
          rw [(h t s).mpr hs] at hr
          cases hr
        | some t => rw [← (h t s).mp hr, Option.elim_some]
      rw [keepSites_of hD, hemb, LogTree.symmEquiv_apply, LogTree.symmEquiv_apply,
        symmetrization_embedSites ℂ h (fun _ => rfl) (fun _ => rfl) (List.nodup_finRange m)
          (List.nodup_finRange n) (perm_finRange h)
          (fun s hs => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hs).2)
          (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
          (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)]
      exact TangleSpace.restrictSites_embedSites ..
    · rw [keepSites_of_eq_zero hD, map_zero, LogTree.symmEquiv_apply, symmetrization_of, map_smul,
        map_list_sum, List.map_map, List.sum_eq_zero, smul_zero]
      intro y hy
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hy
      refine keepSites_of_eq_zero fun h => hD ?_
      rw [forall_exists_mem_legs_iff] at h ⊢
      exact fun s hs => (numLegs_of_mem_reorderings hE s).symm.trans (h s hs)
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

end FurtherTheory.StringLinkIntegral

end
