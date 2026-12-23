/-
Foams that turn a ladder around.
-/
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Basic
import Canon.Lemmas.FoamCategories.Sl2.LetterMoves

/-!
# Turning ladders around

A foam from nothing to a ladder above its reverse, and one from the reverse above the ladder to
nothing, straighten to the identity of the ladder.  The coloured ladders in the first foam are
mirror images of themselves.

## Main results

* `FoamCat.Sl2.Bends`: two foams turn a ladder around.
* `FoamCat.Sl2.bends_revWord`: every ladder can be turned around.
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

open Colouring

variable {m : ℕ} [FoamRelations m] {ℓ ℓ' ν : Labels m} {u v z z' : List (Rung m)} {l : Rung m}

/-- The foam `h` from the trivial ladder evaluates to coloured ladders that are their own mirror
images. -/
def IsMirrored (ℓ : Labels m) (h : Cell m) : Prop :=
  ∀ {K : Type} [Field K] {x : Bool → K}, x false ≠ x true → ∀ c : Colouring m, labels c = ℓ →
    evaluation x h (single [c] 1) ∈ Finsupp.supported K K {r | r.reverse = r}

/-- The ladder `u` from the labels `ℓ` to `ℓ'` can be turned around to `z`. -/
def Bends (ℓ ℓ' : Labels m) (u z : List (Rung m)) : Prop :=
  ∃ h ∈ foamCells (some ℓ') [] (u ++ z), ∃ k ∈ foamCells (some ℓ) (z ++ u) [],
    IsMirrored ℓ' h ∧ whisk ℤ [] u h * whisk ℤ u [] k - 1 ∈ foamIdeal (some ℓ) u u

/-- An invertible ladder turns around to its inverse. -/
theorem InversePair.exists_straighten (h : InversePair (some ℓ) (some ℓ') u z) :
    ∃ h ∈ foamCells (some ℓ') [] (u ++ z), ∃ k ∈ foamCells (some ℓ) (z ++ u) [],
      whisk ℤ [] u h * whisk ℤ u [] k - 1 ∈ foamIdeal (some ℓ) u u := by
  obtain ⟨α, hα, β, hβ, -, hβα⟩ := h.iso
  obtain ⟨α', hα', β', hβ', hαβ', -⟩ := h.iso'
  have hu := h.act
  have a₁ : whisk ℤ u [] α ∈ foamCells (some ℓ) (u ++ z ++ u) u :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp) hα.1
  have a₂ : whisk ℤ u [] β ∈ foamCells (some ℓ) u (u ++ z ++ u) :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp) hβ.1
  have a₃ : whisk ℤ [] u α' ∈ foamCells (some ℓ) (u ++ z ++ u) u :=
    Hom₂.whisk_mem_cells_of_eq _ _ hu (by simp) (by simp) hα'.1
  have a₄ : whisk ℤ [] u β' ∈ foamCells (some ℓ) u (u ++ z ++ u) :=
    Hom₂.whisk_mem_cells_of_eq _ _ hu (by simp) (by simp) hβ'.1
  have a₅ := mul_mem_cells a₂ a₃
  refine ⟨β', hβ'.1, whisk ℤ z [] (whisk ℤ u [] β * whisk ℤ [] u α') * α,
    mul_mem_cells (Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp) a₅) hα.1, ?_⟩
  have e₁ := exchange_mem_ideal (R := FoamRelations.rel) a₅ (hu ▸ hβ'.1)
  have e₂ := whisk_mem_ideal (a := some ℓ) [] u (hu ▸ hαβ')
  have e₃ := whisk_mem_ideal (a := some ℓ) u [] hβα
  rw [List.nil_append] at e₁ e₂
  rw [List.append_nil, List.append_nil] at e₃
  have e := add_mem (add_mem (mul_mem_ideal_of_mem_cells e₁ a₁)
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' a₂ e₂) a₁)) e₃
  refine (congrArg (· ∈ foamIdeal (some ℓ) u u) ?_).mpr e
  simp only [map_sub, map_mul, map_one, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc]
  noncomm_ring

omit [FoamRelations m] in
/-- The coloured ladders of two rungs with equal ends are their own mirror images. -/
theorem isMirrored_pair {l' : Rung m} {h : Cell m} (hh : h ∈ foamCells (some ℓ) [] [l, l']) :
    IsMirrored ℓ h := by
  intro K _ x hx c hc
  refine (Finsupp.mem_supported K _).2 fun r hr => ?_
  obtain ⟨⟨⟨L, M, s, rfl, -, M', R, s', e, -, R', e'⟩, -⟩, h₁, h₂⟩ := ends_of_evaluation_ne_zero hx
    hh (s := [c]) ⟨⟨c, rfl⟩, c, rfl, congrArg some hc.symm⟩ (Finsupp.mem_support_iff.1 hr)
  simp_all

/-- A rung turns around. -/
theorem bends_rung (hl : l.act (some ℓ) = some ℓ') : Bends ℓ ℓ' [l] [l.rev] := by
  obtain ⟨h, hh, k, hk, e⟩ : ∃ h ∈ foamCells (some ℓ') [] ([l] ++ [l.rev]),
      ∃ k ∈ foamCells (some ℓ) ([l.rev] ++ [l]) [],
        whisk ℤ [] [l] h * whisk ℤ [l] [] k - 1 ∈ foamIdeal (some ℓ) [l] [l] := by
    cases l with
    | single a =>
      refine ⟨foamCell (some ℓ') [] (.create a) [], foamCell_mem_of_eq rfl rfl,
        foamCell (some ℓ) [] (.annihilate a.reverse) [],
        foamCell_mem_of_eq (by simp [Piece.dom, Rung.rev]) rfl, ?_⟩
      have h₁ := whisk_foamCell (x := some ℓ) [] [.single a] [] (.create a) []
      have h₂ := whisk_foamCell (x := some ℓ) [.single a] [] [] (.annihilate a.reverse) []
      rw [wordAct_singleton hl] at h₁
      rw [h₁]
      erw [h₂]
      refine mem_of_isotopy (.zigzag_left a ·) (sub_mem (mul_mem_cells
        (foamCell_mem_of_eq (t := [.single a, .single a.reverse, .single a]) rfl rfl)
          (foamCell_mem_of_eq (by simp [Piece.dom]) rfl)) (one_mem_cells _ _))
    | double a =>
      refine (inversePair_rung hl ?_).exists_straighten
      have := act_bounds hl
      simp only [Rung.label, Rung.step] at this ⊢
      have := (ℓ a.source).isLt
      omega
  exact ⟨h, hh, k, hk, isMirrored_pair hh, e⟩

/-- One ladder above another turns around. -/
theorem Bends.append (h₁ : Bends ν ℓ' u z) (h₂ : Bends ℓ ν v z') (hlen : u.length = z.length)
    (hz : wordAct Rung.act z (some ℓ') = some ν) (hu : wordAct Rung.act u (some ν) = some ℓ')
    (hv : wordAct Rung.act v (some ℓ) = some ν) : Bends ℓ ℓ' (u ++ v) (z' ++ z) := by
  obtain ⟨p, hp, q, hq, m₁, e₁⟩ := h₁
  obtain ⟨p', hp', q', hq', m₂, e₂⟩ := h₂
  have huv := wordAct_append_of_eq hv hu
  have hzuv := wordAct_append_of_eq huv hz
  have a₁ : whisk ℤ [] (u ++ v) p ∈ foamCells (some ℓ) (u ++ v) (u ++ (z ++ (u ++ v))) :=
    Hom₂.whisk_mem_cells_of_eq _ _ huv (by simp) (by simp) hp
  have a₂ : whisk ℤ (u ++ v) [] q' ∈ foamCells (some ℓ) (u ++ (v ++ z' ++ v)) (u ++ v) :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp) hq'
  have a₃ : whisk ℤ u v p' ∈ foamCells (some ℓ) (u ++ v) (u ++ (v ++ z' ++ v)) :=
    Hom₂.whisk_mem_cells_of_eq _ _ hv (by simp) (by simp) hp'
  have a₄ : whisk ℤ [] v q ∈ foamCells (some ℓ) (z ++ (u ++ v)) v :=
    Hom₂.whisk_mem_cells_of_eq _ _ hv (by simp) (by simp) hq
  refine ⟨p * whisk ℤ u z p', mul_mem_cells hp
      (Hom₂.whisk_mem_cells_of_eq _ _ hz (by simp) (by simp) hp'),
    whisk ℤ z' v q * q', mul_mem_cells (Hom₂.whisk_mem_cells_of_eq _ _ hv (by simp) (by simp) hq)
      hq', ?_, ?_⟩
  · intro K _ x hx c hc
    have hp₁ := evaluation_mem hx hp (s := [c]) ⟨⟨c, rfl⟩, c, rfl, congrArg some hc.symm⟩
    have hp₂ := m₁ hx c hc
    rw [evaluation_mul]
    refine map_mem_of_forall_single (S := {r | IsPath fits rungMove (some ℓ') (u ++ z) r ∧
      r.reverse = r}) _ (fun r hr => ?_) ((Finsupp.mem_supported K _).2 fun r hr =>
        ⟨((Finsupp.mem_supported K _).1 hp₁ hr).1, (Finsupp.mem_supported K _).1 hp₂ hr⟩)
    obtain ⟨⟨hr, R, hR, hfit⟩, hrev⟩ := hr
    obtain ⟨A, d, B, rfl, hA, hB⟩ := isChain_append_iff.1 hr
    have lA : A.length = u.length := by simpa using hA.length_eq
    have lB : B.length = z.length := by simpa using hB.length_eq
    have hd : labels d = ν := Option.some_injective _ <|
      (wordAct_labels hB rfl (by simpa using hR)).symm.trans (by rw [← hfit, hz])
    have hBA : B.reverse = A := by
      refine (List.append_inj (by simpa using hrev : B.reverse ++ (d :: A.reverse) = A ++ d :: B)
        (by simp [lA, lB, hlen])).1
    have e := evaluation_whisk (x := x) (c := p') lA lB (single [d] 1)
    rw [embed_single] at e
    simp only [List.append_assoc, List.singleton_append] at e
    rw [e]
    refine map_mem_of_forall_single _ (fun r₂ h₂ => ?_) (m₂ hx d hd)
    rw [embed_single]
    refine Finsupp.single_mem_supported K _ ?_
    simp only [Set.mem_ofPred_eq] at h₂ ⊢
    simp [← hBA, h₂]
  have b₁ := whisk_mem_ideal (a := some ℓ) u []
    (exchange_mem_ideal (R := FoamRelations.rel) a₄ (hzuv ▸ hp'))
  have b₂ := whisk_mem_ideal (a := some ℓ) [] v (hv ▸ e₁)
  have b₃ := whisk_mem_ideal (a := some ℓ) u [] e₂
  simp only [List.nil_append, List.append_nil] at b₁ b₂ b₃
  have e := add_mem (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' a₁ b₁) a₂)
    (mul_mem_ideal_of_mem_cells b₂ (mul_mem_cells a₃ a₂))) b₃
  refine (congrArg (· ∈ foamIdeal (some ℓ) (u ++ v) (u ++ v)) ?_).mpr e
  simp only [map_sub, map_mul, map_one, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc]
  noncomm_ring

/-- **Every ladder can be turned around.** -/
theorem bends_revWord (hu : wordAct Rung.act u (some ℓ) = some ℓ') : Bends ℓ ℓ' u (revWord u) := by
  induction u generalizing ℓ' with
  | nil => exact ⟨1, one_mem_cells _ _, 1, one_mem_cells _ _, fun _ c _ => by
      simpa [evaluation, pathOp_one] using Finsupp.single_mem_supported _ _ (by simp), by simp⟩
  | cons l u ih =>
    rcases hν : wordAct Rung.act u (some ℓ) with _ | ν
    · simp [wordAct_cons, hν] at hu
    rw [wordAct_cons, hν] at hu
    have h := (bends_rung hu).append (ih hν) rfl (wordAct_singleton (act_rev hu))
      (wordAct_singleton hu) hν
    rwa [← revWord_singleton, ← revWord_append, List.singleton_append] at h

end FoamCat.Sl2

end
