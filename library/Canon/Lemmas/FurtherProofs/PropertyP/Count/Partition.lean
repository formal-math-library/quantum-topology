/-
The number of solutions for a surface with two parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Independence
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Split

/-!
# Surfaces with two parts

If the surface of a place is the union of two disjoint parts, then the number of solutions is the
sum of the numbers for the two parts.

## Main result

* `FurtherProofs.PropertyP.number_partition`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {l : List (Place X.toPiece)}

/-- Insertions with points near a part of the first surface. -/
theorem Insertions.IsAt.isAtWithin_update {κ : Type} {p p₁ p₂ : Place X.toPiece}
    {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin (l.length + 1)) κ ℂ} (h : C.IsAt (p :: l))
    (hd : Disjoint p₁.region p₂.region) (hsub : p₁.region ⊆ p.region)
    (happ : ∀ x ∈ p₁.region, p₁.toFun x = p.toFun x)
    (hC : C.domain 0 ⊆ p₁.region ∪ p₂.region) :
    Insertions.IsAtWithin (l := p₁ :: l)
      { C with domain := update C.domain 0 (C.domain 0 ∩ p₁.region) } C.domain where
  smul_mem_region := h.smul_mem_region
  smul_mem_domain i g x hx := by
    induction i using Fin.cases with
    | zero => exact ⟨h.smul_mem_domain 0 g hx.1, p₁.smul_mem g hx.2⟩
    | succ i => exact h.smul_mem_domain i.succ g hx
  domain_subset i := by
    induction i using Fin.cases with
    | zero => exact inter_subset_right
    | succ i => exact h.domain_subset i.succ
  zeros_subset i := by
    induction i using Fin.cases with
    | zero => exact fun x hx => ⟨h.zeros_subset 0 ⟨hsub hx.1, (happ x hx.1).symm.trans hx.2⟩, hx.1⟩
    | succ i => exact h.zeros_subset i.succ
  isCompact i := by
    induction i using Fin.cases with
    | zero =>
      have h1 : IsCompact ({z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain 0 ∧
          (1 - z.1) • p.toFun z.2 + z.1 • C.place 0 z.2 = 0} \ Prod.snd ⁻¹' p₂.region) :=
        (h.isCompact 0).diff (p₂.isOpen_region.preimage continuous_snd)
      have h2 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain 0 ∩ p₁.region ∧
          (1 - z.1) • p₁.toFun z.2 + z.1 • C.place 0 z.2 = 0} =
          {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain 0 ∧
            (1 - z.1) • p.toFun z.2 + z.1 • C.place 0 z.2 = 0} \ Prod.snd ⁻¹' p₂.region := by
        ext ⟨t, x⟩
        constructor
        · rintro ⟨ht, ⟨hx, hx₁⟩, h0⟩
          exact ⟨⟨ht, hx, by rw [← happ x hx₁]; exact h0⟩, fun hx₂ => hd.ne_of_mem hx₁ hx₂ rfl⟩
        · rintro ⟨⟨ht, hx, h0⟩, hx₂⟩
          have hx₁ : x ∈ p₁.region := (hC hx).resolve_right hx₂
          exact ⟨ht, ⟨hx, hx₁⟩, by rw [happ x hx₁]; exact h0⟩
      exact h2 ▸ h1
    | succ i => exact h.isCompact i.succ
  subset i := by
    induction i using Fin.cases with
    | zero => exact inter_subset_left
    | succ i => exact subset_rfl
  disjoint hij := h.disjoint_domain hij
  disjoint_region hij := h.disjoint_region hij

/-- **The number for a surface which is divided** is a sum. -/
theorem number_partition (hX : X.IsConnected) {p p₁ p₂ : Place X.toPiece}
    (hl : IsSeparated (p :: l)) (hp : p.IsPartition p₁ p₂) :
    number X (p :: l) = number X (p₁ :: l) + number X (p₂ :: l) := by
  by_cases h : ∃ A₀, IsTrivialFarOut X A₀ ∧ ∃ D, IsLinearization X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧
      D.toLinearMap.index = 2 * (l.length + 1 : ℕ)
  · obtain ⟨A₀, hA₀, hind⟩ := h
    obtain ⟨hpl, hl'⟩ := List.pairwise_cons.1 hl
    obtain ⟨T, κ, _, P, C, K, hT, hthin, hat, hCN⟩ := exists_isAt hX hl hX.isFreePart
      (N := Fin.cons (p₁.region ∪ p₂.region) fun _ => univ)
      (Fin.cases (p₁.isOpen_region.union p₂.isOpen_region) fun _ => isOpen_univ)
      (Fin.cases (fun g x => .imp (p₁.smul_mem g) (p₂.smul_mem g)) fun _ _ _ _ => mem_univ _)
      (Fin.cases (fun x hx => ⟨hp.zeros_subset hx, mem_univ x⟩) fun _ x _ =>
        ⟨mem_univ x, mem_univ x⟩) ⟨0, hX.1⟩ 0 one_pos
    have hC := hthin.isCountData hT (fun i x hx => ((hCN i).2 hx).2) hX hat hA₀ hind
    have hC₀ : C.domain 0 ⊆ p₁.region ∪ p₂.region := (hCN 0).1
    obtain ⟨r, S, hS⟩ := hC.exists_isSlicedBy
    obtain ⟨c, hc⟩ := X.exists_index_solution_eq hX.1
    have hfin := hC.finite_quotient hX fun A D hA hAb hD =>
      (hc hC.hasCompactDomain hS.le_of_mem hA hAb hD).2
    obtain ⟨W, hW, hCW⟩ := hC.exists_isFreePart
    obtain ⟨N, hN⟩ := X.exists_structureFunction_le
    obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
    have key : ∀ {p' p'' : Place X.toPiece}, Disjoint p'.region p''.region →
        p'.region ⊆ p.region → (∀ x ∈ p'.region, p'.toFun x = p.toFun x) →
          C.domain 0 ⊆ p'.region ∪ p''.region → insertionCount P
            { C with domain := update C.domain (0 : Fin (l.length + 1)) (C.domain 0 ∩ p'.region) }
              A₀ X.isTwist X.isComplexField = number X (p' :: l) := by
      intro p' p'' hd hsub happ hC'
      have hz' : p'.zeros ⊆ p.zeros := fun x hx => ⟨hsub hx.1, (happ x hx.1).symm.trans hx.2⟩
      have hle : ∀ i, update C.domain (0 : Fin (l.length + 1)) (C.domain 0 ∩ p'.region) i ⊆
          C.domain i := Fin.cases inter_subset_left fun i => subset_rfl
      refine insertionCount_eq_number (l := p' :: l) (W := W) (D := C.domain) hX
        (List.pairwise_cons.2 ⟨fun p₀ hp₀ => (hpl p₀ hp₀).mono_left hz', hl'⟩) hC.hasCompactDomain
        hC.exists_isSlicedBy (hC.isAdmissible.domain ?_ hle)
        (hC.isAt.isAtWithin_update hd hsub happ hC') hW (fun i => (hle i).trans (hCW i))
        (hC.isInGeneralPosition.domain hle) hA₀ hind
      exact Fin.cases ((hC.isAdmissible.isOpen_domain 0).inter p'.isOpen_region) fun i =>
        hC.isAdmissible.isOpen_domain i.succ
    rw [← hC.insertionCount_eq hX hl, insertionCount_eq_add (i := (0 : Fin (l.length + 1)))
      (V₁ := C.domain 0 ∩ p₁.region) (V₂ := C.domain 0 ∩ p₂.region) X.isTwist hK₀
        X.denseRange_smoothJet hC.isAdmissible X.isComplexField hC.hasCompactDomain X.isExhaustion
          hN hA₀.exists_norm_le]
    · rw [key hp.disjoint hp.subset_left hp.apply_left hC₀,
        key hp.disjoint.symm hp.subset_right hp.apply_right (union_comm _ _ ▸ hC₀)]
    · exact (hC.isAdmissible.isOpen_domain 0).inter p₁.isOpen_region
    · exact (hC.isAdmissible.isOpen_domain 0).inter p₂.isOpen_region
    · exact hp.disjoint.mono inter_subset_right inter_subset_right
    · exact union_subset inter_subset_left inter_subset_left
    · exact fun x hx _ => (hC₀ hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  · push Not at h
    rw [number_eq_zero, number_eq_zero, number_eq_zero]
    · rfl
    all_goals
      rintro A₀ hA₀ ⟨D, hD, hind⟩
      exact h A₀ hA₀ D hD hind

end FurtherProofs.PropertyP
