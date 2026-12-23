/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualReps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfStrandVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotColouring

/-!
# Colourings of an annulus of triangles by dual labels

## Main results

* `FurtherTheorems.GraphHQFT.eq_slotLabel`: the labels of an annulus are those of its cell.
* `FurtherTheorems.GraphHQFT.sum_slotColouring_dual`: a sum over the colourings of the second annulus
  on the inner end of the collar of a slot.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.CouponRows FurtherProofs.HQFTComparison
open scoped Classical

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The labels of an annulus of triangles are those of its cell and those at the slit. -/
theorem eq_slotLabel {J I₀ : Type*} {l : Fin 4 → Fin 3 → J} (s : Fin 4 → I₀)
    (h : ∀ {m i m' i'}, ringSide m i = ringSide m' i' → l m i = l m' i') :
    l = fun m i => slotLabel (l 0 1) (l 3 1) (l 1 2) (l 2 0) (ringCell l s) (ringSide m i) := by
  funext m i
  fin_cases m <;> fin_cases i <;> first | rfl | exact h rfl

/-- The sides at the slits are on both ends of the collar. -/
theorem slotFace_slit (e : Bool) :
    slotFace true e 1 (sideMiddlePoint 2) = slotFace false e 1 (sideMiddlePoint 2) ∧
      slotFace true e 2 (sideMiddlePoint 0) = slotFace false e 2 (sideMiddlePoint 0) :=
  ⟨slotFace_eq_iff.2 ⟨rfl, .inl rfl,
      .inr (by simp [ringHeight, ringWeight, sideMiddlePoint_apply])⟩,
    slotFace_eq_iff.2 ⟨rfl, .inl rfl,
      .inr (by simp [ringHeight, ringWeight, sideMiddlePoint_apply])⟩⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R R' : Reps k γ} {ρ : PathDegree slotPattern.Space G} {Y : Type} [TopologicalSpace Y]
  {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (h : IsRing tri) {d : Fin 4 → Fin 3 → G}
  (c₀ : Colouring tri d R) (e : Bool) (hd : ∀ m l, slotDegree ρ (e, m) l = d m l)

include h hd in
/-- **A sum over the colourings of the second annulus**, by the dual labels. -/
theorem sum_slotColouring_dual (D : R.Dual R') {v s : R'.Label} (hv : D.label v = c₀.label 0 1)
    (hs : D.label s = c₀.label 3 1) {M : Type*} [AddCommMonoid M]
    (X : R'.Label → R'.Label → R'.Label → R'.Label → R'.Label → R'.Label → (Fin 4 → ℕ) → M) :
    (∑ c : Colouring slotTri (slotDegree ρ) R,
      if (∀ m l, c.label (e, m) l = c₀.label m l) ∧ ∀ m, c.state (e, m) = c₀.state m then
        let L m i := D.label.symm (c.label (!e, m) i)
        X (L 2 0) (L 1 2) (L 3 0) (L 3 2) (L 0 2) (L 0 0) fun m => c.state (!e, m) else 0) =
      ∑ l ∈ R'.labelsOfDegree (slotDegree ρ (!e, 2) 0)⁻¹,
        ∑ h ∈ R'.labelsOfDegree (slotDegree ρ (!e, 1) 2)⁻¹,
          ∑ b ∈ R'.labelsOfDegree (slotDegree ρ (!e, 3) 0)⁻¹,
            ∑ c ∈ R'.labelsOfDegree (slotDegree ρ (!e, 3) 2)⁻¹,
              ∑ i₃ ∈ Finset.range (R'.rank c s b),
                ∑ a ∈ R'.labelsOfDegree (slotDegree ρ (!e, 0) 2)⁻¹,
                  ∑ i₂ ∈ Finset.range (R'.rank a c l),
                    ∑ d ∈ R'.labelsOfDegree (slotDegree ρ (!e, 0) 0)⁻¹,
                      ∑ i₀ ∈ Finset.range (R'.rank a v d), ∑ i₁ ∈ Finset.range (R'.rank h d b),
                        X l h b c a d ![i₀, i₁, i₂, i₃] := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_sigma']
  have hdeg : ∀ j, (D.label.symm j).1 = j.1⁻¹ := fun j => by
    rw [← inv_inv (D.label.symm j).1, ← D.label_fst, Equiv.apply_symm_apply]
  have hrank : ∀ a b c, R.rank a b c =
      R'.rank (D.label.symm c) (D.label.symm b) (D.label.symm a) := fun a b c => by
    rw [← D.rank_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsame : ∀ (c : Colouring slotTri (slotDegree ρ) R) {m m' l l'},
      ringSide m l = ringSide m' l' → c.label (!e, m) l = c.label (!e, m') l' := fun c _ _ _ _ h =>
    c.label_eq _ _ _ _ (slotSide_eq_iff.2 ⟨h, .inl rfl⟩)
  have hshared : ∀ (c : Colouring slotTri (slotDegree ρ) R) (m : Fin 4), (m = 0 ∨ m = 3) →
      c.label (!e, m) 1 = c.label (e, m) 1 := fun c m hm =>
    c.label_eq _ _ _ _ (slotSide_eq_iff.2 ⟨rfl, .inr (by
      rcases hm with rfl | rfl <;> simp [ringSide])⟩)
  refine Finset.sum_bij (fun c _ => ⟨D.label.symm (c.label (!e, 2) 0),
    D.label.symm (c.label (!e, 1) 2), D.label.symm (c.label (!e, 3) 0),
    D.label.symm (c.label (!e, 3) 2), c.state (!e, 3), D.label.symm (c.label (!e, 0) 2),
    c.state (!e, 2), D.label.symm (c.label (!e, 0) 0), c.state (!e, 0), c.state (!e, 1)⟩)
    (fun c hc => ?_) (fun c hc c' hc' hcc => ?_) (fun x hx => ?_) fun c hc => ?_
  · obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hc).2
    have hl : ∀ m l, D.label.symm (c.label (!e, m) l) ∈
        R'.labelsOfDegree (slotDegree ρ (!e, m) l)⁻¹ := fun m l => by
      rw [R'.mem_labelsOfDegree, hdeg, R.mem_labelsOfDegree.1 (c.label_mem (!e, m) l)]
    have hst := fun m => (c.state_lt (!e, m)).trans_eq (hrank _ _ _)
    have e₀ : v = D.label.symm (c.label (!e, 0) 1) := by
      rw [hshared c 0 (.inl rfl), h₁, ← hv, Equiv.symm_apply_apply]
    have e₃ : s = D.label.symm (c.label (!e, 3) 1) := by
      rw [hshared c 3 (.inr rfl), h₁, ← hs, Equiv.symm_apply_apply]
    simp only [Finset.mem_sigma, Finset.mem_range]
    refine ⟨hl _ _, hl _ _, hl _ _, hl _ _, ?_, hl _ _, ?_, hl _ _, ?_, ?_⟩
    · exact e₃ ▸ hst 3
    · rw [hsame c (m := 3) (l := 2) (m' := 2) (l' := 1) rfl,
        hsame c (m := 0) (l := 2) (m' := 2) (l' := 2) rfl]
      exact hst 2
    · exact e₀ ▸ hst 0
    · rw [hsame c (m := 3) (l := 0) (m' := 1) (l' := 0) rfl,
        hsame c (m := 0) (l := 0) (m' := 1) (l' := 1) rfl]
      exact hst 1
  · obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨h₁', h₂'⟩ := (Finset.mem_filter.1 hc').2
    simp only [Sigma.mk.injEq, heq_eq_eq, EmbeddingLike.apply_eq_iff_eq] at hcc
    obtain ⟨a₅, a₄, a₃, a₆, s₃, a₂, s₂, a₀, s₀, s₁⟩ := hcc
    have key : ∀ i, c.label (!e, (ringSideAt i).1) (ringSideAt i).2 =
        c'.label (!e, (ringSideAt i).1) (ringSideAt i).2 := fun
      | 0 => a₀
      | 1 => (hshared c 0 (.inl rfl)).trans ((h₁ 0 1).trans ((h₁' 0 1).symm.trans
          (hshared c' 0 (.inl rfl)).symm))
      | 2 => a₂
      | 3 => a₃
      | 4 => a₄
      | 5 => a₅
      | 6 => a₆
      | 7 => (hshared c 3 (.inr rfl)).trans ((h₁ 3 1).trans ((h₁' 3 1).symm.trans
          (hshared c' 3 (.inr rfl)).symm))
    refine Colouring.ext (funext₂ fun p l => ?_) (funext fun p => ?_)
    · obtain ⟨e', m⟩ := p
      by_cases he : e' = e
      · subst he
        exact (h₁ m l).trans (h₁' m l).symm
      · obtain rfl := Bool.eq_not_of_ne he
        rw [← hsame c (ringSide_ringSideAt (ringSide m l)), key,
          hsame c' (ringSide_ringSideAt (ringSide m l))]
    · obtain ⟨e', m⟩ := p
      by_cases he : e' = e
      · subst he
        exact (h₂ m).trans (h₂' m).symm
      · obtain rfl := Bool.eq_not_of_ne he
        fin_cases m
        exacts [s₀, s₁, s₂, s₃]
  · obtain ⟨l, h', b, c, i₃, a, i₂, d', i₀, i₁⟩ := x
    simp only [Finset.mem_sigma, Finset.mem_range, R'.mem_labelsOfDegree] at hx
    obtain ⟨-, hh, -, hc, h₃, -, h₂, -, h₀, h₁⟩ := hx
    obtain ⟨c', hc', ⟨hh', hl'⟩, hy⟩ := exists_slotColouring h c₀ e hd (hi := D.label h')
      (lo := D.label l) (y := ⟨D.label d', D.label a, D.label b, D.label c, c₀.label 3 1,
        ![i₀, i₁, i₂, i₃]⟩) rfl (by rw [D.label_fst, hh, inv_inv])
      (by rw [D.label_fst, hc, inv_inv]) (by rwa [← hv, D.rank_label]) (by rwa [D.rank_label])
      (by rwa [D.rank_label]) (by rwa [← hs, D.rank_label])
    refine ⟨c', Finset.mem_filter.2 ⟨Finset.mem_univ _, hc'⟩, ?_⟩
    have e₀ : c'.label (!e, 0) 0 = D.label d' := congrArg Cell.upLeft hy
    have e₂ : c'.label (!e, 0) 2 = D.label a := congrArg Cell.downLeft hy
    have e₃ : c'.label (!e, 3) 0 = D.label b := congrArg Cell.upRight hy
    have e₆ : c'.label (!e, 3) 2 = D.label c := congrArg Cell.cut hy
    have hst : ∀ m, c'.state (!e, m) = ![i₀, i₁, i₂, i₃] m := congrFun (congrArg Cell.state hy)
    simp only [hl', hh', e₀, e₂, e₃, e₆, Equiv.symm_apply_apply, hst]
    rfl
  · exact congrArg (X _ _ _ _ _ _) (funext fun m => by fin_cases m <;> rfl)

end FurtherTheorems.GraphHQFT

end
