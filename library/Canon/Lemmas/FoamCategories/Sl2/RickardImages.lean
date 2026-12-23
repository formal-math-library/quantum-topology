/-
The images in foams of the words and diagrams of Rickard complexes.
-/
import Canon.FoamCategories.RickardComplex
import Canon.Lemmas.FurtherNotions.Foamation.TableTranslation

/-!
# Rickard complexes seen in foams

Over the labels `ℓ` the words of the terms of a Rickard complex of the node `i` reach the zero
object, with two exceptions: the term of degree `0` and, where the uprights `i` and `i + 1` are
both labelled `1`, the term of exponents `1`, `1`.  Between two uprights labelled `1` the
differential is, up to sign, a creation or an annihilation of the rungs of the I-shaped web.

* `FoamCat.Sl2.wordAct_rickard_eq_none`, `FoamCat.Sl2.wordAct_rickardInv_eq_none`: the terms
  that vanish.
* `FoamCat.Sl2.seqIdem_twoBlock_eq_one`: the idempotents of exponents at most `1` are identities.
* `FoamCat.Sl2.exists_diagramFoam_cupDiagram`, `FoamCat.Sl2.exists_diagramFoam_capDiagram`: the
  differential between two uprights labelled `1`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A run of equal thin rungs takes its length in units from the one upright to the other. -/
theorem labels_of_wordAct_replicate {a : Step m} :
    ∀ {s : ℕ} {ℓ ℓ' : Labels m},
      wordAct Rung.act (singles (List.replicate s a)) (some ℓ) = some ℓ' →
        (ℓ' a.source : ℕ) + s = ℓ a.source ∧ (ℓ' a.target : ℕ) = ℓ a.target + s
  | 0, ℓ, ℓ', h => by
    obtain rfl : ℓ = ℓ' := by simpa [singles] using h
    simp
  | s + 1, ℓ, ℓ', h => by
    rw [singles, List.replicate_succ, List.map_cons, wordAct_cons] at h
    rcases hw : wordAct Rung.act (singles (List.replicate s a)) (some ℓ) with _ | μ
    · rw [show List.map Rung.single (List.replicate s a) = singles (List.replicate s a) from rfl,
        hw, Rung.act_none] at h
      simp at h
    rw [show List.map Rung.single (List.replicate s a) = singles (List.replicate s a) from rfl, hw,
      Rung.act] at h
    obtain ⟨e₁, e₂⟩ := labels_of_wordAct_replicate hw
    split at h
    next hc =>
      obtain rfl := Option.some.inj h
      simp only [Rung.step, Rung.label, Function.update_self, ne_eq, a.source_ne_target,
        not_false_eq_true, Function.update_of_ne] at hc ⊢
      omega
    next => simp at h

section Words

variable {i : Fin (m - 1)} {ℓ : Labels m}

/-- The labels of two runs in opposite directions that do not reach the zero object. -/
theorem labels_of_wordAct_two_runs (e : ℤˣ) (a b : ℕ)
    (h : wordAct Rung.act (singles (List.replicate a ((e, i) : Step m) ++
      List.replicate b ((-e, i) : Step m))) (some ℓ) ≠ none) :
    b ≤ (ℓ (Step.source (-e, i)) : ℕ) ∧ (ℓ (Step.target (-e, i)) : ℕ) + b ≤ 2 ∧
      a ≤ (ℓ (Step.target (-e, i)) : ℕ) + b ∧ (ℓ (Step.source (-e, i)) : ℕ) + a ≤ 2 + b := by
  obtain ⟨ℓ₂, h₂⟩ := Option.ne_none_iff_exists'.1 h
  rw [singles_append, wordAct_append] at h₂
  rcases hw : wordAct Rung.act (singles (List.replicate b ((-e, i) : Step m))) (some ℓ) with _ | μ
  · rw [hw, wordAct_none] at h₂
    simp at h₂
  rw [hw] at h₂
  obtain ⟨e₁, e₂⟩ := labels_of_wordAct_replicate hw
  obtain ⟨e₃, e₄⟩ := labels_of_wordAct_replicate h₂
  have hr : ((e, i) : Step m) = Step.reverse (-e, i) := by simp [Step.reverse]
  rw [hr, Step.source_reverse] at e₃
  rw [hr, Step.target_reverse] at e₄
  have := (μ (Step.target (-e, i))).isLt
  have := (ℓ₂ (Step.source (-e, i))).isLt
  omega

/-- The difference of the labels at a node is the difference of its two uprights. -/
theorem gap_upStep (i : Fin (m - 1)) (ℓ : Labels m) :
    (upStep i).gap ℓ = (ℓ (upStep i).target : ℤ) - (ℓ (upStep i).source : ℕ) := by
  simp [Step.gap, Step.target, Step.source]

/-- The uprights of a node as the ends of the steps along it. -/
theorem labels_ends (i : Fin (m - 1)) (ℓ : Labels m) :
    ℓ (Step.source (-1, i)) = ℓ (upStep i).target ∧
      ℓ (Step.target (-1, i)) = ℓ (upStep i).source ∧
      ℓ (Step.source (1, i)) = ℓ (upStep i).source ∧
      ℓ (Step.target (1, i)) = ℓ (upStep i).target :=
  ⟨congrArg ℓ (upStep i).source_reverse, congrArg ℓ (upStep i).target_reverse, rfl, rfl⟩

/-- **The terms of a Rickard complex that vanish in foams**: all but the term of degree `0` and,
between two uprights labelled `1`, the term of degree `1`. -/
theorem wordAct_rickard_eq_none (s : ℕ) (hs : 1 ≤ s)
    (h : 2 ≤ s ∨ ¬(ℓ (upStep i).source = 1 ∧ ℓ (upStep i).target = 1)) :
    wordAct Rung.act (singles (List.replicate (((upStep i).gap ℓ).natAbs + s)
        ((rickardSign ((upStep i).gap ℓ), i) : Step m) ++
      List.replicate s ((-rickardSign ((upStep i).gap ℓ), i) : Step m))) (some ℓ) = none := by
  by_contra hne
  obtain ⟨h₁, h₂, h₃, h₄⟩ := labels_of_wordAct_two_runs _ _ _ hne
  have hg := gap_upStep i ℓ
  unfold rickardSign at h₁ h₂ h₃ h₄
  obtain ⟨q₁, q₂, q₃, q₄⟩ := labels_ends i ℓ
  rw [Fin.ext_iff, Fin.ext_iff] at h
  simp only [Fin.val_one] at h
  split_ifs at h₁ h₂ h₃ h₄ with hsgn <;>
    simp only [neg_neg, q₁, q₂, q₃, q₄] at h₁ h₂ h₃ h₄ <;> omega

/-- **The terms of an inverse Rickard complex that vanish in foams**: all but the term of
degree `0` and, between two uprights labelled `1`, the term of degree `-1`. -/
theorem wordAct_rickardInv_eq_none (s : ℕ) (hs : 1 ≤ s)
    (h : 2 ≤ s ∨ ¬(ℓ (upStep i).source = 1 ∧ ℓ (upStep i).target = 1)) :
    wordAct Rung.act (singles (List.replicate s
        ((rickardInvSign ((upStep i).gap ℓ), i) : Step m) ++
      List.replicate (((upStep i).gap ℓ).natAbs + s)
        ((-rickardInvSign ((upStep i).gap ℓ), i) : Step m))) (some ℓ) = none := by
  by_contra hne
  obtain ⟨h₁, h₂, h₃, h₄⟩ := labels_of_wordAct_two_runs _ _ _ hne
  have hg := gap_upStep i ℓ
  unfold rickardInvSign at h₁ h₂ h₃ h₄
  obtain ⟨q₁, q₂, q₃, q₄⟩ := labels_ends i ℓ
  rw [Fin.ext_iff, Fin.ext_iff] at h
  simp only [Fin.val_one] at h
  split_ifs at h₁ h₂ h₃ h₄ with hsgn <;>
    simp only [neg_neg, q₁, q₂, q₃, q₄] at h₁ h₂ h₃ h₄ <;> omega

end Words

section Diagrams

open KacMoody FurtherNotions.Foamation

variable {lam : Fin (m - 1) → ℤ} (i : Fin (m - 1)) (x : Option (Labels m))

/-- The idempotent of two blocks with exponents at most `1` is an identity. -/
theorem seqIdem_twoBlock_eq_one (e : ℤˣ) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (seqIdem ℤ (slRoot m) lam (twoBlock e i a b) [] : SlCell m) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;>
      simp [seqIdem_twoBlock, blockIdem, longCross, stairDots] <;>
      erw [one_smul, one_smul]

/-- **The differential of a Rickard complex between two uprights labelled `1`** is, up to sign,
the creation of the rungs of the I-shaped web. -/
theorem exists_diagramFoam_cupDiagram :
    ∃ r : ℤˣ, diagramFoam true x (cupDiagram ℤ (slRoot m) lam (-1) i 0 0) =
      (r : ℤ) • foamCell x [] (.create (downStep i.rev)) [] := by
  have e : cupDiagram ℤ (slRoot m) lam (-1) i 0 0 =
      (FreeAlgebra.ι ℤ ([], Gen.unit i lam, []) : SlCell m) := by
    simp [cupDiagram, cupGen, gen]
  rw [e, diagramFoam_gen]
  refine ⟨(-1) ^ (x.elim 0 (fun ℓ => (ℓ (Step.right ((1, i.rev) : Step m)) : ℕ)) + 1), ?_⟩
  simp [FurtherTheory.sourceFoam, sourceSign, drawnFoam, Gen.unit, nodeFrom]

/-- **The differential of an inverse Rickard complex between two uprights labelled `1`** is, up
to sign, the annihilation of the rungs of the I-shaped web. -/
theorem exists_diagramFoam_capDiagram :
    ∃ r : ℤˣ, diagramFoam true x (capDiagram ℤ (slRoot m) lam (-1) i 0 0) =
      (r : ℤ) • foamCell x [] (.annihilate (downStep i.rev)) [] := by
  have e : capDiagram ℤ (slRoot m) lam (-1) i 0 0 =
      (FreeAlgebra.ι ℤ ([], Gen.lcounit i lam, []) : SlCell m) := by
    simp [capDiagram, capGen, signedLong, longCross, stairDots, gen]
    erw [one_smul, one_smul]
  rw [e, diagramFoam_gen]
  exact ⟨sourceSign true (Gen.lcounit i lam), rfl⟩

end Diagrams

end FoamCat.Sl2
