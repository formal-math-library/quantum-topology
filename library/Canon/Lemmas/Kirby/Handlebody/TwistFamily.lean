import Canon.Lemmas.Kirby.Handlebody.Twist

/-!
# Curls of parallels

The curls of all bundles are the parallels of a marked strand: the marked strand passes to the
other side of the neighbouring parallels, whose own curl is added, and comes back.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

open KirbyDiagram

theorem exists_markedStrand_cast₄ {l r l' r' m n m' n' : ℕ} (h₁ : l = m) (h₂ : r = n)
    (h₃ : l' = m') (h₄ : r' = n') (T : MarkedStrand l r l' r') :
    ∃ T' : MarkedStrand m n m' n', ∀ k, HEq (homMk (T'.realize k)) (homMk (T.realize k)) := by
  subst h₁ h₂ h₃ h₄
  exact ⟨T, fun _ => HEq.rfl⟩

/-- The marked strand passes to the left of its neighbours. -/
theorem exists_markedStrand_passLeft (b : Bool) (j : ℕ) : ∀ r : ℕ,
    ∃ T : MarkedStrand j r 0 (j + r), ∀ k : ℕ, HEq (homMk (T.realize k))
      ((@BraidedCategory.braiding _ _ _ (signedBraiding b) (KirbyTangleCat.mk j) ⟨k⟩).hom ▷
        (KirbyTangleCat.mk r)) := by
  induction j with
  | zero =>
    intro r
    obtain ⟨T, hT⟩ := exists_markedStrand_cast₄ rfl rfl rfl (Nat.zero_add r).symm
      (MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id r))
    refine ⟨T, fun k => (hT k).trans ?_⟩
    let := signedBraiding b
    change HEq ((homMk (KirbyDiagram.id 0) ⊗ₘ homMk (KirbyDiagram.id k)) ⊗ₘ
      homMk (KirbyDiagram.id r)) ((β_ (𝟙_ KirbyTangleCat) (KirbyTangleCat.mk k)).hom ▷ ⟨r⟩)
    rw [braiding_tensorUnit_left, homMk_id, homMk_id, homMk_id, id_tensorHom_id, id_tensorHom_id,
      leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_whiskerRight]
    exact (eqToHom_heq_id_dom _ _ _).symm
  | succ j ih =>
    intro r
    obtain ⟨T', hT'⟩ := ih (r + 1)
    obtain ⟨T, hT⟩ := exists_markedStrand_cast₄ rfl rfl rfl
      (show j + (r + 1) = j + 1 + r by omega) ((MarkedStrand.passLeft j r (!b)).comp T')
    refine ⟨T, fun k => (hT k).trans ?_⟩
    let := signedBraiding b
    change HEq (homMk ((MarkedStrand.passLeft j r (!b)).realize k) ≫ homMk (T'.realize k))
      ((β_ ((KirbyTangleCat.mk j) ⊗ strand) (KirbyTangleCat.mk k)).hom ▷ ⟨r⟩)
    have e : HEq (homMk ((MarkedStrand.passLeft j r (!b)).realize k))
        (((KirbyTangleCat.mk j) ◁ (β_ strand (KirbyTangleCat.mk k)).hom) ▷ ⟨r⟩) := by
      rw [MarkedStrand.realize, homMk_comp, homMk_comp, homMk_strands, homMk_strands]
      refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq_iff _ _ _).mpr ?_)
      change HEq (((KirbyTangleCat.mk j) ◁ homMk (bundleCrossing (!!b) 1 k)) ▷ ⟨r⟩) _
      rw [Bool.not_not, homMk_bundleCrossing]
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp only [associator_eq, eqToIso.hom, eqToIso.inv, comp_whiskerRight, eqToHom_whiskerRight]
    refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl).symm
    refine comp_heq_comp ?_ ?_ ?_ e ?_
    · exact congrArg mk (show j + 1 + k + r = j + (1 + k) + r by omega)
    · exact congrArg mk (show j + k + (r + 1) = j + (k + 1) + r by omega)
    · exact congrArg mk (show 0 + k + (j + (r + 1)) = k + (j + 1) + r by omega)
    · refine (hT' k).trans (((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).trans
        ?_).symm
      exact ((whiskerRight_tensor_heq strand ⟨r⟩ _).symm).trans
        (whiskerRight_heq (congrArg mk (Nat.add_comm 1 r)) rfl rfl HEq.rfl)

/-- The marked strand passes to the right of its neighbours. -/
theorem exists_markedStrand_passRight (b : Bool) (j : ℕ) : ∀ l : ℕ,
    ∃ T : MarkedStrand l j (l + j) 0, ∀ k : ℕ, HEq (homMk (T.realize k))
      ((KirbyTangleCat.mk l) ◁
        (@BraidedCategory.braiding _ _ _ (signedBraiding b) (KirbyTangleCat.mk k) ⟨j⟩).hom) := by
  induction j with
  | zero =>
    intro l
    obtain ⟨T, hT⟩ := exists_markedStrand_cast₄ rfl rfl (Nat.add_zero l).symm rfl
      (MarkedStrand.side (KirbyDiagram.id l) (KirbyDiagram.id 0))
    refine ⟨T, fun k => (hT k).trans ?_⟩
    let := signedBraiding b
    change HEq ((homMk (KirbyDiagram.id l) ⊗ₘ homMk (KirbyDiagram.id k)) ⊗ₘ
      homMk (KirbyDiagram.id 0)) ((KirbyTangleCat.mk l) ◁
        (β_ (KirbyTangleCat.mk k) (𝟙_ KirbyTangleCat)).hom)
    rw [braiding_tensorUnit_right, homMk_id, homMk_id, homMk_id, id_tensorHom_id, id_tensorHom_id,
      leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv, eqToHom_trans, whiskerLeft_eqToHom]
    refine HEq.trans ?_ (eqToHom_heq_id_dom _ _ _).symm
    rfl
  | succ j ih =>
    intro l
    obtain ⟨T', hT'⟩ := ih (l + 1)
    obtain ⟨T, hT⟩ := exists_markedStrand_cast₄ rfl rfl
      (show l + 1 + j = l + (j + 1) by omega) rfl ((MarkedStrand.passRight l j b).comp T')
    refine ⟨T, fun k => (hT k).trans ?_⟩
    let := signedBraiding b
    change HEq (homMk ((MarkedStrand.passRight l j b).realize k) ≫ homMk (T'.realize k)) _
    change HEq _ ((KirbyTangleCat.mk l) ◁
      (β_ (KirbyTangleCat.mk k) (KirbyTangleCat.mk (j + 1))).hom)
    have hj : (KirbyTangleCat.mk (j + 1)) = strand ⊗ ⟨j⟩ := congrArg mk (Nat.add_comm j 1)
    rw [hj, BraidedCategory.braiding_tensor_right_hom]
    simp only [associator_eq, eqToIso.hom, eqToIso.inv, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom]
    have e : HEq (homMk ((MarkedStrand.passRight l j b).realize k))
        ((KirbyTangleCat.mk l) ◁ ((β_ (KirbyTangleCat.mk k) strand).hom ▷ ⟨j⟩)) := by
      rw [MarkedStrand.realize, homMk_comp, homMk_comp, homMk_strands, homMk_strands]
      refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq_iff _ _ _).mpr ?_)
      change HEq (((KirbyTangleCat.mk l) ◁ homMk (bundleCrossing b k 1)) ▷ ⟨j⟩) _
      rw [homMk_bundleCrossing]
      exact whisker_assoc_heq _ _ _
    refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl).symm
    refine comp_heq_comp ?_ ?_ ?_ e ?_
    · exact congrArg mk (show l + k + (j + 1) = l + (k + 1 + j) by omega)
    · exact congrArg mk (show l + 1 + k + j = l + (1 + k + j) by omega)
    · exact congrArg mk (show l + 1 + j + k + 0 = l + (1 + j + k) by omega)
    · refine (hT' k).trans (((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).trans
        ?_).symm
      exact (tensor_whiskerLeft_heq ⟨l⟩ strand _).symm

/-- Curls of bundles are the parallels of a marked strand. -/
theorem isArcFamily_bundleTwist (b : Bool) :
    IsArcFamily fun A => 𝟙_ KirbyTangleCat ◁ bundleTwist b A := by
  intro j
  obtain ⟨T₁, h₁⟩ := exists_markedStrand_passLeft b j 0
  obtain ⟨T₂, h₂⟩ := exists_markedStrand_passRight b j 0
  obtain ⟨T, hT⟩ := exists_markedStrand_cast₄ (Nat.zero_add j).symm rfl rfl rfl
    (T₁.comp ((MarkedStrand.side (KirbyDiagram.id 0) (bundleKink b j)).comp
      (T₂.comp (MarkedStrand.kink (0 + j) 0 b))))
  refine ⟨T, fun k => (hT k).trans ?_⟩
  let := signedBraiding b
  let J : KirbyTangleCat := ⟨j⟩
  let K : KirbyTangleCat := ⟨k⟩
  have e : bundleTwist b (J ⊗ K) =
      (β_ J K).hom ≫ K ◁ bundleTwist b J ≫ (β_ K J).hom ≫ J ◁ bundleTwist b K := by
    rw [bundleTwist_tensor, ← signedBraiding_omega, tensorHom_def]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_naturality_left_assoc]
  refine HEq.trans ?_ (unit_whiskerLeft_heq (bundleTwist b (J ⊗ K))).symm
  rw [e]
  change HEq (homMk (T₁.realize k) ≫
    homMk ((MarkedStrand.side (KirbyDiagram.id 0) (bundleKink b j)).realize k) ≫
      homMk (T₂.realize k) ≫ homMk ((MarkedStrand.kink (0 + j) 0 b).realize k)) _
  refine comp_heq_comp ?_ ?_ ?_ ((h₁ k).trans (whiskerRight_unit_heq _)) ?_
  · exact congrArg mk (show j + k + 0 = j + k from rfl)
  · exact congrArg mk (show 0 + k + (j + 0) = k + j by omega)
  · exact congrArg mk (show 0 + j + k + 0 = j + k by omega)
  refine comp_heq_comp ?_ ?_ ?_ ?_ ?_
  · exact congrArg mk (show 0 + k + j = k + j by omega)
  · exact congrArg mk (show 0 + k + j = k + j by omega)
  · exact congrArg mk (show 0 + j + k + 0 = j + k by omega)
  · change HEq ((homMk (KirbyDiagram.id 0) ⊗ₘ homMk (KirbyDiagram.id k)) ⊗ₘ bundleTwist b J) _
    rw [homMk_id, homMk_id, id_tensorHom_id, id_tensorHom]
    exact whiskerLeft_heq (congrArg mk (Nat.zero_add k)) rfl rfl HEq.rfl
  refine comp_heq_comp ?_ ?_ ?_ ((h₂ k).trans (unit_whiskerLeft_heq _)) ?_
  · exact congrArg mk (show 0 + k + j = k + j by omega)
  · exact congrArg mk (show 0 + j + k + 0 = j + k by omega)
  · exact congrArg mk (show 0 + j + k + 0 = j + k by omega)
  change HEq (((KirbyTangleCat.mk (0 + j)) ◁ bundleTwist b K) ▷ 𝟙_ KirbyTangleCat) _
  exact (whiskerRight_unit_heq _).trans
    (whiskerLeft_heq (congrArg mk (Nat.zero_add j)) rfl rfl HEq.rfl)

end Kirby.KirbyTangleCat
