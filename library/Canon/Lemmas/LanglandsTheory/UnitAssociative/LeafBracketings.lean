import Canon.Lemmas.LanglandsTheory.UnitAssociative.Bracketings

/-!
# Two bracketings, from the restrictions to single outputs

At a point with restrictions to the second operators of two bracketings, slot injectivity of the
first move at the restrictions to the single positions in the middle and joint injectivity of the
last ones make all cycles of one degree boundaries at some leaf.

## Main results

* `LanglandsTheory.exists_forall_mem_boundaries_bracketings`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  {σ : ComposableArrows O 2} {r : Fin (π.obj (σ.obj 2)).card}

/-- **Two bracketings and the restrictions to single outputs**: if the first move is slot
injective at the restrictions to each position in the middle over the output and the last moves
are jointly injective, all cycles of degree `q` at some leaf of the point are boundaries. -/
theorem exists_forall_mem_boundaries_bracketings [Algebra ℚ k] (hW : SSet.leftFibrations (lift ω β))
    (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
    (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
    {σ' : ComposableArrows O 2} {τ : ComposableArrows O 1} {θ : Fin 2 →o Fin 3}
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 2) (h : σ.whiskerLeft θ.monotone.functor = τ)
    (h' : σ'.whiskerLeft θ.monotone.functor = τ)
    {r' : Fin (π.obj (σ'.obj 2)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀)
    (hr' : r' ≍ r₀)
    (hm : ∀ (i j : Fin 3) (hij : i ≤ j) a a' c c', a ≤ a' →
      positionMap π (σ.map (homOfLE hij)) a = some c →
      positionMap π (σ.map (homOfLE hij)) a' = some c' → c ≤ c')
    (hm' : ∀ (i j : Fin 3) (hij : i ≤ j) a a' c c', a ≤ a' →
      positionMap π (σ'.map (homOfLE hij)) a = some c →
      positionMap π (σ'.map (homOfLE hij)) a' = some c' → c ≤ c')
    (a y : W _⦋0⦌) (ρy : SSet.Edge a y)
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 2) (l := 2) (j := 2) le_rfl le_rfl r)))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r')))
    (hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 2) (l := 2) (j := 2) le_rfl le_rfl r')))
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
      (partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀)))
    (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (dropFirst r (le_refl (1 : Fin 3)))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (t : W _⦋2⦌) (ht : ω.app _ t = ComposableArrows.mk₂
      ((SubOperation.toOperation σ).map (dropFirst r (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation σ).map (toLast r (Fin.le_last (1 : Fin 3)))))
    (ht₂ : W.δ 2 t = ρ.edge) (ht₁ : W.δ 1 t = ρy.edge)
    (b' : W _⦋0⦌) (hb' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r')))
    (ρ' : SSet.Edge a b') (hρ' : ω.app _ ρ'.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ').map (dropFirst r' (le_refl (1 : Fin 3)))))
    (t' : W _⦋2⦌) (ht' : ω.app _ t' = ComposableArrows.mk₂
      ((SubOperation.toOperation σ').map (dropFirst r' (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation σ').map (toLast r' (Fin.le_last (1 : Fin 3)))))
    (ht₂' : W.δ 2 t' = ρ'.edge) (ht₁' : W.δ 1 t' = ρy.edge) (q : ℤ)
    (H₁ : ∀ (i : Fin (π.obj (σ.obj 1)).card),
      positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) i = some r → ∀ (b₁ : W _⦋0⦌)
      (hb₁ : ω.app _ b₁ = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
        (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)))
      (g : partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r ⟶
        partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
      (ρ₁ : SSet.Edge a b₁), ω.app _ ρ₁.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation σ).map g) →
      β.app _ ρ₁.edge = (DGAlgebra k).σ 0 (β.app _ a) → ∀ z,
      IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
        hb₁).map (sectionAt F hF σ))) z fun _ => q)
    (H₂ : SmallMovesJointlyInjective F hF r r' a y ha₀ hy ha₀' hy' b hb ρ (W.δ 0 t) b' hb' ρ'
      (W.δ 0 t') q) :
    ∃ p, ∀ x : ((vertexTuple ((sectionAt F hF τ).app _ (pointOf _ a ha).point)).obj p).cycles q,
      x.1 ∈ ((vertexTuple ((sectionAt F hF τ).app _
        (pointOf _ a ha).point)).obj p).boundaries q := by
  have hpt : (sectionAt F hF σ).app _ (pointOf _ a ha₀).point =
      (sectionAt F hF τ).app _ (pointOf _ a ha).point :=
    sectionAt_point_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr _ _
      ((val_pointOf ..).trans (val_pointOf ..).symm)
  rw [← hpt]
  by_contra hne
  push Not at hne
  choose x hx using hne
  suffices key : ∃ p, (x p).1 ∈ ((vertexTuple ((sectionAt F hF σ).app _
      (pointOf _ a ha₀).point)).obj p).boundaries q by
    obtain ⟨p, hp⟩ := key
    exact hx p hp
  refine exists_mem_boundaries_bracketings F hF hθ₀ hθ₁ h h' hr hr' hm hm' a y ρy ha₀ hy ha₀' hy'
    b hb ρ hρ hρβ t ht ht₂ ht₁ b' hb' ρ' hρ' t' ht' ht₂' ht₁' q (fun z => ?_) H₂ x
  have hs := isCorrespondenceSection_sectionAt F hF σ
  obtain ⟨d, rfl⟩ := (leafPosition hs (pointOf (partAtLevel π σ (i := 0) (l := 1) (j := 2)
    (Fin.zero_le _) (Fin.le_last _) r) a ha₀)).surjective z
  let i := (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _)
    r).leaves.orderEmbOfFin rfl d
  have hi : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) i = some r :=
    SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl d)
  let g : partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r ⟶
      partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i :=
    ⟨le_rfl, le_rfl, Fin.le_last _, hi⟩
  let g' : partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r ⟶
      partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl i :=
    ⟨le_rfl, le_rfl, Fin.le_last _, hi⟩
  obtain ⟨b₁, ρ₁, hb₁, hρ₁, hρ₁β⟩ := exists_restriction hW g a ha₀
  have hmem : i ∈ (partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl i).leaves := by
    refine SubOperation.mem_leaves.2 ?_
    rw [show σ.map (homOfLE (le_refl (1 : Fin 3))) = 𝟙 _ from σ.map_id _]
    exact congrFun (positionMap_id π _) i
  obtain ⟨d', hd'⟩ : ∃ d', (partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
      i).leaves.orderEmbOfFin rfl d' = i :=
    ⟨_, congrArg Subtype.val ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨i, hmem⟩)⟩
  refine isSlotInjective_move hs (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) (le_refl 0)
    (le_refl 1) g g' a ha₀ b₁ hb₁ ρ₁ hρ₁ hρ₁β (leavesMap_monotone _ (hm _ _ _))
    ((leavesMap_eq_some_iff g').2 ((positionMap_levelEq g' _).trans (congrArg some hd'.symm))) _
    fun eg heg _ => ?_
  have hq : (fun c => ∑ p ∈ fibre (levelEdgeMap (eg.map (sectionAt F hF σ))).indexHom c, q) =
      fun _ => q := funext fun c => by
    obtain ⟨u, rfl⟩ := (leafPosition hs _).surjective c
    obtain ⟨v, hv⟩ := exists_leaves_single g u
    rw [(fibre_eq_leaves hs heg u).trans ((congrArg (Finset.map _) hv).trans
      (Finset.map_singleton _ _)), Finset.sum_singleton]
  rw [hq]
  exact H₁ i hi b₁ hb₁ g ρ₁ hρ₁ hρ₁β _

end LanglandsTheory

end
