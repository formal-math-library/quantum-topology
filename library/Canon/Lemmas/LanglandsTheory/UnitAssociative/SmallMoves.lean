import Canon.Lemmas.LanglandsTheory.UnitAssociative.Bracketings

/-!
# The small moves of two bracketings on the common restricted chain

If the second operators of two bracketings are one operator and all positions lie under the
outputs, the small moves are jointly injective as soon as the moves of that operator at the two
restricted points are, over the common output, in all pairs of degrees of one total.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.forall_isJointlyInjective_of_eq`: joint injectivity only depends on the edges;
* `LanglandsTheory.RestrictedMovesJointlyInjective`: the hypothesis on the common operator;
* `LanglandsTheory.smallMovesJointlyInjective_of_restricted`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

/-- The fibres of a map that is defined everywhere make up all positions. -/
theorem sum_sum_fibre {p q : ℕ} {α : Fin p → Option (Fin q)} (hα : ∀ c, ∃ j, α c = some j)
    {M : Type*} [AddCommMonoid M] (v : Fin p → M) :
    ∑ j, ∑ c ∈ Koszul.fibre α j, v c = ∑ c, v c := by
  simp only [Koszul.fibre, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨j, hj⟩ := hα c
  simp [hj]

section Modules

variable {k : Type u} [CommRing k]
  {a b d a₁ b₁ d₁ a' b' a₁' b₁' : (moduleFamily k) _⦋0⦌}

/-- Joint injectivity in all degrees of one total passes along equalities of edges. -/
theorem forall_isJointlyInjective_of_eq {f : SSet.Edge a b} {R : SSet.Edge b d}
    {f₁ : SSet.Edge a₁ b₁} {R₁ : SSet.Edge b₁ d} {f' : SSet.Edge a' b'} {R' : SSet.Edge b' d₁}
    {f₁' : SSet.Edge a₁' b₁'} {R₁' : SSet.Edge b₁' d₁}
    (ea : a = a') (eb : b = b') (ea₁ : a₁ = a₁') (eb₁ : b₁ = b₁') (ed : d = d₁)
    (hf : f.edge = f'.edge) (hR : R.edge = R'.edge) (hf₁ : f₁.edge = f₁'.edge)
    (hR₁ : R₁.edge = R₁'.edge) (N : ℤ)
    (H : ∀ {l j j'} (h : Koszul.fibre (levelEdgeMap R').indexHom l = {j})
      (h₁ : Koszul.fibre (levelEdgeMap R₁').indexHom l = {j'}) e e', ∑ c, e c = N → ∑ c, e' c = N →
      IsJointlyInjective (levelEdgeMap f') (levelEdgeMap f₁') h h₁ e e')
    {l : Fin (vertexTuple d).index.card} {j : Fin (vertexTuple b).index.card}
    {j' : Fin (vertexTuple b₁).index.card} (h : Koszul.fibre (levelEdgeMap R).indexHom l = {j})
    (h₁ : Koszul.fibre (levelEdgeMap R₁).indexHom l = {j'})
    (e : Fin (vertexTuple a).index.card → ℤ)
    (e' : Fin (vertexTuple a₁).index.card → ℤ) (he : ∑ c, e c = N) (he' : ∑ c, e' c = N) :
    IsJointlyInjective (levelEdgeMap f) (levelEdgeMap f₁) h h₁ e e' := by
  subst ea eb ea₁ eb₁ ed
  obtain rfl : f = f' := SSet.Edge.ext hf
  obtain rfl : R = R' := SSet.Edge.ext hR
  obtain rfl : f₁ = f₁' := SSet.Edge.ext hf₁
  obtain rfl : R₁ = R₁' := SSet.Edge.ext hR₁
  exact H h h₁ e e' he he'

end Modules

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k]
  {β : W ⟶ DGAlgebra k}
  (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- The moves of one operator at two points are jointly injective over a common output, reached
over `w` and `w'`, in all pairs of degrees of total `N`. -/
def RestrictedMovesJointlyInjective (τ : ComposableArrows O 1) (r₀ : Fin (π.obj (τ.obj 1)).card)
    (b b' y : W _⦋0⦌) (w w' : W _⦋1⦌) (N : ℤ) : Prop :=
  ∀ (hbτ : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
      (partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀)))
    (hbτ' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
      (partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀)))
    (hyτ : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
      (partAtLevel π τ (i := 1) (l := 1) (j := 1) le_rfl le_rfl r₀)))
    (R : SSet.Edge (pointOf (partAtLevel π τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _)
      le_rfl r₀) b hbτ).point (pointOf _ y hyτ).point)
    (R' : SSet.Edge (pointOf (partAtLevel π τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _)
      le_rfl r₀) b' hbτ').point (pointOf _ y hyτ).point),
    (pullback.snd (nerveMap (SubOperation.toOperation τ)) ω).app _ R.edge = w →
    (pullback.snd (nerveMap (SubOperation.toOperation τ)) ω).app _ R'.edge = w' →
    ∀ {l j j'} (h : Koszul.fibre (levelEdgeMap (R.map (sectionAt F hF τ))).indexHom l = {j})
      (h' : Koszul.fibre (levelEdgeMap (R'.map (sectionAt F hF τ))).indexHom l = {j'}) e e',
      ∑ c, e c = N → ∑ c, e' c = N →
      IsJointlyInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
          r₀ b hbτ).map (sectionAt F hF τ)))
        (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
          r₀ b' hbτ').map (sectionAt F hF τ))) h h' e e'

section Positions

variable {σ : ComposableArrows O 2} {r : Fin (π.obj (σ.obj 2)).card}
  (hall : ∀ (s : Fin 3) (c : Fin (π.obj (σ.obj s)).card),
    positionMap π (σ.map (homOfLE (Fin.le_last s))) c = some r)

include hall in
/-- If all positions lie under the output, leaves of parts of the output go to leaves. -/
theorem exists_leavesMap_eq_some {i i' l l' : Fin 3} {hil : i ≤ l} {hil' : i' ≤ l'}
    (g : partAtLevel π σ hil (Fin.le_last l) r ⟶ partAtLevel π σ hil' (Fin.le_last l') r)
    (c : Fin (partAtLevel π σ hil (Fin.le_last l) r).leaves.card) :
    ∃ d, SubOperation.leavesMap g c = some d := by
  have h := hall l ((partAtLevel π σ hil (Fin.le_last l) r).leaves.orderEmbOfFin rfl c)
  rw [← SubOperation.map_map g.level_le (Fin.le_last l'), positionMap_comp,
    Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, hb'⟩ := h
  have hmem : b ∈ (partAtLevel π σ hil' (Fin.le_last l') r).leaves :=
    SubOperation.mem_leaves.2 hb'
  exact ⟨_, (leavesMap_eq_some_iff g).2 (hb.trans (congrArg some (congrArg Subtype.val
    ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨b, hmem⟩)).symm))⟩

include hall in
/-- If all positions lie under the output, the first level of its part is made of leaves. -/
theorem card_leaves_first :
    (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r).leaves.card =
      (π.obj (σ.obj 0)).card := by
  rw [show (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r).leaves =
    Finset.univ from Finset.eq_univ_of_forall fun c => SubOperation.mem_leaves.2 (hall 0 c)]
  exact Finset.card_univ.trans (Fintype.card_fin _)

include hall hF in
/-- The degrees at the small part add up to those at all positions of the first level. -/
theorem sum_sum_degrees (a b : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)))
    (eg : SSet.Edge
      (pointOf (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r)
        a ha).point (pointOf _ b hb).point)
    (heg : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
      ComposableArrows.mk₁ (dropFirst r (le_refl (1 : Fin 3)))) (q : ℤ) :
    ∑ p, ∑ i ∈ Koszul.fibre (levelEdgeMap (eg.map (sectionAt F hF σ))).indexHom p,
      ∑ _c ∈ Koszul.fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
        r a ha).map (sectionAt F hF σ))).indexHom i, q = ((π.obj (σ.obj 0)).card : ℤ) * q := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  rw [sum_sum_fibre, sum_sum_fibre]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (congrArg (fun n : ℕ => n • q) ((card_section_point hs (pointOf (partAtLevel π σ (i := 0)
      (l := 0) (j := 2) le_rfl (Fin.zero_le _) r) a ha)).symm.trans (card_leaves_first hall))).trans
      (nsmul_eq_mul _ q)
  · intro z
    obtain ⟨c, rfl⟩ := (leafPosition hs (pointOf (partAtLevel π σ (i := 0) (l := 0)
      (j := 2) le_rfl (Fin.zero_le _) r) a ha)).surjective z
    obtain ⟨d, hd⟩ := exists_leavesMap_eq_some hall
      (moveHom σ (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r) c
    exact ⟨_, (indexHom_eq_leavesMap hs (fst_moveEdge ..) c).trans (congrArg (Option.map _) hd)⟩
  · intro z
    obtain ⟨c, rfl⟩ := (leafPosition hs (pointOf (partAtLevel π σ (i := 0) (l := 1)
      (j := 2) (Fin.zero_le _) (Fin.le_last _) r) a ha)).surjective z
    obtain ⟨d, hd⟩ := exists_leavesMap_eq_some hall (dropFirst r (le_refl (1 : Fin 3))) c
    exact ⟨_, (indexHom_eq_leavesMap hs heg c).trans (congrArg (Option.map _) hd)⟩

include hall in
/-- **The small moves are jointly injective** once the moves of the common second operator at the
restricted points are, over the common output, in all degrees of the total at the leaves. -/
theorem smallMovesJointlyInjective_of_restricted {σ' : ComposableArrows O 2}
    {r' : Fin (π.obj (σ'.obj 2)).card}
    (hall' : ∀ (s : Fin 3) (c : Fin (π.obj (σ'.obj s)).card),
      positionMap π (σ'.map (homOfLE (Fin.le_last s))) c = some r')
    (hn : (π.obj (σ'.obj 0)).card = (π.obj (σ.obj 0)).card)
    {τ : ComposableArrows O 1} {θ : Fin 2 →o Fin 3} (hθ₀ : θ 0 = 1) (hθ₁ : θ 1 = 2)
    (h : σ.whiskerLeft θ.monotone.functor = τ) (h' : σ'.whiskerLeft θ.monotone.functor = τ)
    {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀) (hr' : r' ≍ r₀)
    (a y b b' : W _⦋0⦌) (ha₀ hy ha₀' hy' hb hb') (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b')
    (w w' : W _⦋1⦌) (q : ℤ)
    (H : RestrictedMovesJointlyInjective F hF τ r₀ b b' y w w'
      (((π.obj (σ.obj 0)).card : ℤ) * q)) :
    SmallMovesJointlyInjective F hF r r' a y ha₀ hy ha₀' hy' b hb ρ w b' hb' ρ' w' q := by
  intro eg eg₁ heg _ heg₁ _ R R₁ hR hRv hR₁ hRv₁ R₂ hR₂ l m m₁ hl hl₁
  let xb := partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀
  let xc := partAtLevel π τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl r₀
  let xy := partAtLevel π τ (i := 1) (l := 1) (j := 1) le_rfl le_rfl r₀
  have gb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xb) :=
    hb.trans (congrArg _ (toOperation_obj_eq h hθ₀.symm hθ₀.symm hθ₁.symm hr))
  have gb' : ω.app _ b' = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xb) :=
    hb'.trans (congrArg _ (toOperation_obj_eq h' hθ₀.symm hθ₀.symm hθ₁.symm hr'))
  have gy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xy) :=
    hy.trans (congrArg _ (toOperation_obj_eq h hθ₁.symm hθ₁.symm hθ₁.symm hr))
  let fy : xc ⟶ xy := ⟨Fin.zero_le _, le_rfl, le_rfl, by
    rw [show τ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from τ.map_id _]
    exact congrFun (positionMap_id π (τ.obj 1)) r₀⟩
  have hcond : ∀ {σ : ComposableArrows O 2} {x z : SubOperation π σ} {g : x ⟶ z}
      {e : (partPoints ω σ) _⦋1⦌} {v : W _⦋1⦌},
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e = ComposableArrows.mk₁ g →
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e = v →
      ω.app _ v = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g) := by
    intro σ x z g e v he hv
    subst hv
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) e).symm.trans
      ((congrArg (fun z => (nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) z) he).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm :
          (nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
            ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g)))
  have hends : ∀ {σ : ComposableArrows O 2} {x z : SubOperation π σ}
      {P : PartPoint ω σ x} {Q : PartPoint ω σ z} (e : SSet.Edge P.point Q.point) {v : W _⦋1⦌},
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge = v →
      W.δ 1 v = P.val ∧ W.δ 0 v = Q.val := by
    intro σ x z P Q e v he
    subst he
    exact ⟨(SSet.δ_naturality_apply (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω) 1
      e.edge).symm.trans (congrArg _ e.src_eq),
      (SSet.δ_naturality_apply (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω) 0
      e.edge).symm.trans (congrArg _ e.tgt_eq)⟩
  obtain ⟨Rτ, hRτ, hRτv⟩ := exists_edge fy w
    ((hcond hR hRv).trans (mk₁_toOperation_eq h hθ₀.symm hθ₁.symm hθ₁.symm hr hθ₁.symm hθ₁.symm
      hθ₁.symm hr fy _))
    (pointOf xc b gb) (pointOf xy y gy)
    ((hends R hRv).1.trans ((val_pointOf ..).trans (val_pointOf ..).symm))
    ((hends R hRv).2.trans ((val_pointOf ..).trans (val_pointOf ..).symm))
  obtain ⟨Rτ', hRτ', hRτv'⟩ := exists_edge fy w'
    ((hcond hR₁ hRv₁).trans (mk₁_toOperation_eq h' hθ₀.symm hθ₁.symm hθ₁.symm hr' hθ₁.symm
      hθ₁.symm hθ₁.symm hr' fy _))
    (pointOf xc b' gb') (pointOf xy y gy)
    ((hends R₁ hRv₁).1.trans ((val_pointOf ..).trans (val_pointOf ..).symm))
    ((hends R₁ hRv₁).2.trans ((val_pointOf ..).trans (val_pointOf ..).symm))
  refine forall_isJointlyInjective_of_eq
    (f' := (moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₀ b gb).map (sectionAt F hF τ))
    (f₁' := (moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₀ b' gb').map (sectionAt F hF τ))
    (R' := Rτ.map (sectionAt F hF τ)) (R₁' := Rτ'.map (sectionAt F hF τ))
    (sectionAt_point_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr (pointOf xb b gb) _
      ((val_pointOf ..).trans (val_pointOf ..).symm))
    (sectionAt_point_eq F hF h hθ₀.symm hθ₁.symm hθ₁.symm hr (pointOf xc b gb) _
      ((val_pointOf ..).trans (val_pointOf ..).symm))
    (sectionAt_point_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' (pointOf xb b' gb') _
      ((val_pointOf ..).trans (val_pointOf ..).symm))
    (sectionAt_point_eq F hF h' hθ₀.symm hθ₁.symm hθ₁.symm hr' (pointOf xc b' gb') _
      ((val_pointOf ..).trans (val_pointOf ..).symm))
    (sectionAt_point_eq F hF h hθ₁.symm hθ₁.symm hθ₁.symm hr (pointOf xy y gy) _
      ((val_pointOf ..).trans (val_pointOf ..).symm))
    ?_ ?_ ?_ ?_ _ (H gb gb' gy Rτ Rτ' hRτv hRτv') hl hl₁ _ _
    (sum_sum_degrees F hF hall a b ha₀ hb eg heg q)
    ((sum_sum_degrees F hF hall' a b' ha₀' hb' eg₁ heg₁ q).trans (by rw [hn]))
  · exact sectionAt_edge_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr hθ₀.symm hθ₁.symm hθ₁.symm hr _ _
      (fst_moveEdge ..) (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)
  · exact sectionAt_edge_eq F hF h hθ₀.symm hθ₁.symm hθ₁.symm hr hθ₁.symm hθ₁.symm hθ₁.symm hr _ _
      hRτ hR (hRv.trans hRτv.symm)
  · exact sectionAt_edge_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' hθ₀.symm hθ₁.symm hθ₁.symm hr'
      _ _ (fst_moveEdge ..) (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)
  · exact hR₂.trans (sectionAt_edge_eq F hF h' hθ₀.symm hθ₁.symm hθ₁.symm hr' hθ₁.symm hθ₁.symm
      hθ₁.symm hr' _ _ hRτ' hR₁ (hRv₁.trans hRτv'.symm))

end Positions

end LanglandsTheory

end
