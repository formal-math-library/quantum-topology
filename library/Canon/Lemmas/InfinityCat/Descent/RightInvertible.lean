import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.Descent.RightPairing
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange

/-!
# A terminal pairing with a represented section is invertible

If the section `d` of a family `ev : A ⊗ I ⟶ Y` is the value of a vertex `a` of `A`, a terminal
pairing of `d` that comes from an edge `φ : e ⟶ a` has `φ` invertible, provided that the family
detects invertible edges: the pair of `a` and the identity maps to the terminal one, which gives
a right inverse of each component, and uniqueness gives a left inverse (compare Lurie, *Higher
topos theory*, Proposition 1.2.12.9).

## Main results

* `InfinityCat.IsTerminalPairing.isInvertibleEdge_of_represented`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {A I S Y : SSet.{u}}

/-- Cylinders of families over the boundary of a simplex are determined by their faces. -/
theorem boundaryFamily_hom_ext {B : SSet.{u}} {n : ℕ}
    {W W' : B ⊗ (I ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ Y}
    (h : ∀ j, B ◁ (I ◁ boundary.ι j) ≫ W = B ◁ (I ◁ boundary.ι j) ≫ W') : W = W' := by
  rw [← cancel_epi (α_ B I _).hom]
  refine curry_injective (boundary.hom_ext fun j => ?_)
  rw [← curry_natural_left, ← curry_natural_left]
  refine congrArg curry ?_
  ext d ⟨⟨b, i⟩, y⟩
  exact congrArg (fun φ : B ⊗ (I ⊗ Δ[n]) ⟶ Y => φ.app d (b, (i, y))) (h j)

/-- Maps of families over the boundary of a simplex are determined by their faces. -/
theorem boundaryMap_hom_ext {n : ℕ} {W W' : I ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Y}
    (h : ∀ j, I ◁ boundary.ι j ≫ W = I ◁ boundary.ι j ≫ W') : W = W' := by
  refine curry_injective (boundary.hom_ext fun j => ?_)
  rw [← curry_natural_left, ← curry_natural_left, h]

/-- Families of cylinders on the two ends of an interval. -/
theorem exists_boundaryFamily₁ {B : SSet.{u}} (f : Fin 2 → (B ⊗ (I ⊗ Δ[0]) ⟶ Y)) :
    ∃ W : B ⊗ (I ⊗ (∂Δ[1] : SSet.{u})) ⟶ Y, ∀ j, B ◁ (I ◁ boundary.ι j) ≫ W = f j := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc₁ fun j => curry ((α_ B I _).hom ≫ f j)
  refine ⟨(α_ B I _).inv ≫ uncurry φ, fun j => ?_⟩
  rw [associator_inv_naturality_right_assoc, ← uncurry_natural_left, hφ, uncurry_curry,
    Iso.inv_hom_id_assoc]

/-- Families of cylinders on the three edges of a triangle. -/
theorem exists_boundaryFamily₂ {B : SSet.{u}} (f : Fin 3 → (B ⊗ (I ⊗ Δ[1]) ⟶ Y))
    (hf : ∀ (j k : Fin 3) (hjk : j < k),
      B ◁ (I ◁ stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk))) ≫ f j =
        B ◁ (I ◁ stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk))) ≫ f k) :
    ∃ W : B ⊗ (I ⊗ (∂Δ[2] : SSet.{u})) ⟶ Y, ∀ j, B ◁ (I ◁ boundary.ι j) ≫ W = f j := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc (n := 0) (fun j => curry ((α_ B I _).hom ≫ f j))
    fun j k hjk => by
      rw [← curry_natural_left, ← curry_natural_left, associator_naturality_right_assoc,
        associator_naturality_right_assoc, hf j k hjk]
  refine ⟨(α_ B I _).inv ≫ uncurry φ, fun j => ?_⟩
  rw [associator_inv_naturality_right_assoc, ← uncurry_natural_left, hφ, uncurry_curry,
    Iso.inv_hom_id_assoc]

theorem intervalMax_zero_left {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMax.app d (endSimplex d 0, t) = t :=
  asOrderHom_injective fun _ => max_eq_right (Fin.zero_le _)

theorem intervalMax_zero_right {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMax.app d (t, endSimplex d 0) = t :=
  asOrderHom_injective fun _ => max_eq_left (Fin.zero_le _)

theorem intervalMax_one_left {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMax.app d (endSimplex d 1, t) = endSimplex d 1 :=
  asOrderHom_injective fun _ => max_eq_left (Fin.le_last _)

theorem intervalMax_one_right {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMax.app d (t, endSimplex d 1) = endSimplex d 1 :=
  asOrderHom_injective fun _ => max_eq_right (Fin.le_last _)

variable {q : Y ⟶ S} {ι : I ⟶ S} {ev : A ⊗ I ⟶ Y} {d : I ⟶ Y}

open Truncated in
/-- **A terminal pairing with a represented section is invertible.** -/
theorem IsTerminalPairing.isInvertibleEdge_of_represented [Quasicategory A] [Quasicategory Y]
    {e : A _⦋0⦌} {F : Δ[1] ⊗ I ⟶ Y} (hF : IsTerminalPairing q ι ev d e F)
    (hev : ev ≫ q = snd A I ≫ ι) (φ : Δ[1] ⟶ A) (a : A _⦋0⦌)
    (h₀ : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = e)
    (h₁ : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = a)
    (had : lift (SSet.const a) (𝟙 I) ≫ ev = d) (hφ : φ ▷ I ≫ ev = F)
    (hcons : ∀ ⦃x y : A _⦋0⦌⦄ (f : SSet.Edge x y),
      (∀ i : I _⦋0⦌, Y.IsInvertibleEdge (ev.app _ (f.edge, I.σ 0 i))) →
        A.IsInvertibleEdge f.edge) :
    A.IsInvertibleEdge (SSet.yonedaEquiv φ) := by
  obtain ⟨⟨hF₀, hF₁, hFq⟩, hfill⟩ := hF
  have hdq : d ≫ q = ι := by
    rw [← had, Category.assoc, hev, lift_snd_assoc, Category.id_comp]
  -- the constant pairings
  let cF : Δ[1] ⊗ (I ⊗ Δ[0]) ⟶ Y := Δ[1] ◁ fst I Δ[0] ≫ F
  let cd : Δ[1] ⊗ (I ⊗ Δ[0]) ⟶ Y := snd _ _ ≫ fst _ _ ≫ d
  -- a right inverse from the pairing of the represented section
  obtain ⟨σ, hσ⟩ := boundary.exists_desc₁ (X := A) ![SSet.const e, SSet.const a]
  obtain ⟨W, hW⟩ := exists_boundaryFamily₁ (B := (Δ[1] : SSet.{u})) ![cF, cd]
  have hW₀ : endIncl 0 _ ≫ W = lift (snd I _ ≫ σ) (fst _ _) ≫ ev := by
    refine boundaryMap_hom_ext fun j => ?_
    rw [endIncl_naturality_assoc, hW, ← Category.assoc (I ◁ _), comp_lift, whiskerLeft_snd_assoc,
      whiskerLeft_fst, hσ]
    fin_cases j
    · change endIncl 0 _ ≫ cF = lift (snd I Δ[0] ≫ SSet.const e) (fst _ _) ≫ ev
      rw [← endIncl_naturality_assoc, hF₀, comp_const, ← Category.assoc, comp_lift, comp_const,
        Category.comp_id]
    · change endIncl 0 _ ≫ cd = lift (snd I Δ[0] ≫ SSet.const a) (fst _ _) ≫ ev
      rw [lift_snd_assoc, Category.id_comp, ← had, comp_const, ← Category.assoc, comp_lift,
        comp_const, Category.comp_id]
  have hW₁ : endIncl 1 _ ≫ W = fst I _ ≫ d := by
    refine boundaryMap_hom_ext fun j => ?_
    rw [endIncl_naturality_assoc, hW, whiskerLeft_fst_assoc]
    fin_cases j
    · change endIncl 1 _ ≫ cF = _
      rw [← endIncl_naturality_assoc, hF₁]
    · change endIncl 1 _ ≫ cd = _
      rw [lift_snd_assoc, Category.id_comp]
  have hWq : W ≫ q = snd _ _ ≫ fst _ _ ≫ ι := by
    refine boundaryFamily_hom_ext fun j => ?_
    rw [← Category.assoc, hW, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]
    fin_cases j
    · change cF ≫ q = _
      rw [Category.assoc, hFq, whiskerLeft_snd_assoc]
    · change cd ≫ q = _
      rw [Category.assoc, Category.assoc, hdq]
  have hσlast : σ.app _ (boundaryVertex 0 (Fin.last 1)) = e := by
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ A =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) (hσ 0)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
    simpa using h
  have hWlast : (Δ[1] : SSet.{u}) ◁ lift (𝟙 I)
      (SSet.const (boundaryVertex 0 (Fin.last 1))) ≫ W = F := by
    have e₁ : (SSet.const (boundaryVertex.{u} 0 (Fin.last 1)) : I ⟶ (∂Δ[1] : SSet.{u})) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι 0 := by
      rw [const_comp, boundary_ι_app_vertex]
      rfl
    have e₂ : lift (𝟙 I) (SSet.const (boundaryVertex.{u} 0 (Fin.last 1))) =
        lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ I ◁ boundary.ι 0 := by
      rw [e₁, lift_whiskerLeft]
    rw [e₂, whiskerLeft_comp_assoc, hW]
    change _ ≫ Δ[1] ◁ fst I Δ[0] ≫ F = F
    rw [← whiskerLeft_comp_assoc, lift_fst, whiskerLeft_id, Category.id_comp]
  obtain ⟨b, W', hb, hW', hW'₀, hW'₁, hW'q⟩ := hfill 0 σ W hW₀ hW₁ hWq hσlast hWlast
  have hb₀ : stdSimplex.δ 0 ≫ b = SSet.const e := by
    rw [← boundary.ι_ι_assoc, hb, hσ]
    rfl
  have hb₁ : stdSimplex.δ 1 ≫ b = SSet.const a := by
    rw [← boundary.ι_ι_assoc, hb, hσ]
    rfl
  have hW'f : ∀ j, (Δ[1] : SSet.{u}) ◁ (I ◁ stdSimplex.δ j) ≫ W' = ![cF, cd] j := fun j => by
    rw [← boundary.ι_ι, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hW', hW]
  -- uniqueness: the composite with the right inverse is the identity
  have hφδ₀ : stdSimplex.δ 0 ≫ φ = SSet.const a := by
    refine SSet.yonedaEquiv.injective ?_
    rw [yonedaEquiv_δ_comp, δ_zero_yonedaEquiv, h₁, SSet.yonedaEquiv_const]
  have hφδ₁ : stdSimplex.δ 1 ≫ φ = SSet.const e := by
    refine SSet.yonedaEquiv.injective ?_
    rw [yonedaEquiv_δ_comp, δ_one_yonedaEquiv, h₀, SSet.yonedaEquiv_const]
  obtain ⟨τ, hτ⟩ := boundary.exists_desc (n := 0) ![b, SSet.const e, φ] (fun j k hjk => by
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | (change stdSimplex.δ 0 ≫ b = stdSimplex.δ 0 ≫ SSet.const e; rw [hb₀, comp_const])
      | (change stdSimplex.δ 1 ≫ b = stdSimplex.δ 0 ≫ φ; rw [hb₁, hφδ₀])
      | (change stdSimplex.δ 1 ≫ SSet.const e = stdSimplex.δ 1 ≫ φ; rw [hφδ₁, comp_const]))
  let K : Δ[1] ⊗ (I ⊗ Δ[1]) ⟶ Y :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax ≫ φ) (snd _ _ ≫ fst _ _) ≫ ev
  have hφ₁ : ∀ d', φ.app d' (endSimplex d' 1) = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d'
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const d'.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0)) := fun d' => by
    refine (NatTrans.naturality_apply φ _ _).trans ?_
    rw [h₁]
    rfl
  obtain ⟨V, hV⟩ := exists_boundaryFamily₂ (B := (Δ[1] : SSet.{u}))
    ![W', (Δ[1] : SSet.{u}) ◁ fst I Δ[1] ≫ F, K] (fun j k hjk => by
    have hc : ∀ i : Fin 2, (Δ[1] : SSet.{u}) ◁ (I ◁ stdSimplex.δ i) ≫
        (Δ[1] : SSet.{u}) ◁ fst I Δ[1] ≫ F = cF := fun i => by
      rw [← whiskerLeft_comp_assoc, whiskerLeft_fst]
    have hK₀ : (Δ[1] : SSet.{u}) ◁ (I ◁ stdSimplex.δ 0) ≫ K = cd := by
      ext d' ⟨t, i, z⟩
      refine Eq.trans ?_ (congrArg (fun f : I ⟶ Y => f.app d' i) had)
      refine congrArg (fun x => ev.app d' (x, i)) ?_
      have e₁ : (stdSimplex.δ (0 : Fin 2)).app d' z = endSimplex.{u} d' 1 :=
        asOrderHom_injective fun l => by
          change (0 : Fin 2).succAbove (stdSimplex.asOrderHom z l) = 1
          rw [Fin.fin_one_eq_zero (stdSimplex.asOrderHom z l)]
          rfl
      change φ.app d' (intervalMax.app d' (t, (stdSimplex.δ (0 : Fin 2)).app d' z)) = _
      rw [e₁, intervalMax_one_right, hφ₁]
      rfl
    have hK₁ : (Δ[1] : SSet.{u}) ◁ (I ◁ stdSimplex.δ 1) ≫ K = cF := by
      ext d' ⟨t, i, z⟩
      refine Eq.trans ?_ (congrArg (fun f : Δ[1] ⊗ I ⟶ Y => f.app d' (t, i)) hφ)
      refine congrArg (fun x => ev.app d' (φ.app d' x, i)) ?_
      have e₁ : (stdSimplex.δ (1 : Fin 2)).app d' z = endSimplex.{u} d' 0 :=
        asOrderHom_injective fun l => by
          change (1 : Fin 2).succAbove (stdSimplex.asOrderHom z l) = 0
          rw [Fin.fin_one_eq_zero (stdSimplex.asOrderHom z l)]
          rfl
      change intervalMax.app d' (t, (stdSimplex.δ (1 : Fin 2)).app d' z) = _
      rw [e₁, intervalMax_zero_right]
      rfl
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | exact (hW'f 0).trans (hc 0).symm
      | exact (hW'f 1).trans hK₀.symm
      | exact (hc 1).trans hK₁.symm)
  have hV₀ : endIncl 0 _ ≫ V = lift (snd I _ ≫ τ) (fst _ _) ≫ ev := by
    refine boundaryMap_hom_ext fun j => ?_
    rw [endIncl_naturality_assoc, hV, ← Category.assoc (I ◁ _), comp_lift, whiskerLeft_snd_assoc,
      whiskerLeft_fst, hτ]
    fin_cases j
    · exact hW'₀
    · change endIncl 0 _ ≫ Δ[1] ◁ fst I Δ[1] ≫ F = lift (snd I Δ[1] ≫ SSet.const e) _ ≫ ev
      rw [← endIncl_naturality_assoc, hF₀, comp_const, ← Category.assoc, comp_lift, comp_const,
        Category.comp_id]
    · change endIncl 0 _ ≫ K = lift (snd I Δ[1] ≫ φ) _ ≫ ev
      ext d' ⟨i, z⟩
      exact congrArg (fun x => ev.app d' (φ.app d' x, i)) (intervalMax_zero_left z)
  have hV₁ : endIncl 1 _ ≫ V = fst I _ ≫ d := by
    refine boundaryMap_hom_ext fun j => ?_
    rw [endIncl_naturality_assoc, hV, whiskerLeft_fst_assoc]
    fin_cases j
    · exact hW'₁
    · change endIncl 1 _ ≫ Δ[1] ◁ fst I Δ[1] ≫ F = _
      rw [← endIncl_naturality_assoc, hF₁]
    · change endIncl 1 _ ≫ K = _
      ext d' ⟨i, z⟩
      refine Eq.trans ?_ (congrArg (fun f : I ⟶ Y => f.app d' i) had)
      refine congrArg (fun x => ev.app d' (x, i)) ?_
      change φ.app d' (intervalMax.app d' (endSimplex d' 1, z)) = _
      rw [intervalMax_one_left, hφ₁]
      rfl
  have hVq : V ≫ q = snd _ _ ≫ fst _ _ ≫ ι := by
    refine boundaryFamily_hom_ext fun j => ?_
    rw [← Category.assoc, hV, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]
    fin_cases j
    · exact hW'q
    · change ((Δ[1] : SSet.{u}) ◁ fst I Δ[1] ≫ F) ≫ q = _
      rw [Category.assoc, hFq, whiskerLeft_snd_assoc]
    · change K ≫ q = _
      rw [Category.assoc, hev, lift_snd_assoc, Category.assoc]
  have hτlast : τ.app _ (boundaryVertex 1 (Fin.last 2)) = e := by
    have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ A =>
      f.app _ (stdSimplex.obj₀Equiv.symm 1)) (hτ 1)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
    simpa using h
  have hVlast : (Δ[1] : SSet.{u}) ◁ lift (𝟙 I)
      (SSet.const (boundaryVertex 1 (Fin.last 2))) ≫ V = F := by
    have e₁ : (SSet.const (boundaryVertex.{u} 1 (Fin.last 2)) : I ⟶ (∂Δ[2] : SSet.{u})) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ boundary.ι 1 := by
      rw [const_comp, boundary_ι_app_vertex]
      rfl
    have e₂ : lift (𝟙 I) (SSet.const (boundaryVertex.{u} 1 (Fin.last 2))) =
        lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ I ◁ boundary.ι 1 := by
      rw [e₁, lift_whiskerLeft]
    rw [e₂, whiskerLeft_comp_assoc, hV]
    change _ ≫ Δ[1] ◁ fst I Δ[1] ≫ F = F
    rw [← whiskerLeft_comp_assoc, lift_fst, whiskerLeft_id, Category.id_comp]
  obtain ⟨b₂, -, hb₂, -, -, -, -⟩ := hfill 1 τ V hV₀ hV₁ hVq hτlast hVlast
  let eφ : SSet.Edge e a := (edgeOfHom φ).ofEq h₀ h₁
  let eb : SSet.Edge a e := SSet.Edge.mk (SSet.yonedaEquiv b)
    (by rw [← yonedaEquiv_δ_comp, hb₁, SSet.yonedaEquiv_const])
    (by rw [← yonedaEquiv_δ_comp, hb₀, SSet.yonedaEquiv_const])
  have hface : ∀ j, A.δ j (SSet.yonedaEquiv b₂) =
      SSet.yonedaEquiv (![b, SSet.const e, φ] j) := fun j => by
    rw [← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, hb₂, hτ]
  have hid : SSet.yonedaEquiv (SSet.const e : (Δ[1] : SSet.{u}) ⟶ A) = (SSet.Edge.id e).edge := by
    rw [SSet.Edge.id_edge]
    exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => A.map r.op e) (Subsingleton.elim _ _)
  let c : SSet.Edge.CompStruct eφ eb (SSet.Edge.id e) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv b₂) (hface 2) (hface 0) ((hface 1).trans hid)
  -- the components
  refine hcons eφ fun i => ?_
  let ψ : A ⟶ Y := lift (𝟙 A) (SSet.const i) ≫ ev
  have hψ : ∀ (x : A _⦋1⦌), ψ.app _ x = ev.app _ (x, I.σ 0 i) := fun x =>
    congrArg (fun z => ev.app _ (x, z))
      (congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => I.map r.op i) (Subsingleton.elim _ _))
  rw [← hψ]
  have hleft := (HomotopyCategory.homMk_comp_homMk (c.map ψ).toTruncated)
  let sq : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Y :=
    lift (fst _ _) (lift (SSet.const i) (snd _ _)) ≫ W'
  have hsq₀ : ∀ x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌, (∀ l, stdSimplex.asOrderHom x.2 l = 0) →
      sq.app _ x = d.app _ (I.σ 0 i) := fun x hx => by
    have e₁ : x.2 = (stdSimplex.δ (1 : Fin 2)).app _ ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)) :=
      asOrderHom_injective fun l => (hx l).trans rfl
    have e₂ := congrArg (fun f : Δ[1] ⊗ (I ⊗ Δ[0]) ⟶ Y => f.app _ (x.1, (I.σ 0 i,
      (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))))
      (hW'f 1)
    refine Eq.trans ?_ e₂
    refine congrArg (W'.app _) (Prod.ext rfl (Prod.ext ?_ e₁))
    exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => I.map r.op i) (Subsingleton.elim _ _)
  have hsq₁ : ∀ x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌, (∀ l, stdSimplex.asOrderHom x.1 l = 1) →
      sq.app _ x = d.app _ (I.σ 0 i) := fun x hx => by
    have e₁ : x.1 = endSimplex (op ⦋1⦌) 1 := asOrderHom_injective fun l => (hx l).trans rfl
    have e₂ := congrArg (fun f : I ⊗ Δ[1] ⟶ Y => f.app _ (I.σ 0 i, x.2)) hW'₁
    refine Eq.trans ?_ e₂
    refine congrArg (W'.app _) (Prod.ext e₁ (Prod.ext ?_ rfl))
    exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => I.map r.op i) (Subsingleton.elim _ _)
  have hsqe : sq.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge =
      ψ.app _ eφ.edge := by
    let x := (squareEdge.{u} 0 1 1 1 (Fin.zero_le _) le_rfl).edge
    have e₁ : x.2 = (stdSimplex.δ (0 : Fin 2)).app _ ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)) :=
      asOrderHom_injective fun l => by fin_cases l <;> rfl
    have e₂ := congrArg (fun f : Δ[1] ⊗ (I ⊗ Δ[0]) ⟶ Y => f.app _ (x.1, (I.σ 0 i,
      (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))))
      (hW'f 0)
    refine Eq.trans ?_ (e₂.trans ?_)
    · refine congrArg (W'.app _) (Prod.ext rfl (Prod.ext ?_ e₁))
      exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => I.map r.op i)
        (Subsingleton.elim _ _)
    · refine (congrArg (fun f : Δ[1] ⊗ I ⟶ Y => f.app _ (x.1, I.σ 0 i)) hφ).symm.trans ?_
      rw [hψ]
      refine congrArg (fun z => ev.app _ (z, I.σ 0 i)) ?_
      have e₃ : x.1 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) :=
        asOrderHom_injective fun l => by fin_cases l <;> rfl
      change φ.app _ x.1 = SSet.yonedaEquiv φ
      rw [e₃, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hσd : d.app _ (I.σ 0 i) = Y.σ 0 (ψ.app _ a) := by
    rw [σ_naturality_apply]
    refine congrArg _ ?_
    refine (congrArg (fun f : I ⟶ Y => f.app _ i) had).symm.trans
      (congrArg (ev.app _) (Prod.ext (const_app_vertex a i) (const_app_vertex i a).symm))
  have hv₀₀ : sq.app _ (squareVertex 0 0) = ψ.app _ a := by
    have h := congrArg (Y.δ 1) ((hsq₀ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge
      fun l => by fin_cases l <;> rfl).trans hσd)
    rw [show (Y.δ 1 (Y.σ 0 (ψ.app _ a))) = ψ.app _ a from δ_comp_σ_succ_apply (i := 0) _,
      ← δ_naturality_apply, SSet.Edge.src_eq] at h
    exact h
  have hv₀₁ : sq.app _ (squareVertex 0 1) = ψ.app _ e := by
    have h := congrArg (Y.δ 1) hsqe
    rw [← δ_naturality_apply, SSet.Edge.src_eq, ← δ_naturality_apply, eφ.src_eq] at h
    exact h
  obtain ⟨l, hl⟩ := homMk_comp_homMk_of_square sq (eφ.map ψ) hv₀₀ hv₀₁
    ((hsq₀ _ fun l => by fin_cases l <;> rfl).trans hσd)
    ((hsq₁ _ fun l => by fin_cases l <;> rfl).trans hσd) hsqe
  rw [show ψ.app _ eφ.edge = (eφ.map ψ).edge from rfl, isInvertibleEdge_iff_isIso_homMk]
  have : IsSplitMono (HomotopyCategory.homMk (eφ.map ψ).toTruncated) :=
    ⟨⟨⟨_, hleft.trans (by rw [SSet.Edge.map_id]; exact HomotopyCategory.homMk_id _)⟩⟩⟩
  have : IsSplitEpi (HomotopyCategory.homMk (eφ.map ψ).toTruncated) := ⟨⟨⟨_, hl⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end InfinityCat
