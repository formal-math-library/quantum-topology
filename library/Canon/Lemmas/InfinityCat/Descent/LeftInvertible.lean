import Canon.Lemmas.InfinityCat.Descent.LeftPush
import Canon.Lemmas.InfinityCat.Descent.PairingColimit
import Canon.Lemmas.InfinityCat.Descent.RightInvertible

/-!
# An initial pairing with a represented section is invertible

If the section `d` of a family `ev : A ⊗ K ⟶ X` is the value of a vertex `a` of `A`, an initial
pairing of arrows out of `d` that comes from an edge `φ : a ⟶ e` has `φ` invertible, provided
that the family detects invertible edges: the pair of `a` and the identities receives a map from
the initial one, which gives a left inverse of each component, and uniqueness gives a right
inverse (compare Lurie, *Higher topos theory*, Proposition 1.2.12.9).

## Main results

* `InfinityCat.IsInitialPairing.isInvertibleEdge_of_represented`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {A E K S X : SSet.{u}}

theorem intervalMin_zero_left {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMin.app d (endSimplex d 0, t) = endSimplex d 0 :=
  asOrderHom_injective fun _ => min_eq_left (Fin.zero_le _)

theorem intervalMin_zero_right {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMin.app d (t, endSimplex d 0) = endSimplex d 0 :=
  asOrderHom_injective fun _ => min_eq_right (Fin.zero_le _)

theorem intervalMin_one_left {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMin.app d (endSimplex d 1, t) = t :=
  asOrderHom_injective fun _ => min_eq_right (Fin.le_last _)

theorem intervalMin_one_right {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    intervalMin.app d (t, endSimplex d 1) = t :=
  asOrderHom_injective fun _ => min_eq_left (Fin.le_last _)

/-- Families on the two ends of an interval. -/
theorem exists_boundaryMap₁ (f : Fin 2 → (K ⊗ Δ[0] ⟶ E)) :
    ∃ W : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ E, ∀ j, K ◁ boundary.ι j ≫ W = f j := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc₁ fun j => curry (f j)
  exact ⟨uncurry φ, fun j => by rw [← uncurry_natural_left, hφ, uncurry_curry]⟩

/-- Families on the three edges of a triangle. -/
theorem exists_boundaryMap₂ (f : Fin 3 → (K ⊗ Δ[1] ⟶ E))
    (hf : ∀ (j k : Fin 3) (hjk : j < k),
      K ◁ stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        K ◁ stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k) :
    ∃ W : K ⊗ (∂Δ[2] : SSet.{u}) ⟶ E, ∀ j, K ◁ boundary.ι j ≫ W = f j := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc (n := 0) (fun j => curry (f j))
    fun j k hjk => by rw [← curry_natural_left, ← curry_natural_left, hf j k hjk]
  exact ⟨uncurry φ, fun j => by rw [← uncurry_natural_left, hφ, uncurry_curry]⟩

variable {p : X ⟶ S} {ι : K ⟶ S} {ev : A ⊗ K ⟶ X} {d : K ⟶ X}

open Truncated in
/-- **An initial pairing with a represented section is invertible.** -/
theorem IsInitialPairing.isInvertibleEdge_of_represented [Quasicategory A] [Quasicategory X]
    [Mono ι]
    (hev : ev ≫ p = snd A K ≫ ι) {e : A _⦋0⦌} {s : K ⟶ vertArrows p d ev}
    (hs : IsInitialPairing (vertArrows.π₁ p d ev) e s) (hs₀ : s ≫ vertArrows.π₀ p d ev = 𝟙 K)
    (φ : Δ[1] ⟶ A) (a : A _⦋0⦌) (h₀ : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = a)
    (h₁ : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = e)
    (had : lift (SSet.const a) (𝟙 K) ≫ ev = d) (hφ : φ ▷ K ≫ ev = vertArrows.arrow s)
    (hcons : ∀ ⦃x y : A _⦋0⦌⦄ (f : SSet.Edge x y),
      (∀ i : K _⦋0⦌, X.IsInvertibleEdge (ev.app _ (f.edge, K.σ 0 i))) →
        A.IsInvertibleEdge f.edge) :
    A.IsInvertibleEdge (SSet.yonedaEquiv φ) := by
  obtain ⟨hsq, hfill⟩ := hs
  have hdp : d ≫ p = ι := by
    rw [← had, Category.assoc, hev, lift_snd_assoc, Category.id_comp]
  -- the identities
  obtain ⟨sA, hsA₀, hsA₁, hsAa⟩ := vertArrows.exists_lift (q := p) (f₀ := d) (f₁ := ev)
    (𝟙 K) (lift (SSet.const a) (𝟙 K)) (snd _ _ ≫ d)
    (by rw [lift_snd_assoc]) (by rw [lift_snd_assoc, Category.id_comp, had])
    (by rw [Category.assoc, Category.id_comp])
  let fp : K ⊗ Δ[0] ⟶ K := fst _ _
  obtain ⟨σ, hσ⟩ := boundary.exists_desc₁ (X := A) ![SSet.const a, SSet.const e]
  obtain ⟨W, hW⟩ := exists_boundaryMap₁ ![fp ≫ sA, fp ≫ s]
  have hWq : W ≫ vertArrows.π₁ p d ev = lift (snd _ _ ≫ σ) (fst _ _) := by
    refine boundaryMap_hom_ext fun j => ?_
    rw [reassoc_of% (hW j), comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, hσ]
    fin_cases j
    · change (fp ≫ sA) ≫ _ = lift (snd K Δ[0] ≫ SSet.const a) fp
      rw [Category.assoc, hsA₁, comp_lift, comp_const, comp_const, Category.comp_id]
    · change (fp ≫ s) ≫ _ = lift (snd K Δ[0] ≫ SSet.const e) fp
      rw [Category.assoc, hsq, comp_lift, comp_const, comp_const, Category.comp_id]
  have hσ₀ : σ.app _ (boundaryVertex 0 0) = e := by
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ A =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) (hσ 1)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
    simpa using h
  have hW₀ : lift (𝟙 K) (SSet.const (boundaryVertex 0 0)) ≫ W = s := by
    have e₁ : (SSet.const (boundaryVertex.{u} 0 0) : K ⟶ (∂Δ[1] : SSet.{u})) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι 1 := by
      rw [const_comp, boundary_ι_app_vertex]
      rfl
    have e₂ : lift (𝟙 K) (SSet.const (boundaryVertex.{u} 0 0)) =
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ K ◁ boundary.ι 1 := by
      rw [e₁, lift_whiskerLeft]
    rw [e₂, Category.assoc, hW]
    change _ ≫ fp ≫ s = s
    rw [lift_fst_assoc, Category.id_comp]
  obtain ⟨b, W', hb, hW', hW'q⟩ := hfill 0 σ W hWq hσ₀ hW₀
  have hW'₀ : W' ≫ vertArrows.π₀ p d ev = fst K Δ[1] := by
    rw [vertArrows.π₀_eq_comp_snd hev hdp, reassoc_of% hW'q, lift_snd]
  have hW'f : ∀ j, K ◁ stdSimplex.δ j ≫ W' = ![fp ≫ sA, fp ≫ s] j := fun j => by
    rw [← boundary.ι_ι, MonoidalCategory.whiskerLeft_comp, Category.assoc, hW', hW]
  have hb₀ : stdSimplex.δ 0 ≫ b = SSet.const a := by
    rw [← boundary.ι_ι_assoc, hb, hσ]
    rfl
  have hb₁ : stdSimplex.δ 1 ≫ b = SSet.const e := by
    rw [← boundary.ι_ι_assoc, hb, hσ]
    rfl
  -- the pair over `φ`
  have hδ : ∀ j, stdSimplex.δ j ≫ φ = SSet.const (![e, a] j) := fun j => by
    refine SSet.yonedaEquiv.injective ?_
    fin_cases j
    · change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ φ) = SSet.yonedaEquiv (SSet.const e)
      rw [yonedaEquiv_δ_comp, δ_zero_yonedaEquiv, h₁, SSet.yonedaEquiv_const]
    · change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ φ) = SSet.yonedaEquiv (SSet.const a)
      rw [yonedaEquiv_δ_comp, δ_one_yonedaEquiv, h₀, SSet.yonedaEquiv_const]
  let H : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ X :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin ≫ φ) (snd _ _ ≫ fst _ _) ≫ ev
  have hφ₀ : ∀ d', φ.app d' (endSimplex d' 0) = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d'
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const d'.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0)) := fun d' => by
    refine (NatTrans.naturality_apply φ _ _).trans ?_
    rw [h₀]
    rfl
  obtain ⟨sφ, hsφ₀, hsφ₁, hsφa⟩ := vertArrows.exists_lift (q := p) (f₀ := d) (f₁ := ev)
    (fst K Δ[1]) (lift (snd K Δ[1] ≫ φ) (fst K Δ[1])) H
    (by
      ext d' ⟨i, z⟩
      refine Eq.trans ?_ (congrArg (fun f : K ⟶ X => f.app d' i) had)
      refine congrArg (fun x => ev.app d' (x, i)) ?_
      change φ.app d' (intervalMin.app d' (endSimplex d' 0, z)) = _
      rw [intervalMin_zero_left, hφ₀]
      rfl)
    (by
      ext d' ⟨i, z⟩
      exact congrArg (fun x => ev.app d' (φ.app d' x, i)) (intervalMin_one_left z))
    (by rw [Category.assoc, hev, lift_snd_assoc, Category.assoc, hdp])
  have hsφq : sφ ≫ vertArrows.π₁ p d ev = lift (snd K Δ[1] ≫ φ) (fst K Δ[1]) := hsφ₁
  have hsφf : ∀ j, K ◁ stdSimplex.δ j ≫ sφ = fp ≫ ![s, sA] j := fun j => by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hsφ₀, whiskerLeft_fst, Category.assoc]
      fin_cases j
      · change fp = fp ≫ s ≫ _
        rw [hs₀, Category.comp_id]
      · change fp = fp ≫ sA ≫ _
        rw [hsA₀, Category.comp_id]
    · rw [Category.assoc, hsφq, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, Category.assoc,
        hδ]
      fin_cases j
      · change lift (snd K Δ[0] ≫ SSet.const e) fp = fp ≫ s ≫ _
        rw [hsq, comp_lift, comp_const, comp_const, Category.comp_id]
      · change lift (snd K Δ[0] ≫ SSet.const a) fp = fp ≫ sA ≫ _
        rw [hsA₁, comp_lift, comp_const, comp_const, Category.comp_id]
    · rw [vertArrows.arrow_comp, hsφa, vertArrows.arrow_comp]
      fin_cases j
      · change _ = Δ[1] ◁ fp ≫ vertArrows.arrow s
        rw [← hφ]
        ext d' ⟨t, i, z⟩
        refine congrArg (fun x => ev.app d' (φ.app d' x, i)) ?_
        change intervalMin.app d' (t, (stdSimplex.δ (0 : Fin 2)).app d' z) = t
        have e₁ : (stdSimplex.δ (0 : Fin 2)).app d' z = endSimplex.{u} d' 1 :=
          asOrderHom_injective fun l => by
            change (0 : Fin 2).succAbove (stdSimplex.asOrderHom z l) = 1
            rw [Fin.fin_one_eq_zero (stdSimplex.asOrderHom z l)]
            rfl
        rw [e₁, intervalMin_one_right]
      · change _ = Δ[1] ◁ fp ≫ vertArrows.arrow sA
        rw [hsAa, whiskerLeft_snd_assoc]
        ext d' ⟨t, i, z⟩
        refine Eq.trans ?_ (congrArg (fun f : K ⟶ X => f.app d' i) had)
        refine congrArg (fun x => ev.app d' (x, i)) ?_
        change φ.app d' (intervalMin.app d' (t, (stdSimplex.δ (1 : Fin 2)).app d' z)) = _
        have e₁ : (stdSimplex.δ (1 : Fin 2)).app d' z = endSimplex.{u} d' 0 :=
          asOrderHom_injective fun l => by
            change (1 : Fin 2).succAbove (stdSimplex.asOrderHom z l) = 0
            rw [Fin.fin_one_eq_zero (stdSimplex.asOrderHom z l)]
            rfl
        rw [e₁, intervalMin_zero_right, hφ₀]
        rfl
  -- the triangle
  obtain ⟨τ, hτ⟩ := boundary.exists_desc (n := 0) ![φ, SSet.const e, b] (fun j k hjk => by
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | (change stdSimplex.δ 0 ≫ φ = stdSimplex.δ 0 ≫ SSet.const e; rw [hδ, comp_const]; rfl)
      | (change stdSimplex.δ 1 ≫ φ = stdSimplex.δ 0 ≫ b; rw [hδ, hb₀]; rfl)
      | (change stdSimplex.δ 1 ≫ SSet.const e = stdSimplex.δ 1 ≫ b; rw [hb₁, comp_const]))
  obtain ⟨V, hV⟩ := exists_boundaryMap₂ ![sφ, fst K Δ[1] ≫ s, W'] (fun j k hjk => by
    have hc : ∀ i : Fin 2, K ◁ stdSimplex.δ i ≫ fst K Δ[1] ≫ s = fp ≫ s := fun i =>
      whiskerLeft_fst_assoc _ _ _
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | exact (hsφf 0).trans (hc 0).symm
      | exact (hsφf 1).trans (hW'f 0).symm
      | exact (hc 1).trans (hW'f 1).symm)
  have hVq : V ≫ vertArrows.π₁ p d ev = lift (snd _ _ ≫ τ) (fst _ _) := by
    refine boundaryMap_hom_ext fun j => ?_
    rw [reassoc_of% (hV j), comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst, hτ]
    fin_cases j
    · exact hsφq
    · change (fst K Δ[1] ≫ s) ≫ _ = lift (snd K Δ[1] ≫ SSet.const e) _
      rw [Category.assoc, hsq, comp_lift, comp_const, comp_const, Category.comp_id]
    · exact hW'q
  have hτ₀ : τ.app _ (boundaryVertex 1 0) = e := by
    have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ A =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) (hτ 1)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
    simpa using h
  have hV₀ : lift (𝟙 K) (SSet.const (boundaryVertex 1 0)) ≫ V = s := by
    have e₁ : (SSet.const (boundaryVertex.{u} 1 0) : K ⟶ (∂Δ[2] : SSet.{u})) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι 1 := by
      rw [const_comp, boundary_ι_app_vertex]
      rfl
    have e₂ : lift (𝟙 K) (SSet.const (boundaryVertex.{u} 1 0)) =
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ K ◁ boundary.ι 1 := by
      rw [e₁, lift_whiskerLeft]
    rw [e₂, Category.assoc, hV]
    change _ ≫ fst K Δ[1] ≫ s = s
    rw [lift_fst_assoc, Category.id_comp]
  obtain ⟨b₂, -, hb₂, -, -⟩ := hfill 1 τ V hVq hτ₀ hV₀
  let eφ : SSet.Edge a e := (edgeOfHom φ).ofEq h₀ h₁
  let eb : SSet.Edge e a := SSet.Edge.mk (SSet.yonedaEquiv b)
    (by rw [← yonedaEquiv_δ_comp, hb₁, SSet.yonedaEquiv_const])
    (by rw [← yonedaEquiv_δ_comp, hb₀, SSet.yonedaEquiv_const])
  have hface : ∀ j, A.δ j (SSet.yonedaEquiv b₂) =
      SSet.yonedaEquiv (![φ, SSet.const e, b] j) := fun j => by
    rw [← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, hb₂, hτ]
  have hid : SSet.yonedaEquiv (SSet.const e : (Δ[1] : SSet.{u}) ⟶ A) = (SSet.Edge.id e).edge := by
    rw [SSet.Edge.id_edge]
    exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => A.map r.op e) (Subsingleton.elim _ _)
  let c : SSet.Edge.CompStruct eb eφ (SSet.Edge.id e) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv b₂) (hface 2) (hface 0) ((hface 1).trans hid)
  -- the components
  refine hcons eφ fun i => ?_
  let ψ : A ⟶ X := lift (𝟙 A) (SSet.const i) ≫ ev
  have hψ : ∀ (x : A _⦋1⦌), ψ.app _ x = ev.app _ (x, K.σ 0 i) := fun x =>
    congrArg (fun z => ev.app _ (x, z))
      (congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map r.op i) (Subsingleton.elim _ _))
  rw [← hψ]
  have hright := HomotopyCategory.homMk_comp_homMk (c.map ψ).toTruncated
  let sq : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X :=
    lift (snd _ _) (lift (SSet.const i) (fst _ _)) ≫ vertArrows.arrow W'
  have hσd : d.app _ (K.σ 0 i) = X.σ 0 (ψ.app _ a) := by
    rw [σ_naturality_apply]
    refine congrArg _ ?_
    refine (congrArg (fun f : K ⟶ X => f.app _ i) had).symm.trans
      (congrArg (ev.app _) (Prod.ext (const_app_vertex a i) (const_app_vertex i a).symm))
  have hconst : ∀ r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌, K.map r.op i = K.σ 0 i := fun r =>
    congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map r.op i) (Subsingleton.elim _ _)
  have hsq₀ : sq.app _ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge =
      X.σ 0 (ψ.app _ a) := by
    rw [← hσd]
    have e₁ := congrArg (fun f : K ⊗ Δ[1] ⟶ X => f.app _
      (K.σ 0 i, (squareEdge.{u} 0 0 1 0 (Fin.zero_le _) le_rfl).edge.1))
      (vertArrows.endIncl_zero_arrow W')
    refine Eq.trans ?_ (e₁.trans ?_)
    · refine congrArg ((vertArrows.arrow W').app _) (Prod.ext ?_ (Prod.ext (hconst _) rfl))
      exact asOrderHom_injective fun l => by fin_cases l <;> rfl
    · rw [reassoc_of% hW'₀]
      rfl
  have hsq₁ : sq.app _ (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).edge =
      X.σ 0 (ψ.app _ a) := by
    rw [← hσd]
    let x := (squareEdge.{u} 1 0 1 1 le_rfl (Fin.zero_le _)).edge
    have e₁ : x.1 = (stdSimplex.δ (0 : Fin 2)).app _ ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)) :=
      asOrderHom_injective fun l => by fin_cases l <;> rfl
    have hf : (Δ[1] : SSet.{u}) ◁ (K ◁ stdSimplex.δ 0) ≫ vertArrows.arrow W' =
        snd _ _ ≫ fp ≫ d := by
      rw [← vertArrows.arrow_comp, hW'f]
      change vertArrows.arrow (fp ≫ sA) = _
      rw [vertArrows.arrow_comp, hsAa, whiskerLeft_snd_assoc]
    have e₂ := congrArg (fun f : Δ[1] ⊗ (K ⊗ Δ[0]) ⟶ X => f.app _ (x.2, (K.σ 0 i,
      (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))))
      hf
    refine Eq.trans ?_ e₂
    exact congrArg ((vertArrows.arrow W').app _) (Prod.ext rfl (Prod.ext (hconst _) e₁))
  have hsqe : sq.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge =
      ψ.app _ eb.edge := by
    let x := (squareEdge.{u} 0 1 1 1 (Fin.zero_le _) le_rfl).edge
    have e₁ := congrArg (fun f : K ⊗ Δ[1] ⟶ X => f.app _ (K.σ 0 i, x.1))
      (vertArrows.endIncl_one_arrow W')
    refine Eq.trans ?_ (e₁.trans ?_)
    · refine congrArg ((vertArrows.arrow W').app _) (Prod.ext ?_ (Prod.ext (hconst _) rfl))
      exact asOrderHom_injective fun l => by fin_cases l <;> rfl
    · rw [reassoc_of% hW'q, hψ]
      refine congrArg (fun z => ev.app _ (z, K.σ 0 i)) ?_
      have e₃ : x.1 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) :=
        asOrderHom_injective fun l => by fin_cases l <;> rfl
      change b.app _ x.1 = SSet.yonedaEquiv b
      rw [e₃, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hv₀₀ : sq.app _ (squareVertex 0 0) = ψ.app _ a := by
    have h := congrArg (X.δ 1) hsq₀
    rw [show (X.δ 1 (X.σ 0 (ψ.app _ a))) = ψ.app _ a from δ_comp_σ_succ_apply (i := 0) _,
      ← δ_naturality_apply, SSet.Edge.src_eq] at h
    exact h
  have hv₀₁ : sq.app _ (squareVertex 0 1) = ψ.app _ e := by
    have h := congrArg (X.δ 1) hsqe
    rw [← δ_naturality_apply, SSet.Edge.src_eq, ← δ_naturality_apply, eb.src_eq] at h
    exact h
  obtain ⟨l, hl⟩ := homMk_comp_homMk_of_square sq (eb.map ψ) hv₀₀ hv₀₁ hsq₀ hsq₁ hsqe
  rw [show ψ.app _ eφ.edge = (eφ.map ψ).edge from rfl, isInvertibleEdge_iff_isIso_homMk]
  have hright' : HomotopyCategory.homMk (eb.map ψ).toTruncated ≫
      HomotopyCategory.homMk (eφ.map ψ).toTruncated = 𝟙 _ :=
    hright.trans (by rw [SSet.Edge.map_id]; exact HomotopyCategory.homMk_id _)
  have hlφ : HomotopyCategory.homMk l.toTruncated =
      HomotopyCategory.homMk (eφ.map ψ).toTruncated := by
    rw [← Category.id_comp (HomotopyCategory.homMk (eφ.map ψ).toTruncated), ← hl, Category.assoc,
      hright', Category.comp_id]
  exact ⟨⟨_, hlφ ▸ hl, hright'⟩⟩

end InfinityCat
