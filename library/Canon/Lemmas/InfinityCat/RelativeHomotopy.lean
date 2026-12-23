import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Homotopies over a trivial fibration that are constant on a part

Two maps into the source of a trivial fibration with the same image are homotopic over the base.
Where they agree, the homotopy may be taken constant.

## Main results

* `InfinityCat.exists_invertibleTransformation_rel`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y L : SSet.{u}} {p : X ⟶ Y}

/-- Maps into the source of a trivial fibration with the same image are joined over the base along
any interval.  Where they agree, the homotopy is constant. -/
theorem exists_interval_homotopy_rel (hp : SSet.trivialFibrations p) {J : SSet.{u}}
    {v₀ v₁ : J _⦋0⦌} (hv : v₀ ≠ v₁) {f g : L ⟶ X} (h : f ≫ p = g ≫ p) {A : SSet.{u}} (i : A ⟶ L)
    (hi : i ≫ f = i ≫ g) :
    ∃ H : J ⊗ L ⟶ X, lift (SSet.const v₀) (𝟙 L) ≫ H = f ∧
      lift (SSet.const v₁) (𝟙 L) ≫ H = g ∧ H ≫ p = snd J L ≫ f ≫ p ∧
        J ◁ i ≫ H = snd J A ≫ i ≫ f := by
  classical
  let A' := Subcomplex.range i
  have hc : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (v : J _⦋0⦌),
      J.map θ (J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) =
        J.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op v := fun θ v => by
    rw [← Functor.map_comp_apply]
    rfl
  have hA : ∀ {m} (x : L.obj m), x ∈ A'.obj m → f.app m x = g.app m x := by
    rintro m _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hi m) x
  let S : (J ⊗ L).Subcomplex :=
    { obj := fun m => {w | w.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₀ ∨
        w.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₁ ∨ w.2 ∈ A'.obj m}
      map := fun {m m'} θ w hw =>
        hw.imp (fun h => (congrArg (J.map θ) h).trans (hc θ v₀))
          (Or.imp (fun h => (congrArg (J.map θ) h).trans (hc θ v₁)) (A'.map θ ·)) }
  let k : (S : SSet.{u}) ⟶ X :=
    { app := fun m => ↾fun w =>
        if w.1.1 = J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₁ then g.app m w.1.2
        else f.app m w.1.2
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun w => by
        change (if J.map θ w.1.1 = _ then g.app m' (L.map θ w.1.2) else f.app m' (L.map θ w.1.2)) =
          X.map θ (if _ then _ else _)
        rcases w.2 with h₀ | h₁ | ha
        · have n₁ : w.1.1 ≠ J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v₁ :=
            h₀ ▸ Export.const_map_ne hv m.unop
          have n₂ : J.map θ w.1.1 ≠ J.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op v₁ := by
            rw [h₀, hc]
            exact Export.const_map_ne hv m'.unop
          rw [if_neg n₂, if_neg n₁, NatTrans.naturality_apply]
        · rw [if_pos h₁, if_pos (by rw [h₁, hc]), NatTrans.naturality_apply]
        · rw [← hA _ ha, ← hA _ (A'.map θ ha), ite_self, ite_self, NatTrans.naturality_apply] }
  have sq : CommSq k S.ι p (snd J L ≫ f ≫ p) := ⟨by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)
    change p.app m (if _ then _ else _) = p.app m (f.app m w.1.2)
    split_ifs
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) w.1.2).symm
    · rfl⟩
  have := hp S.ι (MorphismProperty.monomorphisms.infer_property S.ι)
  have hk : ∀ (m : SimplexCategoryᵒᵖ) (w : (S : SSet.{u}).obj m), sq.lift.app m w.1 = k.app m w :=
    fun m w => ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) w
  refine ⟨sq.lift, ?_, ?_, sq.fac_right, ?_⟩
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact (hk m ⟨(_, a), Or.inl rfl⟩).trans (if_neg (Export.const_map_ne hv m.unop))
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact (hk m ⟨(_, a), Or.inr (Or.inl rfl)⟩).trans (if_pos rfl)
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine (hk m ⟨(a.1, i.app m a.2), Or.inr (Or.inr ⟨a.2, rfl⟩)⟩).trans ?_
    change (if _ then g.app m (i.app m a.2) else f.app m (i.app m a.2)) = f.app m (i.app m a.2)
    rw [← hA _ ⟨a.2, rfl⟩, ite_self]

/-- Maps into the source of a trivial fibration with the same image are the ends of an invertible
transformation over the base, which is constant where they agree. -/
theorem exists_invertibleTransformation_rel (hp : SSet.trivialFibrations p) {f g : L ⟶ X}
    (h : f ≫ p = g ≫ p) {A : SSet.{u}} (i : A ⟶ L) (hi : i ≫ f = i ≫ g) :
    ∃ H : L ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ i ▷ Δ[1] ≫ H = fst _ _ ≫ i ≫ f ∧
      IsInvertibleTransformation H := by
  obtain ⟨H, h₀, h₁, -, hH⟩ :=
    exists_interval_homotopy_rel hp Export.coherentIso_x₀_ne_x₁ h i hi
  let e : Δ[1] ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have e₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ :=
    (yonedaEquiv_symm_app_zero _).trans coherentIso.hom.src_eq
  have e₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ :=
    (yonedaEquiv_symm_app_one _).trans coherentIso.hom.tgt_eq
  refine ⟨lift (snd L Δ[1] ≫ e) (fst L Δ[1]) ≫ H, ?_, ?_, ?_, fun k => ?_⟩
  · rw [comp_lift_assoc, ι₀_fst, ← Category.assoc ι₀, ι₀_snd, const_comp, e₀, h₀]
  · rw [comp_lift_assoc, ι₁_fst, ← Category.assoc ι₁, ι₁_snd, const_comp, e₁, h₁]
  · have hw : i ▷ Δ[1] ≫ lift (snd L Δ[1] ≫ e) (fst L Δ[1]) =
        lift (snd A Δ[1] ≫ e) (fst A Δ[1]) ≫ coherentIso.{u} ◁ i :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% hw, hH, lift_snd_assoc]
  · let F : coherentIso.{u} ⟶ X := lift (𝟙 _) (const k) ≫ H
    let I := (coherentIso.invStructHom.{u}).map F
    have hk : lift (const k) (𝟙 Δ[1]) ≫ lift (snd L Δ[1] ≫ e) (fst L Δ[1]) ≫ H = e ≫ F := by
      simp only [F, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.comp_id, Category.id_comp,
        comp_const]
    refine isInvertibleEdge_of_edge_eq (f := coherentIso.hom.map F) ?_
      ⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    change F.app _ coherentIso.hom.edge = SSet.yonedaEquiv _
    rw [hk, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end InfinityCat
