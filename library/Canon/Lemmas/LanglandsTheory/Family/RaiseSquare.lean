import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.LanglandsTheory.Family.OperatorSection
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsTheory.Family.RaiseTransport

/-!
# The square of a raised homotopy over a transport

The moved points of the space of a part at the start, moved once more, give two loops at the space
of the part at the end.  A homotopy on the points over parts with last level `1`, read on the moved
points, is a square of sections: the edge of the transport followed by the second loop is the edge
prescribed at the start followed by the first.

## Main results

* `LanglandsTheory.exists_raiseAgain`
* `LanglandsTheory.homMk_comp_eq_of_raisedValues`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}
  {H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ}
  (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)

/-- The moved points of the space of a part at the start, among those the move is defined on. -/
def movedHigh (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)
    (c : Fin (π.obj (σ.obj 1)).card) : partSpace ω (startPart (π := π) c) ⊗ Δ[1] ⟶
      (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) :=
  Subcomplex.lift (movedSpace H (x := startPart c) le_rfl)
    (by rintro d _ ⟨z, rfl⟩; exact mem_endingPoints hH _)

include hH

/-- The parts of the points moved twice. -/
theorem movedHigh_obj (c : Fin (π.obj (σ.obj 1)).card) {d : SimplexCategoryᵒᵖ}
    (z : (partSpace ω (startPart c) ⊗ Δ[1]).obj d) (t : (Δ[1] : SSet.{w}).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d
      (H.app d ((movedHigh hH c).app d z, t))).obj i =
      if stdSimplex.asOrderHom t i = 1 ∨ stdSimplex.asOrderHom z.2 i = 1 then endPart c
        else startPart c := by
  refine (hH.obj_app ((movedHigh hH c).app d z, t) i).trans ?_
  have e : ((partsToBase ω β σ).app d ((movedHigh hH c).app d z).1).1.obj i =
      moveObj raiseMap ⟨startPart c, show (1 : Fin 2) ≤ _ from le_rfl⟩
        (stdSimplex.asOrderHom z.2 i) :=
    movedSpace_obj hH (x := startPart c) le_rfl z i
  obtain ⟨a, ha⟩ : ∃ a, stdSimplex.asOrderHom t i = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, stdSimplex.asOrderHom z.2 i = b := ⟨_, rfl⟩
  simp only [moveObj, e, ha, hb]
  fin_cases a <;> fin_cases b <;> rfl

/-- **The loop of the points moved again**, from the transport to the transport followed by the
loop of the part at the end. -/
theorem exists_raiseAgain (c : Fin (π.obj (σ.obj 1)).card) (h : PartTransport ω β (pushHom c))
    (ht : h.target ≫ toPoints ω σ (endPart c) = ι₁ ≫ movedSpace H (x := startPart c) le_rfl)
    (L : partSpace ω (endPart c) ⊗ Δ[1] ⟶ partSpace ω (endPart c))
    (hL : L ≫ toPoints ω σ (endPart c) = movedSpace H (x := endPart c) le_rfl) :
    ∃ γ : partSpace ω (startPart c) ⊗ Δ[1] ⟶ partSpace ω (endPart c),
      γ ≫ toPoints ω σ (endPart c) =
        lift (movedHigh hH c) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H ∧
      γ ≫ partSpace.base ω β (endPart c) = fst _ _ ≫ partSpace.base ω β (startPart c) ∧
      ι₀ ≫ γ = h.target ∧ ι₁ ≫ γ = h.target ≫ ι₁ ≫ L := by
  obtain ⟨γ, hγ⟩ := exists_factor_toPoints
    (lift (movedHigh hH c) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H)
    (x := endPart c) fun d z i => (movedHigh_obj hH c z _ i).trans (if_pos (Or.inl rfl))
  refine ⟨γ, hγ, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_),
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun v =>
      toPoints_app_injective _ d ?_),
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun v =>
      toPoints_app_injective _ d ?_)⟩
  · refine (congrArg (β.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (toPoints_snd (ω := ω) (endPart c)) d) (γ.app d z)).symm).trans ?_
    refine (congrArg (fun w => β.app d ((pullback.snd _ ω).app d w))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hγ d) z)).trans ?_
    refine (hH.snd_app ((movedHigh hH c).app d z, _)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (movedSpace_base hH _) d) z
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hγ d) _).trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app ht d) v).symm)
    refine congrArg (fun a => H.app d (a, _)) (Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_movedSpace hH _) d) v
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hγ d) _).trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) _).symm)
    refine congrArg (fun a => H.app d (a, _)) (Subtype.ext ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ht d) v).symm

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
  (c : Fin (π.obj (σ.obj 1)).card)
  (l : Δ[1] ⊗ (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⟶ E)

include hs in
/-- **The square of a raised homotopy.** -/
theorem homMk_comp_eq_of_raisedValues
    (hl : l ≫ p = lift (snd _ _) (fst _ _) ≫ H ≫ partPoints.base ω β σ)
    (hsl : (pointsOverParts (partsToBase ω β σ) (highParts 1)).ι ≫ s =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ l)
    (hl₁ : ∀ e, IsCoCartesianEdge p
      ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ l).app (op ⦋1⦌) e))
    {u a a' b : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌}
    (T : Edge u a) (J : Edge a b) (left : Edge u a') (K : Edge a' b)
    (hTn : (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ T.edge =
      SSet.yonedaEquiv (partsPositions (partEdge (pushHom c))))
    (hJn : (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ J.edge =
      SSet.yonedaEquiv (SSet.const (positionsVertex (endPart c)) : (Δ[1] : SSet.{w}) ⟶ NFin.{w}))
    (hLn : (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _
      left.edge = SSet.yonedaEquiv (partsPositions (partEdge (pushHom c))))
    (hKn : (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ K.edge =
      SSet.yonedaEquiv (SSet.const (positionsVertex (endPart c)) : (Δ[1] : SSet.{w}) ⟶ NFin.{w}))
    (hT : edgeFamily T.edge =
      lift (snd _ _) (fst _ _ ≫ toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β) ≫ l)
    (hJ : edgeFamily J.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (movedHigh hH c) ≫ l)
    (hleft : edgeFamily left.edge = movedSpace H (x := startPart c) le_rfl ≫ s)
    (hK : edgeFamily K.edge =
      lift (snd _ _) (fst _ _ ≫ ι₁ ≫ movedHigh hH c) ≫ l) :
    HomotopyCategory.homMk left.toTruncated ≫ HomotopyCategory.homMk K.toTruncated =
      HomotopyCategory.homMk T.toTruncated ≫ HomotopyCategory.homMk J.toTruncated := by
  let v₀ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let Ψ : partSpace ω (startPart (π := π) (σ := σ) c) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ E :=
    lift (snd _ _ ≫ fst _ _) (_ ◁ snd _ _ ≫ movedHigh hH c) ≫ l
  let M₂ : partSpace ω (startPart (π := π) (σ := σ) c) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ partPoints ω σ :=
    lift (_ ◁ snd _ _ ≫ movedHigh hH c) (snd _ _ ≫ fst _ _) ≫ H
  let κ : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ nerve (SubOperation π σ) :=
    supSquare ≫ partEdge (pushHom c)
  have hM₂ : M₂ ≫ pullback.fst _ _ = snd _ _ ≫ κ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine chain_ext fun i => (movedHigh_obj hH c _ _ i).trans ?_
    change (if stdSimplex.asOrderHom z.2.1 i = 1 ∨ stdSimplex.asOrderHom z.2.2 i = 1 then _
      else _) = (ComposableArrows.mk₁ (pushHom c)).obj
        (stdSimplex.asOrderHom z.2.1 i ⊔ stdSimplex.asOrderHom z.2.2 i)
    generalize stdSimplex.asOrderHom z.2.1 i = a
    generalize stdSimplex.asOrderHom z.2.2 i = b
    fin_cases a <;> fin_cases b <;> rfl
  have hM₂ω : (M₂ ≫ pullback.snd _ _) ≫ ω =
      snd _ _ ≫ κ ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hM₂]
  have hM₂β : (M₂ ≫ pullback.snd _ _) ≫ β =
      fst _ _ ≫ partSpace.base ω β (startPart c) := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (hH.snd_app ((movedHigh hH c).app d (z.1, z.2.2), z.2.1)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (movedSpace_base hH _) d)
      ((z.1, z.2.2) : (partSpace ω (startPart c) ⊗ Δ[1]).obj d)
  have hΨ : Ψ ≫ p = partSpace ω (startPart c) ◁ partsPositions κ ≫
      partSpace.base ω β (startPart c) ▷ NFin.{w} := by
    rw [← partsPoints_base κ (M₂ ≫ pullback.snd _ _) hM₂ω _ hM₂β, show
      partsPoints κ (M₂ ≫ pullback.snd _ _) hM₂ω = M₂ from
        pullback.hom_ext ((pullback.lift_fst _ _ _).trans hM₂.symm) (pullback.lift_snd _ _ _),
      Category.assoc, hl]
    rfl
  have hMz : ∀ (d : SimplexCategoryᵒᵖ) (z : (pointsOverParts (partsToBase ω β σ)
      (highParts 1) : SSet.{w}).obj d),
      s.app d z.1 = l.app d
        ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
          (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⟶ Δ[1]).app d z, z) :=
    fun d z => ConcreteCategory.congr_hom (NatTrans.congr_app hsl d) z
  obtain ⟨V, hV, hVn⟩ := exists_hom_coCartesianFamilies (q := p)
    (g := partSpace.base ω β (startPart c) ▷ NFin.{w}) Ψ (partsPositions κ) hΨ fun e v => by
      obtain ⟨b₁, b₂⟩ := v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b₁
      let z := (movedHigh hH c).app _ (e, (Δ[1] : SSet.{w}).σ 0 b₂)
      change IsCoCartesianEdge p (l.app _
        ((Δ[1] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm i), z))
      rw [← const_app_one (A := (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}))
          (stdSimplex.obj₀Equiv.symm i) z]
      fin_cases i
      · refine (congrArg (IsCoCartesianEdge p) (hMz _ z)).mp (hs.2 _ ?_)
        change SubOperation.level _ = SubOperation.level _
        exact (congrArg SubOperation.level (movedSpace_obj hH _ _ 0)).trans
          (congrArg SubOperation.level (movedSpace_obj hH (x := startPart c) le_rfl
            (e, (Δ[1] : SSet.{w}).σ 0 b₂) 1)).symm
      · exact hl₁ z
  rw [uncurry_eq_familiesMap] at hV
  have hside : ∀ {x y : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌} (f : Edge x y)
      (side : (Δ[1] : SSet.{w}) ⟶ Δ[1] ⊗ Δ[1]),
      (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ f.edge =
        SSet.yonedaEquiv (side ≫ partsPositions κ) →
      edgeFamily f.edge = _ ◁ side ≫ Ψ → f.edge = SSet.yonedaEquiv (side ≫ V) := by
    intro x y f side hn hfam
    refine edgeFamily_ext (hn.trans ?_) (hfam.trans ?_)
    · rw [← hVn, ← Category.assoc, SSet.yonedaEquiv_comp]
    · rw [edgeFamily, Equiv.symm_apply_apply, whiskerLeft_comp_assoc, hV]
  have hsup₀ : lift (SSet.const v₀) (𝟙 _) ≫ supSquare = 𝟙 (Δ[1] : SSet.{w}) := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change (0 : Fin 2) ⊔ stdSimplex.asOrderHom t i = stdSimplex.asOrderHom t i
    exact max_eq_right (Fin.zero_le _)
  have hsup₁ : lift (SSet.const v₁) (𝟙 _) ≫ supSquare =
      (SSet.const v₁ : (Δ[1] : SSet.{w}) ⟶ Δ[1]) := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change (1 : Fin 2) ⊔ stdSimplex.asOrderHom t i = 1
    exact max_eq_left (Fin.le_last _)
  have hκ : ∀ (side : (Δ[1] : SSet.{w}) ⟶ Δ[1] ⊗ Δ[1]) (k : (Δ[1] : SSet.{w}) ⟶ Δ[1]),
      side ≫ supSquare = k →
      side ≫ partsPositions κ = k ≫ partsPositions (partEdge (pushHom c)) := fun side k hk => by
    subst hk
    exact (congrArg (side ≫ ·) (Category.assoc supSquare _ _)).trans (Category.assoc _ _ _).symm
  have hconst : (SSet.const v₁ : (Δ[1] : SSet.{w}) ⟶ Δ[1]) ≫
      partsPositions (partEdge (pushHom c)) = SSet.const (positionsVertex (endPart c)) := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _) ?_
    exact (yonedaEquiv_symm_app_one _).trans (nerve.edgeMk (pushHom c)).tgt_eq
  have htop : T.edge = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const v₀) ≫ V) := by
    refine hside _ _ (hTn.trans ?_) (hT.trans ?_)
    · rw [hκ _ _ (lift_const_zero_supSquare (𝟙 _)), Category.id_comp]
    · ext d z
      refine congrArg (fun x => l.app d (z.2, x)) (Subtype.ext ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_movedSpace hH _) d) z.1).symm
  have hright : J.edge = SSet.yonedaEquiv (lift (SSet.const v₁) (𝟙 _) ≫ V) := by
    refine hside _ _ (hJn.trans ?_) (hJ.trans ?_)
    · rw [hκ _ _ hsup₁, hconst]
    · ext d z
      rfl
  have hleft' : left.edge = SSet.yonedaEquiv (lift (SSet.const v₀) (𝟙 _) ≫ V) := by
    refine hside _ _ (hLn.trans ?_) (hleft.trans ?_)
    · rw [hκ _ _ hsup₀, Category.id_comp]
    · ext d z
      exact hMz d ((movedHigh hH c).app d z)
  have hbot : K.edge = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const v₁) ≫ V) := by
    refine hside _ _ (hKn.trans ?_) (hK.trans ?_)
    · rw [hκ _ _ (lift_const_one_supSquare (𝟙 _)), hconst]
    · ext d z
      rfl
  let D : Edge u b := Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ V)) (by
      refine Eq.trans ?_ T.src_eq
      rw [htop, LanglandsSpectral.δ_one_yonedaEquiv, LanglandsSpectral.δ_one_yonedaEquiv]
      simp only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      rfl) (by
      refine Eq.trans ?_ J.tgt_eq
      rw [hright, LanglandsSpectral.δ_zero_yonedaEquiv, LanglandsSpectral.δ_zero_yonedaEquiv]
      simp only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      rfl)
  obtain ⟨h₁, h₂⟩ := SSet.homMk_square V T J left K D htop hright hleft' hbot rfl
  exact h₂.trans h₁.symm

end LanglandsTheory
