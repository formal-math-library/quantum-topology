import Canon.Lemmas.InfinityCat.InterchangeComponents
import Canon.Lemmas.InfinityCat.ProductAdjunction

/-!
# Interchanges exist

Let evaluation at `S` be an equivalence from the colimit-preserving functors `U ⟶ T` to `T`.  Then
the identification of `a_T (a_U (S, S), P (x, y))` with `P (a_C (S, x), a_D (S, y))` by the unit
constraints extends, one variable at a time, to an interchange on all of `(U × U) × (C × D)`.  So
exterior products of evaluations exist.

See more: Gaitsgory–Rozenblyum, Chapter 1, Sections 6.1 and 7.4.

## Main results

* `InfinityCat.exists_isIso_whiskerLeft_rowMap`: equivalences of rows at `S` extend.
* `InfinityCat.exists_sphereIdentification`: the identification by unit constraints.
* `InfinityCat.exists_isInterchange`: existence.
* `InfinityCat.exists_isComposite`: exterior products of evaluations exist.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells (timesQCat rowMap tensorHomotopy)
open LocalizationExistence (pairEdge)

/-- An invertible transformation of the rows at `S` is the restriction of an invertible
transformation of functors that preserve colimits in the first variable. -/
theorem exists_isIso_whiskerLeft_rowMap {U Y E : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    (h : IsEquivalence ((cocontinuousFunctors.{w} U.obj E.obj).ι ≫ SSet.evalAt E.obj S))
    {f g : timesQCat U Y ⟶ E}
    (hf : ∀ y : Y.obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const y) ≫ f.hom))
    (hg : ∀ y : Y.obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const y) ≫ g.hom))
    (γ : rowMap Y S ≫ f ⟶ rowMap Y S ≫ g) (hγ : IsIso γ) :
    ∃ m : f ⟶ g, IsIso m ∧ Bicategory.whiskerLeft (rowMap Y S) m = γ := by
  obtain ⟨m, hm⟩ := (bijective_whiskerLeft_rowMap h hf hg).2 γ
  obtain ⟨n, hn⟩ := (bijective_whiskerLeft_rowMap h hg hf).2 (inv γ)
  refine ⟨m, ⟨n, (bijective_whiskerLeft_rowMap h hf hf).1 ?_,
    (bijective_whiskerLeft_rowMap h hg hg).1 ?_⟩, hm⟩
  · exact ((Bicategory.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hm hn).trans
      (IsIso.hom_inv_id _))).trans (Bicategory.whiskerLeft_id _ _).symm
  · exact ((Bicategory.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hn hm).trans
      (IsIso.inv_hom_id _))).trans (Bicategory.whiskerLeft_id _ _).symm

/-- An edge with the class of a component of `a` followed by `b` and the inverse of `c` completes
two triangles with those of `a`, `b` and `c`. -/
theorem exists_triangles_of_app {K X : SSet.QCat.{u}} {f g k l : K ⟶ X}
    (a : K.obj ⊗ Δ[1] ⟶ X.obj) (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = k.hom)
    (b : K.obj ⊗ Δ[1] ⟶ X.obj) (b₀ : ι₀ ≫ b = k.hom) (b₁ : ι₁ ≫ b = l.hom)
    (c : K.obj ⊗ Δ[1] ⟶ X.obj) (c₀ : ι₀ ≫ c = g.hom) (c₁ : ι₁ ≫ c = l.hom)
    [IsIso (TwoCells.twoCell c c₀ c₁)] (z : K.obj _⦋0⦌) (e : Edge (f.hom.app _ z) (g.hom.app _ z))
    (he : HomotopyCategory.homMk e.toTruncated = TwoCells.app (TwoCells.twoCell a a₀ a₁ ≫
      TwoCells.twoCell b b₀ b₁ ≫ inv (TwoCells.twoCell c c₀ c₁)) z) :
    ∃ σ τ : X.obj _⦋2⦌, X.obj.δ 2 σ = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ a) ∧
      X.obj.δ 0 σ = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ b) ∧
      X.obj.δ 2 τ = e.edge ∧
      X.obj.δ 0 τ = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ c) ∧
      X.obj.δ 1 σ = X.obj.δ 1 τ := by
  have : Quasicategory X.obj := X.property
  let e₁ := TwoCells.componentEdge a a₀ a₁ z
  let e₂ := TwoCells.componentEdge b b₀ b₁ z
  let e₃ := TwoCells.componentEdge c c₀ c₁ z
  have h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk e₃.toTruncated =
      HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated := by
    refine (congrArg₂ (· ≫ ·) he (TwoCells.app_twoCell c c₀ c₁ z).symm).trans ?_
    refine (TwoCells.app_comp _ _ z).symm.trans ?_
    refine Eq.trans ?_ ((TwoCells.app_comp _ _ z).trans (congrArg₂ (· ≫ ·)
      (TwoCells.app_twoCell a a₀ a₁ z) (TwoCells.app_twoCell b b₀ b₁ z)))
    refine congrArg (TwoCells.app · z) ?_
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated)
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff e₁ e₂ r).2 hr.symm
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff e e₃ r).2 (h.trans hr.symm)
  exact ⟨σ.simplex, τ.simplex, σ.d₂, σ.d₀, τ.d₂, τ.d₀, σ.d₁.trans τ.d₁.symm⟩

/-- The component of a homotopy at the image of a vertex under two functors is that of its twofold
restriction. -/
theorem homMk_componentEdge_of_whiskerLeft {A B K X : SSet.QCat.{u}} {r : A ⟶ B} {q : B ⟶ K}
    {f g : K ⟶ X} (h : K.obj ⊗ Δ[1] ⟶ X.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom)
    {m : q ≫ f ⟶ q ≫ g} {γ : r ≫ q ≫ f ⟶ r ≫ q ≫ g}
    (e₀ : Bicategory.whiskerLeft q (TwoCells.twoCell h h₀ h₁) = m)
    (e₁ : Bicategory.whiskerLeft r m = γ) (z : A.obj _⦋0⦌) :
    HomotopyCategory.homMk
        (TwoCells.componentEdge h h₀ h₁ (q.hom.app _ (r.hom.app _ z))).toTruncated =
      TwoCells.app γ z := by
  subst e₀ e₁
  exact ((TwoCells.app_whiskerLeft r _ z).trans
    ((TwoCells.app_whiskerLeft q _ _).trans (TwoCells.app_twoCell h h₀ h₁ _))).symm

variable {U C D T : SSet.QCat.{u}} {S : U.obj _⦋0⦌} {aU : U.obj ⊗ U.obj ⟶ U.obj}
  {ηU : U.obj ⊗ Δ[1] ⟶ U.obj} {aC : U.obj ⊗ C.obj ⟶ C.obj} {ηC : C.obj ⊗ Δ[1] ⟶ C.obj}
  {aD : U.obj ⊗ D.obj ⟶ D.obj} {ηD : D.obj ⊗ Δ[1] ⟶ D.obj} {aT : U.obj ⊗ T.obj ⟶ T.obj}
  {ηT : T.obj ⊗ Δ[1] ⟶ T.obj} {P : C.obj ⊗ D.obj ⟶ T.obj}

/-- **The identification by unit constraints.**  An invertible transformation from
`a_T (a_U (S, S), P -)` to the pairs `P (a_C (S, -), a_D (S, -))` whose components complete the
triangles of the unit constraints. -/
theorem exists_sphereIdentification (hU : IsUnitConstraint S aU ηU)
    (hC : IsUnitConstraint S aC ηC) (hD : IsUnitConstraint S aD ηD)
    (hT : IsUnitConstraint S aT ηT) {G₀ G₁ : timesQCat C D ⟶ T}
    (hG₀ : G₀.hom = lift (lift (SSet.const S) (SSet.const S) ≫ aU) P ≫ aT)
    (hG₁ : G₁.hom = ((lift (SSet.const S) (𝟙 C.obj) ≫ aC) ⊗ₘ
      (lift (SSet.const S) (𝟙 D.obj) ≫ aD)) ≫ P) :
    ∃ γ : G₀ ⟶ G₁, IsIso γ ∧ ∀ (z : (timesQCat C D).obj _⦋0⦌)
      (e : Edge (G₀.hom.app _ z) (G₁.hom.app _ z)),
      HomotopyCategory.homMk e.toTruncated = TwoCells.app γ z →
      ∃ σ τ : T.obj _⦋2⦌,
        T.obj.δ 2 σ = aT.app (op ⦋1⦌) (componentSimplex ηU S, T.obj.σ 0 (P.app (op ⦋0⦌) z)) ∧
          T.obj.δ 0 σ = componentSimplex ηT (P.app (op ⦋0⦌) z) ∧ T.obj.δ 2 τ = e.edge ∧
          T.obj.δ 0 τ = P.app (op ⦋1⦌) (componentSimplex ηC z.1, componentSimplex ηD z.2) ∧
          T.obj.δ 1 σ = T.obj.δ 1 τ := by
  have : Quasicategory T.obj := T.property
  let H₀ : timesQCat C D ⟶ T := ObjectProperty.homMk (lift (SSet.const S) P ≫ aT)
  let P' : timesQCat C D ⟶ T := ObjectProperty.homMk P
  let h₁ : (C.obj ⊗ D.obj) ⊗ Δ[1] ⟶ T.obj :=
    lift (snd _ Δ[1] ≫ lift (SSet.const S) (𝟙 Δ[1]) ≫ ηU) (fst _ Δ[1] ≫ P) ≫ aT
  let h₂ : (C.obj ⊗ D.obj) ⊗ Δ[1] ⟶ T.obj := (P ▷ Δ[1]) ≫ ηT
  let h₃ : (C.obj ⊗ D.obj) ⊗ Δ[1] ⟶ T.obj := tensorHomotopy ηC ηD ≫ P
  have a₀ : ι₀ ≫ h₁ = G₀.hom := by
    rw [hG₀]
    ext m a
    exact congrArg (fun t => aT.app m (t, P.app m a))
      (congrArg (fun φ : U.obj ⟶ U.obj =>
        φ.app m ((SSet.const S : (C.obj ⊗ D.obj : SSet.{u}) ⟶ U.obj).app m a)) hU.1)
  have a₁ : ι₁ ≫ h₁ = H₀.hom := by
    ext m a
    exact congrArg (fun t => aT.app m (t, P.app m a))
      (congrArg (fun φ : U.obj ⟶ U.obj =>
        φ.app m ((SSet.const S : (C.obj ⊗ D.obj : SSet.{u}) ⟶ U.obj).app m a)) hU.2.1)
  have b₀ : ι₀ ≫ h₂ = H₀.hom := by
    ext m a
    exact congrArg (fun φ : T.obj ⟶ T.obj => φ.app m (P.app m a)) hT.1
  have b₁ : ι₁ ≫ h₂ = P'.hom := by
    ext m a
    exact congrArg (fun φ : T.obj ⟶ T.obj => φ.app m (P.app m a)) hT.2.1
  have c₀ : ι₀ ≫ h₃ = G₁.hom := by
    rw [hG₁]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) ?_)
    exact (TwoCells.lift_const_tensorHomotopy _ _ _).trans
      (congrArg₂ (fun a b => a ⊗ₘ b) hC.1 hD.1)
  have c₁ : ι₁ ≫ h₃ = P'.hom := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P)
      (TwoCells.lift_const_tensorHomotopy _ _ _)).trans ?_)
    refine (congrArg (· ≫ P) (congrArg₂ (fun a b => a ⊗ₘ b) hC.2.1 hD.2.1)).trans ?_
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl
  -- the components of the three steps
  have k₁ : ∀ z : (C.obj ⊗ D.obj : SSet.{u}) _⦋0⦌,
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h₁) =
        aT.app (op ⦋1⦌) (componentSimplex ηU S, T.obj.σ 0 (P.app (op ⦋0⦌) z)) := fun z => by
    refine congrArg (fun t => aT.app (op ⦋1⦌) (componentSimplex ηU S, t)) ?_
    refine (NatTrans.naturality_apply P _ z).trans ?_
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => T.obj.map φ.op (P.app (op ⦋0⦌) z)) (Subsingleton.elim _ _)
  have k₂ : ∀ z : (C.obj ⊗ D.obj : SSet.{u}) _⦋0⦌,
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h₂) =
        componentSimplex ηT (P.app (op ⦋0⦌) z) := fun z => HoCat.component_whiskerRight ηT P z
  have k₃ : ∀ z : (C.obj ⊗ D.obj : SSet.{u}) _⦋0⦌,
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h₃) =
        P.app (op ⦋1⦌) (componentSimplex ηC z.1, componentSimplex ηD z.2) := fun z => rfl
  have hh₁ : IsInvertibleTransformation h₁ := fun z => by
    let f := pairEdge (Edge.mk' (componentSimplex ηU S)) (Edge.id (P.app (op ⦋0⦌) z))
    have hf : IsInvertibleEdge f :=
      Operators.isInvertibleEdge_of_fst_snd f
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' (componentSimplex ηU S)) rfl (hU.2.2 S))
        (isInvertibleEdge_of_edge_eq (f := Edge.id (P.app (op ⦋0⦌) z)) rfl (isInvertibleEdge_id _))
    exact isInvertibleEdge_of_edge_eq (f := f.map aT) (k₁ z).symm (hf.map aT)
  have hh₂ : IsInvertibleTransformation h₂ := fun z =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (k₂ z).symm (hT.2.2 _)
  have hh₃ : IsInvertibleTransformation h₃ := fun z => by
    let f := pairEdge (Edge.mk' (componentSimplex ηC z.1)) (Edge.mk' (componentSimplex ηD z.2))
    have hf : IsInvertibleEdge f :=
      Operators.isInvertibleEdge_of_fst_snd f
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' (componentSimplex ηC z.1)) rfl (hC.2.2 _))
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' (componentSimplex ηD z.2)) rfl (hD.2.2 _))
    exact isInvertibleEdge_of_edge_eq (f := f.map P) (k₃ z).symm (hf.map P)
  have i₁ := TwoCells.isIso_twoCell (f := G₀) (g := H₀) h₁ a₀ a₁ hh₁
  have i₂ := TwoCells.isIso_twoCell (f := H₀) (g := P') h₂ b₀ b₁ hh₂
  have i₃ := TwoCells.isIso_twoCell (f := G₁) (g := P') h₃ c₀ c₁ hh₃
  refine ⟨TwoCells.twoCell h₁ a₀ a₁ ≫ TwoCells.twoCell h₂ b₀ b₁ ≫
    @inv _ _ _ _ (TwoCells.twoCell h₃ c₀ c₁) i₃, inferInstance, fun z e he => ?_⟩
  obtain ⟨σ, τ, s₂, s₀, t₂, t₀, h₁₁⟩ := exists_triangles_of_app (f := G₀) (g := G₁) (k := H₀)
    (l := P') h₁ a₀ a₁ h₂ b₀ b₁ h₃ c₀ c₁ z e he
  exact ⟨σ, τ, s₂.trans (k₁ z), s₀.trans (k₂ z), t₂, t₀.trans (k₃ z), h₁₁⟩

/-- **An interchange exists.** -/
theorem exists_isInterchange
    (hev : IsEquivalence ((cocontinuousFunctors.{w} U.obj T.obj).ι ≫ SSet.evalAt T.obj S))
    (hU : PreservesColimitsInEachVariable.{w} aU) (hC : PreservesColimitsInEachVariable.{w} aC)
    (hD : PreservesColimitsInEachVariable.{w} aD) (hT : PreservesColimitsInEachVariable.{w} aT)
    (hP : PreservesColimitsInEachVariable.{w} P) (hηU : IsUnitConstraint S aU ηU)
    (hηC : IsUnitConstraint S aC ηC) (hηD : IsUnitConstraint S aD ηD)
    (hηT : IsUnitConstraint S aT ηT) :
    ∃ θ, IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ := by
  let Y : SSet.QCat.{u} := timesQCat U (timesQCat C D)
  let asc : U.obj ⊗ U.obj ⊗ (C.obj ⊗ D.obj) ⟶ (U.obj ⊗ U.obj) ⊗ (C.obj ⊗ D.obj) :=
    (α_ U.obj U.obj (C.obj ⊗ D.obj)).inv
  let F₀ : timesQCat U Y ⟶ T := ObjectProperty.homMk (asc ≫ (aU ⊗ₘ P) ≫ aT)
  let F₁ : timesQCat U Y ⟶ T :=
    ObjectProperty.homMk (asc ≫ tensorμ U.obj U.obj C.obj D.obj ≫ (aC ⊗ₘ aD) ≫ P)
  -- both preserve colimits in the two copies of `U`
  have hF₀ : ∀ y : Y.obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const y) ≫ F₀.hom) := fun ⟨N, z⟩ => by
    have e : lift (𝟙 U.obj) (SSet.const ((N, z) : Y.obj _⦋0⦌)) ≫ F₀.hom =
        tensorWith aU N ≫ tensorWith aT (P.app _ z) := by
      ext m a
      exact congrArg (fun t => aT.app m (aU.app m (a, _), t))
        (NatTrans.naturality_apply P _ z)
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hU.1 N) (hT.1 _)
  have hF₁ : ∀ y : Y.obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const y) ≫ F₁.hom) := fun ⟨N, x, y⟩ => by
    have e : lift (𝟙 U.obj) (SSet.const ((N, x, y) : Y.obj _⦋0⦌)) ≫ F₁.hom =
        tensorWith aC x ≫ lift (𝟙 C.obj) (SSet.const (aD.app (op ⦋0⦌) (N, y))) ≫ P := by
      ext m a
      exact congrArg (fun t => P.app m (aC.app m (a, _), t))
        (NatTrans.naturality_apply aD _ ((N, y) : (U.obj ⊗ D.obj : SSet.{u}) _⦋0⦌))
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hC.1 x) (hP.1 _)
  let G₀ : Y ⟶ T := rowMap Y S ≫ F₀
  let G₁ : Y ⟶ T := rowMap Y S ≫ F₁
  have hG₀ : ∀ z : (timesQCat C D).obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const z) ≫ G₀.hom) := fun z => by
    have e : lift (𝟙 U.obj) (SSet.const z) ≫ G₀.hom =
        (lift (SSet.const S) (𝟙 U.obj) ≫ aU) ≫ tensorWith aT (P.app _ z) := by
      ext m a
      exact congrArg (fun t => aT.app m (aU.app m (_, a), t))
        (NatTrans.naturality_apply P _ z)
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hU.2 S) (hT.1 _)
  have hG₁ : ∀ z : (timesQCat C D).obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const z) ≫ G₁.hom) := fun ⟨x, y⟩ => by
    have e : lift (𝟙 U.obj) (SSet.const ((x, y) : (timesQCat C D).obj _⦋0⦌)) ≫ G₁.hom =
        tensorWith aD y ≫ lift (SSet.const (aC.app (op ⦋0⦌) (S, x))) (𝟙 D.obj) ≫ P := by
      ext m a
      exact congrArg (fun t => P.app m (t, aD.app m (a, _)))
        (NatTrans.naturality_apply aC _ ((S, x) : (U.obj ⊗ C.obj : SSet.{u}) _⦋0⦌))
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp (hD.1 y) (hP.2 _)
  obtain ⟨γ, hγ, hcomp⟩ := exists_sphereIdentification (G₀ := rowMap _ S ≫ G₀)
    (G₁ := rowMap _ S ≫ G₁) hηU hηC hηD hηT (P := P) (by ext m a; rfl) (by ext m a; rfl)
  obtain ⟨m₁, hm₁, e₁⟩ := exists_isIso_whiskerLeft_rowMap hev hG₀ hG₁ γ hγ
  obtain ⟨m₀, hm₀, e₀⟩ := exists_isIso_whiskerLeft_rowMap hev hF₀ hF₁ m₁ hm₁
  obtain ⟨h, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m₀
  have hinv := TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁
  let assoc : (U.obj ⊗ U.obj) ⊗ (C.obj ⊗ D.obj) ⟶ U.obj ⊗ U.obj ⊗ (C.obj ⊗ D.obj) :=
    (α_ U.obj U.obj (C.obj ⊗ D.obj)).hom
  refine ⟨(assoc ▷ Δ[1]) ≫ h, ?_, ?_, fun v => ?_, fun x y => ?_⟩
  · refine (ι₀_comp_assoc _ _).trans ((congrArg (assoc ≫ ·) h₀).trans ?_)
    exact Iso.hom_inv_id_assoc _ _
  · refine (ι₁_comp_assoc _ _).trans ((congrArg (assoc ≫ ·) h₁).trans ?_)
    exact Iso.hom_inv_id_assoc _ _
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (HoCat.component_whiskerRight h assoc v).symm (hinv (assoc.app _ v))
  · let z : (timesQCat C D).obj _⦋0⦌ := (x, y)
    let w := (rowMap Y S).hom.app (op ⦋0⦌) ((rowMap (timesQCat C D) S).hom.app (op ⦋0⦌) z)
    have hw : w = ((S, S, z) : (timesQCat U Y).obj _⦋0⦌) :=
      Prod.ext (const_app_zero (X := Y.obj) S (S, z))
        (Prod.ext (const_app_zero (X := (timesQCat C D).obj) S z) rfl)
    let e := TwoCells.componentEdge (f := F₀) (g := F₁) h h₀ h₁ w
    have he := homMk_componentEdge_of_whiskerLeft h h₀ h₁ e₀ e₁ z
    obtain ⟨σ, τ, s₂, s₀, t₂, t₀, h₁₁⟩ := hcomp z e he
    exact ⟨σ, τ, s₂, s₀, t₂.trans
      ((congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)) hw).trans
        (HoCat.component_whiskerRight h assoc ((S, S), z)).symm), t₀,
      h₁₁⟩

/-- **Composites of interchanges exist**, and with them exterior products of evaluations. -/
theorem exists_isComposite
    (h : ∃ θ, IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ) {M N : U.obj _⦋0⦌} {x x' : C.obj _⦋0⦌}
    {y y' : D.obj _⦋0⦌} (f : Edge (aC.app (op ⦋0⦌) (M, x)) x')
    (g : Edge (aD.app (op ⦋0⦌) (N, y)) y') :
    ∃ ε, IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P f g ε := by
  have : Quasicategory T.obj := T.property
  obtain ⟨θ, hθ⟩ := h
  let e := TwoCells.componentEdge (f := interchangeSource aU aT P) (g := interchangeTarget aC aD P)
    θ hθ.1 hθ.2.1 ((M, N), (x, y))
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk ((pairEdge f g).map P).toTruncated)
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff e ((pairEdge f g).map P) ε).2 hε.symm
  exact ⟨ε, θ, hθ, σ.simplex, σ.d₂, σ.d₀, σ.d₁⟩

end InfinityCat
