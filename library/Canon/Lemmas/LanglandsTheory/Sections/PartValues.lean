import Canon.Lemmas.LanglandsTheory.Sections.ValuesHomotopy

/-!
# Changing the chain and the part of values

The values at the parts under a part restrict along faces of the chain.  At the parts under a
smaller part they are, up to an isomorphism over pointed sets, those read on the moved points;
where the space over every operation is the base they are pullbacks of values on the base.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.UnderPoints.moveTo`: the map of spaces to an operation under one.
* `LanglandsTheory.Sections.underValues_restrict`: values restrict along maps of levels.
* `LanglandsTheory.Sections.exists_underValuesMapIso`: values at the parts under a smaller part.
* `LanglandsTheory.Sections.valuesAlong_pulledBack`: values of a pulled-back section.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- A constant vertex of a nerve under a functor. -/
theorem const_vertex_nerveMap {C D : Type w} [Category.{0} C] [Category.{0} D] (F : C ⥤ D) (c : C)
    (K : SSet.{w}) :
    (SSet.const (nerveEquiv.symm c) : K ⟶ nerve C) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj c)) := by
  refine (SSet.const_comp _ _).trans ?_
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

namespace UnderPoints

variable {ρ ρ' : Operation π} (P : UnderPoints ω β ρ) (f : ρ ⟶ ρ')

/-- The end of the moved points at an operation under the one. -/
def moveEnd : operationPoints ω ρ ⟶ W :=
  lift (𝟙 (operationPoints ω ρ))
    (SSet.const (nerveEquiv.symm (Under.mk f)) : operationPoints ω ρ ⟶ nerve (Under ρ)) ≫ P.path

/-- It lies over that operation. -/
theorem moveEnd_toOperation :
    stdSimplex.isTerminalObj₀.from (operationPoints ω ρ) ≫
        (SSet.const (nerveEquiv.symm ρ') : Δ[0] ⟶ nerve (Operation π)) = P.moveEnd f ≫ ω := by
  rw [moveEnd, Category.assoc, P.path_toOperation, lift_snd_assoc, const_vertex_nerveMap]
  exact SSet.comp_const _ _

/-- The map of spaces to an operation under the one. -/
def moveTo : operationPoints ω ρ ⟶ operationPoints ω ρ' :=
  pullback.lift _ (P.moveEnd f) (P.moveEnd_toOperation f)

/-- It is the end of the moved points. -/
theorem moveTo_snd : P.moveTo f ≫ pullback.snd _ _ = P.moveEnd f :=
  pullback.lift_snd _ _ _

/-- It is constant in the base. -/
theorem moveTo_base : P.moveTo f ≫ operationPoints.base ω β ρ' = operationPoints.base ω β ρ := by
  rw [operationPoints.base, reassoc_of% (P.moveTo_snd f), moveEnd, Category.assoc, P.path_base,
    lift_fst_assoc, Category.id_comp]

/-- At the operation itself it is the projection to the points. -/
theorem moveEnd_id : P.moveEnd (𝟙 ρ) = pullback.snd _ _ := P.start

end UnderPoints

/-- A map followed by a constant vertex and a functor on it. -/
theorem lift_vertex_whiskerLeft {C D : Type w} [Category.{0} C] [Category.{0} D] (G : C ⥤ D)
    {K L : SSet.{w}} (h : L ⟶ K) (c : C) :
    lift h (SSet.const (nerveEquiv.symm c) : L ⟶ nerve C) ≫ K ◁ nerveMap G =
      lift h (SSet.const (nerveEquiv.symm (G.obj c)) : L ⟶ nerve D) := by
  rw [lift_whiskerLeft, const_vertex_nerveMap]

/-- The moved points at a part under a part. -/
theorem lift_vertex_underPath {x : SubOperation π σ}
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x)) (v : Under x) {L : SSet.{w}}
    (h : L ⟶ partSpace ω x) :
    lift h (SSet.const (nerveEquiv.symm v) : L ⟶ nerve (Under x)) ≫ underPath P =
      h ≫ P.moveEnd ((SubOperation.toOperation σ).map v.hom) := by
  rw [underPath, ← Category.assoc, lift_vertex_whiskerLeft, UnderPoints.moveEnd, ← Category.assoc,
    comp_lift, Category.comp_id]
  refine congrArg (fun t => lift h t ≫ P.path) (Eq.trans ?_ (SSet.comp_const _ _).symm)
  rfl

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- **The values of a restricted section are values of the section.** -/
theorem underValues_restrict (τ : Fin (m + 1) →o Fin (n + 1))
    (x : SubOperation π (σ.whiskerLeft τ.monotone.functor))
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj ((SubOperation.restrict σ τ).obj x))) :
    underValues (hs.restrict ω β p τ) (x := x) P =
      Under.post (SubOperation.restrict σ τ) ⋙ underValues hs P := by
  let G : Under x ⥤ Under ((SubOperation.restrict σ τ).obj x) :=
    Under.post (SubOperation.restrict σ τ)
  have hpath : _ ◁ nerveMap G ≫ underPath P = underPath (x := x) P := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  have hω' : (_ ◁ nerveMap G ≫ underPath P) ≫ ω =
      snd _ _ ≫ nerveMap (G ⋙ Under.forget _) ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, underPath_toOperation, whiskerLeft_snd_assoc]
    rfl
  have hβ' : (_ ◁ nerveMap G ≫ underPath P) ≫ β = fst _ _ ≫ partSpace.base ω β _ := by
    rw [Category.assoc, underPath_base, whiskerLeft_fst_assoc]
  refine Eq.trans ?_ (valuesAlong_comp hs _ _ (underPath_toOperation P) (underPath_base P) G
    hω' hβ')
  simp only [hpath]
  exact valuesAlong_restrict hs _ _ _ (underPath_base (x := x) P) τ (Under.forget x) rfl
    (underPath_toOperation (x := x) P)

/-- An isomorphism whiskered between two readings of functors. -/
theorem exists_iso_of_eq_comp {C D D' G : Type*} [Category* C] [Category* D] [Category* D']
    [Category* G] (V : C ⥤ D) {A A' : C ⥤ D'} {S S' : D ⥤ D'} (η : S ≅ S') (I : D' ⥤ G)
    (e : A = V ⋙ S) (e' : A' = V ⋙ S') {good : D → Prop}
    (hgood : ∀ d, good d → ∃ h, η.hom.app d = eqToHom h)
    (hI : ∀ d, ∃ h, I.map (η.hom.app d) = eqToHom h) :
    ∃ θ : A ≅ A', (∀ c, good (V.obj c) → ∃ h, θ.hom.app c = eqToHom h) ∧
      ∀ c, ∃ h, I.map (θ.hom.app c) = eqToHom h := by
  subst e e'
  exact ⟨Functor.isoWhiskerLeft V η, fun c hc => hgood _ hc, fun c => hI _⟩

variable [Quasicategory (B ⊗ NFin.{w})] (hW : leftFibrations (lift ω β))
  (hp : IsCoCartesianFibration p)

include hW hp in
/-- **The values at the parts under a smaller part** are, up to an isomorphism over pointed sets,
those at that part pulled back along the moved points.  The cylinder through which this passes is
returned, to see that the isomorphism is the identity on sections pulled back from the base. -/
theorem exists_underValuesMapIso {x y : SubOperation π σ} (u : x ⟶ y)
    (P : UnderPoints ω β ((SubOperation.toOperation σ).obj x))
    (P' : UnderPoints ω β ((SubOperation.toOperation σ).obj y)) :
    ∃ (L : (partSpace ω x ⊗ Δ[1]) ⊗ nerve (Under y) ⟶ W)
      (hω : L ≫ ω = snd _ _ ≫ nerveMap (Under.forget y) ≫
        nerveMap (SubOperation.toOperation σ))
      (hβ : L ≫ β = fst _ _ ≫ fst _ _ ≫ partSpace.base ω β x)
      (η : Under.map u ⋙ underValues hs P ≅ underValues hs P' ⋙
        sectionsFunctor p (P.moveTo ((SubOperation.toOperation σ).map u)) (P.moveTo_base _)),
      (∀ c, (∃ Y, (valuesAlong hs (Under.forget y) L hω hβ).obj c =
          (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl).obj Y) →
        ∃ h, η.hom.app c = eqToHom h) ∧
      ∀ c, ∃ h, (PartSections.index ω β p x).map (η.hom.app c) = eqToHom h := by
  let F := SubOperation.toOperation (π := π) σ
  let h := P.moveTo (F.map u)
  let H₀ : partSpace ω x ⊗ nerve (Under y) ⟶ W := _ ◁ nerveMap (Under.map u) ≫ underPath P
  let H₁ : partSpace ω x ⊗ nerve (Under y) ⟶ W := h ▷ _ ≫ underPath P'
  let T : nerve (Under y) ⟶ nerve (Operation π) := nerveMap (Under.forget y) ≫ nerveMap F
  have hω₀ : H₀ ≫ ω = snd _ _ ≫ T := by
    rw [Category.assoc, underPath_toOperation, whiskerLeft_snd_assoc]
    rfl
  have hβ₀ : H₀ ≫ β = fst _ _ ≫ partSpace.base ω β x := by
    rw [Category.assoc, underPath_base, whiskerLeft_fst_assoc]
  have hω₁ : H₁ ≫ ω = snd _ _ ≫ T := by
    rw [Category.assoc, underPath_toOperation, whiskerRight_snd_assoc]
  have hβ₁ : H₁ ≫ β = fst _ _ ≫ partSpace.base ω β x := by
    rw [Category.assoc, underPath_base, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (P.moveTo_base _)
  have hstart : lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 y)))) ≫ H₀ =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 y)))) ≫ H₁ := by
    have e₀ : lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 y)))) ≫ H₀ =
        P.moveEnd (F.map u) := by
      rw [← Category.assoc, lift_vertex_whiskerLeft, lift_vertex_underPath, Category.id_comp]
      exact congrArg P.moveEnd (congrArg F.map (Category.comp_id u))
    have e₁ : lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 y)))) ≫ H₁ =
        h ≫ P'.moveEnd (F.map (𝟙 y)) := by
      rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
      exact lift_vertex_underPath P' (Under.mk (𝟙 y)) h
    rw [e₀, e₁, F.map_id, UnderPoints.moveEnd_id, UnderPoints.moveTo_snd]
  obtain ⟨L, hLω, hLβ, hL₀, hL₁⟩ :=
    exists_pointsHomotopy hW Under.mkIdInitial T H₀ H₁ hω₀ hω₁ hβ₀ hβ₁ hstart
  obtain ⟨η, hη, hηi⟩ := exists_cylinderIso p (partSpace.base ω β x) hp
  let V := valuesAlong hs (Under.forget y) L hLω hLβ
  have e₀ : Under.map u ⋙ underValues hs P = V ⋙
      sectionsFunctor p (ι₀ : partSpace ω x ⟶ _ ⊗ Δ[1]) (ι₀_fst_assoc (X := partSpace ω x) _) :=
    (valuesAlong_comp hs (Under.forget x) (underPath P) (underPath_toOperation P)
      (underPath_base P) (Under.map u) hω₀ hβ₀).symm.trans
      (valuesAlong_whiskerRight hs _ L hLω hLβ ι₀ (ι₀_fst_assoc (X := partSpace ω x) _) hL₀
        hω₀ hβ₀)
  have e₁ : underValues hs P' ⋙ sectionsFunctor p h (P.moveTo_base _) = V ⋙
      sectionsFunctor p (ι₁ : partSpace ω x ⟶ _ ⊗ Δ[1]) (ι₁_fst_assoc (X := partSpace ω x) _) :=
    (valuesAlong_whiskerRight hs (Under.forget y) (underPath P') (underPath_toOperation P')
      (underPath_base P') h (P.moveTo_base _) rfl hω₁ hβ₁).symm.trans
      (valuesAlong_whiskerRight hs _ L hLω hLβ ι₁ (ι₁_fst_assoc (X := partSpace ω x) _) hL₁
        hω₁ hβ₁)
  obtain ⟨θ, hθ, hθi⟩ := exists_iso_of_eq_comp V η (PartSections.index ω β p x) e₀ e₁
    (good := fun Z => ∃ Y, Z = (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl).obj Y)
    (fun d ⟨Y, hY⟩ => by subst hY; exact hη Y) hηi
  exact ⟨L, hLω, hLβ, θ, hθ, hθi⟩

section Pairs

variable {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  [IsIso (lift ω β)]

/-- The only points over a diagram of operations, where the space over every operation is the
base. -/
def pairPoints (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) [IsIso (lift ω β)] {C : SSet.{w}}
    (T : C ⟶ nerve (Operation π)) : B ⊗ C ⟶ W :=
  lift (snd _ _ ≫ T) (fst _ _) ≫ inv (lift ω β)

omit [Quasicategory (B ⊗ NFin.{w})] in
/-- They lie over the operations. -/
theorem pairPoints_toOperation {C : SSet.{w}} (T : C ⟶ nerve (Operation π)) :
    pairPoints ω β T ≫ ω = snd _ _ ≫ T := by
  rw [pairPoints, Category.assoc, (IsIso.inv_comp_eq (lift ω β)).2 (lift_fst ω β).symm, lift_fst]

omit [Quasicategory (B ⊗ NFin.{w})] in
/-- They keep the base. -/
theorem pairPoints_base {C : SSet.{w}} (T : C ⟶ nerve (Operation π)) :
    pairPoints ω β T ≫ β = fst _ _ ≫ 𝟙 B := by
  rw [pairPoints, Category.assoc, (IsIso.inv_comp_eq (lift ω β)).2 (lift_snd ω β).symm, lift_snd,
    Category.comp_id]

/-- The values of a section at a diagram of parts, in the sections on the base. -/
abbrev baseValues {C : Type w} [Category.{0} C] (Γ : C ⥤ SubOperation π σ) :
    C ⥤ SectionsHo p (𝟙 B) :=
  valuesAlong hs Γ
    (pairPoints ω β (nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ)))
    (pairPoints_toOperation _) (pairPoints_base _)

omit [Quasicategory (B ⊗ NFin.{w})] in
/-- **The values of a pulled-back section** are the pullbacks of those on the base. -/
theorem valuesAlong_pulledBack (g : W' ⟶ W) (hgω : g ≫ ω = ω') (hgβ : g ≫ β = β')
    {C : Type w} [Category.{0} C] (Γ : C ⥤ SubOperation π σ) {K : SSet.{w}} {a : K ⟶ B}
    (H : K ⊗ nerve C ⟶ W')
    (hω : H ≫ ω' = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ : H ≫ β' = fst _ _ ≫ a) :
    valuesAlong (hs.comp_map p g hgω hgβ) Γ H hω hβ =
      baseValues hs Γ ⋙ sectionsFunctor p a (Category.comp_id a) := by
  have hω₂ : (H ≫ g) ≫ ω = snd _ _ ≫ nerveMap Γ ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, hgω, hω]
  have hβ₂ : (H ≫ g) ≫ β = fst _ _ ≫ a := by rw [Category.assoc, hgβ, hβ]
  refine (valuesAlong_map hs Γ (H ≫ g) hω₂ hβ₂ g hgω hgβ hω hβ rfl).trans ?_
  refine valuesAlong_whiskerRight hs Γ _ (pairPoints_toOperation _) (pairPoints_base _) a _ ?_
    hω₂ hβ₂
  refine (cancel_mono (lift ω β)).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, lift_fst, pairPoints_toOperation]
    rw [hgω, hω, whiskerRight_snd_assoc]
  · simp only [Category.assoc, lift_snd, pairPoints_base]
    rw [hgβ, hβ, whiskerRight_fst_assoc, Category.comp_id]

end Pairs

end LanglandsTheory.Sections

end
