import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.LocalizationTwoCells
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Endomorphisms of the identity commute with suspension

A homotopy from the identity of a stable ∞-category to itself gives an endomorphism of the
identity of the homotopy category, and it commutes with the shifts that are identified with
suspension: composed with a suspension square it gives an endomorphism of the square.  On a
localisation of the nerve of a category an endomorphism of the identity of that category
extends to such a homotopy.

## Main results

* `InfinityCat.shift_map_hoEndo`: compatibility with the shifts.
* `InfinityCat.exists_hoEndo_commShift_of_isLocalizationAt`: the extension from a category.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

variable {X C : SSet.{u}} [Quasicategory C]

/-- The endomorphism of the identity of the homotopy category given by a homotopy from the
identity to itself. -/
def hoEndo (H : C ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = 𝟙 C) :
    𝟭 (hoFunctor.obj C) ⟶ 𝟭 (hoFunctor.obj C) :=
  eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_id C)).symm ≫ hoNatTrans H h₀ h₁ ≫
    eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_id C))

/-- The value at an object is the class of the component edge. -/
theorem hoEndo_app (H : C ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = 𝟙 C) (x : C _⦋0⦌) :
    (hoEndo H h₀ h₁).app (hoObj x) =
      Truncated.HomotopyCategory.homMk (MapEdge.component H h₀ h₁ x).toTruncated := by
  rw [hoEndo, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A functor carries the endomorphism of a compatible homotopy to that of the homotopy. -/
theorem map_hoEndo [Quasicategory X] {G : X ⊗ Δ[1] ⟶ X} {g₀ : ι₀ ≫ G = 𝟙 X}
    {g₁ : ι₁ ≫ G = 𝟙 X} {H : C ⊗ Δ[1] ⟶ C} {h₀ : ι₀ ≫ H = 𝟙 C} {h₁ : ι₁ ≫ H = 𝟙 C} (F : X ⟶ C)
    (hF : G ≫ F = F ▷ Δ[1] ≫ H) (a : hoFunctor.obj X) :
    (hoFunctor.map F).toFunctor.map ((hoEndo G g₀ g₁).app a) =
      (hoEndo H h₀ h₁).app ((hoFunctor.map F).toFunctor.obj a) := by
  obtain ⟨x, rfl⟩ : ∃ x, hoObj x = a := ⟨a.as.as, rfl⟩
  refine (congrArg _ (hoEndo_app G g₀ g₁ x)).trans (Eq.trans ?_ (hoEndo_app H h₀ h₁ _).symm)
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans
    (congrArg (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext ?_))
  refine Eq.trans ?_ (HoCat.component_whiskerRight H F x)
  rw [← hF]
  rfl

/-- An endomorphism of the identity functor that commutes with the shift by one commutes with
every shift. -/
theorem shift_map_app_eq_of_one {D : Type*} [Category D] [HasShift D ℤ] (Z : 𝟭 D ⟶ 𝟭 D)
    (h : ∀ a, (Z.app a)⟦(1 : ℤ)⟧' = Z.app (a⟦(1 : ℤ)⟧)) (n : ℤ) (a : D) :
    (Z.app a)⟦n⟧' = Z.app (a⟦n⟧) := by
  have of_iso : ∀ {F G : D ⥤ D} (e : F ≅ G), (∀ b, F.map (Z.app b) = Z.app (F.obj b)) →
      ∀ b, G.map (Z.app b) = Z.app (G.obj b) := fun {F G} e hF b => by
    rw [← cancel_epi (e.hom.app b)]
    exact (e.hom.naturality (Z.app b)).symm.trans ((congrArg (· ≫ _) (hF b)).trans
      (Z.naturality (e.hom.app b)).symm)
  have add : ∀ {m k : ℤ}, (∀ b, (Z.app b)⟦m⟧' = Z.app (b⟦m⟧)) →
      (∀ b, (Z.app b)⟦k⟧' = Z.app (b⟦k⟧)) → ∀ b, (Z.app b)⟦m + k⟧' = Z.app (b⟦m + k⟧) :=
    fun {m k} hm hk => of_iso (shiftFunctorAdd D m k).symm fun b =>
      (congrArg (shiftFunctor D k).map (hm b)).trans (hk _)
  have zero : ∀ b, (Z.app b)⟦(0 : ℤ)⟧' = Z.app (b⟦(0 : ℤ)⟧) :=
    of_iso (shiftFunctorZero D ℤ).symm fun b => rfl
  have neg : ∀ b, (Z.app b)⟦(-1 : ℤ)⟧' = Z.app (b⟦(-1 : ℤ)⟧) := fun b => by
    apply (shiftFunctor D (1 : ℤ)).map_injective
    rw [h]
    exact of_iso (shiftFunctorCompIsoId D (-1 : ℤ) 1 (neg_add_cancel 1)).symm (fun c => rfl) b
  induction n generalizing a with
  | zero => exact zero a
  | succ m hm => exact add hm h a
  | pred m hm => exact add hm neg a

/-- The homotopy of postcomposition with a homotopy. -/
def postHomotopy (K : SSet.{u}) (H : C ⊗ Δ[1] ⟶ C) :
    (ihom K).obj C ⊗ Δ[1] ⟶ (ihom K).obj C :=
  curry (lift (K ◁ fst _ _ ≫ (ihom.ev K).app C) (snd _ _ ≫ snd _ _) ≫ H)

omit [Quasicategory C] in
/-- The homotopy of postcomposition starts at the identity. -/
theorem ι₀_postHomotopy (K : SSet.{u}) {H : C ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ H = 𝟙 C) :
    ι₀ ≫ postHomotopy K H = 𝟙 _ := by
  have e : K ◁ ι₀ ≫ lift (K ◁ fst ((ihom K).obj C) Δ[1] ≫ (ihom.ev K).app C)
      (snd _ _ ≫ snd _ _) = (ihom.ev K).app C ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> ext m p <;> rfl
  rw [postHomotopy, ← curry_natural_left, ← Category.assoc, e, Category.assoc, h₀]
  refine (congrArg curry (Category.comp_id _)).trans ?_
  rw [← uncurry_id_eq_ev, curry_uncurry]

omit [Quasicategory C] in
/-- The homotopy of postcomposition ends at the identity. -/
theorem ι₁_postHomotopy (K : SSet.{u}) {H : C ⊗ Δ[1] ⟶ C} (h₁ : ι₁ ≫ H = 𝟙 C) :
    ι₁ ≫ postHomotopy K H = 𝟙 _ := by
  have e : K ◁ ι₁ ≫ lift (K ◁ fst ((ihom K).obj C) Δ[1] ≫ (ihom.ev K).app C)
      (snd _ _ ≫ snd _ _) = (ihom.ev K).app C ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> ext m p <;> rfl
  rw [postHomotopy, ← curry_natural_left, ← Category.assoc, e, Category.assoc, h₁]
  refine (congrArg curry (Category.comp_id _)).trans ?_
  rw [← uncurry_id_eq_ev, curry_uncurry]

omit [Quasicategory C] in
/-- The homotopy of postcomposition evaluates to the homotopy. -/
theorem postHomotopy_evalAt (K : SSet.{u}) (H : C ⊗ Δ[1] ⟶ C) (k : K _⦋0⦌) :
    postHomotopy K H ≫ evalAt C k = evalAt C k ▷ Δ[1] ≫ H := by
  have e : postHomotopy K H ≫ evalAt C k =
      lift (SSet.const k) (𝟙 _) ≫ uncurry (postHomotopy K H) := by
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    refine (comp_lift_assoc _ _ _ _).trans ?_
    rw [comp_const, Category.comp_id]
  rw [e, postHomotopy, uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ H) ?_
  apply CartesianMonoidalCategory.hom_ext <;> ext m p <;> rfl

omit [Quasicategory C] in
/-- A homotopy from the identity to itself gives one of the suspension squares, over both
corners. -/
theorem exists_suspensionDiagrams_homotopy {H : C ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ H = 𝟙 C)
    (h₁ : ι₁ ≫ H = 𝟙 C) :
    ∃ G : (suspensionDiagrams C : SSet.{u}) ⊗ Δ[1] ⟶ suspensionDiagrams C,
      ι₀ ≫ G = 𝟙 _ ∧ ι₁ ≫ G = 𝟙 _ ∧
      G ≫ suspensionSource C = suspensionSource C ▷ Δ[1] ≫ H ∧
      G ≫ suspensionTarget C = suspensionTarget C ▷ Δ[1] ≫ H := by
  let K : SSet.{u} := Δ[1] ⊗ Δ[1]
  let P := {F : ((ihom K).obj C) _⦋0⦌ |
    IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  let f := (suspensionDiagrams C).ι ▷ Δ[1] ≫ postHomotopy K H
  have hf : Subcomplex.range f ≤ fullSubcomplex ((ihom K).obj C) P := by
    refine range_le_fullSubcomplex f fun a => ?_
    obtain ⟨s, t⟩ := a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have key : f.app _ (s, stdSimplex.obj₀Equiv.symm i) = s.1 := by
      fin_cases i
      · exact congrArg (fun φ => φ.app _ s.1) (ι₀_postHomotopy K h₀)
      · exact congrArg (fun φ => φ.app _ s.1) (ι₁_postHomotopy K h₁)
    rw [key]
    exact (vertex_mem_fullSubcomplex_iff_pred _ _).1 s.2
  let G : (suspensionDiagrams C : SSet.{u}) ⊗ Δ[1] ⟶ suspensionDiagrams C :=
    Subcomplex.lift f hf
  have hG : G ≫ (suspensionDiagrams C).ι = f := Subcomplex.lift_ι _ _
  have hev : ∀ k : K _⦋0⦌, G ≫ (suspensionDiagrams C).ι ≫ evalAt C k =
      ((suspensionDiagrams C).ι ≫ evalAt C k) ▷ Δ[1] ≫ H := fun k => by
    rw [← Category.assoc, hG, Category.assoc, postHomotopy_evalAt, comp_whiskerRight,
      Category.assoc]
  refine ⟨G, ?_, ?_, hev _, hev _⟩
  · rw [← cancel_mono (suspensionDiagrams C).ι, Category.assoc, hG, Category.id_comp,
      ι₀_comp_assoc, ι₀_postHomotopy K h₀, Category.comp_id]
  · rw [← cancel_mono (suspensionDiagrams C).ι, Category.assoc, hG, Category.id_comp,
      ι₁_comp_assoc, ι₁_postHomotopy K h₁, Category.comp_id]

/-- **An endomorphism of the identity of a stable ∞-category commutes with the shifts.** -/
theorem shift_map_hoEndo (hC : IsStableCategory C) [HasShift (hoFunctor.obj C) ℤ]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {H : C ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = 𝟙 C) (n : ℤ)
    (a : hoFunctor.obj C) :
    ((hoEndo H h₀ h₁).app a)⟦n⟧' = (hoEndo H h₀ h₁).app (a⟦n⟧) := by
  have : Quasicategory (suspensionDiagrams C : SSet.{u}) :=
    quasicategory_fullSubcomplex {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  obtain ⟨G, g₀, g₁, hs, ht⟩ := exists_suspensionDiagrams_homotopy h₀ h₁
  refine shift_map_app_eq_of_one _ (fun b => ?_) n a
  let P := (hoFunctor.map (suspensionSource C)).toFunctor
  have := isEquivalence_hoFunctor_suspensionSource hC
  let S := P.objPreimage b
  let i : P.obj S ≅ b := P.objObjPreimageIso b
  let Z := hoEndo H h₀ h₁
  have key : (Z.app (P.obj S))⟦(1 : ℤ)⟧' = Z.app ((P.obj S)⟦(1 : ℤ)⟧) := by
    have : IsIso (φ.hom.app S) := (φ.app S).isIso_hom
    rw [← cancel_mono (φ.hom.app S)]
    refine ((congrArg (· ≫ _) (congrArg (shiftFunctor _ (1 : ℤ)).map
      (map_hoEndo (g₀ := g₀) (g₁ := g₁) (suspensionSource C) hs S).symm)).trans
      (φ.hom.naturality ((hoEndo G g₀ g₁).app S))).trans ?_
    exact (congrArg (φ.hom.app S ≫ ·)
      (map_hoEndo (g₀ := g₀) (g₁ := g₁) (suspensionTarget C) ht S)).trans
      (Z.naturality (φ.hom.app S))
  rw [← cancel_epi ((shiftFunctor _ (1 : ℤ)).map i.hom)]
  refine ((Functor.map_comp _ _ _).symm.trans (congrArg (shiftFunctor _ (1 : ℤ)).map
    (Z.naturality i.hom))).trans ((Functor.map_comp _ _ _).trans ?_)
  exact (congrArg (· ≫ _) key).trans (Z.naturality ((shiftFunctor _ (1 : ℤ)).map i.hom)).symm

section Homotopy

attribute [local instance] TwoCells.homCategoryQCat

/-- Equal 2-cells after whiskering have equal components. -/
theorem component_eq_of_whiskerLeft_eq {P Q : SSet.QCat.{u}} (i : P ⟶ Q) {f g : Q ⟶ Q}
    (H : Q.obj ⊗ Δ[1] ⟶ Q.obj) (h₀ : ι₀ ≫ H = f.hom) (h₁ : ι₁ ≫ H = g.hom)
    (h : P.obj ⊗ Δ[1] ⟶ Q.obj) (k₀ : ι₀ ≫ h = (i ≫ f).hom) (k₁ : ι₁ ≫ h = (i ≫ g).hom)
    (hm : Bicategory.whiskerLeft i (TwoCells.twoCell H h₀ h₁) = TwoCells.twoCell h k₀ k₁)
    (x : P.obj _⦋0⦌) :
    HoCat.component H h₀ h₁ (i.hom.app _ x) = HoCat.component h k₀ k₁ x := by
  have a := TwoCells.toHo_whiskerLeft_app i (TwoCells.twoCell H h₀ h₁) x
  rw [hm] at a
  exact (TwoCells.toHo_twoCell_app H h₀ h₁ _).symm.trans
    (a.symm.trans (TwoCells.toHo_twoCell_app h k₀ k₁ x))

/-- A homotopy from a localisation to itself comes from one from the identity to itself. -/
theorem exists_hoEndo_app_of_homotopy [Quasicategory X] {S : X _⦋1⦌ → Prop} {L : X ⟶ C}
    (hL : IsLocalizationAt S L) (h : X ⊗ Δ[1] ⟶ C) (e₀ : ι₀ ≫ h = L) (e₁ : ι₁ ≫ h = L) :
    ∃ (H : C ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = 𝟙 C), ∀ x : X _⦋0⦌,
      (hoEndo H h₀ h₁).app (hoObj (L.app _ x)) =
        Truncated.HomotopyCategory.homMk (MapEdge.component h e₀ e₁ x).toTruncated := by
  let XQ : SSet.QCat.{u} := ⟨X, inferInstance⟩
  let CQ : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let i : XQ ⟶ CQ := ObjectProperty.homMk L
  have k₀ : ι₀ ≫ h = (i ≫ 𝟙 CQ).hom := e₀.trans (Category.comp_id L).symm
  have k₁ : ι₁ ≫ h = (i ≫ 𝟙 CQ).hom := e₁.trans (Category.comp_id L).symm
  obtain ⟨m, hm⟩ := (TwoCells.whiskerLeft_bijective_of_isLocalizationAt (i := i) hL
    (𝟙 CQ) (𝟙 CQ)).2 (TwoCells.twoCell h k₀ k₁)
  beta_reduce at hm
  obtain ⟨H, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  refine ⟨H, h₀, h₁, fun x => (hoEndo_app H h₀ h₁ _).trans ?_⟩
  exact component_eq_of_whiskerLeft_eq i H h₀ h₁ h k₀ k₁ hm x

end Homotopy

section Localization

variable {A : Type u} [Category.{v} A] {D : SSet.{max u v}} [Quasicategory D]

/-- An endomorphism of the identity of a category extends along a localisation of its nerve. -/
theorem exists_hoEndo_app_of_isLocalizationAt {S : (nerve A) _⦋1⦌ → Prop} {L : nerve A ⟶ D}
    (hL : IsLocalizationAt S L) (τ : 𝟭 A ⟶ 𝟭 A) :
    ∃ (H : D ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ H = 𝟙 D) (h₁ : ι₁ ≫ H = 𝟙 D), ∀ a : A,
      (hoEndo H h₀ h₁).app (hoObj (L.app _ (ComposableArrows.mk₀ a))) =
        Truncated.HomotopyCategory.homMk ((nerve.edgeMk (τ.app a)).map L).toTruncated := by
  have e : nerveMap (𝟭 A) = 𝟙 (nerve A) := rfl
  have e₀ : ι₀ ≫ nerveHomotopy τ ≫ L = L := by
    rw [ι₀_nerveHomotopy_assoc, e, Category.id_comp]
  have e₁ : ι₁ ≫ nerveHomotopy τ ≫ L = L := by
    rw [ι₁_nerveHomotopy_assoc, e, Category.id_comp]
  obtain ⟨H, h₀, h₁, h⟩ := exists_hoEndo_app_of_homotopy hL (nerveHomotopy τ ≫ L) e₀ e₁
  refine ⟨H, h₀, h₁, fun a => (h (nerveEquiv.symm a)).trans ?_⟩
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (congrArg (L.app _) (component_nerveHomotopy τ a)))

/-- **An endomorphism of the identity of a category gives one of the homotopy category of a
stable localisation of its nerve that commutes with all shifts.** -/
theorem exists_hoEndo_commShift_of_isLocalizationAt {S : (nerve A) _⦋1⦌ → Prop}
    {L : nerve A ⟶ D} (hD : IsStableCategory D) (hL : IsLocalizationAt S L) (τ : 𝟭 A ⟶ 𝟭 A) :
    ∃ Z : 𝟭 (hoFunctor.obj D) ⟶ 𝟭 (hoFunctor.obj D),
      (∀ a : A, Z.app (hoObj (L.app _ (ComposableArrows.mk₀ a))) =
        Truncated.HomotopyCategory.homMk ((nerve.edgeMk (τ.app a)).map L).toTruncated) ∧
      ∀ [HasShift (hoFunctor.obj D) ℤ]
        (_ : SuspensionIso D (shiftFunctor (hoFunctor.obj D) (1 : ℤ))) (n : ℤ)
        (x : hoFunctor.obj D), (Z.app x)⟦n⟧' = Z.app (x⟦n⟧) := by
  obtain ⟨H, h₀, h₁, h⟩ := exists_hoEndo_app_of_isLocalizationAt hL τ
  exact ⟨hoEndo H h₀ h₁, h, fun φ n x => shift_map_hoEndo hD φ h₀ h₁ n x⟩

end Localization

end InfinityCat

end
