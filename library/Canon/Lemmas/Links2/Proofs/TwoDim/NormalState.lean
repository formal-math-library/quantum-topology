import Canon.Lemmas.Links2.Proofs.TwoDim.CircleObject
import Canon.Lemmas.Links2.TwoDimBordism.ConnectedSurface
import Canon.Published2.TwoDimBordism.NormalForm

/-!
# Normal states

The proofs consider the surfaces whose incoming end is empty. Such a surface is a normal state when
it is a disjoint union of components that are made of a disc, handles, and coproducts and counits
which split the circle into the outgoing circles. Officially, every cobordism of dimension two has a
normal form, a disjoint union of composites of an in-part, handles and an out-part. When the
incoming end is empty the in-parts are discs, and the two notions agree component by component.

## Main definitions and results

* `Published2.Links.TwoDim.HasComponents L s`: the normal state `s` with the list `L` of its
  components, each given by its genus and the number of its outgoing circles.
* `Published2.Links.TwoDim.map_component`: one component of a normal state with `n` handles and `k`
  outgoing circles is the official normal form of the same genus with these circles.
* `Published2.Links.TwoDim.hasComponents_iff`: a state is a normal state with given components
  exactly when the official bordism has the normal form with these components.
* `Published2.Links.TwoDim.isNormalState_iff`: the normal states are the states with an official
  normal form.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open BordismB (Hom IsGeometric)
open Canon (Bord)
open Canon.TQFT (IsDiffeoHom IsNormalState IsSplit componentCount)
open Published2.TwoDimBordism

noncomputable section

namespace Published2.Links.TwoDim

open Bordism

attribute [local instance] Canon.TQFT.circleMonObj Canon.TQFT.circleComonObj

/-- A cylinder of a diffeomorphism is sent to the official one. -/
theorem exists_isGeometric {X Y : Bord 1} {d : X ⟶ Y} (hd : IsDiffeoHom d) :
    ∃ e : (toOfficial 1).obj X ≅ (toOfficial 1).obj Y,
      IsGeometric e ∧ e.hom = (toOfficial 1).map d := by
  obtain ⟨φ, hφ, rfl⟩ := hd
  exact ⟨(toOfficial 1).mapIso (Bord.isoOfDiffeomorph φ hφ),
    officialIso_isoOfDiffeomorph φ hφ ▸ BordismB.isGeometric_isoOfDiffeo _ _, rfl⟩

/-- The identification of the two circles comes from a diffeomorphism. -/
theorem isGeometric_circleIso : IsGeometric circleIso :=
  BordismB.isGeometric_isoOfDiffeo _ _

/-- The identification of the two disjoint unions comes from a diffeomorphism. -/
theorem isGeometric_μIso (X Y : Bord 1) :
    IsGeometric (Functor.Monoidal.μIso (toOfficial 1) X Y) := by
  have h : Functor.Monoidal.μIso (toOfficial 1) X Y =
    BordismB.ClosedOrientedManifold.isoOfDiffeo _ (preserves_sumRefl _ _) := Iso.ext rfl
  exact h ▸ BordismB.isGeometric_isoOfDiffeo _ _

/-- The identification of the two empty manifolds comes from a diffeomorphism. -/
theorem isGeometric_εIso : IsGeometric (Functor.Monoidal.εIso (toOfficial 1)) := by
  have h : Functor.Monoidal.εIso (toOfficial 1) = Iso.refl _ := Iso.ext rfl
  exact h ▸ BordismB.isGeometric_refl _

/-- **Splits** are sent to connected surfaces of genus zero with one incoming circle. -/
theorem counts_split {Y : Bord 1} {f : Bord.circle ⟶ Y} (hf : IsSplit f) :
    Hom.IsInSurjective (circleIso.hom ≫ (toOfficial 1).map f) ∧
      Hom.compCount (circleIso.hom ≫ (toOfficial 1).map f) = 1 ∧
      Hom.genusSum (circleIso.hom ≫ (toOfficial 1).map f) = 0 := by
  induction hf with
  | single hd =>
    obtain ⟨e, he, h⟩ := exists_isGeometric hd
    have he := isGeometric_circleIso.trans he
    rw [← h]
    exact ⟨he.isInSurjective_hom, he.compCount_hom.trans BordismB.card_circles_circle,
      he.genusSum_hom⟩
  | close hd =>
    obtain ⟨e, he, h⟩ := exists_isGeometric hd
    have he := isGeometric_εIso.trans he
    have h₁ : circleIso.hom ≫ (toOfficial 1).map (ComonObj.counit (X := Bord.circle)) =
      Hom.mk BordismB.cap ≫ ε (toOfficial 1) := circleIso_comp_map_discToHom
    rw [Functor.map_comp, reassoc_of% h₁, ← h]
    exact ⟨BordismB.isInSurjective_mk_cap.comp he.isInSurjective_hom,
      (he.compCount_comp_hom _).trans BordismB.compCount_mk_cap,
      (he.genusSum_comp_hom _).trans BordismB.genusSum_mk_cap⟩
  | @node Y Y' X f f' d hf hf' hd ih ih' =>
    obtain ⟨e, he, h⟩ := exists_isGeometric hd
    have he := (isGeometric_μIso Y Y').trans he
    have h₁ : circleIso.hom ≫ (toOfficial 1).map (ComonObj.comul (X := Bord.circle)) =
      Hom.mk BordismB.copants ≫ (circleIso.hom ⊗ₘ circleIso.hom) ≫
        μ (toOfficial 1) Bord.circle Bord.circle := circleIso_comp_map_pantsComulHom
    let a := circleIso.hom ≫ (toOfficial 1).map f
    let b := circleIso.hom ≫ (toOfficial 1).map f'
    have h₂ : circleIso.hom ≫ (toOfficial 1).map (ComonObj.comul ≫ (f ⊗ₘ f') ≫ d) =
        ((Hom.mk BordismB.copants ≫ BordismB.circle ◁ b) ≫ a ▷ (toOfficial 1).obj Y') ≫
          (Functor.Monoidal.μIso (toOfficial 1) Y Y' ≪≫ e).hom := by
      rw [Functor.map_comp, reassoc_of% h₁, Functor.map_comp, ← μ_natural_assoc, ← h,
        tensorHom_comp_tensorHom_assoc, tensorHom_def']
      simp only [Category.assoc]
      rfl
    obtain ⟨hs, hc, hg⟩ := counts_copants_comp_whiskerLeft ih'.1 ih'.2.1
    have ha : Hom.IsInSurjective (a ▷ (toOfficial 1).obj Y') := by
      rw [← tensorHom_id]
      exact ih.1.tensorHom (Hom.isInSurjective_id _)
    have hc' := Hom.compCount_comp_eq_one hc ha
    have hg' := Hom.genusSum_comp (Hom.mk BordismB.copants ≫ BordismB.circle ◁ b)
      (a ▷ (toOfficial 1).obj Y')
    have hk := Hom.compCount_tensorHom a (𝟙 ((toOfficial 1).obj Y'))
    have hl := Hom.genusSum_tensorHom a (𝟙 ((toOfficial 1).obj Y'))
    rw [tensorHom_id] at hk hl
    rw [hc, hc', hk, hl, hg, ih.2.1, ih.2.2, ih'.2.2, Hom.genusSum_id, Hom.compCount_id,
      BordismB.card_circles_tensorObj, BordismB.card_circles_circle] at hg'
    rw [h₂]
    exact ⟨(hs.comp ha).comp he.isInSurjective_hom, (he.compCount_comp_hom _).trans hc',
      (he.genusSum_comp_hom _).trans (by omega)⟩

/-- Connected classes with the same ends and the same genus are equal. -/
theorem eq_of_counts {M N : BordismB.ClosedOrientedManifold 1} {f g : M ⟶ N}
    (hf : Hom.compCount f = 1) (hg : Hom.compCount g = 1)
    (h : Hom.genusSum f = Hom.genusSum g) : f = g := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep g
  exact ((mk_eq_iff_of_counts hf h W).2 ((mk_eq_iff_of_counts hg rfl W).1 rfl)).symm

/-- The out-part of a normal form is a connected surface of genus zero. -/
theorem counts_outPart (k : ℕ) : Hom.IsInSurjective (outPart k) ∧
    Hom.compCount (outPart k) = 1 ∧ Hom.genusSum (outPart k) = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨BordismB.isInSurjective_mk_cap, BordismB.compCount_mk_cap,
      BordismB.genusSum_mk_cap⟩
  | one =>
    have h := (BordismB.isGeometric_rightUnitor BordismB.circle).symm
    exact ⟨h.isInSurjective_hom, h.compCount_hom.trans BordismB.card_circles_circle, h.genusSum_hom⟩
  | more k _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := counts_copants_comp_whiskerLeft ih.1 ih.2.1
    exact ⟨h₁, h₂, h₃.trans ih.2.2⟩

/-- A disc with handles of the proofs is sent to the official one. -/
theorem ε_comp_map_genusState (n : ℕ) :
    ε (toOfficial 1) ≫ (toOfficial 1).map (Canon.genusState Bord.circle n) =
      Hom.mk BordismB.disc ≫ BordismB.handlePow n ≫ circleIso.hom := by
  induction n with
  | zero => exact ε_comp_map_discFromHom.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  | succ n ih =>
    have h : circleIso.hom ≫ (toOfficial 1).map (Canon.handle Bord.circle) =
        BordismB.handle ≫ circleIso.hom := by
      refine (congrArg (circleIso.hom ≫ ·) ((toOfficial 1).map_comp _ _)).trans ?_
      refine ((reassoc_of% circleIso_comp_map_pantsComulHom) _).trans ?_
      exact (congrArg (_ ≫ ·) circleIso_comp_map_pantsMulHom).trans (Category.assoc _ _ _).symm
    rw [Canon.genusState, Functor.map_comp, reassoc_of% ih, h, BordismB.handlePow_succ,
      Category.assoc]

/-- A monoidal functor on a tensor product, when its value on the first factor is known up to
isomorphisms of the ends. -/
theorem map_tensorHom_eq {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {V W Y Z : C} {P K : D} {a : V ⟶ Y} {g : P ⟶ K}
    {u : F.obj V ≅ P} {ψ : K ≅ F.obj Y} (h : F.map a = u.hom ≫ g ≫ ψ.hom) (t : W ⟶ Z) :
    F.map (a ⊗ₘ t) = ((Functor.Monoidal.μIso F V W).symm ≪≫ (u ⊗ᵢ Iso.refl _)).hom ≫
      (g ⊗ₘ F.map t) ≫ ((ψ ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso F Y Z).hom := by
  have h' : (u.hom ⊗ₘ 𝟙 _) ≫ (g ⊗ₘ F.map t) ≫ (ψ.hom ⊗ₘ 𝟙 _) = F.map a ⊗ₘ F.map t := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% h', Iso.eq_inv_comp]
  exact (μ_natural F a t).symm

/-- **One component** of a normal state, made of a disc, `n` handles and a split into `k` circles,
is sent to the official normal form of genus `n` with `k` outgoing circles. -/
theorem map_component (n : ℕ) {X Y Z : Bord 1} {f : Bord.circle ⟶ Y} (hf : IsSplit f)
    (t : 𝟙_ (Bord 1) ⟶ Z) {d : Y ⊗ Z ⟶ X} (hd : IsDiffeoHom d) {k : ℕ}
    {ψ : BraidRep.tensorPow BordismB.circle k ≅ (toOfficial 1).obj Y} (hψ : IsGeometric ψ) :
    ∃ (A : (toOfficial 1).obj (𝟙_ (Bord 1)) ≅
        BraidRep.tensorPow BordismB.circle 0 ⊗ (toOfficial 1).obj (𝟙_ (Bord 1)))
      (B : BraidRep.tensorPow BordismB.circle k ⊗ (toOfficial 1).obj Z ≅ (toOfficial 1).obj X),
      IsGeometric A ∧ IsGeometric B ∧
        (toOfficial 1).map ((λ_ (𝟙_ (Bord 1))).inv ≫
          ((Canon.genusState Bord.circle n ≫ f) ⊗ₘ t) ≫ d) =
            A.hom ≫ (normalForm 0 n k ⊗ₘ (toOfficial 1).map t) ≫ B.hom := by
  have h₁ : circleIso.hom ≫ (toOfficial 1).map f = outPart k ≫ ψ.hom := by
    obtain ⟨-, h₂, h₃⟩ := counts_split hf
    obtain ⟨-, h₄, h₅⟩ := counts_outPart k
    exact eq_of_counts h₂ ((hψ.compCount_comp_hom _).trans h₄)
      (h₃.trans ((hψ.genusSum_comp_hom _).trans h₅).symm)
  let u : (toOfficial 1).obj (𝟙_ (Bord 1)) ≅ BraidRep.tensorPow BordismB.circle 0 :=
    (Functor.Monoidal.εIso (toOfficial 1)).symm
  have hu : IsGeometric u := isGeometric_εIso.symm
  have h₂ : (toOfficial 1).map (Canon.genusState Bord.circle n ≫ f) =
      u.hom ≫ normalForm 0 n k ≫ ψ.hom := by
    refine ((Iso.inv_comp_eq (Functor.Monoidal.εIso (toOfficial 1))).2 ?_).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).symm
    refine Eq.trans ?_ ((reassoc_of% ε_comp_map_genusState n) _).symm
    rw [h₁]
    simp only [normalForm, Category.assoc]
    rfl
  obtain ⟨e, he, h⟩ := exists_isGeometric hd
  obtain ⟨l, hl, h'⟩ := exists_isGeometric (IsDiffeoHom.leftUnitor_inv (𝟙_ (Bord 1)))
  refine ⟨l ≪≫ (Functor.Monoidal.μIso _ _ _).symm ≪≫ (u ⊗ᵢ Iso.refl _),
    ((ψ ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso _ _ _) ≪≫ e,
    hl.trans ((isGeometric_μIso _ _).symm.trans (hu.tensor (BordismB.isGeometric_refl _))),
    ((hψ.tensor (BordismB.isGeometric_refl _)).trans (isGeometric_μIso _ _)).trans he, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, map_tensorHom_eq _ h₂, ← h, ← h', Iso.trans_hom l,
    Iso.trans_hom _ e]
  simp only [Category.assoc]

/-- Isomorphisms of the ends that come from diffeomorphisms do not change the normal form. -/
theorem hasNormalForm_comp {L : List (ℕ × ℕ × ℕ)} {M N M' N' : BordismB.ClosedOrientedManifold 1}
    {f : M ⟶ N} (h : HasNormalForm L f) {φ : M' ≅ M} (hφ : IsGeometric φ) {ψ : N ≅ N'}
    (hψ : IsGeometric ψ) : HasNormalForm L (φ.hom ≫ f ≫ ψ.hom) := by
  obtain ⟨d, hd, rfl⟩ := hφ
  obtain ⟨e, he, rfl⟩ := hψ
  exact h.relabel d hd e he

/-- The state `s` is a normal state with the components listed in `L`: each is given by its genus
and the number of its outgoing circles. -/
inductive HasComponents : List (ℕ × ℕ) → ∀ {X : Bord 1}, (𝟙_ (Bord 1) ⟶ X) → Prop
  /-- The empty surface has no components. -/
  | unit {X : Bord 1} {d : 𝟙_ (Bord 1) ⟶ X} : IsDiffeoHom d → HasComponents [] d
  /-- One more component, next to the others. -/
  | component {L : List (ℕ × ℕ)} {Y Z X : Bord 1} (n : ℕ) {f : Bord.circle ⟶ Y}
      {t : 𝟙_ (Bord 1) ⟶ Z} {d : Y ⊗ Z ⟶ X} :
      IsSplit f → HasComponents L t → IsDiffeoHom d →
        HasComponents ((n, componentCount Y.manifold.carrier) :: L)
          ((λ_ (𝟙_ (Bord 1))).inv ≫ ((Canon.genusState Bord.circle n ≫ f) ⊗ₘ t) ≫ d)

/-- The normal states are the states with some list of components. -/
theorem isNormalState_iff_exists_hasComponents {X : Bord 1} {s : 𝟙_ (Bord 1) ⟶ X} :
    IsNormalState s ↔ ∃ L, HasComponents L s := by
  constructor
  · intro hs
    induction hs with
    | unit hd => exact ⟨[], .unit hd⟩
    | component n hf _ hd ih => exact ih.elim fun L hL => ⟨_, .component n hf hL hd⟩
  · rintro ⟨L, hL⟩
    induction hL with
    | unit hd => exact .unit hd
    | component n hf _ hd ih => exact .component n hf ih hd

/-- A manifold that is identified with `k` circles has `k` components. -/
theorem componentCount_eq {Y : Bord 1} {k : ℕ}
    {ψ : BraidRep.tensorPow BordismB.circle k ≅ (toOfficial 1).obj Y} (hψ : IsGeometric ψ) :
    componentCount Y.manifold.carrier = k :=
  (Nat.card_eq_fintype_card (α := ConnectedComponents ((toOfficial 1).obj Y).carrier)).trans
    (hψ.card_circles_eq.symm.trans (BordismB.card_circles_tensorPow_circle k))

/-- A normal state is sent to a bordism in the normal form with the same components. -/
theorem HasComponents.hasNormalForm {L : List (ℕ × ℕ)} {X : Bord 1} {s : 𝟙_ (Bord 1) ⟶ X}
    (hs : HasComponents L s) : HasNormalForm (L.map (Prod.mk 0)) ((toOfficial 1).map s) := by
  induction hs with
  | unit hd =>
    obtain ⟨e, he, h⟩ := exists_isGeometric hd
    have h' := hasNormalForm_comp .empty isGeometric_εIso.symm (isGeometric_εIso.trans he)
    rw [Category.id_comp, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc, h] at h'
    exact h'
  | @component L Y Z X n f t d hf _ hd ih =>
    obtain ⟨k, ψ, hψ⟩ := BordismB.exists_isGeometric_labeling ((toOfficial 1).obj Y)
    obtain ⟨A, B, hA, hB, h⟩ := map_component n hf t hd hψ
    rw [componentCount_eq hψ]
    exact h ▸ hasNormalForm_comp (.union 0 n k ih) hA hB

/-- Splits onto any number of circles. -/
theorem exists_isSplit (n : ℕ) : ∃ (Y : Bord 1) (f : Bord.circle ⟶ Y)
    (ψ : BraidRep.tensorPow BordismB.circle n ≅ (toOfficial 1).obj Y),
      IsSplit f ∧ IsGeometric ψ := by
  induction n with
  | zero => exact ⟨𝟙_ (Bord 1), _, Functor.Monoidal.εIso (toOfficial 1),
      .close (IsDiffeoHom.id _), isGeometric_εIso⟩
  | succ n ih =>
    obtain ⟨Y, f, ψ, hf, hψ⟩ := ih
    exact ⟨Bord.circle ⊗ Y, _, (circleIso ⊗ᵢ ψ) ≪≫ Functor.Monoidal.μIso (toOfficial 1) _ _,
      .node (.single (IsDiffeoHom.id _)) hf (IsDiffeoHom.id _),
      (isGeometric_circleIso.tensor hψ).trans (isGeometric_μIso _ _)⟩

/-- A bordism out of an empty manifold with a normal form is a normal state with the same
components, up to diffeomorphisms of the ends. -/
theorem exists_hasComponents {L : List (ℕ × ℕ × ℕ)} {M N : BordismB.ClosedOrientedManifold 1}
    {f : M ⟶ N} (h : HasNormalForm L f) (hM : IsEmpty M.carrier) :
    ∃ (K : List (ℕ × ℕ)) (X : Bord 1) (s : 𝟙_ (Bord 1) ⟶ X)
      (α : M ≅ (toOfficial 1).obj (𝟙_ (Bord 1))) (β : (toOfficial 1).obj X ≅ N),
        K.map (Prod.mk 0) = L ∧ IsGeometric α ∧ IsGeometric β ∧ HasComponents K s ∧
          f = α.hom ≫ (toOfficial 1).map s ≫ β.hom := by
  induction h with
  | empty =>
    refine ⟨[], 𝟙_ (Bord 1), 𝟙 _, Functor.Monoidal.εIso (toOfficial 1),
      (Functor.Monoidal.εIso (toOfficial 1)).symm, rfl, isGeometric_εIso, isGeometric_εIso.symm,
      .unit (IsDiffeoHom.id _), ?_⟩
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.symm_hom, Iso.hom_inv_id]
  | @union m g n L M N f h ih =>
    obtain ⟨K, X, s, α, β, rfl, hα, hβ, hs, rfl⟩ := ih ⟨fun x => hM.false (.inr x)⟩
    obtain rfl : m = 0 := by
      cases m with
      | zero => rfl
      | succ m => exact (hM.false (.inl (.inl (1 : Circle)))).elim
    obtain ⟨Y, f, ψ, hf, hψ⟩ := exists_isSplit n
    obtain ⟨A, B, hA, hB, h'⟩ := map_component g hf s (IsDiffeoHom.id (Y ⊗ X)) hψ
    have hc := HasComponents.component g hf hs (IsDiffeoHom.id (Y ⊗ X))
    rw [componentCount_eq hψ] at hc
    refine ⟨(g, n) :: K, Y ⊗ X, _, (Iso.refl _ ⊗ᵢ α) ≪≫ A.symm, B.symm ≪≫ (Iso.refl _ ⊗ᵢ β), rfl,
      ((BordismB.isGeometric_refl _).tensor hα).trans hA.symm,
      hB.symm.trans ((BordismB.isGeometric_refl _).tensor hβ), hc, ?_⟩
    rw [h']
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  | @relabel L M N M' N' f φ hφ ψ hψ h ih =>
    have : IsEmpty M.carrier := φ.symm.toEquiv.isEmpty
    obtain ⟨K, X, s, α, β, hK, hα, hβ, hs, rfl⟩ := ih this
    refine ⟨K, X, s, BordismB.ClosedOrientedManifold.isoOfDiffeo φ hφ ≪≫ α,
      β ≪≫ BordismB.ClosedOrientedManifold.isoOfDiffeo ψ hψ, hK,
      (BordismB.isGeometric_isoOfDiffeo φ hφ).trans hα,
      hβ.trans (BordismB.isGeometric_isoOfDiffeo ψ hψ), hs, ?_⟩
    simp only [Iso.trans_hom, Category.assoc]
    rfl

/-- A normal state read through a diffeomorphism of its end has the same components. -/
theorem HasComponents.comp {L : List (ℕ × ℕ)} {X Y : Bord 1} {s : 𝟙_ (Bord 1) ⟶ X}
    (hs : HasComponents L s) {d : X ⟶ Y} (hd : IsDiffeoHom d) : HasComponents L (s ≫ d) := by
  cases hs with
  | unit he => exact .unit (he.comp hd)
  | component n h ht he => simp only [Category.assoc]; exact .component n h ht (he.comp hd)

/-- A state whose official bordism has a normal form is a normal state with the same components. -/
theorem exists_hasComponents_of_hasNormalForm {L : List (ℕ × ℕ × ℕ)} {X : Bord 1}
    {s : 𝟙_ (Bord 1) ⟶ X} (hL : HasNormalForm L ((toOfficial 1).map s)) :
    ∃ K : List (ℕ × ℕ), K.map (Prod.mk 0) = L ∧ HasComponents K s := by
  have h₀ : IsEmpty ((toOfficial 1).obj (𝟙_ (Bord 1))).carrier :=
    inferInstanceAs (IsEmpty (Canon.ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨K, Y, t, α, β, hK, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩, ht, h⟩ := exists_hasComponents hL h₀
  have hφ' : (BordismB.ClosedOrientedManifold.isoOfDiffeo φ hφ).hom = 𝟙 _ :=
    (Hom.ofDiffeo_congr _ _ fun x => h₀.elim x).trans (Hom.ofDiffeo_refl _)
  have hψ' := (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hψ
  have hs : s = t ≫ Bord.ofDiffeomorph ψ hψ' := by
    refine (toOfficial 1).map_injective (h.trans ?_)
    rw [hφ', Category.id_comp, Functor.map_comp]
    exact congrArg (_ ≫ ·) (officialHom_ofDiffeomorph ψ hψ').symm
  exact ⟨K, hK, hs ▸ ht.comp ⟨ψ, hψ', rfl⟩⟩

/-- **Normal states.**  A state of the bordism category of the proofs is a normal state with the
components listed in `L` exactly when the corresponding official bordism has the normal form with
the same components: the same genera, the same numbers of outgoing circles, and no incoming
circles. -/
theorem hasComponents_iff {L : List (ℕ × ℕ)} {X : Bord 1} (s : 𝟙_ (Bord 1) ⟶ X) :
    HasComponents L s ↔ HasNormalForm (L.map (Prod.mk 0)) ((toOfficial 1).map s) := by
  refine ⟨HasComponents.hasNormalForm, fun h => ?_⟩
  obtain ⟨K, hK, hs⟩ := exists_hasComponents_of_hasNormalForm h
  exact List.map_injective_iff.2 (Prod.mk_right_injective 0) hK ▸ hs

/-- A state is a normal state exactly when the corresponding official bordism has a normal form. -/
theorem isNormalState_iff {X : Bord 1} (s : 𝟙_ (Bord 1) ⟶ X) :
    IsNormalState s ↔ ∃ L, HasNormalForm L ((toOfficial 1).map s) :=
  isNormalState_iff_exists_hasComponents.trans
    ⟨fun ⟨_, h⟩ => ⟨_, h.hasNormalForm⟩, fun ⟨_, h⟩ =>
      (exists_hasComponents_of_hasNormalForm h).imp fun _ => And.right⟩

end Published2.Links.TwoDim
