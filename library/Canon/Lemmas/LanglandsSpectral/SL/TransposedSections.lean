import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripsOverVertex
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Cocones from universal arrows, by transposition along an adjunction over a base

Let `P` be left adjoint to `pull : L ⊗ E ⟶ M`, and let a cone `Q ⊗ E ⟶ M` be fully faithful onto
the classes of vertical transformations of sections and restrict to `pull` along `p : L ⟶ Q`.
If an arrow `κ : K ⟶ p d` is universal from `K` to `p`, then the composite of its transformation
with the counit at `d` is a colimit cocone (Lurie, *Higher topos theory*, Proposition 5.2.4.4
and Lemma 5.5.2.3).

## Main results

* `LanglandsSpectral.eq_of_cls_eq_nerve`: transformations into a nerve are their classes.
* `LanglandsSpectral.isColimitCocone_of_transpose`: the colimit cocone.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.MapEdge
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- Transformations into the nerve of a category with one class are equal. -/
theorem eq_of_cls_eq_nerve {A : Type u} [SmallCategory A] {K : SSet.{u}} {f g : K ⟶ nerve A}
    {H H' : K ⊗ Δ[1] ⟶ nerve A} {H₀ : ι₀ ≫ H = f} {H₁ : ι₁ ≫ H = g} {H₀' : ι₀ ≫ H' = f}
    {H₁' : ι₁ ≫ H' = g} (h : cls H H₀ H₁ = cls H' H₀' H₁') : H = H' := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff H (fst _ _ ≫ g) H' H₀ H₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) H₀' H₁').1 (by rw [cls_fst, Category.comp_id, h])
  refine nerve_hom_ext_of_edges fun ⟨x, t⟩ => ?_
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  have key : ∀ a b : Fin 2, a ≤ b → (a = b) ∨ (a = 0 ∧ b = 1) := by decide
  rcases key _ _ (φ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) with h₀₁ | ⟨ha, hb⟩
  · have hx : ((x, stdSimplex.objEquiv.symm φ) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌) =
        (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (φ.toOrderHom 0)))).app _ x := by
      refine Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j : Fin 2 => ?_))))
      fin_cases j
      · rfl
      · exact h₀₁.symm
    have hi : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H' := fun i => by
      match i with
      | 0 => exact H₀.trans H₀'.symm
      | 1 => exact H₁.trans H₁'.symm
    exact (congrArg (H.app _) hx).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (hi (φ.toOrderHom 0)) _) x).trans (congrArg (H'.app _) hx).symm)
  · obtain rfl : φ = 𝟙 ⦋1⦌ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun j : Fin 2 => by fin_cases j; exacts [ha, hb]))
    let top : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let τ := σ.app (op ⦋2⦌) ((K.σ 1 x, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :
      K _⦋2⦌ × (Δ[2] : SSet.{u}) _⦋2⦌)
    have face : ∀ (i : Fin 3) (y : K _⦋1⦌) (d : K ⊗ Δ[1] ⟶ nerve A),
        K.δ i (K.σ 1 x) = y → K ◁ stdSimplex.δ i ≫ σ = d →
        (nerve A).δ i τ = d.app _ ((y, top) : K _⦋1⦌ × (Δ[1] : SSet.{u}) _⦋1⦌) := by
      rintro i y d rfl rfl
      refine (NatTrans.naturality_apply σ (SimplexCategory.δ i).op _).symm.trans ?_
      exact congrArg (σ.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective
        ((Category.comp_id (SimplexCategory.δ i)).trans (Category.id_comp _).symm)))
    have hend : ∀ (i : Fin 2) (d : K ⊗ Δ[1] ⟶ nerve A) (c : K ⟶ nerve A),
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ d = c →
        (nerve A).δ (1 - i) (d.app _ ((x, top) : K _⦋1⦌ × (Δ[1] : SSet.{u}) _⦋1⦌)) =
          c.app _ (K.δ (1 - i) x) := by
      rintro i d c rfl
      refine (NatTrans.naturality_apply d (SimplexCategory.δ (1 - i)).op _).symm.trans ?_
      refine congrArg (d.app _) (Prod.ext rfl ?_)
      refine stdSimplex.obj₀Equiv.injective ?_
      fin_cases i <;> rfl
    let e : Edge (f.app _ (K.δ 1 x)) (g.app _ (K.δ 0 x)) :=
      Edge.mk (H.app _ ((x, top) : K _⦋1⦌ × (Δ[1] : SSet.{u}) _⦋1⦌))
        (hend 0 H f H₀) (hend 1 H g H₁)
    let e' : Edge (f.app _ (K.δ 1 x)) (g.app _ (K.δ 0 x)) :=
      Edge.mk (H'.app _ ((x, top) : K _⦋1⦌ × (Δ[1] : SSet.{u}) _⦋1⦌))
        (hend 0 H' f H₀') (hend 1 H' g H₁')
    have c : Edge.CompStruct e (Edge.id (g.app _ (K.δ 0 x))) e' := Edge.CompStruct.mk τ
      (face 2 x H (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_succ K (i := (1 : Fin 2))) x) h₂)
      ((face 0 (K.σ 0 (K.δ 0 x)) _ (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le K (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) x)
          h₀).trans (NatTrans.naturality_apply g (SimplexCategory.σ 0).op (K.δ 0 x)))
      (face 1 x H' (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_self K (i := (1 : Fin 2))) x) h₁)
    have key := nerve.homEquiv_comp c
    exact congrArg Edge.edge (nerve.homEquiv.injective
      (((Category.comp_id _).symm.trans
        (congrArg (nerve.homEquiv e ≫ ·) (nerve.homEquiv_id _).symm)).trans key))

/-- Transformations into the opposite of a nerve with one class are equal. -/
theorem eq_of_cls_eq_nerve_op {A : Type u} [SmallCategory A] {K : SSet.{u}}
    {f g : K ⟶ (nerve A).op} {H H' : K ⊗ Δ[1] ⟶ (nerve A).op} {H₀ : ι₀ ≫ H = f}
    {H₁ : ι₁ ≫ H = g} {H₀' : ι₀ ≫ H' = f} {H₁' : ι₁ ≫ H' = g} [Quasicategory (nerve A).op]
    (h : cls H H₀ H₁ = cls H' H₀' H₁') : H = H' := by
  have h' : cls H H₀ H₁ ≫ cls (fst _ _ ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) =
      cls H' H₀' H₁' := by rw [cls_fst, Category.comp_id, h]
  have h'' := cls_comp_postcomp (SSet.nerveOppositeIso A).inv h'
  simp only [Category.assoc, cls_fst, Category.comp_id] at h''
  exact (cancel_mono (SSet.nerveOppositeIso A).inv).1 (eq_of_cls_eq_nerve h'')

/-- Classes of transformations into a product are determined by their components. -/
theorem cls_eq_of_fst_snd {K A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory (A ⊗ B)] {f g : K ⟶ A ⊗ B} {b b' : K ⊗ Δ[1] ⟶ A ⊗ B} {b₀ : ι₀ ≫ b = f}
    {b₁ : ι₁ ≫ b = g} {b₀' : ι₀ ≫ b' = f} {b₁' : ι₁ ≫ b' = g}
    (h₁ : cls (f := f ≫ fst A B) (g := g ≫ fst A B) (b ≫ fst A B)
        (by rw [← Category.assoc, b₀]) (by rw [← Category.assoc, b₁]) =
      cls (b' ≫ fst A B) (by rw [← Category.assoc, b₀']) (by rw [← Category.assoc, b₁']))
    (h₂ : cls (f := f ≫ snd A B) (g := g ≫ snd A B) (b ≫ snd A B)
        (by rw [← Category.assoc, b₀]) (by rw [← Category.assoc, b₁]) =
      cls (b' ≫ snd A B) (by rw [← Category.assoc, b₀']) (by rw [← Category.assoc, b₁'])) :
    cls b b₀ b₁ = cls b' b₀' b₁' := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff (b ≫ fst A B) (fst _ _ ≫ g ≫ fst A B)
    (b' ≫ fst A B) (f := f ≫ fst A B) (g := g ≫ fst A B) (by rw [← Category.assoc, b₀])
    (by rw [← Category.assoc, b₁]) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [← Category.assoc, b₀']) (by rw [← Category.assoc, b₁'])).1
      (by rw [cls_fst]; exact (Category.comp_id _).trans h₁)
  obtain ⟨τ, t₂, t₀, t₁⟩ := (cls_comp_cls_iff (b ≫ snd A B) (fst _ _ ≫ g ≫ snd A B)
    (b' ≫ snd A B) (f := f ≫ snd A B) (g := g ≫ snd A B) (by rw [← Category.assoc, b₀])
    (by rw [← Category.assoc, b₁]) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [← Category.assoc, b₀']) (by rw [← Category.assoc, b₁'])).1
      (by rw [cls_fst]; exact (Category.comp_id _).trans h₂)
  refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (cls_fst g (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).symm)).trans
    ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨lift σ τ, ?_, ?_, ?_⟩)
  all_goals ext : 1 <;> simp [s₂, s₀, s₁, t₂, t₀, t₁]

/-- Composition with a map respects equality of classes. -/
theorem cls_postcomp_eq {K D D' : SSet.{u}} [Quasicategory D] [Quasicategory D'] (F : D ⟶ D')
    {f g : K ⟶ D} {a b : K ⊗ Δ[1] ⟶ D} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = f}
    {b₁ : ι₁ ≫ b = g} (h : cls a a₀ a₁ = cls b b₀ b₁) :
    cls (f := f ≫ F) (g := g ≫ F) (a ≫ F) (by rw [← Category.assoc, a₀])
        (by rw [← Category.assoc, a₁]) =
      cls (b ≫ F) (by rw [← Category.assoc, b₀]) (by rw [← Category.assoc, b₁]) := by
  have h' : cls a a₀ a₁ ≫ cls (fst K Δ[1] ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) =
      cls b b₀ b₁ := by rw [cls_fst, Category.comp_id, h]
  have h'' := cls_comp_postcomp F h'
  simp only [Category.assoc, cls_fst, Category.comp_id] at h''
  exact h''

variable {E L Q : SSet.{u}} [Quasicategory E] [Quasicategory Q] [Quasicategory L]
  [Quasicategory (L ⊗ E)]
  {M : SSet.QCat.{u}} {P : M ⟶ (⟨L ⊗ E, inferInstance⟩ : SSet.QCat.{u})} {pull : L ⊗ E ⟶ M.obj}
  (adj : InfinityCat.Adjunction P (ObjectProperty.homMk pull)) {p : L ⟶ Q}
  {cone : Q ⊗ E ⟶ M.obj} (hp : p ▷ E ≫ cone = pull)

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

omit [Quasicategory E] [Quasicategory L] [Quasicategory (L ⊗ E)] in
/-- Composable edges give composable transformations. -/
theorem cls_sectionArrow_comp {a b c : Q _⦋0⦌} {x : Edge a b} {y : Edge b c} {z : Edge a c}
    (h : HomotopyCategory.homMk x.toTruncated ≫ HomotopyCategory.homMk y.toTruncated =
      HomotopyCategory.homMk z.toTruncated) :
    cls (sectionArrow cone x) (ι₀_sectionArrow cone x) (ι₁_sectionArrow cone x) ≫
        cls (sectionArrow cone y) (ι₀_sectionArrow cone y) (ι₁_sectionArrow cone y) =
      cls (sectionArrow cone z) (ι₀_sectionArrow cone z) (ι₁_sectionArrow cone z) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff x y z).2 h
  have face : ∀ (i : Fin 3) (w : Q _⦋1⦌), Q.δ i s.simplex = w →
      E ◁ stdSimplex.δ i ≫ lift (snd E Δ[2] ≫ SSet.yonedaEquiv.symm s.simplex) (fst E Δ[2]) ≫
        cone = lift (snd E Δ[1] ≫ SSet.yonedaEquiv.symm w) (fst E Δ[1]) ≫ cone := fun i w hw => by
    rw [← Category.assoc, comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst,
      SSet.δ_comp_yonedaEquiv_symm, hw]
  exact (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨lift (snd E Δ[2] ≫ SSet.yonedaEquiv.symm s.simplex) (fst E Δ[2]) ≫ cone,
      face 2 _ s.d₂, face 0 _ s.d₀, face 1 _ s.d₁⟩

/-- The section of an edge of `L` in the constant family. -/
abbrev constSectionArrow {d d' : L _⦋0⦌} (ψ : Edge d d') : E ⊗ Δ[1] ⟶ L ⊗ E :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm ψ.edge) (fst _ _)

variable {K : Q _⦋0⦌} {d : L _⦋0⦌} (κ : Edge K (p.app _ d))
  (h : E ⊗ Δ[1] ⟶ L)
  (h₀ : ι₀ ≫ h = (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom ≫ fst L E)
  (h₁ : ι₁ ≫ h = SSet.const d)

omit [Quasicategory E] [Quasicategory Q] [Quasicategory L] [Quasicategory (L ⊗ E)] in
include hp in
/-- The value of the pullback at the section of an object is the section of its image. -/
theorem lift_const_pull (d : L _⦋0⦌) :
    lift (SSet.const (p.app _ d)) (𝟙 E) ≫ cone = lift (SSet.const d) (𝟙 E) ≫ pull := by
  rw [← hp, lift_whiskerRight_assoc, const_comp]

omit [Quasicategory E] [Quasicategory Q] [Quasicategory L] [Quasicategory (L ⊗ E)] in
include hp in
/-- The transformation of the image of an edge is the pullback of its section. -/
theorem sectionArrow_map {d d' : L _⦋0⦌} (ψ : Edge d d') :
    sectionArrow cone (ψ.map p) = constSectionArrow ψ ≫ pull := by
  rw [sectionArrow, ← hp, lift_whiskerRight_assoc, Category.assoc, yonedaEquiv_symm_comp]
  rfl

variable (hh : cls (f := (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom ≫ fst L E)
      (g := (lift (SSet.const d) (𝟙 E) ≫ pull) ≫ P.hom ≫ fst L E)
      (sectionArrow cone κ ≫ P.hom ≫ fst L E)
      (by rw [← Category.assoc, ι₀_sectionArrow])
      (by rw [← Category.assoc, ι₁_sectionArrow, lift_const_pull hp]) ≫
    cls (g := SSet.const d) (lift (SSet.const d) (𝟙 E) ▷ Δ[1] ≫ adj.counit ≫ fst L E)
      (by simp [ι₀_comp_assoc, reassoc_of% adj.ι₀_counit])
      (by simp [ι₁_comp_assoc, reassoc_of% adj.ι₁_counit]) = cls h h₀ h₁)

include hh in
/-- **Factorisations transpose**: an arrow `κ ≫ p ψ` has as transpose one with first component
the cocone followed by `ψ` and second component that of the transpose of `κ`. -/
theorem exists_transpose (b₀ : E ⊗ Δ[1] ⟶ L ⊗ E)
    (b₀₀ : ι₀ ≫ b₀ = (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom)
    (b₀₁ : ι₁ ≫ b₀ = lift (SSet.const d) (𝟙 E))
    (hb₀ : cls (sectionArrow cone κ ≫ P.hom)
        (by rw [← Category.assoc, ι₀_sectionArrow] :
          _ = (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom)
        (by rw [← Category.assoc, ι₁_sectionArrow, lift_const_pull hp] :
          _ = (lift (SSet.const d) (𝟙 E) ≫ pull) ≫ P.hom) ≫
      cls (lift (SSet.const d) (𝟙 E) ▷ Δ[1] ≫ adj.counit) (adj.ι₀_whisker_counit _)
        (adj.ι₁_whisker_counit _) = cls b₀ b₀₀ b₀₁)
    {d' : L _⦋0⦌} (ψ : Edge d d') (ξ : Edge K (p.app _ d'))
    (hξ : HomotopyCategory.homMk κ.toTruncated ≫
      HomotopyCategory.homMk (ψ.map p).toTruncated = HomotopyCategory.homMk ξ.toTruncated) :
    ∃ (b : E ⊗ Δ[1] ⟶ L ⊗ E) (b₀' : ι₀ ≫ b = (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom)
      (b₁' : ι₁ ≫ b = lift (SSet.const d') (𝟙 E)),
      cls (sectionArrow cone ξ ≫ P.hom)
          (by rw [← Category.assoc, ι₀_sectionArrow] :
            _ = (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom)
          (by rw [← Category.assoc, ι₁_sectionArrow, lift_const_pull hp] :
            _ = (lift (SSet.const d') (𝟙 E) ≫ pull) ≫ P.hom) ≫
        cls (lift (SSet.const d') (𝟙 E) ▷ Δ[1] ≫ adj.counit) (adj.ι₀_whisker_counit _)
          (adj.ι₁_whisker_counit _) = cls b b₀' b₁' ∧
      cls (f := (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom ≫ fst L E)
          (g := SSet.const d') (b ≫ fst L E) (by rw [← Category.assoc, b₀', Category.assoc])
          (by rw [← Category.assoc, b₁', lift_fst]) = cls h h₀ h₁ ≫ constCls E ψ ∧
      cls (f := (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom ≫ snd L E) (g := 𝟙 E)
          (b ≫ snd L E) (by rw [← Category.assoc, b₀', Category.assoc])
          (by rw [← Category.assoc, b₁', lift_snd]) =
        cls (b₀ ≫ snd L E) (by rw [← Category.assoc, b₀₀, Category.assoc])
          (by rw [← Category.assoc, b₀₁, lift_snd]) := by
  let T : ∀ (x : L _⦋0⦌), E ⟶ L ⊗ E := fun x => lift (SSet.const x) (𝟙 E)
  let B := constSectionArrow (E := E) ψ
  have B₀ : ι₀ ≫ B = T d := by
    rw [comp_lift, ι₀_fst]
    exact congrArg (fun w => lift w (𝟙 E)) (ι₀_constEdge (K := E) ψ)
  have B₁ : ι₁ ≫ B = T d' := by
    rw [comp_lift, ι₁_fst]
    exact congrArg (fun w => lift w (𝟙 E)) (ι₁_constEdge (K := E) ψ)
  -- composition of the arrows, pushed forward
  have k₁ := cls_comp_postcomp P.hom (cls_sectionArrow_comp (cone := cone) hξ)
  have k₁' : cls (f := (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom) (g := (T d ≫ pull) ≫ P.hom)
        (sectionArrow cone κ ≫ P.hom) (by rw [← Category.assoc, ι₀_sectionArrow])
        (by rw [← Category.assoc, ι₁_sectionArrow, lift_const_pull hp]) ≫
      cls (g := (T d' ≫ pull) ≫ P.hom) ((B ≫ pull) ≫ P.hom) (by simp [reassoc_of% B₀])
        (by simp [reassoc_of% B₁]) =
      cls (sectionArrow cone ξ ≫ P.hom) (by rw [← Category.assoc, ι₀_sectionArrow])
        (by rw [← Category.assoc, ι₁_sectionArrow, lift_const_pull hp]) :=
    cls_comp_congr_eq rfl (congrArg (· ≫ P.hom) (lift_const_pull hp d))
      (congrArg (· ≫ P.hom) (lift_const_pull hp d')) rfl
      (congrArg (· ≫ P.hom) (sectionArrow_map hp ψ)) rfl k₁
  -- naturality of the counit
  have k₂ : cls (f := (T d ≫ pull) ≫ P.hom) (g := (T d' ≫ pull) ≫ P.hom) ((B ≫ pull) ≫ P.hom)
        (by simp [reassoc_of% B₀]) (by simp [reassoc_of% B₁]) ≫
      cls (T d' ▷ Δ[1] ≫ adj.counit) (adj.ι₀_whisker_counit _) (adj.ι₁_whisker_counit _) =
      cls (T d ▷ Δ[1] ≫ adj.counit) (adj.ι₀_whisker_counit _) (adj.ι₁_whisker_counit _) ≫
        cls B B₀ B₁ := by
    have n := cls_whisker_natural adj.counit adj.ι₀_counit adj.ι₁_counit B B₀ B₁
    simp only [Category.assoc, Category.comp_id] at n ⊢
    exact n
  obtain ⟨b, b₀', b₁', hb⟩ := exists_cls_eq (cls b₀ b₀₀ b₀₁ ≫ cls B B₀ B₁)
  refine ⟨b, b₀', b₁', ?_, ?_, ?_⟩
  · rw [hb, ← hb₀, ← k₁']
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k₂).trans (Category.assoc _ _ _).symm)
  · have e₁ : cls (f := (lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom ≫ fst L E)
        (g := SSet.const d) (b₀ ≫ fst L E) (by rw [← Category.assoc, b₀₀, Category.assoc])
        (by rw [← Category.assoc, b₀₁, lift_fst]) = cls h h₀ h₁ := by
      rw [← hh]
      exact (cls_comp_congr_eq (Category.assoc _ _ _) (Category.assoc _ _ _) (lift_fst _ _)
        (Category.assoc _ _ _) (Category.assoc _ _ _) rfl (cls_comp_postcomp (fst L E) hb₀)).symm
    rw [← e₁]
    exact (cls_comp_congr_eq (Category.assoc _ _ _) (lift_fst _ _) (lift_fst _ _) rfl
      (lift_fst _ _ : B ≫ fst L E = constEdge E ψ) rfl (cls_comp_postcomp (fst L E) hb.symm)).symm
  · have e₂ := cls_comp_congr_eq (a₀' := by rw [← Category.assoc, b₀₀, Category.assoc])
      (a₁' := by rw [← Category.assoc, b₀₁, lift_snd]) (b₀' := ι₀_fst_assoc _ _)
      (b₁' := ι₁_fst_assoc _ _) (c₀' := by rw [← Category.assoc, b₀', Category.assoc])
      (c₁' := by rw [← Category.assoc, b₁', lift_snd]) (Category.assoc _ _ _) (lift_snd _ _)
      (lift_snd _ _) rfl ((lift_snd _ _).trans (Category.comp_id _).symm) rfl
      (cls_comp_postcomp (snd L E) hb.symm)
    rw [cls_fst] at e₂
    exact e₂.symm.trans (Category.comp_id _)

include hp hh in
/-- **The composite with the counit is a colimit cocone.** -/
theorem isColimitCocone_of_transpose (π : M.obj ⟶ E) (hπ : cone ≫ π = snd Q E)
    (hE : ∀ {f g : E ⟶ E} {H H' : E ⊗ Δ[1] ⟶ E} {H₀ : ι₀ ≫ H = f} {H₁ : ι₁ ≫ H = g}
      {H₀' : ι₀ ≫ H' = f} {H₁' : ι₁ ≫ H' = g}, cls H H₀ H₁ = cls H' H₀' H₁' → H = H')
    (hfull : ∀ {a b : Q _⦋0⦌} (c : E ⊗ Δ[1] ⟶ M.obj)
      (c₀ : ι₀ ≫ c = lift (SSet.const a) (𝟙 E) ≫ cone)
      (c₁ : ι₁ ≫ c = lift (SSet.const b) (𝟙 E) ≫ cone), c ≫ π = fst E Δ[1] →
      ∃ θ : Edge a b, cls (sectionArrow cone θ) (ι₀_sectionArrow _ θ) (ι₁_sectionArrow _ θ) =
        cls c c₀ c₁)
    (hfaith : ∀ {a b : Q _⦋0⦌} (θ θ' : Edge a b),
      cls (sectionArrow cone θ) (ι₀_sectionArrow _ θ) (ι₁_sectionArrow _ θ) =
        cls (sectionArrow cone θ') (ι₀_sectionArrow _ θ') (ι₁_sectionArrow _ θ') →
      HomotopyCategory.homMk θ.toTruncated = HomotopyCategory.homMk θ'.toTruncated)
    (hκ : (mapHomotopyCategory ((truncation 2).map p)).IsUniversalArrowTo
      (M := HomotopyCategory.mk K) (N := HomotopyCategory.mk d)
      (HomotopyCategory.homMk κ.toTruncated))
    (hL : ∀ f : E ⟶ L, ∃ (c : E ⊗ Δ[1] ⟶ L) (x : L _⦋0⦌), ι₀ ≫ c = f ∧ IsColimitCocone c x) :
    IsColimitCocone h d := by
  let fK := lift (SSet.const K) (𝟙 E) ≫ cone
  let T : ∀ (x : L _⦋0⦌), E ⟶ L ⊗ E := fun x => lift (SSet.const x) (𝟙 E)
  have a₀ : ∀ {y : Q _⦋0⦌} (θ : Edge K y), ι₀ ≫ sectionArrow cone θ ≫ P.hom = fK ≫ P.hom :=
    fun θ => by rw [← Category.assoc, ι₀_sectionArrow]
  have a₁ : ∀ {x : L _⦋0⦌} (θ : Edge K (p.app _ x)),
      ι₁ ≫ sectionArrow cone θ ≫ P.hom = (T x ≫ pull) ≫ P.hom :=
    fun θ => by rw [← Category.assoc, ι₁_sectionArrow, lift_const_pull hp]
  have a₁' : ∀ {x : L _⦋0⦌} (θ : Edge K (p.app _ x)),
      ι₁ ≫ sectionArrow cone θ = T x ≫ pull :=
    fun θ => by rw [ι₁_sectionArrow, lift_const_pull hp]
  obtain ⟨b₀, b₀₀, b₀₁, hb₀⟩ := exists_cls_eq
    (cls (sectionArrow cone κ ≫ P.hom) (a₀ κ) (a₁ κ) ≫
      cls (T d ▷ Δ[1] ≫ adj.counit) (adj.ι₀_whisker_counit _) (adj.ι₁_whisker_counit _))
  have hpullπ : pull ≫ π = snd L E := by
    rw [← hp, Category.assoc, hπ, whiskerRight_snd]
  obtain ⟨c, x, c₀, hc⟩ := hL ((lift (SSet.const K) (𝟙 E) ≫ cone) ≫ P.hom ≫ fst L E)
  obtain ⟨c₁, -⟩ := id hc
  refine isColimitCocone_of_comp_constCls_bijective hc c₀ c₁ h₀ h₁ ?_ fun v w hvw => ?_
  · let b : E ⊗ Δ[1] ⟶ L ⊗ E := lift c (b₀ ≫ snd L E)
    have bl : ι₀ ≫ b = fK ≫ P.hom := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [b, fK, c₀]
      · simp [b, fK, reassoc_of% b₀₀]
    have br : ι₁ ≫ b = T x := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [b, T, c₁]
      · simp [b, T, reassoc_of% b₀₁]
    obtain ⟨a, al, ar, ha⟩ := exists_cls_eq
      (cls (fK ▷ Δ[1] ≫ adj.unit) (adj.ι₀_whisker_unit fK) (adj.ι₁_whisker_unit fK) ≫
        cls (f := (fK ≫ P.hom) ≫ pull) (g := T x ≫ pull) (b ≫ pull)
          (by rw [← Category.assoc, bl]) (by rw [← Category.assoc, br]))
    have eκ := cls_comp_postcomp π (adj.cls_transpose b₀₀ b₀₁ (ι₀_sectionArrow cone κ) (a₁' κ)
      hb₀.symm)
    have ea := cls_comp_postcomp π ha.symm
    have hsnd : b ≫ pull ≫ π = b₀ ≫ pull ≫ π := by rw [hpullπ]; exact lift_snd _ _
    have eπ : a ≫ π = sectionArrow cone κ ≫ π := by
      have eids : ∀ y : L _⦋0⦌, (T y ≫ pull) ≫ π = 𝟙 E := fun y => by
        rw [Category.assoc, hpullπ, lift_snd]
      have ea' := cls_comp_congr_eq (a' := (fK ▷ Δ[1] ≫ adj.unit) ≫ π)
        (b' := (b₀ ≫ pull) ≫ π) (c' := a ≫ π)
        (a₀' := by rw [← Category.assoc, adj.ι₀_whisker_unit])
        (a₁' := by rw [← Category.assoc, adj.ι₁_whisker_unit])
        (b₀' := by rw [← Category.assoc, ← Category.assoc ι₀, b₀₀]; rfl)
        (b₁' := by rw [← Category.assoc, ← Category.assoc ι₁, b₀₁]; exact eids d)
        (c₀' := by rw [← Category.assoc, al])
        (c₁' := by rw [← Category.assoc, ar]; exact eids x) rfl rfl (eids x) rfl
        ((Category.assoc _ _ _).trans (hsnd.trans (Category.assoc _ _ _).symm)) rfl ea
      have eκ' := cls_comp_congr_eq (a' := (fK ▷ Δ[1] ≫ adj.unit) ≫ π)
        (b' := (b₀ ≫ pull) ≫ π) (c' := sectionArrow cone κ ≫ π)
        (a₀' := by rw [← Category.assoc, adj.ι₀_whisker_unit])
        (a₁' := by rw [← Category.assoc, adj.ι₁_whisker_unit])
        (b₀' := by rw [← Category.assoc, ← Category.assoc ι₀, b₀₀]; rfl)
        (b₁' := by rw [← Category.assoc, ← Category.assoc ι₁, b₀₁]; exact eids d)
        (c₀' := by rw [← Category.assoc, ι₀_sectionArrow])
        (c₁' := by rw [← Category.assoc, a₁' κ]; exact eids d) rfl rfl (eids d) rfl rfl rfl eκ
      exact hE (ea'.symm.trans eκ')
    have hvert : a ≫ π = fst E Δ[1] := by
      rw [eπ, sectionArrow, Category.assoc, hπ, lift_snd]
    obtain ⟨θ, hθ⟩ := hfull (a := K) (b := p.app _ x) a al
      (ar.trans (lift_const_pull hp x).symm) hvert
    obtain ⟨φ, hφ⟩ := (hκ (HomotopyCategory.mk x)).2 (HomotopyCategory.homMk θ.toTruncated)
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq φ
    have hξ := (congrArg (_ ≫ ·) (Truncated.mapHomotopyCategory_homMk
      ((truncation 2).map p) v.toTruncated).symm).trans hφ
    obtain ⟨b', bl', br', hb', hb'f, -⟩ :=
      exists_transpose adj hp κ h h₀ h₁ hh b₀ b₀₀ b₀₁ hb₀.symm v θ hξ
    refine ⟨v, hb'f.symm.trans ?_⟩
    have hPa : cls (sectionArrow cone θ ≫ P.hom) (a₀ θ) (a₁ θ) =
        cls (g := (T x ≫ pull) ≫ P.hom) (a ≫ P.hom) (by rw [← Category.assoc, al])
          (by rw [← Category.assoc, ar]) :=
      cls_eq_cls_of_eq rfl (congrArg (· ≫ P.hom) (lift_const_pull hp x)) (cls_postcomp_eq P.hom hθ)
    have hbb : cls b bl br = cls b' bl' br' := by
      rw [← hb', hPa]
      exact (adj.cls_transpose_symm bl br al ar ha.symm).symm
    have hbf : cls (f := fK ≫ P.hom ≫ fst L E) (g := SSet.const x) (b ≫ fst L E)
        (by rw [← Category.assoc, bl, Category.assoc]) (by rw [← Category.assoc, br, lift_fst]) =
      cls (b' ≫ fst L E) (by rw [← Category.assoc, bl', Category.assoc])
        (by rw [← Category.assoc, br', lift_fst]) :=
      cls_eq_cls_of_eq (Category.assoc _ _ _) (lift_fst _ _) (cls_postcomp_eq (fst L E) hbb)
    exact hbf.symm.trans (cls_congr (lift_fst _ _))
  · obtain ⟨θv, hθv⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk κ.toTruncated ≫
      HomotopyCategory.homMk (v.map p).toTruncated)
    obtain ⟨θw, hθw⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk κ.toTruncated ≫
      HomotopyCategory.homMk (w.map p).toTruncated)
    obtain ⟨bv, vl, vr, hbv, hvf, hvs⟩ :=
      exists_transpose adj hp κ h h₀ h₁ hh b₀ b₀₀ b₀₁ hb₀.symm v θv hθv.symm
    obtain ⟨bw, wl, wr, hbw, hwf, hws⟩ :=
      exists_transpose adj hp κ h h₀ h₁ hh b₀ b₀₀ b₀₁ hb₀.symm w θw hθw.symm
    have hb : cls bv vl vr = cls bw wl wr :=
      cls_eq_of_fst_snd
        (cls_eq_cls_of_eq (Category.assoc _ _ _).symm (lift_fst _ _).symm
          (hvf.trans (hvw.trans hwf.symm)))
        (cls_eq_cls_of_eq (Category.assoc _ _ _).symm (lift_snd _ _).symm (hvs.trans hws.symm))
    have ev := adj.cls_transpose vl vr (ι₀_sectionArrow cone θv) (a₁' θv) hbv
    have ew := adj.cls_transpose wl wr (ι₀_sectionArrow cone θw) (a₁' θw) hbw
    have hpull := cls_postcomp_eq pull hb
    have hA := hfaith θv θw (cls_eq_cls_of_eq rfl (lift_const_pull hp d).symm
      (ev.symm.trans ((congrArg (_ ≫ ·) hpull).trans ew)))
    refine (hκ (HomotopyCategory.mk d)).1 ?_
    refine ((congrArg (_ ≫ ·) (Truncated.mapHomotopyCategory_homMk
      ((truncation 2).map p) v.toTruncated)).trans hθv.symm).trans ?_
    exact hA.trans (((congrArg (_ ≫ ·) (Truncated.mapHomotopyCategory_homMk
      ((truncation 2).map p) w.toTruncated)).trans hθw.symm)).symm

end LanglandsSpectral

end
