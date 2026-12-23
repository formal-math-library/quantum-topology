import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralMultifusion

/-!
# 1-morphisms of the Morita 4-category

The endomorphisms of a 1-morphism of the Morita 4-category are a central multifusion category, on
which the endomorphisms of the two units act.  Strict functors respect these actions.

## Main definitions

* `FurtherNotions.MugerFibre.centralLeftIso`, `FurtherNotions.MugerFibre.centralRightIso`: strict functors
  respect the two central actions.
* `FurtherNotions.MugerFibre.PointedArrow k`: the 1-morphisms of the Morita 4-category.
* `FurtherNotions.MugerFibre.endArrow k`: their endomorphisms.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory HigherFusion TensorCat HigherFusion.LinearTwoCat
open FurtherProofs.MultifusionClassification Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

/-! ### Identifications -/

section

variable {C : Type*} [Category C] {a b c d e a' b' c' : C}

private theorem heq_of_eqToHom {m : a ⟶ b} {n : a' ⟶ b'} {p : a = b} {q : a' = b'}
    (hm : m = eqToHom p) (hn : n = eqToHom q) (h : a = a') : HEq m n := by
  subst h p q hm hn
  rfl

private theorem chain_aux {m : a ⟶ b} {f : b ⟶ c} {n : c ⟶ d} {p : a = b} {q : c = d}
    (hm : m = eqToHom p) (hn : n = eqToHom q) {r : d = e} :
    m ≫ f ≫ n ≫ eqToHom r = eqToHom p ≫ f ≫ eqToHom (q.trans r) := by
  subst hm hn
  simp

private theorem eqToHom_chain (p : a = b) (q : b = c) (r : c = d) (p' : a = b') (q' : b' = c')
    (r' : c' = d) :
    (eqToHom p ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ eqToHom q' ≫ eqToHom r' := by
  simp

private theorem tensorHom_eqToHom [MonoidalCategory C] (p : a = b) (q : a' = b') :
    eqToHom p ⊗ₘ eqToHom q = eqToHom (congrArg₂ (· ⊗ ·) p q) := by
  subst p q
  exact id_tensorHom_id _ _

end

/-! ### Strict functors and the central actions -/

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι} (x : D.hom i j)

/-- The action of the endomorphisms of the unit of the target is linear. -/
theorem linear_centralLeft : (D.centralLeft x ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive ∧
    (D.centralLeft x ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k := by
  obtain ⟨_, _⟩ := (D.left x).linear (D.unit j) (D.unit j)
  exact ⟨inferInstanceAs (_ ⋙ castEnd (D.tensor_unit x)).Additive,
    inferInstanceAs ((_ ⋙ castEnd (D.tensor_unit x)).Linear k)⟩

/-- The action of the endomorphisms of the unit of the source is linear. -/
theorem linear_centralRight : (D.centralRight x ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive ∧
    (D.centralRight x ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k := by
  obtain ⟨_, _⟩ := (D.right x).linear (D.unit i) (D.unit i)
  exact ⟨inferInstanceAs (_ ⋙ castEnd (D.unit_tensor x)).Additive,
    inferInstanceAs ((_ ⋙ castEnd (D.unit_tensor x)).Linear k)⟩

/-- The tensor cells of the central action are identifications. -/
theorem μ_centralLeft (z z' : D.EndUnit j) :
    μ (D.centralLeft x ⋙ DrinfeldCenter.forget (x ⟶ x)) z z' =
      eqToHom (D.actLeft_comp x z z').symm :=
  Category.id_comp _

/-- The tensor cells of the central action are identifications. -/
theorem μ_centralRight (z z' : D.EndUnit i) :
    μ (D.centralRight x ⋙ DrinfeldCenter.forget (x ⟶ x)) z z' =
      eqToHom (D.actRight_comp x z z').symm :=
  Category.id_comp _

end HigherFusion.LinearGrayCat

namespace FurtherNotions.MugerFibre

section

variable {k : Type w} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D')
  (Ψ : D' ⟶ D'') {i j : ι} (x : D.hom i j) {x' : D'.hom i j} {x'' : D''.hom i j}
  (h : Φ.obj i j x = x') (h' : Ψ.obj i j x' = x'') (h'' : (Φ ≫ Ψ).obj i j x = x'')

/-- The functor that a strict functor induces on the endomorphisms of a 1-morphism. -/
def onEnd : (x ⟶ x) ⥤ (x' ⟶ x') := (Φ.fn i j).map x x ⋙ castEnd h

instance : (onEnd Φ x h).Monoidal := ((Φ.fn i j).endCore x h).toMonoidal

theorem onEnd_id : (onEnd Φ x h).obj (𝟙_ (x ⟶ x)) = 𝟙_ (x' ⟶ x') :=
  (congrArg (castEnd h).obj ((Φ.fn i j).map_id x)).trans (castEnd_id h)

theorem onEnd_tensor (f g : x ⟶ x) :
    (onEnd Φ x h).obj f ⊗ (onEnd Φ x h).obj g = (onEnd Φ x h).obj (f ⊗ g) :=
  ((congrArg (castEnd h).obj ((Φ.fn i j).map_comp f g)).trans (castEnd_comp h _ _)).symm

theorem ε_onEnd : ε (onEnd Φ x h) = eqToHom (onEnd_id Φ x h).symm := rfl

theorem μ_onEnd (f g : x ⟶ x) : μ (onEnd Φ x h) f g = eqToHom (onEnd_tensor Φ x h f g) := rfl

theorem δ_onEnd (f g : x ⟶ x) : δ (onEnd Φ x h) f g = eqToHom (onEnd_tensor Φ x h f g).symm := rfl

theorem linear_onEnd : (onEnd Φ x h).Additive ∧ (onEnd Φ x h).Linear k := by
  obtain ⟨_, _⟩ := (Φ.fn i j).linear x x
  exact ⟨inferInstanceAs (_ ⋙ castEnd h).Additive, inferInstanceAs ((_ ⋙ castEnd h).Linear k)⟩

theorem isEquivalence_onEnd (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) :
    (onEnd Φ x h).IsEquivalence := by
  subst h
  exact hΦ.isEquivalence i j x x

theorem cell_onEnd {f g : x ⟶ x} (θ : f ⟶ g) :
    cell ((onEnd Φ x h).map θ) = mapCell (Φ.fn i j) (cell θ) := by
  simp [onEnd]

theorem onEnd_comp : onEnd (Φ ≫ Ψ) x h'' = onEnd Φ x h ⋙ onEnd Ψ x' h' := by
  subst h h'
  rfl

theorem ε_onEnd_comp : HEq (ε (onEnd (Φ ≫ Ψ) x h'')) (ε (onEnd Φ x h ⋙ onEnd Ψ x' h')) := by
  subst h h'
  refine heq_of_eq (Eq.symm ?_)
  rw [Functor.LaxMonoidal.comp_ε, ε_onEnd, ε_onEnd, eqToHom_map]
  exact eqToHom_trans _ _

theorem μ_onEnd_comp (f g : x ⟶ x) :
    HEq (μ (onEnd (Φ ≫ Ψ) x h'') f g) (μ (onEnd Φ x h ⋙ onEnd Ψ x' h') f g) := by
  subst h h'
  refine heq_of_eq (Eq.symm ?_)
  rw [Functor.LaxMonoidal.comp_μ, μ_onEnd, μ_onEnd, eqToHom_map]
  exact eqToHom_trans _ _

/-- A strict functor respects the central actions. -/
theorem centralLeft_comp : (D.centralLeft x ⋙ DrinfeldCenter.forget (x ⟶ x)) ⋙ onEnd Φ x h =
    Φ.endMap j ⋙ D'.centralLeft x' ⋙ DrinfeldCenter.forget (x' ⟶ x') := by
  subst h
  exact Φ.actLeft_comp_fn x

/-- A strict functor respects the central actions. -/
def centralLeftIso :
    CentralIso (D.centralLeft x) (D'.centralLeft x') (Φ.endMap j) (onEnd Φ x h) where
  iso := eqToIso (centralLeft_comp Φ x h)
  isMonoidal := by
    refine NatTrans.isMonoidal_of_tensor _ fun X Y => ?_
    have h₁ := D.μ_centralLeft x X Y
    have h₂ := D'.μ_centralLeft x' ((Φ.endMap j).obj X) ((Φ.endMap j).obj Y)
    rw [Functor.LaxMonoidal.comp_μ (D.centralLeft x ⋙ DrinfeldCenter.forget (x ⟶ x)), h₁,
      Functor.LaxMonoidal.comp_μ (Φ.endMap j), h₂]
    have h₃ : μ (Φ.endMap j) X Y = eqToHom (LinearGrayCat.Functor.endMap_comp Φ j X Y).symm := rfl
    have h₄ := μ_onEnd Φ x h ((D.actLeft x).obj X) ((D.actLeft x).obj Y)
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, tensorHom_eqToHom, h₃]
    refine (congrArg (· ≫ _) (congrArg₂ (· ≫ ·) h₄
      (eqToHom_map (onEnd Φ x h) (D.actLeft_comp x X Y).symm))).trans ?_
    exact eqToHom_chain (C := x' ⟶ x') _ _ _ _ _ _
  halfBraiding a X := by
    have e : (eqToIso (centralLeft_comp Φ x h)).hom.app a = eqToHom (Functor.congr_obj
        (centralLeft_comp Φ x h) a) := by
      rw [eqToIso.hom, eqToHom_app]
    rw [e, MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight]
    refine (chain_aux (μ_onEnd Φ x h ((D.actLeft x).obj a) X)
      (δ_onEnd Φ x h X ((D.actLeft x).obj a))).trans (eq_of_cell ?_)
    refine (cell_eqToHom_comp _ _).trans ((cell_comp_eqToHom
      ((onEnd Φ x h).map (D.swapLeft a X).hom) _).trans ((cell_onEnd Φ x h _).trans ?_))
    refine Eq.trans ?_ (cell_eqToHom_comp _ _).symm
    refine (congrArg (mapCell _) (cell_swapLeft_hom D a X)).trans ((mapCell_crossInv Φ _ _).trans
      (Eq.trans ?_ (cell_swapLeft_hom D' _ _).symm))
    exact congrArg₂ (crossInv D') (arr_castEnd h _).symm (arr_endMap Φ a).symm

theorem centralLeftIso_app (a : D.EndUnit j) : (centralLeftIso Φ x h).iso.hom.app a =
    eqToHom (Functor.congr_obj (centralLeft_comp Φ x h) a) :=
  eqToHom_app (centralLeft_comp Φ x h) _

theorem centralLeftIso_comp (a : D.EndUnit j) :
    HEq ((centralLeftIso (Φ ≫ Ψ) x h'').iso.hom.app a)
      (((centralLeftIso Φ x h).trans (centralLeftIso Ψ x' h')).iso.hom.app a) := by
  subst h h'
  rw [CentralIso.trans_app, centralLeftIso_app, centralLeftIso_app, centralLeftIso_app, eqToHom_map,
    eqToHom_trans]
  exact heq_of_eqToHom rfl rfl rfl

/-- A strict functor respects the central actions. -/
theorem centralRight_comp : (D.centralRight x ⋙ DrinfeldCenter.forget (x ⟶ x)) ⋙ onEnd Φ x h =
    Φ.endMap i ⋙ D'.centralRight x' ⋙ DrinfeldCenter.forget (x' ⟶ x') := by
  subst h
  exact Φ.actRight_comp_fn x

/-- A strict functor respects the central actions. -/
def centralRightIso :
    CentralIso (D.centralRight x) (D'.centralRight x') (Φ.endMap i) (onEnd Φ x h) where
  iso := eqToIso (centralRight_comp Φ x h)
  isMonoidal := by
    refine NatTrans.isMonoidal_of_tensor _ fun X Y => ?_
    have h₁ := D.μ_centralRight x X Y
    have h₂ := D'.μ_centralRight x' ((Φ.endMap i).obj X) ((Φ.endMap i).obj Y)
    rw [Functor.LaxMonoidal.comp_μ (D.centralRight x ⋙ DrinfeldCenter.forget (x ⟶ x)), h₁,
      Functor.LaxMonoidal.comp_μ (Φ.endMap i), h₂]
    have h₃ : μ (Φ.endMap i) X Y = eqToHom (LinearGrayCat.Functor.endMap_comp Φ i X Y).symm := rfl
    have h₄ := μ_onEnd Φ x h ((D.actRight x).obj X) ((D.actRight x).obj Y)
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, tensorHom_eqToHom, h₃]
    refine (congrArg (· ≫ _) (congrArg₂ (· ≫ ·) h₄
      (eqToHom_map (onEnd Φ x h) (D.actRight_comp x X Y).symm))).trans ?_
    exact eqToHom_chain (C := x' ⟶ x') _ _ _ _ _ _
  halfBraiding a X := by
    have e : (eqToIso (centralRight_comp Φ x h)).hom.app a = eqToHom (Functor.congr_obj
        (centralRight_comp Φ x h) a) := by
      rw [eqToIso.hom, eqToHom_app]
    rw [e, MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight]
    refine (chain_aux (μ_onEnd Φ x h ((D.actRight x).obj a) X)
      (δ_onEnd Φ x h X ((D.actRight x).obj a))).trans (eq_of_cell ?_)
    refine (cell_eqToHom_comp _ _).trans ((cell_comp_eqToHom
      ((onEnd Φ x h).map (D.swapRight a X).hom) _).trans ((cell_onEnd Φ x h _).trans ?_))
    refine Eq.trans ?_ (cell_eqToHom_comp _ _).symm
    refine (congrArg (mapCell _) (cell_swapRight_hom D a X)).trans ((mapCell_cross Φ _ _).trans
      (Eq.trans ?_ (cell_swapRight_hom D' _ _).symm))
    exact congrArg₂ (cross D') (arr_endMap Φ a).symm (arr_castEnd h _).symm

theorem centralRightIso_app (a : D.EndUnit i) : (centralRightIso Φ x h).iso.hom.app a =
    eqToHom (Functor.congr_obj (centralRight_comp Φ x h) a) :=
  eqToHom_app (centralRight_comp Φ x h) _

theorem centralRightIso_comp (a : D.EndUnit i) :
    HEq ((centralRightIso (Φ ≫ Ψ) x h'').iso.hom.app a)
      (((centralRightIso Φ x h).trans (centralRightIso Ψ x' h')).iso.hom.app a) := by
  subst h h'
  rw [CentralIso.trans_app, centralRightIso_app, centralRightIso_app, centralRightIso_app,
    eqToHom_map, eqToHom_trans]
  exact heq_of_eqToHom rfl rfl rfl

end

/-! ### The endomorphisms of a 1-morphism -/

/-- The 1-morphisms of the Morita 4-category: diagrams of the shape `0 ≤ 1` with a chosen 1-morphism
from `0` to `1`. -/
structure PointedArrow (k : Type 1) [Field k] where
  /-- The linear Gray category. -/
  toGrayCat : LinearGrayCat.{1, 1} k (Fin 2)
  /-- It is a diagram. -/
  isMoritaDiagram : IsMoritaDiagram (· ≤ ·) toGrayCat
  /-- The 1-morphism. -/
  point : toGrayCat.hom 0 1

namespace PointedArrow

variable {k : Type 1} [Field k]

/-- Equivalences of diagrams that respect the chosen 1-morphisms. -/
structure Hom (X Y : PointedArrow k) where
  /-- The functor. -/
  functor : X.toGrayCat ⟶ Y.toGrayCat
  /-- It is an equivalence. -/
  isWeakEquivalence : LinearGrayCat.Functor.IsWeakEquivalence functor
  /-- It respects the chosen 1-morphisms. -/
  obj_point : functor.obj 0 1 X.point = Y.point

instance : Category (PointedArrow k) where
  Hom := Hom
  id X := ⟨𝟙 X.toGrayCat, LinearGrayCat.Functor.isWeakEquivalence_id _, rfl⟩
  comp f g := ⟨f.functor ≫ g.functor, f.isWeakEquivalence.comp g.isWeakEquivalence,
    (congrArg (g.functor.obj 0 1) f.obj_point).trans g.obj_point⟩

/-- The endomorphisms of 1-morphisms are multifusion categories. -/
theorem isMultifusion (X : PointedArrow k) {i j : Fin 2} (x : X.toGrayCat.hom i j) :
    IsMultifusion k (x ⟶ x) :=
  isMultifusion_end (X.isMoritaDiagram.isFiniteSemisimple _ _)
    fun f => X.isMoritaDiagram.hasAdjoints f

end PointedArrow

variable (k : Type 1) [Field k]

/-- The endomorphisms of a 1-morphism of the Morita 4-category, with the central actions of the
endomorphisms of the units of its ends. The unit of `1` acts from the left, as the source `B₁` of a
central multifusion category `B₁ ↛ B₂` does, and the unit of `0` from the right. -/
def endArrow : PointedArrow k ⥤ CentralMultifusion k where
  obj X :=
    { source := .ofEndUnit X.toGrayCat 1 (X.isMultifusion _)
      target := .ofEndUnit X.toGrayCat 0 (X.isMultifusion _)
      carrier := X.point ⟶ X.point
      isMultifusion := X.isMultifusion _
      ofSource := X.toGrayCat.centralLeft X.point
      braided_ofSource := X.toGrayCat.centralLeftBraided X.point
      linear_ofSource := X.toGrayCat.linear_centralLeft X.point
      ofTarget := X.toGrayCat.centralRight X.point
      braided_ofTarget :=
        { toMonoidal := X.toGrayCat.centralRightMonoidal X.point
          braided := X.toGrayCat.centralRight_braided X.point }
      linear_ofTarget := X.toGrayCat.linear_centralRight X.point
      centralize := X.toGrayCat.centralize_centralLeft_centralRight X.point }
  map Φ :=
    { source := onEndUnit Φ.isWeakEquivalence _ _
      target := onEndUnit Φ.isWeakEquivalence _ _
      functor := onEnd Φ.functor _ Φ.obj_point
      monoidal := inferInstanceAs (onEnd Φ.functor _ Φ.obj_point).Monoidal
      additive := (linear_onEnd Φ.functor _ Φ.obj_point).1
      linear := (linear_onEnd Φ.functor _ Φ.obj_point).2
      isEquivalence := isEquivalence_onEnd Φ.functor _ Φ.obj_point Φ.isWeakEquivalence
      ofSource := centralLeftIso Φ.functor _ Φ.obj_point
      ofTarget := (centralRightIso Φ.functor _ Φ.obj_point :) }
  map_id X := CentralMultifusion.Hom.ext' (onEndUnit_id _) (onEndUnit_id _) rfl HEq.rfl
    (fun _ _ => HEq.rfl)
    (fun a => heq_of_eq ((centralLeftIso_app (𝟙 X.toGrayCat) X.point rfl a).trans
      (CentralIso.refl_app (F := X.toGrayCat.centralLeft X.point) a).symm))
    (fun a => heq_of_eq ((centralRightIso_app (𝟙 X.toGrayCat) X.point rfl a).trans
      (CentralIso.refl_app (F := X.toGrayCat.centralRight X.point) a).symm))
  map_comp Φ Ψ := CentralMultifusion.Hom.ext'
    (onEndUnit_comp Φ.isWeakEquivalence Ψ.isWeakEquivalence _ _ _)
    (onEndUnit_comp Φ.isWeakEquivalence Ψ.isWeakEquivalence _ _ _) (onEnd_comp _ _ _ _ _ _)
    (ε_onEnd_comp _ _ _ _ _ _) (fun _ _ => μ_onEnd_comp _ _ _ _ _ _ _ _)
    (fun _ => centralLeftIso_comp _ _ _ _ _ _ _) fun _ => centralRightIso_comp _ _ _ _ _ _ _

end FurtherNotions.MugerFibre
