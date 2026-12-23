import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.DualCurrying
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaDiagram
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central

/-!
# Diagrams of invertible 1-morphisms in the Morita 4-category

When a 1-morphism `y` of a linear Gray category has a dual whose coevaluation has an adjoint, all
composites with `y` are relative tensor products.  So the diagrams in the Morita 4-category with
1-morphisms between all objects are the linear Gray categories whose 1-morphisms are 2-faithful and
2-dominant.

## Main results

* `FurtherNotions.MugerFibre.isRelativeProduct_of_dual`: composites are relative tensor products.
* `FurtherNotions.MugerFibre.isMoritaDiagram_iff`: the diagrams with 1-morphisms between
  all objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat FurtherNotions.DualCurrying
open FurtherProofs FurtherProofs.Cells
open FurtherProofs.MultifusionClassification (arr castArr arr_castArr arr_comp_eq
  leftArr_rightArr)

namespace FurtherNotions.MugerFibre

section

variable {B : Type*} [Bicategory B] {a b a' b' a₀ b₀ : B}

/-- A 2-morphism may be given new names of its ends. -/
theorem exists_cell_of_arr {f g : a ⟶ b} {f₀ g₀ : a₀ ⟶ b₀} (hf : arr f = arr f₀)
    (hg : arr g = arr g₀) (η : f ⟶ g) : ∃ κ : f₀ ⟶ g₀, cell κ = cell η := by
  cases hf; cases hg; exact ⟨η, rfl⟩

/-- 2-morphisms that can be composed up to the names of their ends have a composite. -/
theorem exists_cell_mul {f g : a ⟶ b} {g' h : a' ⟶ b'} {f₀ h₀ : a₀ ⟶ b₀} (hf : arr f = arr f₀)
    (hg : arr g = arr g') (hh : arr h = arr h₀) (η : f ⟶ g) (θ : g' ⟶ h) :
    ∃ κ : f₀ ⟶ h₀, cell κ = cell η * cell θ := by
  cases hf; cases hg; cases hh; exact ⟨η ≫ θ, cell_comp η θ⟩

/-- What depends on a 1-morphism with its ends does not depend on their names. -/
theorem congr_of_arr {α : Sort*} (F : ∀ {a b : B}, (a ⟶ b) → α) {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : arr f = arr f') : F f = F f' := by
  cases h; rfl

end

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

section

variable {x : D.hom j l} {y : D.hom l j} {ev : D.tensor y x ⟶ D.unit l}
  {coev : D.unit j ⟶ D.tensor x y} {a : D.hom i j} {n : D.tensor x y ⟶ D.unit j}

/-- An endomorphism `d` of `x` has a universal 2-morphism `ρ ⊗ x ⟶ d` from an endomorphism `ρ` of
the unit. -/
theorem exists_coinduced (h : ArrowClasses.IsDual ev coev) (A : coev ⊣ n) (d : x ⟶ x) :
    ∃ ε : (D.actRight x).obj ((coev ≫ ((D.right y).map x x).obj d) ≫ n) ⟶ d,
      left coev (tensorRight D y (cell ε)) =
        crossInv D ((coev ≫ ((D.right y).map x x).obj d) ≫ n) coev *
          left (coev ≫ ((D.right y).map x x).obj d) (cell A.counit) := by
  have := full_curry (a := D.unit j) (d := x) h
  let p := coev ≫ ((D.right y).map x x).obj d
  let ρ : D.EndUnit j := p ≫ n
  let f := castArr ((D.actRight x).obj ρ) (D.unit_tensor x).symm rfl
  let g := castArr d (D.unit_tensor x).symm rfl
  have h₁ : arr (((D.left (D.unit j)).map _ _).obj coev ≫
      ((D.right (D.tensor x y)).map _ _).obj ρ) = arr ((curry coev (D.unit j) x).obj f) := by
    simp [arr_curry, f]
  have h₂ : arr (((D.right (D.unit j)).map _ _).obj ρ ≫ ((D.left (D.unit j)).map _ _).obj coev) =
      arr (ρ ≫ coev) := by
    simp
  have h₃ : arr p = arr ((curry coev (D.unit j) x).obj g) := by
    simp [arr_curry, p, g]
  obtain ⟨t, ht⟩ := exists_cell_mul h₁ h₂ h₃ (D.interchange ρ coev).inv
    ((α_ p n coev).hom ≫ p ◁ A.counit ≫ (ρ_ p).hom)
  obtain ⟨ε₁, rfl⟩ := (curry coev (D.unit j) x).map_surjective t
  obtain ⟨ε, hε⟩ := exists_cell_of_arr (f₀ := (D.actRight x).obj ρ) (g₀ := d) (arr_castArr _ _ _)
    (arr_castArr _ _ _) ε₁
  refine ⟨ε, ?_⟩
  rw [cell_curry, cell_comp, cell_comp, cell_associator_hom, cell_rightUnitor_hom, one_mul,
    mul_one, ← left_cell] at ht
  have h₄ : left (((D.left (D.unit j)).map _ _).obj coev) = left coev :=
    congr_of_arr (fun f => left f) (by simp)
  rw [hε, ← h₄, ht]
  rfl

/-- The 2-morphisms from `c ⊗ x` to `a ⊗ d` are those from `c` to the product of `a` with the
coinduced endomorphism. -/
theorem bijective_coinduced (h : ArrowClasses.IsDual ev coev) (A : coev ⊣ n) (d : x ⟶ x)
    {ε : (D.actRight x).obj ((coev ≫ ((D.right y).map x x).obj d) ≫ n) ⟶ d}
    (hε : left coev (tensorRight D y (cell ε)) =
      crossInv D ((coev ≫ ((D.right y).map x x).obj d) ≫ n) coev *
        left (coev ≫ ((D.right y).map x x).obj d) (cell A.counit)) (c : a ⟶ a) :
    Function.Bijective fun φ : c ⟶ (D.actLeft a).obj ((coev ≫ ((D.right y).map x x).obj d) ≫ n) =>
      ((D.right x).map a a).map φ ≫ eqToHom (D.act_middle a x _) ≫
        ((D.left a).map x x).map ε := by
  let p := coev ≫ ((D.right y).map x x).obj d
  let ρ : D.EndUnit j := p ≫ n
  let q := ((D.left a).map _ _).obj coev
  let m := ((D.left a).map _ _).obj n
  let P := ((D.left a).map _ _).obj p
  let adj : q ⊣ m := MultifusionClassification.mapAdjunction (D.left a) A
  let c₀ := castArr c (D.tensor_unit a).symm (D.tensor_unit a).symm
  have := faithful_curry (a := a) (d := D.tensor a x) h
  let M (φ : c ⟶ (D.actLeft a).obj ρ) := ((D.right x).map a a).map φ ≫
    eqToHom (D.act_middle a x ρ) ≫ ((D.left a).map x x).map ε
  have key (φ : c ⟶ (D.actLeft a).obj ρ) : cell ((curry coev a (D.tensor a x)).map (M φ)) =
      crossInv D c coev * (right q (cell φ) * left P (cell adj.counit)) := by
    have h₁ := crossInv_natural_left D φ coev
    have h₂ : cell adj.counit = tensorLeft D a (cell A.counit) := by
      simp only [adj, MultifusionClassification.mapAdjunction, cell_comp, cell_eqToHom, one_mul,
        mul_one]
      rfl
    have h₃ : left q (tensorLeft D a (tensorRight D y (cell ε))) =
        tensorLeft D a (left coev (tensorRight D y (cell ε))) :=
      (mapFun_left (D.left a) coev (((D.right y).map x x).map ε)).symm
    have h₄ : tensorLeft D a (left p (cell A.counit)) = left P (tensorLeft D a (cell A.counit)) :=
      mapFun_left (D.left a) p A.counit
    have h₅ : crossInv D (((D.left a).map _ _).obj ρ) coev =
        crossInv D ((D.actLeft a).obj ρ) coev :=
      congr_of_arr (fun f => crossInv D f coev) (by simp)
    rw [cell_curry, cell_comp, cell_comp, cell_eqToHom, one_mul, ← mapFun_cell (D.right x),
      ← mapFun_cell (D.left a), map_mul, ← tensorRight_tensor, ← tensorLeft_tensorRight, map_mul,
      h₃, hε, map_mul, tensorLeft_crossInv, h₅, h₄, ← mul_assoc, h₁, tensorRight_unit, mul_assoc,
      h₂]
  have hc : arr c = arr c₀ := (arr_castArr _ _ _).symm
  have hρ : arr ((D.actLeft a).obj ρ) = arr (P ≫ m) := by
    rw [← (D.left a).map_comp]
    simp [ρ]
  have hsymm (φ : c₀ ⟶ P ≫ m) : cell (adj.homEquiv₂.symm φ) =
      right q (cell φ) * left P (cell adj.counit) := by
    change cell (φ ▷ q ≫ (α_ _ _ _).hom ≫ P ◁ adj.counit ≫ (ρ_ _).hom) = _
    rw [cell_comp, cell_comp, cell_comp, cell_associator_hom, cell_rightUnitor_hom, one_mul,
      mul_one, right_cell, left_cell]
  constructor
  · intro φ φ' hφ
    obtain ⟨φ₀, h₀⟩ := exists_cell_of_arr hc hρ φ
    obtain ⟨φ₀', h₀'⟩ := exists_cell_of_arr hc hρ φ'
    have h₁ := (key φ).symm.trans ((congrArg (fun t => cell ((curry coev a _).map t)) hφ).trans
      (key φ'))
    have h₂ := congrArg (cross D c coev * ·) h₁
    simp only [← mul_assoc, cross_mul_crossInv, one_mul] at h₂
    rw [← h₀, ← h₀', ← hsymm, ← hsymm] at h₂
    have h₃ := adj.homEquiv₂.symm.injective (cell_injective h₂)
    exact cell_injective (by rw [← h₀, ← h₀', h₃])
  · intro Y
    have h₁ : arr (((D.right (D.unit j)).map _ _).obj c ≫ ((D.left a).map _ _).obj coev) =
        arr (c₀ ≫ q) := by
      simp [c₀, q]
    have h₂ : arr (((D.left a).map _ _).obj coev ≫ ((D.right (D.tensor x y)).map _ _).obj c) =
        arr ((curry coev a (D.tensor a x)).obj (((D.right x).map a a).obj c)) := by
      simp [arr_curry]
    have h₃ : arr ((curry coev a (D.tensor a x)).obj (((D.left a).map x x).obj d)) = arr P := by
      rw [arr_curry, show P = _ from (D.left a).map_comp _ _]
      simp [leftArr_rightArr]
    obtain ⟨β, hβ⟩ := exists_cell_mul h₁ h₂ h₃ (D.interchange c coev).hom
      ((curry coev a (D.tensor a x)).map Y)
    obtain ⟨φ, hφ⟩ := exists_cell_of_arr hc.symm hρ.symm (adj.homEquiv₂ β)
    refine ⟨φ, (curry coev a (D.tensor a x)).map_injective (cell_injective ?_)⟩
    refine (key φ).trans ?_
    rw [hφ, ← hsymm, Equiv.symm_apply_apply, hβ, ← mul_assoc]
    exact (congrArg (· * _) (crossInv_mul_cross D c coev)).trans (one_mul _)

/-- The 2-morphisms from `c ⊗ x` to `a ⊗ d` are those from `c` to the product of `a` with `R d`, for
a right adjoint `R` of the action on `x`. -/
theorem bijective_of_adjunction (h : ArrowClasses.IsDual ev coev) (A : coev ⊣ n)
    {R : (x ⟶ x) ⥤ D.EndUnit j} (B : D.actRight x ⊣ R) (c : a ⟶ a) (d : x ⟶ x) :
    Function.Bijective fun φ : c ⟶ (D.actLeft a).obj (R.obj d) =>
      ((D.right x).map a a).map φ ≫ eqToHom (D.act_middle a x (R.obj d)) ≫
        ((D.left a).map x x).map (B.counit.app d) := by
  obtain ⟨ε, hε⟩ := exists_coinduced h A d
  let ρ : D.EndUnit j := (coev ≫ ((D.right y).map x x).obj d) ≫ n
  have hu (z : D.EndUnit j) := bijective_coinduced (a := D.unit j) h A d hε z
  have hcell {i : ι} {a : D.hom i j} {c : a ⟶ a} {z : D.EndUnit j} (φ : c ⟶ (D.actLeft a).obj z)
      (ψ : (D.actRight x).obj z ⟶ d) : cell (((D.right x).map a a).map φ ≫
        eqToHom (D.act_middle a x z) ≫ ((D.left a).map x x).map ψ) =
          tensorRight D x (cell φ) * tensorLeft D a (cell ψ) := by
    rw [cell_comp, cell_comp, cell_eqToHom, one_mul]
    rfl
  have hl (z : D.EndUnit j) : arr ((D.actLeft (D.unit j)).obj z) = arr z := by simp
  have hinj {z : D.EndUnit j} {m m' : z ⟶ ρ}
      (H : (D.actRight x).map m ≫ ε = (D.actRight x).map m' ≫ ε) : m = m' := by
    obtain ⟨φ, hφ⟩ := exists_cell_of_arr rfl (hl ρ).symm m
    obtain ⟨φ', hφ'⟩ := exists_cell_of_arr rfl (hl ρ).symm m'
    have h₁ : φ = φ' := (hu z).1 (cell_injective (by
      refine (hcell φ ε).trans (.trans ?_ (hcell φ' ε).symm)
      rw [hφ, hφ', tensorLeft_unit, ← cell_actRight, ← cell_actRight, ← cell_comp, ← cell_comp, H]))
    exact cell_injective (by rw [← hφ, ← hφ', h₁])
  obtain ⟨e, he⟩ : ∃ e : R.obj d ⟶ ρ, (D.actRight x).map e ≫ ε = B.counit.app d := by
    have h₁ : arr ((D.actRight x).obj (R.obj d)) =
        arr (((D.right x).map _ _).obj (R.obj d)) := by simp
    have h₂ : arr d = arr (((D.left (D.unit j)).map x x).obj d) := by simp
    obtain ⟨ψ, hψ⟩ := exists_cell_of_arr (f := (D.actRight x).obj (R.obj d)) h₁ h₂
      (B.counit.app d)
    obtain ⟨φ, rfl⟩ := (hu (R.obj d)).2 ψ
    obtain ⟨e, he⟩ := exists_cell_of_arr rfl (hl ρ) φ
    refine ⟨e, cell_injective ((cell_comp _ _).trans (.trans ?_ hψ))⟩
    rw [cell_actRight, he]
    refine .trans ?_ (hcell φ ε).symm
    rw [tensorLeft_unit]
  have : IsIso e := by
    let e' : ρ ⟶ R.obj d := B.homEquiv _ _ ε
    have he' : (D.actRight x).map e' ≫ B.counit.app d = ε :=
      (B.homEquiv_counit _ _ _).symm.trans ((B.homEquiv _ _).symm_apply_apply ε)
    refine ⟨e', (B.homEquiv _ _).symm.injective ?_, hinj ?_⟩
    · rw [B.homEquiv_counit, B.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
        he', he, CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [CategoryTheory.Functor.map_comp, Category.assoc, he, he', CategoryTheory.Functor.map_id,
        Category.id_comp]
  have hM (φ : c ⟶ (D.actLeft a).obj (R.obj d)) : ((D.right x).map a a).map φ ≫
      eqToHom (D.act_middle a x (R.obj d)) ≫ ((D.left a).map x x).map (B.counit.app d) =
        ((D.right x).map a a).map (φ ≫ (D.actLeft a).map e) ≫ eqToHom (D.act_middle a x ρ) ≫
          ((D.left a).map x x).map ε := by
    refine cell_injective ((hcell φ _).trans (.trans ?_ (hcell _ ε).symm))
    rw [← he, cell_comp, cell_comp, cell_actRight, cell_actLeft, map_mul, map_mul, mul_assoc,
      tensorLeft_tensorRight]
  have hb := bijective_coinduced (a := a) h A d hε c
  refine ⟨fun φ φ' H => ?_, fun Y => ?_⟩
  · exact (cancel_mono ((D.actLeft a).map e)).1 (hb.1 ((hM φ).symm.trans (H.trans (hM φ'))))
  · obtain ⟨ψ, rfl⟩ := hb.2 Y
    exact ⟨ψ ≫ inv ((D.actLeft a).map e), (hM _).trans (by rw [Category.assoc, IsIso.inv_hom_id,
      Category.comp_id])⟩

open ArrowClasses (cls cls_comp map_cls cls_eq_iff) in
/-- If `x ⊗ y` is a condensate of the unit, then every endomorphism of `a ⊗ x` is a retract of a
product of endomorphisms of `a` and of `x`. -/
theorem exists_retract_product (h : ArrowClasses.IsDual ev coev) {u : D.tensor x y ⟶ D.unit j}
    {v : D.unit j ⟶ D.tensor x y} {s : 𝟙 _ ⟶ u ≫ v} {r : u ≫ v ⟶ 𝟙 _} (hsr : s ≫ r = 𝟙 _)
    (f : D.tensor a x ⟶ D.tensor a x) : ∃ (c : a ⟶ a) (d : x ⟶ x),
      Nonempty (Retract f (((D.right x).map a a).obj c ≫ ((D.left a).map x x).obj d)) := by
  let m := (curry coev a (D.tensor a x)).obj f
  let u' := castArr (((D.left a).map _ _).obj u) (D.tensor_assoc a x y).symm (D.tensor_unit a)
  let v' := castArr (((D.left a).map _ _).obj v) (D.tensor_unit a) (D.tensor_assoc a x y).symm
  have hu : arr u' = arr (((D.left a).map _ _).obj u) := arr_castArr _ _ _
  have hv : arr v' = arr (((D.left a).map _ _).obj v) := arr_castArr _ _ _
  have h₁ : arr (((D.left a).map _ _).obj (𝟙 (D.tensor x y))) =
      arr (𝟙 (D.tensor (D.tensor a x) y)) := by simp [D.tensor_assoc]
  have h₂ : arr (((D.left a).map _ _).obj (u ≫ v)) = arr (u' ≫ v') := by
    rw [(D.left a).map_comp, arr_comp_eq, arr_comp_eq, hu, hv]
  obtain ⟨s', hs⟩ := exists_cell_of_arr h₁ h₂ (((D.left a).map _ _).map s)
  obtain ⟨r', hr⟩ := exists_cell_of_arr h₂ h₁ (((D.left a).map _ _).map r)
  have hsr' : s' ≫ r' = 𝟙 _ := cell_injective (by
    rw [cell_comp, hs, hr, ← cell_comp, ← CategoryTheory.Functor.map_comp, hsr,
      CategoryTheory.Functor.map_id, cell_id, cell_id])
  have R : Retract m (m ≫ u' ≫ v') :=
    ⟨(ρ_ m).inv ≫ m ◁ s', m ◁ r' ≫ (ρ_ m).hom, by
      rw [Category.assoc, ← whiskerLeft_comp_assoc, hsr', whiskerLeft_id, Category.id_comp,
        Iso.inv_hom_id]⟩
  let d := castArr ((uncurry ev (D.unit j) x).obj v) (D.unit_tensor x) rfl
  have e : Nonempty ((uncurry ev a (D.tensor a x)).obj (m ≫ u' ≫ v') ≅
      ((D.right x).map a a).obj (m ≫ u') ≫ ((D.left a).map x x).obj d) := by
    have hd : cls d = ArrowClasses.tensorRight D x (cls v) * ArrowClasses.tensorLeft D x (cls ev) :=
      (congr_of_arr (fun f => cls f) (arr_castArr _ _ _)).trans (cls_uncurry ev _ x v)
    have hv' : cls v' = ArrowClasses.tensorLeft D a (cls v) := congr_of_arr (fun f => cls f) hv
    rw [← cls_eq_iff, cls_uncurry]
    simp only [cls_comp, ← map_cls, hd, hv', map_mul, mul_assoc, ArrowClasses.tensorLeft_tensor,
      ArrowClasses.tensorLeft_tensorRight]
  obtain ⟨e₀⟩ := nonempty_uncurry_curry h f
  exact ⟨m ≫ u', d, ⟨(Retract.ofIso e₀.symm).trans ((R.map _).trans (Retract.ofIso e.some))⟩⟩

end

/-- **Composites are relative tensor products** when the second factor `y` has a dual `y'` whose
coevaluation has a right adjoint and `y ⊗ y'` is a condensate of the unit. -/
theorem isRelativeProduct_of_dual {y : D.hom j l} {y' : D.hom l j} (h : D.IsDualPair y y')
    (hadj : ∀ f : D.unit j ⟶ D.tensor y y', HasAdjoints f)
    (hy : ∃ (u : D.tensor y y' ⟶ D.unit j) (v : D.unit j ⟶ D.tensor y y') (s : 𝟙 _ ⟶ u ≫ v)
      (r : u ≫ v ⟶ 𝟙 _), s ≫ r = 𝟙 _) (x : D.hom i j) : IsRelativeProduct D x y := by
  obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 h
  obtain ⟨⟨n, ⟨A⟩⟩, -⟩ := hadj coev
  obtain ⟨u, v, s, r, hsr⟩ := hy
  exact ⟨exists_retract_product h hsr, bijective_of_adjunction h A⟩

open FurtherNotions.WittBimodule TensorCat GrayCategories in
/-- **The 4-groupoid of objects of the Morita 4-category**: the diagrams with 1-morphisms between
all objects are the linear Gray categories whose 1-morphisms are 2-faithful and 2-dominant. -/
theorem isMoritaDiagram_iff :
    IsMoritaDiagram (fun _ _ => True) D ↔ IsMoritaSimplex D := by
  have hB (hss : ∀ {i j : ι} (x y : D.hom i j), Linear.IsFiniteSemisimple k (x ⟶ y))
      (hadj : ∀ {i j : ι} {x y : D.hom i j} (f : x ⟶ y), HasAdjoints f) (i : ι) :
      IsMultifusion k (D.EndUnit i) :=
    isMultifusion_end (hss (D.unit i) (D.unit i)) fun f => hadj f
  have hc (hss : ∀ {i j : ι} (x y : D.hom i j), Linear.IsFiniteSemisimple k (x ⟶ y)) {i j : ι}
      {x y : D.hom i j} (h : (D.hom i j).IsCondensate (fun _ : PUnit.{1} => x) y) :
      ∃ (f : y ⟶ x) (g : x ⟶ y) (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y), s ≫ r = 𝟙 (𝟙 y) := by
    have := (hss y x).1
    have := (hss x y).1
    exact ShortProofs.WeakEquivalence.isCondensate_const_iff.1 h
  constructor
  · intro h
    have hB := hB h.isFiniteSemisimple h.hasAdjoints
    have hc {i j : ι} (x y : D.hom i j) := hc h.isFiniteSemisimple (h.generates x y)
    refine ⟨fun i => h.generates (D.unit i), fun i j => (h.nonempty_iff i j).2 trivial,
      h.isFiniteSemisimple, h.hasAdjoints, h.hasDuals trivial, fun {i j} x => ?_, fun {i j} x => ?_⟩
    all_goals obtain ⟨y⟩ := (h.nonempty_iff j i).2 trivial
    · exact centralLeft_of_condensates (y := y) (hB j) (hc _ _) (hc _ _)
    · exact centralLeft_of_condensates (D := reverse D) (i := j) (j := i) (x := x) (y := y) (hB i)
        (hc (i := j) (j := j) _ _) (hc (i := i) (j := i) _ _)
  · intro h
    refine ⟨fun i j => ⟨fun _ => trivial, fun _ => h.nonempty i j⟩, fun {i j} x => ?_,
      h.isFiniteSemisimple, h.hasAdjoints, fun _ => h.hasDuals, fun {i j l} x y => ?_⟩
    · -- `x' = x' ⊗ 1` is a condensate of `x' ⊗ y ⊗ x`, and this one of `1 ⊗ x = x`
      obtain ⟨-, y, hyx⟩ := h.hasDuals x
      obtain ⟨_, hf, -⟩ := h.two_dominant y
      obtain ⟨f, g, s, r, hsr⟩ := exists_condensation_unit (hB h.isFiniteSemisimple h.hasAdjoints j)
        hyx (fun f => h.hasAdjoints f) fun e he => hf.map_injective
          (DrinfeldCenter.hom_ext (he.trans (CategoryTheory.Functor.map_zero _ _ _).symm))
      refine Generates.trans (p := fun x' : D.hom i j => D.tensor x' (D.tensor y x)) (fun x' => ?_)
        fun x' => ?_
      · have h₁ : (D.hom j j).IsCondensate (fun _ : PUnit.{1} => D.tensor y x) (D.unit j) :=
          ⟨1, fun _ => ⟨⟩, fun _ => f, fun _ => g, fun _ => s, fun _ => r, by simpa using hsr⟩
        have h₂ := h₁.map (D.left x')
        rw [D.tensor_unit] at h₂
        obtain ⟨n, _, h₂⟩ := h₂
        exact ⟨n, fun _ => x', h₂⟩
      · have h₁ := (h.generates_unit i (D.tensor x' y)).map (D.right x)
        rwa [D.unit_tensor, D.tensor_assoc] at h₁
    · obtain ⟨⟨y', hy⟩, -⟩ := h.hasDuals y
      exact isRelativeProduct_of_dual hy (fun f => h.hasAdjoints f)
        (hc h.isFiniteSemisimple (h.generates_unit j (D.tensor y y'))) x

end FurtherNotions.MugerFibre
