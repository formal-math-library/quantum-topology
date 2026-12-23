/-
Scalars at a coupon, and the scalar of a 1-handle with a small circle.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.UnitScalars
import Canon.Lemmas.FurtherNotions.KirbyPlug.TwoCoupons
import Canon.Lemmas.FurtherNotions.KirbyPlug.Used

/-!
# Scalars at a coupon

An endomorphism of the unit object of a ribbon category acts on all morphisms
(`FurtherTheory.UnitScalars.act`).  When it acts on the colour of one coupon of a ribbon diagram, it
acts on the value.

A 1-handle that is put in with a small circle through it is such a scalar.

## Main definitions

* `FurtherNotions.KirbyPlug.handleScalar j`: the handle `j` with a small circle through it.

## Main results

* `FurtherNotions.KirbyPlug.presentedVal_act`: scalars at a coupon.
* `FurtherNotions.KirbyPlug.contract_act_comp_map`: a new handle with a small circle changes nothing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DefectTQFT.RT FurtherTheory.UnitScalars

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

section Coupon

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D D' : Diagram A B} {w : unitSquare → ℝ × ℝ × ℝ} {X Y : V} {f g : X ⟶ Y}
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}

/-- A diagram with another colour at one coupon differs from the given one in this coupon alone. -/
theorem figure_withCoupon {c : Fin D.graph.coupons}
    (hD : D.figure.2 = insert (unitSquare.domRestrict (D.plaque c), Arrow.mk f) K)
    (hK : ∀ z ∈ K, z.1 ≠ unitSquare.domRestrict (D.plaque c))
    {h : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true} (hg : Arrow.mk h = Arrow.mk g) :
    (withCoupon D c h).figure =
      (D.figure.1, insert (unitSquare.domRestrict (D.plaque c), Arrow.mk g) K) := by
  refine Prod.ext rfl ((figure_snd_withCoupon D c h).trans ?_)
  rw [hD, image_insert_eq, recolourSquare_image_eq_self, recolourSquare, if_pos rfl, hg]
  intro z hz e
  obtain ⟨c', rfl⟩ : z ∈ D.figure.2 := hD ▸ mem_insert_of_mem _ hz
  exact hK _ hz (by rw [eq_of_range_plaque_eq D e])

/-- The colour of a coupon may be changed. -/
theorem exists_figure_eq (hD : D.figure.2 = insert (w, Arrow.mk f) K) (hK : ∀ z ∈ K, z.1 ≠ w)
    (g : X ⟶ Y) : ∃ E : Diagram A B, E.figure = (D.figure.1, insert (w, Arrow.mk g) K) := by
  obtain ⟨c, hc⟩ : (w, Arrow.mk f) ∈ D.figure.2 := hD ▸ mem_insert _ _
  obtain ⟨rfl, e⟩ := Prod.mk.inj hc
  obtain ⟨h, hg⟩ := exists_mk_eq e g
  exact ⟨_, figure_withCoupon hD hK hg⟩

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred) (a : 𝟙_ V ⟶ 𝟙_ V)

variable (D) in
/-- A scalar at the colour of one coupon is a scalar at the value of the diagram. -/
theorem presentedVal_withCoupon_act {c : Fin D.graph.coupons}
    (f : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true) :
    (withCoupon D c (act a _ ≫ f)).presentedVal hθ hA hB =
      act a _ ≫ (withCoupon D c f).presentedVal hθ hA hB := by
  let := commRing (C := V)
  let := linear (C := V)
  have := monoidalLinear (C := V)
  have h := sum_smul_presentedVal_withCoupon_eq_zero D hθ hA hB (k := End (𝟙_ V)) (c := c)
    (g := fun b : Bool => if b then act a _ ≫ f else f)
    (t := fun b => if b then 1 else -(a : End (𝟙_ V))) (by
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, one_smul, neg_smul]
      exact add_neg_cancel _)
  rw [Fintype.sum_bool] at h
  simp only [if_true, Bool.false_eq_true, if_false, one_smul, neg_smul] at h
  exact add_neg_eq_zero.1 h

/-- **Scalars at a coupon.**  A scalar that acts on the colour of one coupon acts on the value. -/
theorem presentedVal_act (h₁ : D'.figure.1 = D.figure.1)
    (hD : D.figure.2 = insert (w, Arrow.mk f) K)
    (hD' : D'.figure.2 = insert (w, Arrow.mk (act a X ≫ f)) K) (hK : ∀ z ∈ K, z.1 ≠ w) :
    D'.presentedVal hθ hA hB = act a _ ≫ D.presentedVal hθ hA hB := by
  obtain ⟨c, hc⟩ : (w, Arrow.mk f) ∈ D.figure.2 := hD ▸ mem_insert _ _
  obtain ⟨rfl, e⟩ := Prod.mk.inj hc
  have he : Arrow.mk (act a _ ≫ D.colouring.coupon c) = Arrow.mk (act a X ≫ f) :=
    congrArg (fun x : Arrow V => Arrow.mk (act a x.left ≫ x.hom)) e
  have h₂ : (withCoupon D c (act a _ ≫ D.colouring.coupon c)).figure = D'.figure :=
    (figure_withCoupon hD hK he).trans (Prod.ext h₁.symm hD'.symm)
  have h₃ : (withCoupon D c (D.colouring.coupon c)).figure = D.figure :=
    (figure_withCoupon hD hK e).trans (Prod.ext rfl hD.symm)
  rw [← Diagram.presentedVal_eq_of_figure_eq hθ hA hB h₂, presentedVal_withCoupon_act,
    Diagram.presentedVal_eq_of_figure_eq hθ hA hB h₃]

end Coupon

section Handles

open Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {R : Rings θ} {N : ℕ}

/-- The scalar of the handle `j`: the handle is put in with a small circle through it. -/
def handleScalar (j : Fin N) : 𝟙_ (handles hθ R N).Obj ⟶ 𝟙_ (handles hθ R N).Obj :=
  used {j} (𝟙 (𝟙_ C))

/-- A handle with a small circle through it acts as an identity that is made with this handle. -/
theorem act_handleScalar (j : Fin N) (X : (handles hθ R N).Obj) :
    act (handleScalar j) X = used {j} (𝟙 X.base) := by
  rw [act, handleScalar, used_whiskerRight]
  refine (congrArg ((λ_ X).inv ≫ ·) (used_comp_incl _ _ _)).trans
    ((incl_comp_used _ _ _).trans (congrArg (used {j}) ?_))
  exact (congrArg ((λ_ X.base).inv ≫ ·) (congrArg (· ≫ (λ_ X.base).hom)
    (id_whiskerRight (𝟙_ C) X.base))).trans (by simp)

/-- A handle with a small circle beside a morphism is this morphism, made with this handle. -/
theorem act_handleScalar_comp (j : Fin N) {X Y : (handles hθ R N).Obj} (f : X.base ⟶ Y.base) :
    act (handleScalar j) X ≫ (incl f : X ⟶ Y) = used {j} f := by
  rw [act_handleScalar, used_comp_incl, Category.id_comp]

/-- A new handle with a small circle through it, beside a morphism without this handle. -/
theorem act_comp_map {X Y : C} (f : (⟨X⟩ : (handles hθ R N).Obj) ⟶ ⟨Y⟩) :
    act (handleScalar (Fin.last N)) (⟨X⟩ : (handles hθ R (N + 1)).Obj) ≫
      (toFooted hθ (handles hθ R N)).functor.map f =
        Footed.ofTop (X := (⟨⟨X⟩⟩ : Footed (handles hθ R N).rings)) (Y := ⟨⟨Y⟩⟩) f := by
  have e : Fin.castSucc ⁻¹' {Fin.last N} = (∅ : Set (Fin N)) := by
    ext j
    simp
  rw [act_handleScalar, used_of_mem _ (mem_singleton _), e, used_empty]
  exact (Footed.ofTop_comp_ofBase _ _).trans (congrArg Footed.ofTop (Category.id_comp _))

/-- **A new handle with a small circle** through it changes nothing. -/
theorem contract_act_comp_map {X Y : C} (f : (⟨X⟩ : (handles hθ R N).Obj) ⟶ ⟨Y⟩) :
    contract (act (handleScalar (Fin.last N)) (⟨X⟩ : (handles hθ R (N + 1)).Obj) ≫
      (toFooted hθ (handles hθ R N)).functor.map f) = contract f :=
  congrArg contract (act_comp_map f)

end Handles

end FurtherNotions.KirbyPlug

end
