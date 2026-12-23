import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.DeriveFintype

/-!
# A sifted category whose nerve is not sifted

Let `RightZeroBand` be the monoid `{1, x, y}` with `xy = y` and `yx = x`; splitting its idempotents
gives the indexing category of reflexive coequalisers. As a category with one object it is sifted,
but its nerve is not a sifted simplicial set: the monoid `Twist` is fibred in groupoids with group
`ℤ/2` over the square of the band, the diagonal lifts to it by tags `x ↦ 1`, `y ↦ 0`, and every
section has one tag on all non-units.

## Main results

* `FoundationalLemmas.SiftedCategory.exists_section_homotopy_of_isCofinal`: a lift along a cofinal
  map extends to a section up to a homotopy.
* `FoundationalLemmas.SiftedCategory.isRightFibration_nerveMap_of_existsUnique`: the nerve of a
  functor fibred in groupoids is a right fibration.
* `FoundationalLemmas.SiftedCategory.isSifted_rightZeroBand`: the band is a sifted category.
* `FoundationalLemmas.SiftedCategory.not_isSifted_nerve_rightZeroBand`: its nerve is not sifted.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace FoundationalLemmas.SiftedCategory

open InfinityCat

/-- A lift `l` of a cofinal map `p` along a right fibration comes, up to a homotopy, from a
section: there is a homotopy from the restriction of a section to `l`. -/
theorem exists_section_homotopy_of_isCofinal {S T X : SSet.{u}} {p : S ⟶ T} (hp : IsCofinal p)
    {q : X ⟶ T} (hq : IsRightFibration q) (l : S ⟶ X) (hl : l ≫ q = p) :
    ∃ k : T ⟶ X, k ≫ q = 𝟙 T ∧
      ∃ h : S ⊗ Δ[1] ⟶ X, ι₀ ≫ h = p ≫ k ∧ ι₁ ≫ h = l := by
  obtain ⟨g, -, ⟨H⟩⟩ := hp X q hq
  let w : (mapOver p q) _⦋0⦌ := ⟨fst _ _ ≫ l, by rw [Category.assoc, hl]⟩
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let c : (Δ[0] : SSet.{u}) ⟶ mapOver p q := SSet.yonedaEquiv.symm w
  let x : (mapOver p q) _⦋1⦌ :=
    SSet.yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ H.h)
  let k : T ⟶ X := lift (𝟙 T) (SSet.const pt) ≫ (g.app _ w).1
  have hk : k ≫ q = 𝟙 T := by
    rw [Category.assoc, (g.app _ w).2, Category.comp_id, lift_fst]
  have hc : (c.app (op ⦋0⦌) pt) = w := by
    have : pt = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by ext i; fin_cases i; rfl
    rw [this]
    exact (SSet.yonedaEquiv_comp _ c).symm.trans (by rw [Category.id_comp, Equiv.apply_symm_apply])
  have face : ∀ i : Fin 2, (mapOver p q).δ i x =
      SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ H.h) := fun i ↦
    yonedaEquiv_naturality _ _
  refine ⟨k, hk, x.1, ?_, ?_⟩
  · have e : stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) = c ≫ ι₀ := by
      ext : 1
      · rw [Category.assoc, lift_fst, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp, Category.assoc,
          ι₀_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const]
        exact SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)
    have hx : (mapOver p q).δ 1 x = (g ≫ mapOver.restrict p q).app _ w := by
      rw [face, ← Category.assoc, e, Category.assoc, H.h₀, SSet.yonedaEquiv_comp]
      exact congrArg _ (Equiv.apply_symm_apply _ _)
    have hx' := congrArg Subtype.val hx
    change (S ◁ stdSimplex.map (SimplexCategory.δ 1)) ≫ x.1 = (p ▷ _) ≫ (g.app _ w).1 at hx'
    have e₀ : (ι₀ : S ⟶ S ⊗ Δ[1]) =
        lift (𝟙 S) (SSet.const pt) ≫ (S ◁ stdSimplex.map (SimplexCategory.δ 1)) := by
      ext : 1
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, ι₀_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, ι₀_snd, SSet.const_comp]
        congr 1
    rw [e₀, Category.assoc, hx', ← Category.assoc, ← Category.assoc]
    congr 1
  · have e : stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) = c ≫ ι₁ := by
      ext : 1
      · rw [Category.assoc, lift_fst, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp, Category.assoc,
          ι₁_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const]
        exact SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)
    have hx : (mapOver p q).δ 0 x = w := by
      rw [face, ← Category.assoc, e, Category.assoc, H.h₁, Category.comp_id]
      exact Equiv.apply_symm_apply _ _
    have hx' := congrArg Subtype.val hx
    change (S ◁ stdSimplex.map (SimplexCategory.δ 0)) ≫ x.1 = fst _ _ ≫ l at hx'
    have e₁ : (ι₁ : S ⟶ S ⊗ Δ[1]) =
        lift (𝟙 S) (SSet.const pt) ≫ (S ◁ stdSimplex.map (SimplexCategory.δ 0)) := by
      ext : 1
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, ι₁_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, ι₁_snd, SSet.const_comp]
        congr 1
    rw [e₁, Category.assoc, hx', lift_fst_assoc, Category.id_comp]

section

variable {C D : Type u} [Category.{v} C] [Category.{v} D] (P : C ⥤ D)

/-- The nerve of a functor fibred in groupoids is a right fibration. -/
theorem isRightFibration_nerveMap_of_existsUnique
    (hlift : ∀ (a : C) {S : D} (f : S ⟶ P.obj a), ∃ (b : C) (φ : b ⟶ a), P.IsHomLift f φ)
    (hfac : ∀ {a b : C} (φ : b ⟶ a) ⦃c : C⦄ (g : c ⟶ a) (w : P.obj c ⟶ P.obj b),
      w ≫ P.map φ = P.map g → ∃! χ : c ⟶ b, P.map χ = w ∧ χ ≫ φ = g) :
    IsRightFibration (nerveMap P) := by
  have hl : SSet.leftFibrations (nerveMap P.op) := by
    refine leftFibrations_nerveMap_of_existsUnique P.op (fun a {S} f ↦ ?_)
      fun {a b} φ {c} g w hw ↦ ?_
    · obtain ⟨b, φ, hφ⟩ := hlift a.unop f.unop
      refine ⟨op b, φ.op, ?_⟩
      refine IsHomLift.of_fac P.op f φ.op rfl
        (congrArg op (IsHomLift.domain_eq P f.unop φ)) ?_
      apply Quiver.Hom.unop_inj
      simpa using IsHomLift.fac P f.unop φ
    · obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hfac φ.unop g.unop w.unop (congrArg Quiver.Hom.unop hw)
      refine ⟨χ.op, ⟨congrArg Quiver.Hom.op h₁, congrArg Quiver.Hom.op h₂⟩, fun χ' h' ↦ ?_⟩
      exact Quiver.Hom.unop_inj (hu χ'.unop
        ⟨congrArg Quiver.Hom.unop h'.1, congrArg Quiver.Hom.unop h'.2⟩)
  let rev : ∀ (A : Type u) [Category.{v} A], nerve A ≅ (nerve Aᵒᵖ).op := fun A _ ↦
    { hom := nerveMap (opOp A)
      inv := nerveMap (unopUnop A) : nerve A ≅ nerve Aᵒᵖᵒᵖ } ≪≫ SSet.nerveOppositeIso Aᵒᵖ
  have hrev : nerveMap P ≫ (rev D).hom = (rev C).hom ≫ opFunctor.map (nerveMap P.op) := rfl
  intro n i hi σ₀ τ h
  obtain ⟨σ, h₁, h₂⟩ := isRightFibration_op hl n i hi (σ₀ ≫ (rev C).hom) (τ ≫ (rev D).hom)
    (by rw [Category.assoc, ← hrev, reassoc_of% h])
  refine ⟨σ ≫ (rev C).inv, by rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id,
    Category.comp_id], (cancel_mono (rev D).hom).1 ?_⟩
  rw [Category.assoc, Category.assoc, hrev, Iso.inv_hom_id_assoc, h₂]

end

/-- The monoid `{1, x, y}` in which a product is its last factor other than the unit. -/
inductive RightZeroBand where
  /-- The unit. -/
  | one
  /-- The first idempotent. -/
  | x
  /-- The second idempotent. -/
  | y
  deriving DecidableEq

namespace RightZeroBand

/-- The band is finite. -/
instance : Fintype RightZeroBand :=
  ⟨{one, x, y}, fun a ↦ by cases a <;> decide⟩

/-- The monoid of the band. -/
instance : Monoid RightZeroBand where
  one := one
  mul a b := if b = one then a else b
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

end RightZeroBand

/-- An element of the square of the band with a tag in `ℤ/2`: the twist by the character that is
`1` at the unit and `0` elsewhere. -/
@[ext]
structure Twist where
  /-- The tag. -/
  tag : Bool
  /-- The underlying pair. -/
  base : RightZeroBand × RightZeroBand
  deriving DecidableEq, Fintype

namespace Twist

/-- The monoid of the twist. -/
instance : Monoid Twist where
  one := ⟨false, 1⟩
  mul a b := ⟨if b.base = 1 then xor a.tag b.tag else b.tag, a.base * b.base⟩
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel

/-- The projection to the square of the band, as a functor. -/
def proj : SingleObj Twist ⥤ SingleObj RightZeroBand × SingleObj RightZeroBand where
  obj _ := (SingleObj.star _, SingleObj.star _)
  map (f : Twist) := (f.base.1, f.base.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The tags `x ↦ 1`, `1, y ↦ 0` of the diagonal, as a functor. -/
def diagonalLift : SingleObj RightZeroBand ⥤ SingleObj Twist where
  obj _ := SingleObj.star _
  map (m : RightZeroBand) := (⟨decide (m = .x), (m, m)⟩ : Twist)
  map_id _ := rfl
  map_comp f g := (by decide : ∀ f g : RightZeroBand,
    (⟨decide (g * f = .x), (g * f, g * f)⟩ : Twist) =
      (⟨decide (g = .x), (g, g)⟩ : Twist) * ⟨decide (f = .x), (f, f)⟩) f g

/-- The projection of `Twist` is fibred in groupoids. -/
theorem isRightFibration_proj : IsRightFibration (nerveMap proj) := by
  refine isRightFibration_nerveMap_of_existsUnique proj (fun a {S} f ↦ ?_)
    fun {a b} φ {c} g w hw ↦ ?_
  · refine ⟨SingleObj.star _, (⟨false, f⟩ : Twist), ?_⟩
    obtain ⟨S₁, S₂⟩ := S
    exact IsHomLift.map proj (⟨false, f⟩ : Twist)
  · obtain ⟨χ, h, hu⟩ := (by decide +kernel :
      ∀ (φ g : Twist) (w : RightZeroBand × RightZeroBand), φ.base * w = g.base →
        ∃ χ : Twist, (χ.base = w ∧ φ * χ = g) ∧ ∀ χ' : Twist, χ'.base = w ∧ φ * χ' = g → χ' = χ)
      φ g w hw
    exact ⟨χ, h, hu⟩

/-- No functor that is a section of the projection is, along the diagonal, conjugate to the
tags `x ↦ 1`, `y ↦ 0`. -/
theorem not_exists_natTrans (K : SingleObj RightZeroBand × SingleObj RightZeroBand ⥤
    SingleObj Twist) (hK : K ⋙ proj = 𝟭 _) :
    IsEmpty (Functor.diag _ ⋙ K ⟶ diagonalLift) := by
  let f : RightZeroBand → RightZeroBand → Twist := fun a b ↦
    K.map (X := (SingleObj.star _, SingleObj.star _))
      (Y := (SingleObj.star _, SingleObj.star _)) (a, b)
  have hb : ∀ a b, (f a b).base = (a, b) := fun a b ↦ by
    have := CategoryTheory.Functor.congr_hom hK (X := (SingleObj.star _, SingleObj.star _))
      (Y := (SingleObj.star _, SingleObj.star _)) (a, b)
    simpa [proj, f] using this
  have hm : ∀ a b a' b', f (a * a') (b * b') = f a b * f a' b' := fun a b a' b' ↦
    K.map_comp (X := (SingleObj.star _, SingleObj.star _))
      (Y := (SingleObj.star _, SingleObj.star _)) (Z := (SingleObj.star _, SingleObj.star _))
      (a', b') (a, b)
  refine ⟨fun α ↦ ?_⟩
  let e : Twist := α.app (SingleObj.star _)
  have hα : ∀ m, e * f m m = ⟨decide (m = RightZeroBand.x), (m, m)⟩ * e := fun m ↦
    α.naturality (X := SingleObj.star _) (Y := SingleObj.star _) m
  have ht : ∀ a b a' b', (a', b') ≠ (1, 1) → (f (a * a') (b * b')).tag = (f a' b').tag := by
    intro a b a' b' h
    rw [hm]
    exact if_neg (by rw [hb]; exact h)
  have hxx : (f .x .x).tag = (f .x 1).tag := ht .x .x .x 1 (by decide)
  have hxy : (f .x .y).tag = (f .x 1).tag := ht .x .y .x 1 (by decide)
  have hxy' : (f .x .y).tag = (f 1 .y).tag := ht .x .y 1 .y (by decide)
  have hyy : (f .y .y).tag = (f 1 .y).tag := ht .y .y 1 .y (by decide)
  exact (by decide +kernel : ∀ e u w : Twist, u.base = (.x, .x) → w.base = (.y, .y) →
      u.tag = w.tag → e * u = ⟨true, (.x, .x)⟩ * e → ¬ e * w = ⟨false, (.y, .y)⟩ * e)
    e (f .x .x) (f .y .y) (hb _ _) (hb _ _) (hxx.trans (hxy.symm.trans (hxy'.trans hyy.symm)))
    (hα .x) (hα .y)

end Twist

/-- As a category with one object the band is sifted. -/
theorem isSifted_rightZeroBand : CategoryTheory.IsSifted (SingleObj RightZeroBand) := by
  have : (Functor.diag (SingleObj RightZeroBand)).Final := by
    refine ⟨fun d ↦ ?_⟩
    let o : RightZeroBand → RightZeroBand → StructuredArrow d (Functor.diag _) := fun a b ↦
      StructuredArrow.mk (Y := SingleObj.star _) ((a, b) : d ⟶ _)
    have st : ∀ a b m, Zigzag (o a b) (o (m * a) (m * b)) := fun a b m ↦
      Zigzag.of_hom (StructuredArrow.homMk m rfl)
    have xx : ∀ a b, Zigzag (o a b) (o .x .x) := by
      have h₁ : Zigzag (o .x .y) (o .x .x) := (st .x 1 .y).symm.trans (st .x 1 .x)
      have h₂ : Zigzag (o .y .x) (o .x .x) := (st 1 .x .y).symm.trans (st 1 .x .x)
      have h₃ : Zigzag (o .y .y) (o .x .x) :=
        ((st .y 1 .y).symm.trans (st .y 1 .x)).trans h₂
      intro a b
      have h := st a b .x
      cases a <;> cases b
      all_goals first
        | exact h
        | exact h.trans h₁
        | exact h.trans h₂
        | exact h.trans h₃
    have : Nonempty (StructuredArrow d (Functor.diag (SingleObj RightZeroBand))) := ⟨o 1 1⟩
    refine zigzag_isConnected fun j j' ↦ ?_
    have e : ∀ j : StructuredArrow d (Functor.diag (SingleObj RightZeroBand)),
        Zigzag j (o .x .x) := fun j ↦ xx j.hom.1 j.hom.2
    exact (e j).trans (e j').symm
  have : Nonempty (SingleObj RightZeroBand) := ⟨SingleObj.star _⟩
  exact {}

/-- The nerve of the band is not a sifted simplicial set, although the band is a sifted
category. -/
theorem not_isSifted_nerve_rightZeroBand :
    ¬ InfinityCat.IsSifted (nerve (SingleObj RightZeroBand)) := by
  intro h
  let e := nerveProdIso (SingleObj RightZeroBand) (SingleObj RightZeroBand)
  obtain ⟨k, hk, H, h₀, h₁⟩ := exists_section_homotopy_of_isCofinal h.2
    (Twist.isRightFibration_proj.comp_iso e) (nerveMap Twist.diagonalLift) rfl
  let K := functorOfNerveMap (e.hom ≫ k)
  have hK : nerveMap K = e.hom ≫ k := nerveMap_functorOfNerveMap _
  have hKP : K ⋙ Twist.proj = 𝟭 _ := by
    refine NerveCone.nerveMap_injective ((cancel_mono e.hom).1 ?_)
    change (nerveMap K ≫ nerveMap Twist.proj) ≫ e.hom = nerveMap (𝟭 _) ≫ e.hom
    rw [hK, Category.assoc, Category.assoc, hk, Category.comp_id]
    rfl
  refine (Twist.not_exists_natTrans K hKP).false (homotopyTransformation H ?_ h₁)
  rw [h₀]
  change _ = nerveMap (Functor.diag _) ≫ nerveMap K
  rw [hK, ← Category.assoc]
  rfl

end FoundationalLemmas.SiftedCategory
