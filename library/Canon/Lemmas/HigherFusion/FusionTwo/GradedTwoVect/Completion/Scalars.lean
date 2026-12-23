/-
The scalars of the comparison cells of a monoidal functor with lines as values.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Data
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Multiplication

/-!
# Scalars of monoidal functors on a linearised group

A linear functor `F` from a linearised group to the graded 2-vector spaces, with values that have
one summand, multiplies by scalars: by units `u a` where it compares the identities of `a`, by their
inverses where it compares composites, and, if it is monoidal, by `u a * u b / u (a * b)` where its
tensor comparison is natural.

## Main results

* `HigherFusion.GradedTwoVect.exists_mapId_scalar`: the units `u a`.
* `HigherFusion.GradedTwoVect.multipliesBy_map₂`, `HigherFusion.GradedTwoVect.multipliesBy_mapComp`,
  `HigherFusion.GradedTwoVect.multipliesBy_χNat`: the scalars of the other cells.
-/

universe u v

open CategoryTheory Bicategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

section Functor

variable (F : Linearisation k (Discrete G) ⥤ᵖ GradedTwoVect k G)

/-- The values of a functor on the 1-morphisms over a set have one basis vector at each summand. -/
theorem bijective_src_map {A B : Linearisation k (Discrete G)} (f : A ⟶ B) :
    Function.Bijective (F.map f).src := by
  obtain ⟨⟨A⟩⟩ := A
  obtain ⟨⟨B⟩⟩ := B
  obtain ⟨f⟩ := f
  obtain rfl : A = B := f.1.1
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact (ends_of_iso_id (F.mapId _).symm).2

/-- A linear functor sends a scalar to the multiplication by it. -/
theorem multipliesBy_map₂ [F.LocallyLinear k] {A B : Linearisation k (Discrete G)} {f g : A ⟶ B}
    (η : f ⟶ g) : MultipliesBy (F.map₂ η) (scalar η) := by
  obtain ⟨⟨A⟩⟩ := A
  obtain ⟨⟨B⟩⟩ := B
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain rfl : f = g := Subsingleton.elim _ _
  have h : η = scalar η • 𝟙 _ := hom_ext (mul_one _).symm
  have h' : F.map₂ η = scalar η • 𝟙 _ := by
    conv_lhs => rw [h, Pseudofunctor.LocallyLinear.map₂_smul, F.map₂_id]
  rw [h']
  exact multipliesBy_smul_id _ _

variable {F} (hF : ∀ A, Subsingleton (F.obj A).ι)

include hF

/-- The comparison of the identities multiplies by a unit. -/
theorem exists_mapId_scalar : ∃ u : G → kˣ, ∀ A : Linearisation k (Discrete G),
    MultipliesBy (F.mapId A).hom (u A.as.as : k) := by
  choose u hu using fun g : G => exists_multipliesBy (hF _) (hF _) (bijective_src_map F _)
    Function.bijective_id (F.mapId ⟨⟨g⟩⟩)
  exact ⟨u, fun A => hu A.as.as⟩

/-- The comparison of the composites divides by the scalar of the identities. -/
theorem multipliesBy_mapComp [F.LocallyLinear k] (hN : ∀ A, Nonempty (F.obj A).ι) {u : G → kˣ}
    (hu : ∀ A : Linearisation k (Discrete G), MultipliesBy (F.mapId A).hom (u A.as.as : k))
    {A B C : Linearisation k (Discrete G)} (f : A ⟶ B) (g : B ⟶ C) :
    MultipliesBy (F.mapComp f g).hom ((u A.as.as)⁻¹ : kˣ) := by
  obtain ⟨⟨A⟩⟩ := A
  obtain ⟨⟨B⟩⟩ := B
  obtain ⟨⟨C⟩⟩ := C
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain rfl : A = B := f.1.1
  obtain rfl : A = C := g.1.1
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  let a : Linearisation k (Discrete G) := ⟨⟨A⟩⟩
  obtain ⟨c, hc⟩ := exists_multipliesBy (hF _) (hF _) (bijective_src_map F _)
    (bijective_src_comp (bijective_src_map F _) (bijective_src_map F _)) (F.mapComp (𝟙 a) (𝟙 a))
  have h₁ := multipliesBy_map₂ F (λ_ (𝟙 a)).hom
  rw [F.map₂_left_unitor (𝟙 a)] at h₁
  have h₂ := hc.comp (((hu a).whiskerRight (F.map (𝟙 a))).comp
    (ScalesBy.of_isPlain (λ_ (F.map (𝟙 a))).hom))
  obtain ⟨b, -⟩ := (bijective_src_map F (𝟙 a ≫ 𝟙 a)).2 (hN a).some
  have h₃ : (1 : k) = c * (u A * 1) := h₁.weight_eq h₂ b one_ne_zero
  have h₄ : c = (u A)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    exact Units.ext ((h₃.trans (congrArg _ (mul_one _))).symm)
  exact h₄ ▸ hc

end Functor

variable [Group G]
  {F : MonoidalHomomorphismData (Linearisation.tensorUnit k (Discrete G)) (tensorUnit k G)}

variable (F) in
/-- The tensor comparison has one basis vector at each summand. -/
theorem bijective_src_χApp (A B : Linearisation k (Discrete G)) :
    Function.Bijective (F.χApp A B).src :=
  bijective_src_of_isEquivalence (MonoidalHomomorphismData.isEquivalence_χApp A B)

set_option backward.isDefEq.respectTransparency false in
/-- The scalars of the naturality of the tensor comparison. -/
theorem multipliesBy_χNat [F.toPseudofunctor.LocallyLinear k] (hF : ∀ A, Subsingleton (F.obj A).ι)
    (hN : ∀ A, Nonempty (F.obj A).ι) {u : G → kˣ}
    (hu : ∀ A : Linearisation k (Discrete G), MultipliesBy (F.mapId A).hom (u A.as.as : k))
    {A B A' B' : Linearisation k (Discrete G)} (f : A ⟶ A') (g : B ⟶ B') :
    MultipliesBy (TensorComparison.χNat F.χ.hom f g).hom
      (u A.as.as * u B.as.as / u (A.as.as * B.as.as) : kˣ) := by
  obtain ⟨⟨A⟩⟩ := A
  obtain ⟨⟨B⟩⟩ := B
  obtain ⟨⟨A'⟩⟩ := A'
  obtain ⟨⟨B'⟩⟩ := B'
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain rfl : A = A' := f.1.1
  obtain rfl : B = B' := g.1.1
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  let a : Linearisation k (Discrete G) := ⟨⟨A⟩⟩
  let b : Linearisation k (Discrete G) := ⟨⟨B⟩⟩
  have hs : Function.Bijective
      ((tensorAssociator k G).tensorHom (F.map (𝟙 a)) (F.map (𝟙 b)) ≫ F.χApp a b).src :=
    bijective_src_comp ((bijective_src_map _ _).prodMap (bijective_src_map _ _))
      (bijective_src_χApp F a b)
  obtain ⟨c, hc⟩ : ∃ c : kˣ, MultipliesBy (F.χ.hom.naturality (𝟙 (a, b))).hom (c : k) :=
    exists_multipliesBy (@instSubsingletonProd _ _ (hF a) (hF b)) (hF _) hs
      (bijective_src_comp (bijective_src_χApp F a b) (bijective_src_map _ _)) _
  have h₁ : MultipliesBy ((Linearisation.tensorAssociator k (Discrete G)).tensor.comp
      F.toPseudofunctor |>.mapId (a, b)).hom (u (A * B) : k) :=
    ((multipliesBy_map₂ F.toPseudofunctor _).comp (hu _)).congr (one_mul _)
  have h₂ : MultipliesBy ((F.toPseudofunctor.prod F.toPseudofunctor).comp
      (tensorAssociator k G).tensor |>.mapId (a, b)).hom (u A * u B : k) :=
    (((hu a).tensor₂ (hu b)).comp (ScalesBy.of_isPlain _)).congr fun _ => mul_one _
  have h₃ := hc.comp (h₁.whiskerLeft (F.χ.hom.app (a, b)))
  rw [F.χ.hom.naturality_id (a, b)] at h₃
  have h₄ := (h₂.whiskerRight (F.χ.hom.app (a, b))).comp ((ScalesBy.of_isPlain
    (λ_ (F.χ.hom.app (a, b))).hom).comp (ScalesBy.of_isPlain (ρ_ (F.χ.hom.app (a, b))).inv))
  obtain ⟨p, -⟩ := hs.2 ((hN a).some, (hN b).some)
  have h₅ : (c : k) * u (A * B) = u A * u B * (1 * 1) :=
    h₃.weight_eq h₄ p (mul_ne_zero c.ne_zero (u (A * B)).ne_zero)
  have h₆ : c = u A * u B / u (A * B) := by
    rw [eq_div_iff_mul_eq']
    refine Units.ext ?_
    rw [mul_one, mul_one] at h₅
    exact h₅.trans (Units.val_mul _ _).symm
  exact h₆ ▸ hc

end HigherFusion.GradedTwoVect
