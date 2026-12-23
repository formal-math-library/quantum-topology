import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Mates in the homotopy category

Let `F ⊣ U` and `J ⊣ J'` be adjunctions of infinity-categories and `ν` a transformation from `a`
followed by `F` to `J` followed by `b`.  Its mate at an object is an arrow of the homotopy category.
Transformations from `a` to `a'` and from `b` to `b'` that commute with `ν` and `ν'` commute with
the mates.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13.

## Main definitions and results

* `FurtherNotions.mateAt`: the mate at an object.
* `FurtherNotions.comp_mateAt`: its naturality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace FurtherNotions

variable {A B Z L : SSet.QCat.{u}} {F : A ⟶ B} {U : B ⟶ A} (adj : InfinityCat.Adjunction F U)
  {J : Z ⟶ L} {J' : L ⟶ Z} (adjJ : InfinityCat.Adjunction J J') {a a' : Z.obj ⟶ A.obj}
  {b b' : L.obj ⟶ B.obj}

/-- The *mate* at `l` of a transformation from `a` followed by `F` to `J` followed by `b`: the unit
of `F ⊣ U`, the image of the transformation and the image of the counit of `J ⊣ J'`. -/
noncomputable def mateAt {ν : Z.obj ⊗ Δ[1] ⟶ B.obj} (h₀ : ι₀ ≫ ν = a ≫ F.hom)
    (h₁ : ι₁ ≫ ν = J.hom ≫ b) (l : L.obj _⦋0⦌) :
    HomotopyCategory.mk (V := (truncation 2).obj A.obj) (a.app _ (J'.hom.app _ l)) ⟶
      HomotopyCategory.mk (V := (truncation 2).obj A.obj) (U.hom.app _ (b.app _ l)) :=
  HomotopyCategory.homMk (component adj.unit adj.ι₀_unit adj.ι₁_unit
      (a.app _ (J'.hom.app _ l))).toTruncated ≫
    HomotopyCategory.homMk ((component ν h₀ h₁ (J'.hom.app _ l)).map U.hom).toTruncated ≫
      HomotopyCategory.homMk ((component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l).map
        (b ≫ U.hom)).toTruncated

/-- Three commutative squares side by side. -/
private theorem comp_three {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : C} {g : X₀ ⟶ Y₀}
    {e₁ : X₀ ⟶ X₁} {e₂ : X₁ ⟶ X₂} {e₃ : X₂ ⟶ X₃} {d₁ : Y₀ ⟶ Y₁} {d₂ : Y₁ ⟶ Y₂} {d₃ : Y₂ ⟶ Y₃}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} (h₁ : e₁ ≫ f₁ = g ≫ d₁)
    (h₂ : f₁ ≫ d₂ = e₂ ≫ f₂) (h₃ : f₂ ≫ d₃ = e₃ ≫ f₃) :
    g ≫ d₁ ≫ d₂ ≫ d₃ = (e₁ ≫ e₂ ≫ e₃) ≫ f₃ := by
  rw [← reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- **Mates are natural** in transformations that commute with the given ones. -/
theorem comp_mateAt {G : Z.obj ⊗ Δ[1] ⟶ A.obj} (hG₀ : ι₀ ≫ G = a) (hG₁ : ι₁ ≫ G = a')
    {K : L.obj ⊗ Δ[1] ⟶ B.obj} (hK₀ : ι₀ ≫ K = b) (hK₁ : ι₁ ≫ K = b')
    {ν ν' : Z.obj ⊗ Δ[1] ⟶ B.obj} (h₀ : ι₀ ≫ ν = a ≫ F.hom) (h₁ : ι₁ ≫ ν = J.hom ≫ b)
    (h₀' : ι₀ ≫ ν' = a' ≫ F.hom) (h₁' : ι₁ ≫ ν' = J.hom ≫ b') (l : L.obj _⦋0⦌)
    (hsq : HomotopyCategory.homMk
          ((component G hG₀ hG₁ (J'.hom.app _ l)).map F.hom).toTruncated ≫
        HomotopyCategory.homMk (component ν' h₀' h₁' (J'.hom.app _ l)).toTruncated =
      HomotopyCategory.homMk (component ν h₀ h₁ (J'.hom.app _ l)).toTruncated ≫
        HomotopyCategory.homMk
          (component K hK₀ hK₁ (J.hom.app _ (J'.hom.app _ l))).toTruncated) :
    HomotopyCategory.homMk (component G hG₀ hG₁ (J'.hom.app _ l)).toTruncated ≫
        mateAt adj adjJ h₀' h₁' l =
      mateAt adj adjJ h₀ h₁ l ≫
        HomotopyCategory.homMk ((component K hK₀ hK₁ l).map U.hom).toTruncated := by
  have := A.property
  have := B.property
  let g := component G hG₀ hG₁ (J'.hom.app _ l)
  let ε := component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l
  have s₁ : HomotopyCategory.homMk (component adj.unit adj.ι₀_unit adj.ι₁_unit
        (a.app _ (J'.hom.app _ l))).toTruncated ≫ HomotopyCategory.homMk
          (g.map (F.hom ≫ U.hom)).toTruncated =
      HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk
        (component adj.unit adj.ι₀_unit adj.ι₁_unit (a'.app _ (J'.hom.app _ l))).toTruncated :=
    homMk_component_square adj.unit adj.ι₀_unit adj.ι₁_unit g
  have s₂ : HomotopyCategory.homMk ((g.map F.hom).map U.hom).toTruncated ≫
        HomotopyCategory.homMk ((component ν' h₀' h₁' (J'.hom.app _ l)).map U.hom).toTruncated =
      HomotopyCategory.homMk ((component ν h₀ h₁ (J'.hom.app _ l)).map U.hom).toTruncated ≫
        HomotopyCategory.homMk
          ((component K hK₀ hK₁ (J.hom.app _ (J'.hom.app _ l))).map U.hom).toTruncated :=
    ((HoCat.functor U).map_comp _ _).symm.trans ((congrArg (HoCat.functor U).map hsq).trans
      ((HoCat.functor U).map_comp _ _))
  have s₃ : HomotopyCategory.homMk
          ((component K hK₀ hK₁ (J.hom.app _ (J'.hom.app _ l))).map U.hom).toTruncated ≫
        HomotopyCategory.homMk (ε.map (b' ≫ U.hom)).toTruncated =
      HomotopyCategory.homMk (ε.map (b ≫ U.hom)).toTruncated ≫
        HomotopyCategory.homMk ((component K hK₀ hK₁ l).map U.hom).toTruncated :=
    ((HoCat.functor U).map_comp _ _).symm.trans ((congrArg (HoCat.functor U).map
      (homMk_component_square K hK₀ hK₁ ε)).trans ((HoCat.functor U).map_comp _ _))
  exact comp_three s₁ s₂ s₃

/-- An equation between composites of three edges depends on the underlying simplices alone. -/
private theorem homMk_eq_comp_of_edge_eq {C : SSet.{u}} {x y z w x₁ y₁ z₁ w₁ : C _⦋0⦌}
    {d : Edge x w} {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge z w} {d' : Edge x₁ w₁}
    {f₁ : Edge x₁ y₁} {f₂ : Edge y₁ z₁} {f₃ : Edge z₁ w₁}
    (h : HomotopyCategory.homMk d.toTruncated = HomotopyCategory.homMk e₁.toTruncated ≫
      HomotopyCategory.homMk e₂.toTruncated ≫ HomotopyCategory.homMk e₃.toTruncated)
    (hd : d'.edge = d.edge) (h₁ : f₁.edge = e₁.edge) (h₂ : f₂.edge = e₂.edge)
    (h₃ : f₃.edge = e₃.edge) :
    HomotopyCategory.homMk d'.toTruncated = HomotopyCategory.homMk f₁.toTruncated ≫
      HomotopyCategory.homMk f₂.toTruncated ≫ HomotopyCategory.homMk f₃.toTruncated := by
  obtain rfl : x₁ = x := f₁.src_eq.symm.trans ((congrArg _ h₁).trans e₁.src_eq)
  obtain rfl : y₁ = y := f₁.tgt_eq.symm.trans ((congrArg _ h₁).trans e₁.tgt_eq)
  obtain rfl : z₁ = z := f₂.tgt_eq.symm.trans ((congrArg _ h₂).trans e₂.tgt_eq)
  obtain rfl : w₁ = w := f₃.tgt_eq.symm.trans ((congrArg _ h₃).trans e₃.tgt_eq)
  rw [Edge.ext hd, Edge.ext h₁, Edge.ext h₂, Edge.ext h₃]
  exact h

/-- **Mates restrict** along maps that commute with the right adjoints and the counits. -/
theorem homMk_eq_mateAt_restrict {Z' L' : SSet.QCat.{u}} {J₁ : Z' ⟶ L'} {J₁' : L' ⟶ Z'}
    (adjJ₁ : InfinityCat.Adjunction J₁ J₁') {s : Z'.obj ⟶ Z.obj} {t : L'.obj ⟶ L.obj}
    (hJ' : J₁'.hom ≫ s = t ≫ J'.hom) (hc : adjJ₁.counit ≫ t = t ▷ Δ[1] ≫ adjJ.counit)
    {ν : Z.obj ⊗ Δ[1] ⟶ B.obj} (h₀ : ι₀ ≫ ν = a ≫ F.hom) (h₁ : ι₁ ≫ ν = J.hom ≫ b)
    (h₀' : ι₀ ≫ s ▷ Δ[1] ≫ ν = (s ≫ a) ≫ F.hom) (h₁' : ι₁ ≫ s ▷ Δ[1] ≫ ν = J₁.hom ≫ t ≫ b)
    (l : L'.obj _⦋0⦌)
    {d : Edge (a.app _ (J'.hom.app _ (t.app _ l))) (U.hom.app _ (b.app _ (t.app _ l)))}
    (hd : HomotopyCategory.homMk d.toTruncated = mateAt adj adjJ h₀ h₁ (t.app _ l))
    {d' : Edge ((s ≫ a).app _ (J₁'.hom.app _ l)) (U.hom.app _ ((t ≫ b).app _ l))}
    (hd' : d'.edge = d.edge) :
    HomotopyCategory.homMk d'.toTruncated = mateAt adj adjJ₁ h₀' h₁' l := by
  have hl : s.app _ (J₁'.hom.app _ l) = J'.hom.app _ (t.app _ l) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) l) hJ'
  refine homMk_eq_comp_of_edge_eq hd hd' ?_ ?_ ?_
  · exact congrArg (fun x => (component adj.unit adj.ι₀_unit adj.ι₁_unit (a.app _ x)).edge) hl
  · exact congrArg (U.hom.app _) ((HoCat.component_whiskerRight ν s _).trans
      (congrArg (fun x => SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ν)) hl))
  · refine congrArg ((b ≫ U.hom).app _) ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    rw [Category.assoc, hc]
    exact HoCat.component_whiskerRight adjJ.counit t l

/-- **Mates extend** along maps that commute with the right adjoints and the units. -/
theorem homMk_eq_mateAt_map {A' B' : SSet.QCat.{u}} {F' : A' ⟶ B'} {U' : B' ⟶ A'}
    (adj' : InfinityCat.Adjunction F' U') {i : A' ⟶ A} {j : B'.obj ⟶ B.obj}
    (hU : U'.hom ≫ i.hom = j ≫ U.hom) (hη : adj'.unit ≫ i.hom = i.hom ▷ Δ[1] ≫ adj.unit)
    {a₀ : Z.obj ⟶ A'.obj} {b₀ : L.obj ⟶ B'.obj} {ν : Z.obj ⊗ Δ[1] ⟶ B'.obj}
    (h₀ : ι₀ ≫ ν = a₀ ≫ F'.hom) (h₁ : ι₁ ≫ ν = J.hom ≫ b₀)
    (h₀' : ι₀ ≫ ν ≫ j = (a₀ ≫ i.hom) ≫ F.hom) (h₁' : ι₁ ≫ ν ≫ j = J.hom ≫ b₀ ≫ j)
    (l : L.obj _⦋0⦌) {d : Edge (a₀.app _ (J'.hom.app _ l)) (U'.hom.app _ (b₀.app _ l))}
    (hd : HomotopyCategory.homMk d.toTruncated = mateAt adj' adjJ h₀ h₁ l)
    {d' : Edge ((a₀ ≫ i.hom).app _ (J'.hom.app _ l)) (U.hom.app _ ((b₀ ≫ j).app _ l))}
    (hd' : d'.edge = i.hom.app _ d.edge) :
    HomotopyCategory.homMk d'.toTruncated = mateAt adj adjJ h₀' h₁' l := by
  have := A.property
  have := A'.property
  have hU' : ∀ e : B'.obj _⦋1⦌, U.hom.app _ (j.app _ e) = i.hom.app _ (U'.hom.app _ e) := fun e =>
    (congrArg (fun φ => φ.app (op ⦋1⦌) e) hU).symm
  refine homMk_eq_comp_of_edge_eq (((congrArg (HoCat.functor i).map hd).trans
    ((HoCat.functor i).map_comp _ _)).trans (congrArg (_ ≫ ·) ((HoCat.functor i).map_comp _ _)))
    hd' ?_ ?_ ?_
  · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [Category.assoc, hη]
    exact (HoCat.component_whiskerRight adj.unit i.hom _).symm
  · exact (congrArg (U.hom.app _) ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _))).trans (hU' _)
  · exact hU' _

end FurtherNotions
