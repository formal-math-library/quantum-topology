import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# The mate of a square of adjunctions over a base

Let `F ⊣ U` and `J ⊣ J'` be adjunctions over a base and `ν` an invertible transformation over it
from `act ≫ F` to `J ≫ P`.  Its mate is a transformation over the base from `J' ≫ act` to
`P ≫ U`.  After the image of the unit of `J ⊣ J'` it is the unit of `F ⊣ U` followed by an
invertible arrow, hence a universal arrow to `U` (Lurie, *Higher algebra*, Definition 4.7.4.13).

## Main results

* `InfinityCat.Adjunction.IsOver.exists_mate`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MapEdge (component isInvertibleTransformation_iff nonempty_compStruct_component)

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {B : SSet.{u}} {M₀ T₀ Z₀ L₀ : SSet.QCat.{u}} {mM : M₀.obj ⟶ B}
  {mT : T₀.obj ⟶ B} {mZ : Z₀.obj ⟶ B} {mL : L₀.obj ⟶ B} [InnerFibration mM]
  {F : M₀ ⟶ T₀} {U : T₀ ⟶ M₀} {adj : Adjunction F U} {J : Z₀ ⟶ L₀} {J' : L₀ ⟶ Z₀}
  {adjJ : Adjunction J J'} {act : Z₀.obj ⟶ M₀.obj} {P : L₀.obj ⟶ T₀.obj}

/-- Two commutative squares followed by a retraction. -/
private theorem comp_squares {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₁ Y₂ : C} {a : X₀ ⟶ X₁}
    {n₁ : X₁ ⟶ X₂} {n₂ : X₂ ⟶ X₃} {n₁' : X₀ ⟶ Y₁} {a₁ : Y₁ ⟶ X₂} {n₂' : Y₁ ⟶ Y₂}
    {a₂ : Y₂ ⟶ X₃} {n₃ : X₃ ⟶ Y₂} (h₁ : a ≫ n₁ = n₁' ≫ a₁) (h₂ : a₁ ≫ n₂ = n₂' ≫ a₂)
    (h₃ : a₂ ≫ n₃ = 𝟙 Y₂) : a ≫ n₁ ≫ n₂ ≫ n₃ = n₁' ≫ n₂' := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.comp_id]

/-- **The mate** of an invertible transformation over the base, with its components and the
universality of its composites with the unit. -/
theorem Adjunction.IsOver.exists_mate (hadj : adj.IsOver mM mT) (hadjJ : adjJ.IsOver mZ mL)
    (hact : act ≫ mM = mZ) (hP : P ≫ mT = mL) {ν : Z₀.obj ⊗ Δ[1] ⟶ T₀.obj}
    (hν : ν ≫ mT = fst _ _ ≫ mZ) (hν₀ : ι₀ ≫ ν = act ≫ F.hom) (hν₁ : ι₁ ≫ ν = J.hom ≫ P)
    (hνi : IsInvertibleTransformation ν) :
    ∃ θ : L₀.obj ⊗ Δ[1] ⟶ M₀.obj, θ ≫ mM = fst _ _ ≫ mL ∧
      ∃ (h₀ : ι₀ ≫ θ = J'.hom ≫ act) (h₁ : ι₁ ≫ θ = P ≫ U.hom),
        (∀ l : L₀.obj _⦋0⦌, HomotopyCategory.homMk (component θ h₀ h₁ l).toTruncated =
          HomotopyCategory.homMk
              (component adj.unit adj.ι₀_unit adj.ι₁_unit (act.app _ (J'.hom.app _ l))).toTruncated ≫
            HomotopyCategory.homMk
              ((component ν hν₀ hν₁ (J'.hom.app _ l)).map U.hom).toTruncated ≫
            HomotopyCategory.homMk ((component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l).map
              (P ≫ U.hom)).toTruncated) ∧
        ∀ (z : Z₀.obj _⦋0⦌)
          (a : Edge (act.app _ z) (act.app _ (J'.hom.app _ (J.hom.app _ z))))
          (b : Edge (act.app _ (J'.hom.app _ (J.hom.app _ z)))
            (U.hom.app _ (P.app _ (J.hom.app _ z))))
          (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.hom.app _ z)))),
          a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ adjJ.unit ≫ act) →
          b.edge = SSet.yonedaEquiv (lift (SSet.const (J.hom.app _ z)) (𝟙 Δ[1]) ≫ θ) →
          HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
              HomotopyCategory.homMk e.toTruncated →
          IsUniversalArrow U.hom e := by
  have : Quasicategory M₀.obj := M₀.property
  have : Quasicategory T₀.obj := T₀.property
  obtain ⟨hFb, hUb, hηb, -, -, -⟩ := id hadj
  obtain ⟨hJb, hJ'b, -, hεb, ⟨σ, -, hσ₂, hσ₀, hσ₁⟩, -⟩ := id hadjJ
  -- the three transformations and their composite as sections
  let x₀ := sectionVertex (π := mM) (m := mL) (P := fun _ => True) (J'.hom ≫ act)
    (by rw [Category.assoc, hact, hJ'b]) trivial
  let x₁ := sectionVertex (π := mM) (m := mL) (P := fun _ => True)
    (J'.hom ≫ act ≫ F.hom ≫ U.hom)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hUb, hFb, hact, hJ'b]) trivial
  let x₂ := sectionVertex (π := mM) (m := mL) (P := fun _ => True)
    (J'.hom ≫ J.hom ≫ P ≫ U.hom)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hUb, hP, hJb, hJ'b]) trivial
  let x₃ := sectionVertex (π := mM) (m := mL) (P := fun _ => True) (P ≫ U.hom)
    (by rw [Category.assoc, hUb, hP]) trivial
  have hx₀ : (homVertexEquiv L₀.obj M₀.obj).symm x₀.1 = J'.hom ≫ act :=
    homVertexEquiv_symm_sectionVertex ..
  have hx₁ : (homVertexEquiv L₀.obj M₀.obj).symm x₁.1 = J'.hom ≫ act ≫ F.hom ≫ U.hom :=
    homVertexEquiv_symm_sectionVertex ..
  have hx₂ : (homVertexEquiv L₀.obj M₀.obj).symm x₂.1 = J'.hom ≫ J.hom ≫ P ≫ U.hom :=
    homVertexEquiv_symm_sectionVertex ..
  have hx₃ : (homVertexEquiv L₀.obj M₀.obj).symm x₃.1 = P ≫ U.hom :=
    homVertexEquiv_symm_sectionVertex ..
  obtain ⟨n₁, hn₁⟩ := exists_sectionEdge (x := x₀) (y := x₁)
    (((J'.hom ≫ act) ▷ Δ[1]) ≫ adj.unit)
    (by rw [Category.assoc, hηb, whiskerRight_fst_assoc, Category.assoc, hact, hJ'b])
    (by rw [ι₀_comp_assoc, adj.ι₀_unit, hx₀]; exact Category.comp_id _)
    (by rw [ι₁_comp_assoc, adj.ι₁_unit, hx₁, Category.assoc])
  obtain ⟨n₂, hn₂⟩ := exists_sectionEdge (x := x₁) (y := x₂)
    ((J'.hom ▷ Δ[1]) ≫ ν ≫ U.hom)
    (by rw [Category.assoc, Category.assoc, hUb, hν, whiskerRight_fst_assoc, hJ'b])
    (by rw [ι₀_comp_assoc, reassoc_of% hν₀, hx₁])
    (by rw [ι₁_comp_assoc, reassoc_of% hν₁, hx₂])
  obtain ⟨n₃, hn₃⟩ := exists_sectionEdge (x := x₂) (y := x₃) (adjJ.counit ≫ P ≫ U.hom)
    (by rw [Category.assoc, Category.assoc, hUb, hP, hεb])
    (by rw [← Category.assoc, adjJ.ι₀_counit, hx₂, Category.assoc])
    (by rw [← Category.assoc, adjJ.ι₁_counit, hx₃]; exact Category.id_comp _)
  let SM : SSet.{u} := sectionsWith mM mL fun _ => True
  have : Quasicategory SM := inferInstanceAs (Quasicategory (sectionsWith mM mL _ : SSet.{u}))
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj SM) n₂.toTruncated ≫
      HomotopyCategory.homMk n₃.toTruncated)
  obtain ⟨κ, hκ⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj SM) n₁.toTruncated ≫
      HomotopyCategory.homMk c.toTruncated)
  have h₀ : ι₀ ≫ edgeFamily κ = J'.hom ≫ act := (ι₀_edgeFamily κ).trans hx₀
  have h₁ : ι₁ ≫ edgeFamily κ = P ≫ U.hom := (ι₁_edgeFamily κ).trans hx₃
  have hcomp : ∀ l : L₀.obj _⦋0⦌,
      HomotopyCategory.homMk (component (edgeFamily κ) h₀ h₁ l).toTruncated =
        HomotopyCategory.homMk
            (component adj.unit adj.ι₀_unit adj.ι₁_unit (act.app _ (J'.hom.app _ l))).toTruncated ≫
          HomotopyCategory.homMk
            ((component ν hν₀ hν₁ (J'.hom.app _ l)).map U.hom).toTruncated ≫
          HomotopyCategory.homMk ((component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l).map
            (P ≫ U.hom)).toTruncated := by
    intro l
    have e₁ : (component adj.unit adj.ι₀_unit adj.ι₁_unit
        (act.app _ (J'.hom.app _ l))).edge = (edgeComponent n₁ l).edge := by
      change _ = SSet.yonedaEquiv _
      rw [hn₁, HoCat.component_whiskerRight]
      rfl
    have e₂ : ((component ν hν₀ hν₁ (J'.hom.app _ l)).map U.hom).edge =
        (edgeComponent n₂ l).edge := by
      change _ = SSet.yonedaEquiv _
      rw [hn₂, HoCat.component_whiskerRight]
      rfl
    have e₃ : ((component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l).map (P ≫ U.hom)).edge =
        (edgeComponent n₃ l).edge := by
      change _ = SSet.yonedaEquiv _
      rw [hn₃]
      rfl
    let d : Edge (U.hom.app _ (F.hom.app _ (act.app _ (J'.hom.app _ l))))
        ((P ≫ U.hom).app _ l) :=
      Edge.mk (edgeComponent c l).edge
        ((edgeComponent c l).src_eq.trans (by rw [hx₁]; rfl))
        ((edgeComponent c l).tgt_eq.trans (by rw [hx₃]))
    have hd : HomotopyCategory.homMk
          ((component ν hν₀ hν₁ (J'.hom.app _ l)).map U.hom).toTruncated ≫
        HomotopyCategory.homMk ((component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l).map
          (P ≫ U.hom)).toTruncated = HomotopyCategory.homMk d.toTruncated := by
      refine (homMk_comp_eq_of_edge_eq (a := edgeComponent n₂ l) (b := edgeComponent n₃ l)
        (c := edgeComponent c l) (d := Edge.id _) (d₁ := Edge.id _)
        ((homMk_edgeComponent_comp hc.symm l).trans
          ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm)
        e₂ e₃ rfl (by rw [Edge.id_edge, Edge.id_edge, hx₃]; rfl)).trans ?_
      exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hd.symm)
    refine Eq.symm ?_
    refine (homMk_comp_eq_of_edge_eq (a := edgeComponent n₁ l) (b := edgeComponent c l)
      (c := edgeComponent κ l) (d := Edge.id _) (d₁ := Edge.id _)
      (c₁ := component (edgeFamily κ) h₀ h₁ l)
      ((homMk_edgeComponent_comp hκ.symm l).trans
        ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm)
      e₁ rfl rfl (by rw [Edge.id_edge, Edge.id_edge, hx₃])).trans ?_
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  refine ⟨edgeFamily κ, edgeFamily_comp κ, h₀, h₁, hcomp, fun z a b e ha hb hab => ?_⟩
  -- at a free object the mate is the unit followed by the given arrow
  let η := component adj.unit adj.ι₀_unit adj.ι₁_unit
  let εJ := component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit
  let ηJ : Edge z (J'.hom.app _ (J.hom.app _ z)) :=
    component adjJ.unit adjJ.ι₀_unit adjJ.ι₁_unit z
  obtain rfl : a = ηJ.map act := Edge.ext ha
  obtain rfl : b = component (edgeFamily κ) h₀ h₁ (J.hom.app _ z) := Edge.ext hb
  have htri : HomotopyCategory.homMk ((ηJ.map J.hom).map (P ≫ U.hom)).toTruncated ≫
      HomotopyCategory.homMk ((εJ (J.hom.app _ z)).map (P ≫ U.hom)).toTruncated = 𝟙 _ := by
    obtain ⟨s⟩ := nonempty_compStruct_component
      (f := J.hom) (g := J.hom ≫ J'.hom ≫ J.hom) (j := J.hom)
      (a₀ := by rw [← Category.assoc, adjJ.ι₀_unit]; exact Category.id_comp _)
      (a₁ := by rw [← Category.assoc, adjJ.ι₁_unit, Category.assoc])
      (b₀ := by rw [ι₀_comp_assoc, adjJ.ι₀_counit])
      (b₁ := by rw [ι₁_comp_assoc, adjJ.ι₁_counit]; exact Category.comp_id _)
      (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hσ₂ hσ₀ hσ₁ z
    have key := HomotopyCategory.homMk_comp_homMk (s.map (P ≫ U.hom)).toTruncated
    refine (homMk_comp_eq_of_edge_eq (d := Edge.id _) (d₁ := Edge.id _)
      (c₁ := Edge.id _)
      (key.trans ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm)
      rfl ?_ ?_ rfl).trans ?_
    · change ((P ≫ U.hom).app _ _) = ((P ≫ U.hom).app _ _)
      exact congrArg _ (HoCat.component_whiskerRight adjJ.counit J.hom z).symm
    · rw [MapEdge.component_fst, Edge.map_id, Edge.id_edge]
    · exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans (HomotopyCategory.homMk_id _))
  have hηnat := homMk_component_square adj.unit adj.ι₀_unit adj.ι₁_unit (ηJ.map act)
  have hνnat := homMk_component_square (F := act ≫ F.hom ≫ U.hom) (G := J.hom ≫ P ≫ U.hom)
    (ν ≫ U.hom) (by rw [reassoc_of% hν₀]) (by rw [reassoc_of% hν₁]) ηJ
  have heq : HomotopyCategory.homMk (η (act.app _ z)).toTruncated ≫
      HomotopyCategory.homMk ((component ν hν₀ hν₁ z).map U.hom).toTruncated =
        HomotopyCategory.homMk e.toTruncated := by
    refine Eq.trans ?_ hab
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (hcomp (J.hom.app _ z)).symm)
    exact (comp_squares hηnat.symm hνnat.symm htri).symm
  obtain ⟨-, -, hu⟩ := adj.isUnitTransformation
  obtain ⟨e₀, he₀, hu₀⟩ := hu (act.app _ z)
  obtain rfl : e₀ = η (act.app _ z) := Edge.ext he₀
  have : IsIso (HomotopyCategory.homMk (component ν hν₀ hν₁ z).toTruncated) :=
    (isInvertibleTransformation_iff ν hν₀ hν₁).1 hνi z
  exact @IsUniversalArrow.of_homMk_eq _ _ _ _ _ _ _ _ _ _ hu₀ (component ν hν₀ hν₁ z) this heq

end InfinityCat
