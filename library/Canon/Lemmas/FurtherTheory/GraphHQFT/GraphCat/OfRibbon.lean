import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Neutral

/-!
# Isotopic ribbon graphs as coloured `G`-graphs

* `FurtherTheory.GraphHQFT.GraphDiagram.isotopic_ofRibbon`: isotopic ribbon graphs are isotopic as
  coloured `G`-graphs.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

open GraphCat

section Pure

variable {D : Type u} [Category.{v} D] {A A' B B' E E' F F' : D}

/-- A morphism and two squares beside it, carried along isomorphisms. -/
theorem coupon_square {s : A' ⟶ A} {s' : B' ⟶ B} {t : E ⟶ E'} {t' : F ⟶ F'} (a : A ≅ B)
    (a' : A' ≅ B') (e : E ≅ F) (e' : E' ≅ F') (hs : s ≫ a.hom = a'.hom ≫ s')
    (ht : t ≫ e'.hom = e.hom ≫ t') (f : B ⟶ F) :
    s ≫ (a.hom ≫ f ≫ e.inv) ≫ t = a'.hom ≫ (s' ≫ f ≫ t') ≫ e'.inv := by
  rw [← cancel_mono e'.hom]
  simp [reassoc_of% hs, ht]

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {γ : Grading G C}
  {hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X}
  [RightRigidCategory C] (h₁ : ∀ X, γ.component 1 X)

variable (k hγ) in
/-- A row of signed objects as a row of degree `1`. -/
def neutralRow (X : FreeMonoidalCategory (C × Bool)) :
    (neutral (BraidedGCrossed.ofBraided k γ hγ)).FullSubcategory :=
  ⟨(ofRow k hγ h₁).obj X, rowDegree_ofRow h₁ X⟩

variable {X Y : FreeMonoidalCategory (C × Bool)}

/-- A ribbon graph as a graph between rows of degree `1`. -/
def neutralHom (D : RibbonDiagramB C X Y) : neutralRow k hγ h₁ X ⟶ neutralRow k hγ h₁ Y :=
  ObjectProperty.homMk (homMk (ofRibbon h₁ D))

/-- Ribbon graphs that agree between rows of degree `1` are isotopic as `G`-graphs. -/
theorem isotopic_of_neutralHom {D D' : RibbonDiagramB C X Y}
    (h : neutralHom (k := k) (hγ := hγ) h₁ D = neutralHom h₁ D') :
    (ofRibbon (k := k) (hγ := hγ) h₁ D).Isotopic (ofRibbon h₁ D') :=
  homMk_eq_iff.1 (congrArg (fun f : neutralRow k hγ h₁ X ⟶ neutralRow k hγ h₁ Y => f.hom) h)

/-- A full twist is the twist of the braided pivotal category. -/
theorem neutralHom_twist (X : FreeMonoidalCategory (C × Bool)) :
    neutralHom (k := k) (hγ := hγ) h₁ (.twist X) =
      (pivotalTwist _ pivotalIso pivotalIso_naturality).hom.app (neutralRow k hγ h₁ X) :=
  ObjectProperty.hom_ext _ (pivotalTwist_hom_app_hom (neutralRow k hγ h₁ X)).symm

/-- The opposite full twist is the inverse. -/
theorem neutralHom_twistInv (X : FreeMonoidalCategory (C × Bool)) :
    neutralHom (k := k) (hγ := hγ) h₁ (.twistInv X) =
      (pivotalTwist _ pivotalIso pivotalIso_naturality).inv.app (neutralRow k hγ h₁ X) :=
  ObjectProperty.hom_ext _ (pivotalTwist_inv_app_hom (neutralRow k hγ h₁ X)).symm

/-- **Isotopic coloured ribbon graphs are isotopic as coloured `G`-graphs.** -/
theorem isotopic_ofRibbon {D D' : RibbonDiagramB C X Y} (h : RibbonDiagramB.IsotopicB D D') :
    (ofRibbon (k := k) (hγ := hγ) h₁ D).Isotopic (ofRibbon h₁ D') := by
  induction h with
  | refl f => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_id X Y =>
    exact isotopic_of_neutralHom h₁ (id_tensorHom_id (neutralRow k hγ h₁ X) (neutralRow k hγ h₁ Y))
  | tensor_comp f₁ g₁ f₂ g₂ => exact .tensor_comp _ _ _ _
  | struct_id X => exact .refl _
  | struct_comp s t =>
    change (GraphDiagram.strands ((ofRow k hγ h₁).map (s ≫ t))).Isotopic _
    rw [Functor.map_comp]
    exact .strands_comp _ _
  | struct_tensor s t =>
    induction s using Quotient.inductionOn
    induction t using Quotient.inductionOn
    exact .strands_tensor _ _
  | alpha_naturality f g h => exact .associator _ _ _
  | lambda_naturality f => exact .leftUnitor _
  | rho_naturality f => exact .rightUnitor _
  | coupon_struct s f t =>
    have h := Isotopic.coupon_strands ((ofRow k hγ h₁).map s)
      ((ofRowIso k hγ h₁ _).hom ≫ f ≫ (ofRowIso k hγ h₁ _).inv) ((ofRow k hγ h₁).map t)
    rw [coupon_square _ _ _ _ (ofRowIso_naturality h₁ s) (ofRowIso_naturality h₁ t)] at h
    exact h
  | crossing_crossingInv X Y => exact .crossing_inv _ _ _ _
  | crossingInv_crossing X Y => exact .inv_crossing _ _ _ _
  | crossing_naturality f g =>
    exact isotopic_of_neutralHom h₁
      (BraidedCategory.braiding_naturality (neutralHom h₁ f) (neutralHom h₁ g))
  | hexagon_forward X Y Z => exact .crossing_tensor _ _ _ _ _ _ _
  | hexagon_reverse X Y Z => exact .tensor_crossing _ _ _ _ _ _ _ _
  | twist_twistInv X =>
    exact isotopic_of_neutralHom h₁ ((congrArg₂ (· ≫ ·) (neutralHom_twist h₁ X)
      (neutralHom_twistInv h₁ X)).trans (Iso.hom_inv_id_app _ _))
  | twistInv_twist X =>
    exact isotopic_of_neutralHom h₁ ((congrArg₂ (· ≫ ·) (neutralHom_twistInv h₁ X)
      (neutralHom_twist h₁ X)).trans (Iso.inv_hom_id_app _ _))
  | twist_naturality f =>
    exact isotopic_of_neutralHom h₁ ((congrArg (neutralHom h₁ f ≫ ·) (neutralHom_twist h₁ _)).trans
      ((NatTrans.naturality _ (neutralHom h₁ f)).trans
        (congrArg (· ≫ neutralHom h₁ f) (neutralHom_twist h₁ _)).symm))
  | twist_tensor X Y =>
    exact isotopic_of_neutralHom h₁ ((neutralHom_twist h₁ (X.tensor Y)).trans
      ((isTwist_pivotalTwist _ (neutralRow k hγ h₁ X) (neutralRow k hγ h₁ Y)).trans
        (congrArg₂ (fun a b => (β_ _ _).hom ≫ (β_ _ _).hom ≫ (a ⊗ₘ b)) (neutralHom_twist h₁ X).symm
          (neutralHom_twist h₁ Y).symm)))
  | cup_cap V => exact .cup_cap _ _ _
  | cap_cup V => exact .cap_cup _ _ _
  | twist_cup V =>
    let A := neutralRow k hγ h₁ (.of (V, true))
    have h := coevaluation_twist _ (rowDegree_ofRow (k := k) (hγ := hγ) h₁ (.of (V, true)))
    exact isotopic_of_neutralHom h₁ ((congrArg (fun f => η_ A Aᘁ ≫ f ▷ Aᘁ)
      (neutralHom_twist h₁ (.of (V, true)))).trans (h.trans (congrArg (fun f => η_ A Aᘁ ≫ A ◁ f)
        (neutralHom_twist h₁ (.of (V, false)))).symm))

end FurtherTheory.GraphHQFT.GraphDiagram

end
