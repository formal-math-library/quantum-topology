/-
The 2-functors from the categorified quantum group of gl_0 to foams.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.FoamCategories.NFoam
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.FurtherTheory.Foamation.StrictShift
import Canon.Lemmas.FoamCategories.EmptySequence
import Canon.Lemmas.FoamCategories.PresentedFunctor.Completion
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# 2-functors given by a ring map and a map of shifts

The categorified quantum group of `gl_0` has one weight, its 1-morphisms are the formal sums of
shifts `1{t}` of the identity and its 2-morphisms matrices of scalars. An endomorphism `σ` of the
scalars and an endomorphism `τ` of the shifts give a 2-functor to foams: `1{t}` goes to the empty
web shifted by `τ t` and a scalar `r` to `σ r`.

* `FurtherTheory.Foamation.rescaledPseudofunctor`: the extension to shifted 1-morphisms of a
  2-functor that changes degrees by `τ`.
* `FurtherTheory.Foamation.scalarFunctor`: the 2-functor of `σ` and `τ`.
-/

universe u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat

noncomputable section

namespace FurtherTheory.Foamation

/-! ### Shifted 1-morphisms -/

section Rescaled

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]

open Grading

/-- The extension to shifted 1-morphisms of a 2-functor that changes degrees by `τ` and whose
constraints have degree zero: it takes `f{t}` to the image of `f` shifted by `τ t`. -/
def rescaledPseudofunctor (τ : ℤ →+ ℤ) (F : Pseudofunctor B C)
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g},
      η ∈ deg f g n → F.map₂ η ∈ deg (F.map f) (F.map g) (τ n))
    (hid : ∀ a : B, (F.mapId a).hom ∈ deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (F.mapComp f g).hom ∈ deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0) :
    Pseudofunctor (Shifted B) (Shifted C) where
  obj a := ⟨F.obj a.as⟩
  map f := Shifted.Hom.mk (F.map f.1) (τ f.2)
  map₂ η := ⟨F.map₂ η.1, mem_of_eq (map_sub τ _ _) (hdeg η.2)⟩
  map₂_id _ := Subtype.ext (F.map₂_id _)
  map₂_comp _ _ := Subtype.ext (F.map₂_comp _ _)
  mapId a :=
    { hom := ⟨(F.mapId a.as).hom,
        mem_of_eq (show (0 : ℤ) = τ 0 - 0 by simp) (hid a.as)⟩
      inv := ⟨(F.mapId a.as).inv,
        mem_of_eq (show (0 : ℤ) = 0 - τ 0 by simp) (inv_mem _ (hid a.as))⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  mapComp f g :=
    { hom := ⟨(F.mapComp f.1 g.1).hom,
        mem_of_eq (show 0 = τ (f.2 + g.2) - (τ f.2 + τ g.2) by simp) (hcomp f.1 g.1)⟩
      inv := ⟨(F.mapComp f.1 g.1).inv,
        mem_of_eq (show 0 = τ f.2 + τ g.2 - τ (f.2 + g.2) by simp) (inv_mem _ (hcomp f.1 g.1))⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  map₂_whisker_left _ _ _ _ := Subtype.ext (F.map₂_whisker_left _ _)
  map₂_whisker_right _ _ := Subtype.ext (F.map₂_whisker_right _ _)
  map₂_associator _ _ _ := Subtype.ext (F.map₂_associator _ _ _)
  map₂_left_unitor _ := Subtype.ext (F.map₂_left_unitor _)
  map₂_right_unitor _ := Subtype.ext (F.map₂_right_unitor _)

end Rescaled

/-! ### The scalars of the 2-morphisms -/

variable {k : Type u} [CommRing k]

/-- `gl_0` has no nodes. -/
theorem isEmpty_node : IsEmpty (Fin (0 - 1)) := inferInstanceAs (IsEmpty (Fin 0))

/-- So its diagrams have no layers. -/
theorem isEmpty_layer : IsEmpty (Layer (Letter (Fin (0 - 1)))
    (Gen (Fin (0 - 1)) (Fin 0 → ℤ) (LeftGen (Fin (0 - 1)) (Fin 0 → ℤ)))) :=
  ⟨fun l => by
    have := isEmpty_node
    rcases l.2.1 with ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ <;> exact isEmptyElim i⟩

/-- The relations hold for the model in which the generating diagrams are zero. -/
theorem charHom_rel : ∀ b x y ρ,
    ρ ∈ coreRel k (QuantumGroup.ReductiveDatum.gl 0).root (glQ k 0) b x y ∪
        extendedRel k (QuantumGroup.ReductiveDatum.gl 0).root
          (QuantumGroup.ReductiveDatum.gl 0).coroot (glBubble k 0) b x y →
      ρ ∈ cells k (act (QuantumGroup.ReductiveDatum.gl 0).root) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) b x y →
      Supported (act (QuantumGroup.ReductiveDatum.gl 0).root) Set.univ b x →
      Supported (act (QuantumGroup.ReductiveDatum.gl 0).root) Set.univ b y →
      charHom (k := k) (act (QuantumGroup.ReductiveDatum.gl 0).root) (Gen.dom leftDom)
        (Gen.cod leftCod) Set.univ (fun _ => 0) b ρ = 0 := by
  intro b x y ρ h _ _ _
  have := isEmpty_node
  simp [coreRel, extendedRel] at h

variable (k) in
/-- The diagrams of `gl_0`. -/
abbrev GlZeroDiagrams : Type :=
  KacMoody.U k (QuantumGroup.ReductiveDatum.gl 0).root (QuantumGroup.ReductiveDatum.gl 0).coroot
    (glQ k 0) (glBubble k 0)

variable {a b c : GlZeroDiagrams k}

/-- The scalar of a 2-morphism of the diagrams of `gl_0`. -/
def diagramScalar (f g : a ⟶ b) : (f ⟶ g) →ₗ[k] k :=
  PresentedBicategory.character (S := Set.univ) (val := fun _ => (0 : k)) charHom_rel f g

/-- The scalar of the class of a combination of diagrams is its constant coefficient. -/
theorem diagramScalar_cell {f g : a ⟶ b} {ρ}
    (hρ : ρ ∈ cells k (act (QuantumGroup.ReductiveDatum.gl 0).root) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 g.1) :
    diagramScalar f g (cell f g ρ hρ) =
      charHom (act (QuantumGroup.ReductiveDatum.gl 0).root) (Gen.dom leftDom) (Gen.cod leftCod)
        Set.univ (fun _ => 0) a.as ρ :=
  character_cell charHom_rel (supported_univ _ _) (supported_univ _ _) hρ

/-- The scalar of an identity is one. -/
theorem diagramScalar_id (f : a ⟶ b) : diagramScalar f f (𝟙 f) = 1 :=
  character_id charHom_rel (supported_univ _ _)

/-- Scalars multiply under vertical composition. -/
theorem diagramScalar_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    diagramScalar f h (η ≫ θ) = diagramScalar f g η * diagramScalar g h θ :=
  character_comp charHom_rel η θ

/-- Whiskering on the left keeps the scalar. -/
theorem diagramScalar_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    diagramScalar (f ≫ g) (f ≫ h) (f ◁ η) = diagramScalar g h η :=
  character_whiskerLeft charHom_rel f η (supported_univ _ _) (supported_univ _ _)

/-- Whiskering on the right keeps the scalar. -/
theorem diagramScalar_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    diagramScalar (f ≫ h) (g ≫ h) (η ▷ h) = diagramScalar f g η := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_cell η
  refine Eq.trans (congrArg (diagramScalar (f ≫ h) (g ≫ h)) (cell_whiskerRight h hρ)) ?_
  refine (diagramScalar_cell _).trans (Eq.trans ?_ (diagramScalar_cell hρ).symm)
  have key : (charHom (act (QuantumGroup.ReductiveDatum.gl 0).root) (Gen.dom leftDom)
      (Gen.cod leftCod) Set.univ (fun _ => (0 : k)) a.as).comp (whisk k h.1 []) =
      charHom (act (QuantumGroup.ReductiveDatum.gl 0).root) (Gen.dom leftDom) (Gen.cod leftCod)
        Set.univ (fun _ => 0) a.as :=
    FreeAlgebra.hom_ext (funext fun l => (isEmpty_layer.false l).elim)
  exact DFunLike.congr_fun key ρ

/-- A 2-morphism of a degree other than zero has scalar zero. -/
theorem diagramScalar_deg {f g : a ⟶ b} {d : ℤ} {η : f ⟶ g} (hη : η ∈ Grading.deg f g d)
    (hd : d ≠ 0) : diagramScalar f g η = 0 := by
  obtain ⟨ρ, hρ, hh, rfl⟩ := Hom₂.mem_degree_iff.1 hη
  refine (diagramScalar_cell hρ).trans ?_
  clear hρ hη
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    cases w with
    | nil => exact absurd hw.symm hd
    | cons l w => exact (isEmpty_layer.false l).elim
  | zero => exact map_zero _
  | add x y _ _ ix iy => rw [map_add, ix, iy, add_zero]
  | smul c x _ ix => rw [map_smul, ix, smul_zero]

/-- The scalar of an identification is one. -/
theorem diagramScalar_eqToHom {f g : a ⟶ b} (h : f = g) :
    diagramScalar f g (eqToHom h) = 1 := by
  subst h
  exact diagramScalar_id f

/-! ### Identifications -/

section Identification

variable {C : Type*}

/-- An identification composed with an identification is one. -/
theorem isId_comp [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ∃ h, f = eqToHom h) (hg : ∃ h, g = eqToHom h) : ∃ h, f ≫ g = eqToHom h := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, Category.id_comp _⟩

/-- Two identifications of the same objects are equal. -/
theorem isId_eq [Category C] {X Y : C} {f g : X ⟶ Y} (hf : ∃ h, f = eqToHom h)
    (hg : ∃ h, g = eqToHom h) : f = g := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  rfl

/-- A functor keeps identifications. -/
theorem isId_map {D : Type*} [Category C] [Category D] (P : C ⥤ D) {X Y : C} {f : X ⟶ Y}
    (hf : ∃ h, f = eqToHom h) : ∃ h, P.map f = eqToHom h := by
  obtain ⟨rfl, rfl⟩ := hf
  exact ⟨rfl, P.map_id _⟩

/-- Whiskering on the right keeps identifications. -/
theorem isId_whiskerRight [Bicategory C] {x y z : C} {f g : x ⟶ y} {η : f ⟶ g}
    (hη : ∃ h, η = eqToHom h) (K : y ⟶ z) : ∃ h, η ▷ K = eqToHom h := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, id_whiskerRight f K⟩

/-- Whiskering on the left keeps identifications. -/
theorem isId_whiskerLeft [Bicategory C] {x y z : C} {f g : y ⟶ z} {η : f ⟶ g}
    (K : x ⟶ y) (hη : ∃ h, η = eqToHom h) : ∃ h, K ◁ η = eqToHom h := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, whiskerLeft_id K f⟩

end Identification

/-! ### The 2-functor -/

section Functor

variable (k) (n : ℕ)

/-- The empty sequence of labels. -/
abbrev emptySequence : NFoamDiagrams k n := FoamTwoCategory.obj (some [])

variable {k n}

/-- Multiples of an identity have degree zero. -/
theorem smul_id_mem_deg {x y : NFoamDiagrams k n} (r : k) (f : x ⟶ y) :
    r • 𝟙 f ∈ Grading.deg f f 0 :=
  smul_mem_foamDegree r (Grading.id_mem f)

variable (n)

/-- The 2-functor from the diagrams of `gl_0` to the empty web that acts on scalars by `σ`. -/
def scalarDiagramFunctor (σ : k →+* k) :
    Pseudofunctor (GlZeroDiagrams k) (NFoamDiagrams k n) where
  obj _ := emptySequence k n
  map _ := 𝟙 (emptySequence k n)
  map₂ {_ _ f g} η := σ (diagramScalar f g η) • 𝟙 (𝟙 (emptySequence k n))
  map₂_id f := by simp [diagramScalar_id]
  map₂_comp η θ := by
    simp [diagramScalar_comp, Linear.comp_smul, smul_smul, mul_comm]
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_whisker_left f g h η := by
    simp only [diagramScalar_whiskerLeft, FoamTwoCategory.whiskerLeft_smul]
    simp [Linear.comp_smul, Linear.smul_comp]
  map₂_whisker_right η h := by
    simp only [diagramScalar_whiskerRight, FoamTwoCategory.smul_whiskerRight]
    simp [Linear.comp_smul, Linear.smul_comp]
  map₂_associator f g h := by
    rw [show diagramScalar _ _ (α_ f g h).hom = 1 by
      rw [Strict.associator_eqToIso]; exact diagramScalar_eqToHom (Category.assoc f g h)]
    simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, Strict.associator_eqToIso]
  map₂_left_unitor f := by
    rw [show diagramScalar _ _ (λ_ f).hom = 1 by
      rw [Strict.leftUnitor_eqToIso]; exact diagramScalar_eqToHom (Category.id_comp f)]
    simp
  map₂_right_unitor f := by
    rw [show diagramScalar _ _ (ρ_ f).hom = 1 by
      rw [Strict.rightUnitor_eqToIso]; exact diagramScalar_eqToHom (Category.comp_id f)]
    simp

/-- It is additive on 2-morphisms. -/
theorem scalarDiagramFunctor_add (σ : k →+* k) {f g : a ⟶ b} (η θ : f ⟶ g) :
    (scalarDiagramFunctor n σ).map₂ (η + θ) =
      (scalarDiagramFunctor n σ).map₂ η + (scalarDiagramFunctor n σ).map₂ θ := by
  show σ (diagramScalar f g (η + θ)) • 𝟙 (𝟙 (emptySequence k n)) = _
  rw [map_add, map_add]
  exact add_smul _ _ _

/-- It changes degrees by every `τ`, as only 2-morphisms of degree zero have a scalar. -/
theorem scalarDiagramFunctor_mem_deg (σ : k →+* k) (τ : ℤ →+ ℤ) {f g : a ⟶ b} {d : ℤ} {η : f ⟶ g}
    (hη : η ∈ Grading.deg f g d) :
    (scalarDiagramFunctor n σ).map₂ η ∈
      Grading.deg ((scalarDiagramFunctor n σ).map f) ((scalarDiagramFunctor n σ).map g) (τ d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact Grading.mem_of_eq (map_zero τ).symm (smul_id_mem_deg _ _)
  · have h0 : (scalarDiagramFunctor n σ).map₂ η = 0 := by
      show σ (diagramScalar f g η) • 𝟙 (𝟙 (emptySequence k n)) = 0
      rw [diagramScalar_deg hη hd, map_zero]
      exact zero_smul _ _
    rw [h0]
    exact zero_mem _

/-- The 2-functor from the categorified quantum group of `gl_0` to foams that sends the shift
`1{t}` of the identity to the empty web shifted by `τ t` and a scalar `r` to `σ r`. -/
def scalarFunctor (σ : k →+* k) (τ : ℤ →+ ℤ) : Pseudofunctor (CategorifiedGl k 0) (NFoam k n) :=
  formalSumsPseudofunctor
    (rescaledPseudofunctor τ (scalarDiagramFunctor n σ)
      (fun h => scalarDiagramFunctor_mem_deg n σ τ h) (fun _ => Grading.id_mem _)
      (fun _ _ => Grading.leftUnitor_inv_mem _))
    fun η θ => Subtype.ext (scalarDiagramFunctor_add n σ η.1 θ.1)

/-- It is additive. -/
theorem scalarFunctor_additive (σ : k →+* k) (τ : ℤ →+ ℤ) (x y : CategorifiedGl k 0) :
    ((scalarFunctor n σ τ).mapFunctor x y).Additive :=
  ⟨fun {_ _ η θ} => funext fun p => funext fun q =>
    Subtype.ext (scalarDiagramFunctor_add n σ (η p q).1 (θ p q).1)⟩

/-- It is semilinear over `σ`. -/
theorem scalarFunctor_semilinear (σ : k →+* k) (τ : ℤ →+ ℤ) {x y : CategorifiedGl k 0}
    {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G) (h : ∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1)
    (p : F.ι) (q : G.ι) :
    ((scalarFunctor n σ τ).map₂ ψ p q).1 =
      σ r • ((scalarFunctor n σ τ).map₂ η p q).1 + ((scalarFunctor n σ τ).map₂ θ p q).1 := by
  show σ (diagramScalar _ _ (ψ p q).1) • 𝟙 (𝟙 (emptySequence k n)) =
    σ r • σ (diagramScalar _ _ (η p q).1) • 𝟙 (𝟙 (emptySequence k n)) +
      σ (diagramScalar _ _ (θ p q).1) • 𝟙 (𝟙 (emptySequence k n))
  rw [h p q, map_add, map_smul, smul_eq_mul, map_add, map_mul, add_smul, mul_smul]

/-- The foam of an identification of shifted webs is an identification. -/
theorem fst_eqToHom {f g : Shifted.Hom (B := NFoamDiagrams k n) ⟨emptySequence k n⟩
    ⟨emptySequence k n⟩} (h : f = g) : (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by
  subst h
  rfl

/-- Its composition constraint is an identification. -/
theorem scalarFunctor_mapComp (σ : k →+* k) {x y z : CategorifiedGl k 0} (F : x ⟶ y)
    (G : y ⟶ z) :
    ∃ h, ((scalarFunctor n σ (AddMonoidHom.id ℤ)).mapComp F G).hom = eqToHom h := by
  let X : F.ι × G.ι → Shifted.Hom (B := NFoamDiagrams k n) ⟨emptySequence k n⟩
      ⟨emptySequence k n⟩ := fun p =>
    Shifted.Hom.mk (𝟙 (emptySequence k n)) ((F.X p.1).2 + (G.X p.2).2)
  let Y : F.ι × G.ι → Shifted.Hom (B := NFoamDiagrams k n) ⟨emptySequence k n⟩
      ⟨emptySequence k n⟩ := fun p =>
    Shifted.Hom.mk (𝟙 (emptySequence k n) ≫ 𝟙 (emptySequence k n)) ((F.X p.1).2 + (G.X p.2).2)
  have h : ∀ p, X p = Y p := fun p => Prod.ext (Category.id_comp _).symm rfl
  refine ⟨(Mat_.mk_congr h : ((scalarFunctor n σ (AddMonoidHom.id ℤ)).map (F ≫ G)) =
    (scalarFunctor n σ (AddMonoidHom.id ℤ)).map F ≫
      (scalarFunctor n σ (AddMonoidHom.id ℤ)).map G), ?_⟩
  refine Eq.trans ?_ (Mat_.eqToHom_eq_diag h).symm
  have hφ : (fun p : F.ι × G.ι => ((rescaledPseudofunctor (AddMonoidHom.id ℤ)
      (scalarDiagramFunctor n σ)
      (fun h => scalarDiagramFunctor_mem_deg n σ (AddMonoidHom.id ℤ) h)
      (fun _ => Grading.id_mem _) (fun _ _ => Grading.leftUnitor_inv_mem _)).mapComp
        (F.X p.1) (G.X p.2)).hom) = fun p => eqToHom (h p) := funext fun p => Subtype.ext (by
    refine Eq.trans ?_ (fst_eqToHom n (h p)).symm
    show (λ_ (𝟙 (emptySequence k n))).inv = _
    rw [Strict.leftUnitor_eqToIso]
    rfl)
  show matDiag _ = Mat_.diag _
  rw [← hφ]
  rfl

attribute [local instance] Shifted.formalSumsHomShift

/-- If it keeps shifts it commutes with them naturally, coherently and compatibly with composition:
all the isomorphisms are identifications. -/
theorem scalarFunctor_commShift (σ : k →+* k) {Φ : Pseudofunctor (CategorifiedGl k 0) (NFoam k n)}
    (hΦ : Φ = scalarFunctor n σ (AddMonoidHom.id ℤ)) :
    ∃ c : ∀ x y : CategorifiedGl k 0, (Φ.mapFunctor x y).CommShift ℤ,
      (∀ (x y z : CategorifiedGl k 0) (F : x ⟶ y) (G : y ⟶ z) (t : ℤ)
        (h : (F⟦t⟧ ≫ G) = (F ≫ G)⟦t⟧) (h' : ((Φ.map F)⟦t⟧ ≫ Φ.map G) = (Φ.map F ≫ Φ.map G)⟦t⟧),
        Φ.map₂ (eqToHom h) ≫ ((c x z).commShiftIso t).hom.app (F ≫ G) ≫
            ((Φ.mapComp F G).hom)⟦t⟧' =
          (Φ.mapComp (F⟦t⟧) G).hom ≫ ((c x y).commShiftIso t).hom.app F ▷ Φ.map G ≫
            eqToHom h') ∧
      ∀ (x y z : CategorifiedGl k 0) (F : x ⟶ y) (G : y ⟶ z) (t : ℤ)
        (h : F ≫ G⟦t⟧ = (F ≫ G)⟦t⟧) (h' : Φ.map F ≫ (Φ.map G)⟦t⟧ = (Φ.map F ≫ Φ.map G)⟦t⟧),
        Φ.map₂ (eqToHom h) ≫ ((c x z).commShiftIso t).hom.app (F ≫ G) ≫
            ((Φ.mapComp F G).hom)⟦t⟧' =
          (Φ.mapComp F (G⟦t⟧)).hom ≫ Φ.map F ◁ ((c y z).commShiftIso t).hom.app G ≫
            eqToHom h' := by
  subst hΦ
  refine ⟨fun a b => commShiftOfEq _ (isStrictShift_formalSums a b)
    (isStrictShift_formalSums _ _) (fun t M => rfl) (fun t {M N} φ => ?_), ?_, ?_⟩
  · refine (Category.comp_id _).trans ((Category.id_comp _).trans ?_).symm
    funext p q
    rfl
  · intro a b d F G t h h'
    exact isId_eq
      (isId_comp (isId_map ((scalarFunctor n σ (AddMonoidHom.id ℤ)).mapFunctor a d) ⟨_, rfl⟩)
        (isId_comp ⟨rfl, rfl⟩ (isId_map (shiftFunctor _ t) (scalarFunctor_mapComp n σ F G))))
      (isId_comp (scalarFunctor_mapComp n σ (F⟦t⟧) G)
        (isId_comp (isId_whiskerRight ⟨rfl, rfl⟩ _) ⟨_, rfl⟩))
  · intro a b d F G t h h'
    exact isId_eq
      (isId_comp (isId_map ((scalarFunctor n σ (AddMonoidHom.id ℤ)).mapFunctor a d) ⟨_, rfl⟩)
        (isId_comp ⟨rfl, rfl⟩ (isId_map (shiftFunctor _ t) (scalarFunctor_mapComp n σ F G))))
      (isId_comp (scalarFunctor_mapComp n σ F (G⟦t⟧))
        (isId_comp (isId_whiskerLeft _ ⟨rfl, rfl⟩) ⟨_, rfl⟩))

end Functor

/-! ### Which of them are graded -/

section Field

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {σ : k →+* k} {τ : ℤ →+ ℤ}

variable (k) in
/-- The only weight of `gl_0`. -/
abbrev glZeroWeight : CategorifiedGl k 0 :=
  FormalSums.of ⟨(KacMoody.U.obj k (QuantumGroup.ReductiveDatum.gl 0).root
    (QuantumGroup.ReductiveDatum.gl 0).coroot (glQ k 0) (glBubble k 0) 0 : GlZeroDiagrams k)⟩

omit [CharZero k] in
/-- Scalars are seen by a combination of foams on a web that is not zero. -/
theorem smul_inj_of_add_eq {x y : NFoamDiagrams k n} {f : x ⟶ y} (hf : 𝟙 f ≠ 0) {r s : k}
    {η : f ⟶ f} (h : r • 𝟙 f + η = s • 𝟙 f + η) : r = s := by
  have e := add_right_cancel h
  rw [← sub_eq_zero, ← sub_smul] at e
  by_contra hr
  exact hf ((smul_eq_zero_iff_right (sub_ne_zero.2 hr)).1 e)

variable (k n) in
/-- The identity web on the empty sequence is not zero. -/
theorem id_id_emptySequence_ne_zero : 𝟙 (𝟙 (emptySequence k n)) ≠ 0 :=
  NFoamDiagrams.id_ne_zero _ (Option.some_ne_none _)

/-- If it is linear then `σ` is the identity. -/
theorem scalarFunctor_eq_id_of_linear
    (h : ∀ {x y : CategorifiedGl k 0} {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G),
      (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
        ∀ p q, ((scalarFunctor n σ τ).map₂ ψ p q).1 =
          r • ((scalarFunctor n σ τ).map₂ η p q).1 + ((scalarFunctor n σ τ).map₂ θ p q).1) :
    σ = RingHom.id k := by
  ext r
  let F : glZeroWeight k ⟶ glZeroWeight k := 𝟙 _
  let ψ : F ⟶ F := fun p q => ⟨r • ((𝟙 F : F ⟶ F) p q).1,
    Submodule.smul_mem (Hom₂.degree _ _ _ _ _ _) r ((𝟙 F : F ⟶ F) p q).2⟩
  have hψ : ∀ p q, (ψ p q).1 = r • ((𝟙 F : F ⟶ F) p q).1 + ((0 : F ⟶ F) p q).1 :=
    fun p q => (add_zero _).symm
  have hi : ((scalarFunctor n σ τ).map₂ (𝟙 F) PUnit.unit PUnit.unit).1 =
      𝟙 (𝟙 (emptySequence k n)) :=
    (congrArg (fun A => (A PUnit.unit PUnit.unit).1) ((scalarFunctor n σ τ).map₂_id F)).trans
      (congrArg Subtype.val (Mat_.id_apply_self ((scalarFunctor n σ τ).map F) PUnit.unit))
  have e := (scalarFunctor_semilinear n σ τ r (𝟙 F) 0 ψ hψ PUnit.unit PUnit.unit).symm.trans
    (h r (𝟙 F) 0 ψ hψ PUnit.unit PUnit.unit)
  rw [hi] at e
  exact smul_inj_of_add_eq (id_id_emptySequence_ne_zero k n) e

attribute [local instance] Shifted.formalSumsHomShift

omit [CharZero k] in
/-- A foam on the empty sequence of a degree other than zero is zero. -/
theorem eq_zero_of_deg {f g : emptySequence k n ⟶ emptySequence k n} {d : ℤ} {η : f ⟶ g}
    (h : η ∈ Grading.deg f g d) (hd : d ≠ 0) : η = 0 := by
  by_cases hf : Limits.IsZero f
  · exact hf.eq_of_src _ _
  by_cases hg : Limits.IsZero g
  · exact hg.eq_of_tgt _ _
  refine (EmptySequence.scalar_spec rfl hf hg η).trans ?_
  rw [EmptySequence.scalar_of_deg rfl hf hg h hd, zero_smul]

/-- If it keeps the shifts of the identity then `τ` is the identity. -/
theorem scalarFunctor_eq_id_of_shift
    (h : ∀ t : ℤ, Nonempty ((scalarFunctor n σ τ).map ((𝟙 (glZeroWeight k))⟦t⟧) ≅
      ((scalarFunctor n σ τ).map (𝟙 (glZeroWeight k)))⟦t⟧)) : τ = AddMonoidHom.id ℤ := by
  refine AddMonoidHom.ext fun t => ?_
  obtain ⟨e⟩ := h t
  by_contra ht
  have hd : (e.hom PUnit.unit PUnit.unit).1 = 0 :=
    eq_zero_of_deg (e.hom PUnit.unit PUnit.unit).2 (by
      show τ (0 + t) - (τ 0 + t) ≠ 0
      simpa using sub_ne_zero.2 ht)
  have hc : (e.hom PUnit.unit PUnit.unit).1 ≫ (e.inv PUnit.unit PUnit.unit).1 =
      𝟙 (𝟙 (emptySequence k n)) :=
    (congrArg Subtype.val (Fintype.sum_unique fun p : PUnit =>
      e.hom PUnit.unit p ≫ e.inv p PUnit.unit)).symm.trans
      ((congrArg (fun A => (A PUnit.unit PUnit.unit).1) e.hom_inv_id).trans
        (congrArg Subtype.val (Mat_.id_apply_self
          ((scalarFunctor n σ τ).map ((𝟙 (glZeroWeight k))⟦t⟧)) PUnit.unit)))
  rw [hd, Limits.zero_comp] at hc
  exact id_id_emptySequence_ne_zero k n hc.symm

end Field

end FurtherTheory.Foamation
