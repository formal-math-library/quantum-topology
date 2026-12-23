import Canon.Lemmas.InfinityCat.FamilyTensor.EdgeValues
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges

/-!
# Maps of values of sections in a family receiving part of the objects

Let a map over the parameters send the objects of a coCartesian family that lie in a set `T` to
another family.  A map of colours over a point between values in `T` then gives a map in the fibre
of the other family, functorially, and squares along edges between objects of `T` are sent to
squares.

## Main definitions and results

* `InfinityCat.familyOver.colourFibre`: colours over a point as objects of the fibre.
* `InfinityCat.familyOver.mappedHom`: the map of a map of colours.
* `InfinityCat.familyOver.mappedHom_square`: squares are sent to squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

section Conjugation

universe w' w

variable {𝒞 : Type w} [Category.{w'} 𝒞] {𝒟 : Type*} [Category 𝒟]

/-- Composites of conjugates are conjugates. -/
theorem eqToHom_conj_comp {x y z x' y' z' : 𝒞} (h₁ : x' = x) (h₂ : y = y') (h₂' : y' = y)
    (h₃ : z = z') (m : x ⟶ y) (n : y ⟶ z) :
    (eqToHom h₁ ≫ m ≫ eqToHom h₂) ≫ eqToHom h₂' ≫ n ≫ eqToHom h₃ =
      eqToHom h₁ ≫ (m ≫ n) ≫ eqToHom h₃ := by
  subst_vars
  simp

/-- Functors carry conjugates to conjugates. -/
theorem exists_map_eqToHom_conj (F : 𝒞 ⥤ 𝒟) {x y x' y' : 𝒞} (h₁ : x' = x) (h₂ : y = y')
    (m : x ⟶ y) {g : 𝒟} {g' : 𝒟} {m₀ : g ⟶ g'} {k₁ : F.obj x = g} {k₂ : g' = F.obj y}
    (hm : F.map m = eqToHom k₁ ≫ m₀ ≫ eqToHom k₂) {z z' : 𝒟} (k₃ : z = F.obj x')
    (k₄ : F.obj y' = z') :
    ∃ h h', eqToHom k₃ ≫ F.map (eqToHom h₁ ≫ m ≫ eqToHom h₂) ≫ eqToHom k₄ =
      eqToHom h ≫ m₀ ≫ eqToHom h' := by
  subst_vars
  exact ⟨rfl, rfl, by simp [hm]⟩

/-- A faithful functor reflects conjugated squares. -/
theorem square_of_faithful (F : 𝒞 ⥤ 𝒟) [F.Faithful] {a b a' b' : 𝒞} {m : a ⟶ b} {n : b ⟶ b'}
    {l : a ⟶ a'} {m' : a' ⟶ b'} {A B A' B' : 𝒟} {m₀ : A ⟶ B} {β : B ⟶ B'} {α : A ⟶ A'}
    {m₀' : A' ⟶ B'} {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈}
    (hm : F.map m = eqToHom h₁ ≫ m₀ ≫ eqToHom h₂) (hn : F.map n = eqToHom h₃ ≫ β ≫ eqToHom h₄)
    (hl : F.map l = eqToHom h₅ ≫ α ≫ eqToHom h₆)
    (hm' : F.map m' = eqToHom h₇ ≫ m₀' ≫ eqToHom h₈) (h : m₀ ≫ β = α ≫ m₀') :
    m ≫ n = l ≫ m' :=
  F.map_injective (by
    rw [F.map_comp, F.map_comp, hm, hn, hl, hm']
    simp [reassoc_of% h])

end Conjugation

variable {X S P Z : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory P]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S}

variable (hq f) in
/-- The values of the sections over a point, in the fibre there. -/
def pointEval (c : P _⦋0⦌) :
    (underlying (pointSections hq f c).proj : SSet.{u}) ⟶
      (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) :=
  Subcomplex.lift (evalSection q f (NFin.pt 1) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ P)
      (stdSimplex.obj₀Equiv.symm 0))
    (range_le_fibre _ _ _ (by rw [evalSection_proj, const_app_vertex]))

variable (hq f) in
/-- A colour over a point as an object of the fibre there. -/
def colourFibre (c : P _⦋0⦌) :
    Colours (isOperatorCategory_homotopyIndex (pointSections hq f c)) ⥤
      ((truncation 2).obj (fibre (proj q f (NFin.pt 1)) c : SSet.{u})).HomotopyCategory :=
  coloursToUnderlying _ ⋙ mapHo (pointEval hq f c)

/-- Its image in the family is the value. -/
theorem colourFibre_comp_ι (c : P _⦋0⦌) :
    colourFibre hq f c ⋙ mapHo (fibre (proj q f (NFin.pt 1)) c).ι = pointValue hq f c :=
  (Functor.assoc _ _ _).trans (congrArg (coloursToUnderlying _ ⋙ ·)
    ((mapHo_comp _ _).symm.trans (congrArg mapHo (Subcomplex.lift_ι _ _))))

/-- **The sections over a point are the fibre there.** -/
theorem isIso_pointEval (c : P _⦋0⦌) : IsIso (pointEval hq f c) := by
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let h : (Δ[0] : SSet.{u}) ⟶ P := SSet.const c
  let F := fibre (proj q f (NFin.pt 1)) c
  have := (isCoCartesianFibration_proj (v := NFin.pt 1) (f := f) hq.1).1
  obtain ⟨φ, hφ⟩ := exists_lift hq.1 h (snd (Δ[0] : SSet.{u}) (F : SSet.{u}) ≫ F.ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (fun y e => by
      let s := (Δ[0] : SSet.{u}).δ 1 e
      have he : e = (Δ[0] : SSet.{u}).σ 0 s :=
        stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
      rw [he, σ_naturality_apply]
      exact isCoCartesianEdge_σ inferInstance _)
  have hto : (SSet.const o : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : φ ≫ pointEval hq f c = 𝟙 _ := by
    rw [← cancel_mono F.ι, Category.assoc, pointEval, Subcomplex.lift_ι, evalSection,
      comp_lift_const_assoc, hφ, lift_snd_assoc, Category.id_comp]
  have h₂ : pointEval hq f c ≫ φ = 𝟙 _ := by
    refine sectionFamily_hom_ext (h := h) ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, whiskerLeft_snd_assoc, pointEval,
      Subcomplex.lift_ι, evalSection, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (sectionFamily q f (NFin.pt 1) h)]
    refine congrArg (· ≫ _) ?_
    rw [comp_lift, comp_const, Category.comp_id]
    exact CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (stdSimplex.isTerminalObj₀.hom_ext _ _))
      ((lift_snd _ _).trans (Category.id_comp _).symm)
  exact ⟨φ, h₂, h₁⟩

/-- Colours over a point are the fibre there. -/
theorem isEquivalence_colourFibre (c : P _⦋0⦌) : (colourFibre hq f c).IsEquivalence := by
  have := isIso_pointEval (hq := hq) (f := f) c
  have : IsIso ((truncation 2).map (pointEval hq f c)) := inferInstance
  have hid : ∀ {Y Y' : SSet.{u}} (a : Y ⟶ Y') (b : Y' ⟶ Y), a ≫ b = 𝟙 Y →
      mapHo a ⋙ mapHo b = 𝟭 _ := fun a b h => by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hE : (mapHo (pointEval hq f c)).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (mapHo (pointEval hq f c)) (mapHo (inv (pointEval hq f c)))
      (eqToIso (hid _ _ (IsIso.hom_inv_id _)).symm)
      (eqToIso (hid _ _ (IsIso.inv_hom_id _)))).isEquivalence_functor
  let C := pointSections hq f c
  have := isEquivalence_underlyingToColours C
  have hK : (coloursToUnderlying C).IsEquivalence :=
    { faithful := ⟨fun {a b m m'} h => by
        rw [← underlyingToColours_map_underlyingHom C m, ← underlyingToColours_map_underlyingHom C m']
        exact congrArg (underlyingToColours C).map h⟩
      full := ⟨fun {a b} n => ⟨(underlyingToColours C).map n, (underlyingToColours C).map_injective
        (underlyingToColours_map_underlyingHom C _)⟩⟩
      essSurj := ⟨fun a => by
        obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective a
        exact ⟨(underlyingToColours C).obj (HomotopyCategory.mk v), ⟨eqToIso rfl⟩⟩⟩ }
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hK hE

variable (T : Set ((familyOver q f (NFin.pt 1)) _⦋0⦌))

/-- The objects of the fibre at a point that lie in `T`. -/
abbrev fibrePart (c : P _⦋0⦌) : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {x : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) _⦋0⦌ | x.1 ∈ T}

/-- Their inclusion in the objects of `T`. -/
def fibrePartToPart (c : P _⦋0⦌) :
    (fibrePart T c : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) :=
  Subcomplex.lift ((fibrePart T c).ι ≫ (fibre (proj q f (NFin.pt 1)) c).ι)
    (InfinityCat.range_le_fullSubcomplex _ fun x =>
      (InfinityCat.vertex_mem_fullSubcomplex_iff
        (P := {y : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) _⦋0⦌ | y.1 ∈ T}) _).1 x.2)

variable {T} {p : Z ⟶ P}
  (Φ : (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) ⟶ Z)
  (hΦ : Φ ≫ p = (InfinityCat.fullSubcomplex _ T).ι ≫ proj q f (NFin.pt 1))

/-- The map of the objects of `T` at a point to the fibre of the other family. -/
def mappedFibre (c : P _⦋0⦌) : (fibrePart T c : SSet.{u}) ⟶ (fibre p c : SSet.{u}) :=
  Subcomplex.lift (fibrePartToPart T c ≫ Φ) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hΦ, fibrePartToPart, Subcomplex.lift_ι_assoc, Category.assoc,
      fibre_ι_comp, comp_const]))

variable {c : P _⦋0⦌} {A B C : Colours (isOperatorCategory_homotopyIndex (pointSections hq f c))}
  {a b e : (fibrePart T c : SSet.{u}) _⦋0⦌}
  (hA : (colourFibre hq f c).obj A =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) c : SSet.{u})) a.1)
  (hB : (colourFibre hq f c).obj B =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) c : SSet.{u})) b.1)
  (hC : (colourFibre hq f c).obj C =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) c : SSet.{u})) e.1)

/-- The map among the objects of `T` at a point of a map of colours. -/
def partHom (m : A ⟶ B) :
    HomotopyCategory.mk (V := (truncation 2).obj (fibrePart T c : SSet.{u})) a ⟶
      HomotopyCategory.mk b :=
  haveI : Quasicategory (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) :=
    haveI := (isCoCartesianFibration_proj (v := NFin.pt 1) (f := f) hq.1).1
    quasicategory_fibre _ _
  haveI := full_mapHomotopyCategory_ι {x : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) _⦋0⦌ |
    x.1 ∈ T}
  (mapHo (fibrePart T c).ι).preimage (eqToHom hA.symm ≫ (colourFibre hq f c).map m ≫ eqToHom hB)

/-- **The map in the other family of a map of colours.** -/
def mappedHom (m : A ⟶ B) :
    HomotopyCategory.mk (V := (truncation 2).obj (fibre p c : SSet.{u}))
        ((mappedFibre Φ hΦ c).app _ a) ⟶
      HomotopyCategory.mk ((mappedFibre Φ hΦ c).app _ b) :=
  (mapHo (mappedFibre Φ hΦ c)).map (partHom hA hB m)

/-- The image of the part of a map is the map. -/
theorem map_partHom (m : A ⟶ B) :
    (mapHo (fibrePart T c).ι).map (partHom hA hB m) =
      eqToHom hA.symm ≫ (colourFibre hq f c).map m ≫ eqToHom hB := by
  have : Quasicategory (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) :=
    have := (isCoCartesianFibration_proj (v := NFin.pt 1) (f := f) hq.1).1
    quasicategory_fibre _ _
  have := full_mapHomotopyCategory_ι {x : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) _⦋0⦌ |
    x.1 ∈ T}
  exact (mapHo (fibrePart T c).ι).map_preimage _

/-- Composites go to composites. -/
theorem mappedHom_comp (m : A ⟶ B) (m' : B ⟶ C) :
    mappedHom Φ hΦ hA hC (m ≫ m') = mappedHom Φ hΦ hA hB m ≫ mappedHom Φ hΦ hB hC m' := by
  have : Quasicategory (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) :=
    have := (isCoCartesianFibration_proj (v := NFin.pt 1) (f := f) hq.1).1
    quasicategory_fibre _ _
  have := faithful_mapHomotopyCategory_ι {x : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) _⦋0⦌ |
    x.1 ∈ T}
  refine (congrArg _ ((mapHo (fibrePart T c).ι).map_injective ?_)).trans
    ((mapHo (mappedFibre Φ hΦ c)).map_comp (partHom hA hB m) (partHom hB hC m'))
  refine (map_partHom hA hC (m ≫ m')).trans (Eq.trans ?_
    ((Functor.map_comp _ (partHom hA hB m) (partHom hB hC m')).trans (congrArg₂ (· ≫ ·)
      (map_partHom hA hB m) (map_partHom hB hC m'))).symm)
  exact ((eqToHom_conj_comp hA.symm hB hB.symm hC _ _).trans (congrArg
    (fun z => eqToHom hA.symm ≫ z ≫ eqToHom hC) (Functor.map_comp _ m m').symm)).symm

/-- The image in the family of the map among the objects of `T`. -/
theorem map_fibrePartToPart_partHom (m : A ⟶ B) :
    ∃ h h', (mapHo (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι).map
        ((mapHo (fibrePartToPart T c)).map (partHom hA hB m)) =
      eqToHom h ≫ (pointValue hq f c).map m ≫ eqToHom h' := by
  have e₁ : mapHo (fibrePartToPart T c) ⋙
      mapHo (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι =
        mapHo (fibrePart T c).ι ⋙ mapHo (fibre (proj q f (NFin.pt 1)) c).ι :=
    (mapHo_comp _ _).symm.trans ((congrArg mapHo (Subcomplex.lift_ι _ _)).trans (mapHo_comp _ _))
  have hv : (mapHo (fibre (proj q f (NFin.pt 1)) c).ι).map ((colourFibre hq f c).map m) =
      eqToHom (Functor.congr_obj (colourFibre_comp_ι c) A) ≫ (pointValue hq f c).map m ≫
        eqToHom (Functor.congr_obj (colourFibre_comp_ι c) B).symm :=
    Functor.congr_hom (colourFibre_comp_ι c) m
  obtain ⟨h, h', he⟩ := exists_map_eqToHom_conj (mapHo (fibre (proj q f (NFin.pt 1)) c).ι) hA.symm
    hB ((colourFibre hq f c).map m) hv (Functor.congr_obj e₁ (HomotopyCategory.mk (V := (truncation 2).obj (fibrePart T c : SSet.{u})) a))
    (Functor.congr_obj e₁ (HomotopyCategory.mk (V := (truncation 2).obj (fibrePart T c : SSet.{u})) b)).symm
  exact ⟨h, h', (Functor.congr_hom e₁ (partHom hA hB m)).trans
    ((congrArg (fun z => eqToHom _ ≫ (mapHo (fibre (proj q f (NFin.pt 1)) c).ι).map z ≫ eqToHom _)
      (map_partHom hA hB m)).trans he)⟩

variable {d : P _⦋0⦌}
  {A' B' : Colours (isOperatorCategory_homotopyIndex (pointSections hq f d))}
  {a' b' : (fibrePart T d : SSet.{u}) _⦋0⦌}
  (hA' : (colourFibre hq f d).obj A' =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) d : SSet.{u})) a'.1)
  (hB' : (colourFibre hq f d).obj B' =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) d : SSet.{u})) b'.1)

/-- **Squares between objects of `T` go to squares.** -/
theorem mappedHom_square [Quasicategory (familyOver q f (NFin.pt 1))] (m : A ⟶ B) (m' : A' ⟶ B')
    (l : HomotopyCategory.mk (V := (truncation 2).obj
        (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}))
          ((fibrePartToPart T c).app _ a) ⟶ HomotopyCategory.mk ((fibrePartToPart T d).app _ a'))
    (n : HomotopyCategory.mk (V := (truncation 2).obj
        (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}))
          ((fibrePartToPart T c).app _ b) ⟶ HomotopyCategory.mk ((fibrePartToPart T d).app _ b'))
    {α : (pointValue hq f c).obj A ⟶ (pointValue hq f d).obj A'}
    {β : (pointValue hq f c).obj B ⟶ (pointValue hq f d).obj B'}
    (hl : ∃ h h', (mapHo (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι).map l =
      eqToHom h ≫ α ≫ eqToHom h')
    (hn : ∃ h h', (mapHo (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι).map n =
      eqToHom h ≫ β ≫ eqToHom h')
    (hsq : (pointValue hq f c).map m ≫ β = α ≫ (pointValue hq f d).map m') :
    (mapHo (fibre p c).ι).map (mappedHom Φ hΦ hA hB m) ≫ (mapHo Φ).map n =
      (mapHo Φ).map l ≫ (mapHo (fibre p d).ι).map (mappedHom Φ hΦ hA' hB' m') := by
  obtain ⟨h₁, h₂, hl⟩ := hl
  obtain ⟨h₃, h₄, hn⟩ := hn
  obtain ⟨h₅, h₆, hm⟩ := map_fibrePartToPart_partHom hA hB m
  obtain ⟨h₇, h₈, hm'⟩ := map_fibrePartToPart_partHom hA' hB' m'
  have := faithful_mapHomotopyCategory_ι T
  have key : (mapHo (fibrePartToPart T c)).map (partHom hA hB m) ≫ n =
      l ≫ (mapHo (fibrePartToPart T d)).map (partHom hA' hB' m') :=
    square_of_faithful (mapHo (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι)
      hm hn hl hm' hsq
  have e₂ : ∀ (c : P _⦋0⦌), mapHo (mappedFibre Φ hΦ c) ⋙ mapHo (fibre p c).ι =
      mapHo (fibrePartToPart T c) ⋙ mapHo Φ := fun c =>
    (mapHo_comp _ _).symm.trans ((congrArg mapHo (Subcomplex.lift_ι _ _)).trans (mapHo_comp _ _))
  have hc : (mapHo (fibre p c).ι).map (mappedHom Φ hΦ hA hB m) =
      (mapHo Φ).map ((mapHo (fibrePartToPart T c)).map (partHom hA hB m)) :=
    (Functor.congr_hom (e₂ c) (partHom hA hB m)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hd : (mapHo (fibre p d).ι).map (mappedHom Φ hΦ hA' hB' m') =
      (mapHo Φ).map ((mapHo (fibrePartToPart T d)).map (partHom hA' hB' m')) :=
    (Functor.congr_hom (e₂ d) (partHom hA' hB' m')).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine (congrArg (· ≫ (mapHo Φ).map n) hc).trans (Eq.trans ?_
    (congrArg ((mapHo Φ).map l ≫ ·) hd).symm)
  exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ key)).trans (Functor.map_comp _ _ _)

end InfinityCat.familyOver
