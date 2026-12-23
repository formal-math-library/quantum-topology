import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.AssociativityAlong

/-!
# Associativity of composition of loops along an object

* `exists_composite_degenerate`: every grid three long along `x` is composed, along the identity,
  of two grids with an identity in the last and in the first place along `x`.
* `associatesAlong_of_interchange`: in a complete fold Segal space a product that is unital along
  `x` and interchanges with composition along the identity is associative along `x`.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherFusion

universe u v w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory BraidedCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} (hX : IsCompleteNFoldSegal X) (x : X.Obj)

/-- A grid three long along `x` is the triple of its columns. -/
theorem isEquivalence_columnTriple :
    ((ChainDiagram.functor (columnMap hX x (SimplexCategory.mkOfSucc (0 : Fin 3)))).prod'
      (ChainDiagram.functor (rowFace hX x (SimplexCategory.δ (0 : Fin 4))) ⋙
        (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))).prod'
          (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))))).IsEquivalence :=
  have := isEquivalence_columnCons hX x 2
  have := isEquivalence_columnPair hX x
  isEquivalence_prod'_comp _ _ _

include hX in
/-- Every grid three long along `x` is composed, along the identity, of two grids with an identity
in the last and in the first place along `x`. -/
theorem exists_composite_degenerate (T : hoCat (gridSpace X x ⦋3⦌ ⦋1⦌)) :
    ∃ (U V : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) (W : hoCat (gridSpace X x ⦋3⦌ ⦋2⦌)),
      Nonempty ((hoCat.map (gridMap X x (SimplexCategory.σ (2 : Fin 3)) (𝟙 ⦋1⦌))).obj U ≅
          (hoCat.map (gridMap X x (𝟙 ⦋3⦌) (SimplexCategory.δ (0 : Fin 3)))).obj W) ∧
      Nonempty ((hoCat.map (gridMap X x (SimplexCategory.σ (0 : Fin 3)) (𝟙 ⦋1⦌))).obj V ≅
          (hoCat.map (gridMap X x (𝟙 ⦋3⦌) (SimplexCategory.δ (2 : Fin 3)))).obj W) ∧
      Nonempty ((hoCat.map (gridMap X x (𝟙 ⦋3⦌) (SimplexCategory.δ (1 : Fin 3)))).obj W ≅ T) := by
  let P := rowDiagram hX x 3
  let Q := loopDiagram hX x
  let := P.monoidalCategory
  let := Q.monoidalCategory
  let := (rowDiagram hX x 0).monoidalCategory
  let T₀ : P.Underlying := T
  let F := fun φ : ⦋3⦌ ⟶ ⦋3⦌ => (ChainDiagram.functor (rowFace hX x φ)).obj T₀
  let φ₁ : ⦋3⦌ ⟶ ⦋3⦌ := SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)
  let φ₂ : ⦋3⦌ ⟶ ⦋3⦌ := SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) ≫
    SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)
  let W : P.Level ⦋2⦌ := ChainDiagram.lift₂ (F φ₁) (F φ₂)
  have col : ∀ (f : ⦋1⦌ ⟶ ⦋3⦌) (φ : ⦋3⦌ ⟶ ⦋3⦌) {c : ⦋1⦌ ⟶ ⦋3⦌}, f ≫ φ = c →
      (ChainDiagram.functor (columnMap hX x f)).obj (F φ) =
        (ChainDiagram.functor (columnMap hX x c)).obj T₀ := fun f φ {c} h =>
    Functor.congr_obj (congrArg (fun Φ => ChainDiagram.functor Φ)
      (rowFace_comp_columnMap hX x φ f h)) T₀
  obtain ⟨t, -, -⟩ := ChainDiagram.exists_trivialisation
    (columnMap hX x (SimplexCategory.σ (0 : Fin 1))) (unique_hom_rowZero hX x)
  have triv : ∀ (f : ⦋1⦌ ⟶ ⦋3⦌) (φ : ⦋3⦌ ⟶ ⦋3⦌) (z : ⦋0⦌ ⟶ ⦋3⦌),
      f ≫ φ = SimplexCategory.σ (0 : Fin 1) ≫ z →
      Nonempty ((ChainDiagram.functor (columnMap hX x f)).obj (F φ) ≅ 𝟙_ Q.Underlying) :=
    fun f φ z h => ⟨eqToIso ((col f φ h).trans (Functor.congr_obj
      (congrArg (fun Φ => ChainDiagram.functor Φ)
        (rowFace_comp_columnMap hX x z (SimplexCategory.σ (0 : Fin 1)) rfl)) T₀).symm) ≪≫
      t ((ChainDiagram.functor (rowFace hX x z)).obj T₀)⟩
  have left : ∀ f : ⦋1⦌ ⟶ ⦋3⦌, (f ≫ φ₁ = f) →
      (∃ z, f ≫ φ₂ = SimplexCategory.σ (0 : Fin 1) ≫ z) →
      Nonempty ((ChainDiagram.functor (columnMap hX x f)).obj (F φ₁ ⊗ F φ₂) ≅
        (ChainDiagram.functor (columnMap hX x f)).obj T₀) := fun f h₁ ⟨z, h₂⟩ => by
    let := ChainDiagram.functorMonoidal (columnMap hX x f)
    obtain ⟨j⟩ := triv f φ₂ z h₂
    exact ⟨(Functor.Monoidal.μIso (ChainDiagram.functor (columnMap hX x f)) _ _).symm ≪≫
      (eqToIso (col f φ₁ h₁) ⊗ᵢ j) ≪≫ ρ_ _⟩
  have right : ∀ f : ⦋1⦌ ⟶ ⦋3⦌, (f ≫ φ₂ = f) →
      (∃ z, f ≫ φ₁ = SimplexCategory.σ (0 : Fin 1) ≫ z) →
      Nonempty ((ChainDiagram.functor (columnMap hX x f)).obj (F φ₁ ⊗ F φ₂) ≅
        (ChainDiagram.functor (columnMap hX x f)).obj T₀) := fun f h₂ ⟨z, h₁⟩ => by
    let := ChainDiagram.functorMonoidal (columnMap hX x f)
    obtain ⟨j⟩ := triv f φ₁ z h₁
    exact ⟨(Functor.Monoidal.μIso (ChainDiagram.functor (columnMap hX x f)) _ _).symm ≪≫
      (j ⊗ᵢ eqToIso (col f φ₂ h₂)) ≪≫ λ_ _⟩
  obtain ⟨i₀⟩ := left (SimplexCategory.mkOfSucc (0 : Fin 3)) (by ext i; fin_cases i <;> rfl)
    ⟨SimplexCategory.const ⦋0⦌ ⦋3⦌ 2, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨i₁⟩ := left (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (by ext i; fin_cases i <;> rfl)
    ⟨SimplexCategory.const ⦋0⦌ ⦋3⦌ 2, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨i₂⟩ := right (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
    (by ext i; fin_cases i <;> rfl)
    ⟨SimplexCategory.const ⦋0⦌ ⦋3⦌ 2, by ext i; fin_cases i <;> rfl⟩
  have hcol : ∀ (f : ⦋1⦌ ⟶ ⦋2⦌) (S : P.Underlying),
      (ChainDiagram.functor (columnMap hX x f)).obj
          ((ChainDiagram.functor (rowFace hX x (SimplexCategory.δ (0 : Fin 4)))).obj S) =
        (ChainDiagram.functor (columnMap hX x (f ≫ SimplexCategory.δ (0 : Fin 4)))).obj S :=
    fun f S => Functor.congr_obj (congrArg (fun Φ => ChainDiagram.functor Φ)
      (rowFace_comp_columnMap hX x (SimplexCategory.δ (0 : Fin 4)) f rfl)) S
  have := isEquivalence_columnTriple hX x
  let K := (ChainDiagram.functor (columnMap hX x (SimplexCategory.mkOfSucc (0 : Fin 3)))).prod'
    (ChainDiagram.functor (rowFace hX x (SimplexCategory.δ (0 : Fin 4))) ⋙
      (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))).prod'
        (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))))
  let e : F φ₁ ⊗ F φ₂ ≅ T₀ := K.preimageIso (Iso.prod i₀ (Iso.prod
    (eqToIso (hcol _ _) ≪≫ i₁ ≪≫ eqToIso (hcol _ T₀).symm)
    (eqToIso (hcol _ _) ≪≫ i₂ ≪≫ eqToIso (hcol _ T₀).symm)))
  refine ⟨(hoCat.map (gridMap X x (SimplexCategory.δ (3 : Fin 4)) (𝟙 ⦋1⦌))).obj T,
    (hoCat.map (gridMap X x (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)) (𝟙 ⦋1⦌))).obj T, W, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact eqToIso ((map_gridMap_obj_map_gridMap _ _ _ _ rfl (Category.id_comp _) T).trans
      (Functor.congr_obj (map_gridMap_one hX x φ₁) T₀)) ≪≫
          (ChainDiagram.fstIso (F φ₁) (F φ₂)).symm ≪≫
      eqToIso (Functor.congr_obj (map_gridMap_id x _) W).symm
  · exact eqToIso ((map_gridMap_obj_map_gridMap _ _ _ _ rfl (Category.id_comp _) T).trans
      (Functor.congr_obj (map_gridMap_one hX x φ₂) T₀)) ≪≫
          (ChainDiagram.sndIso (F φ₁) (F φ₂)).symm ≪≫
      eqToIso (Functor.congr_obj (map_gridMap_id x _) W).symm
  · exact eqToIso (Functor.congr_obj (map_gridMap_id x _) W) ≪≫ e

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}

include hX in
/-- In a complete fold Segal space a product that is unital along `x` and interchanges with
composition along the identity is associative along `x`. -/
theorem associatesAlong_of_interchange
    (τ : (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (1 : Fin 3)))
    (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    (u : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌))
    (hl : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((u.hom.app
              ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x G (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv) ▷
              (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (hr : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (ρ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T ◁
            (u.hom.app
                ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
              (cellCompIso X x G (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl
                (Category.id_comp _) T).inv)) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (hI : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      ((horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (0 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
          (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (2 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
        (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T)).hom =
      tensorμ ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3))
            (SimplexCategory.δ (0 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3))
            (SimplexCategory.δ (0 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3))
            (SimplexCategory.δ (2 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3))
            (SimplexCategory.δ (2 : Fin 3))).obj T) ≫
        ((compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T)).hom ⊗ₘ
          (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T)).hom) ≫
          (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (1 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom)
    (T : hoCat (gridSpace X x ⦋3⦌ ⦋1⦌)) :
    AssociatesAlong η (𝟙 ⦋1⦌) T := by
  obtain ⟨U, V, W, ⟨iU⟩, ⟨iV⟩, ⟨iT⟩⟩ := exists_composite_degenerate hX x T
  have h₀ := (associatesAlong_map_row (η := η) (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)
    (Category.id_comp _) W).1 ((associatesAlong_of_last_unit u hr U).of_iso iU)
  have h₂ := (associatesAlong_map_row (η := η) (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)
    (Category.id_comp _) W).1 ((associatesAlong_of_first_unit u hl V).of_iso iV)
  exact ((associatesAlong_map_row (η := η) (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)
    (Category.id_comp _) W).2 (associatesAlong_composite τ hI W h₀ h₂)).of_iso iT

end HigherFusion

end

end FurtherTheory.FusionLoops
