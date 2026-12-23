import Canon.Lemmas.InfinityCat.DualWords.CellPair

/-!
# Adjoint arrows act by adjoint functors

For the dual pair of words of an adjunction the two triangle identities hold, so the words of the
two adjoints act by adjoint functors.

## Main results

* `Supplements.CellReading.DualCells.exists_rightTriangle`,
  `Supplements.CellReading.DualCells.exists_leftTriangle`: the triangle identities.
* `Supplements.CellReading.nonempty_adjunction`: the adjunction.
-/

universe u v w w'

open CategoryTheory Simplicial Opposite HigherCat InfinityCat InfinityCat.DualWords
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction (ordinal IsLastVertex)
open SimplexCategory (δ σ mkOfSucc)

noncomputable section

namespace Supplements.CellReading

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {𝒜 : Type w} [Category.{v} 𝒜]
  {hY : ∀ k, IsSegalSpace (Y.obj k)} {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} {R : CellReading hY q}
  (h₀ : IsTrivialAtZero q)

/-- A part of a degenerate part that is the part itself. -/
theorem face_comp_id {N m n : ℕ} {ω : ((Y _⦋N⦌) _⦋0⦌) _⦋0⦌} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌} {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {k : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌} (h : g ≫ θ = θ') (h' : k ≫ θ' = θ) (hg : k ≫ g = 𝟙 _) :
    R.face (ω := ω) g h ≫ R.face k h' = 𝟙 _ :=
  (R.face_comp h h' hg (Category.id_comp θ)).trans (R.face_id rfl _)

/-- The identity of a part of dimension one is strongly cocartesian. -/
theorem isStronglyCocartesian_id {N : ℕ} {ω : ((Y _⦋N⦌) _⦋0⦌) _⦋0⦌}
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    q.IsStronglyCocartesian (ordHom (𝟙 (⦋1⦌ : SimplexCategory))) (𝟙 (R.part ω θ)) :=
  have : q.IsHomLift (𝟙 (ordinal 1)) (𝟙 (R.part ω θ)) := IsHomLift.id (R.obj_part θ)
  (Functor.IsStronglyCocartesian.of_isIso _ _ _ : q.IsStronglyCocartesian (𝟙 (ordinal 1)) _)

namespace DualCells

variable {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} (D : R.DualCells ω)

/-- The triangle identity for the left adjoint. -/
theorem exists_rightTriangle :
    ∃ t : (D.pair h₀).RightTriangle, ∀ {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜}
      (hr : IsTensored q r (ordinal 0) IsLastVertex) (m : (r ⋙ q).Fiber (ordinal 0)),
      haveI := isIso_valueMap hr t.μA t.cocartesian_μA m
      haveI := isIso_valueMap hr t.υA t.cocartesian_υA m
      valueMap hr t.κA (𝟙 m) ≫ inv (valueMap hr t.μA (𝟙 m)) ≫ valueMap hr t.νA (𝟙 m) ≫
        inv (valueMap hr t.υA (𝟙 m)) = 𝟙 _ := by
  let t : (D.pair h₀).RightTriangle :=
    { ABA := partWord R ω (δ 0)
      c₁ := wordCut _ _ _ (δ 3) (mkOfSucc 2) (R.face (δ 3))
        (R.face (θ' := edge 3 4) (mkOfSucc 2) ≫ D.k'.1) inferInstance
        (isStronglyCocartesian_comp _ inferInstance _) (by decide) (by decide) (by decide)
      c₂ := wordCut _ _ _ (mkOfSucc 0) (δ 0) (R.face (mkOfSucc 0))
        (R.face (θ' := triangle 2 3 4) (δ 0) ≫ D.τ.1) inferInstance
        (isStronglyCocartesian_comp _ inferInstance _) (by decide) (by decide) (by decide)
      assoc₁ := R.face_comp (by decide) (by decide) (by decide) (by decide)
      assoc₂ := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.assoc, reassoc_of% D.τ_two, D.s'_s, Category.comp_id]
        exact R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      assoc₃ := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.assoc, D.τ_zero, ← Category.assoc]
        exact congrArg (· ≫ _) (R.face_comp (by decide) (by decide) (by decide) (by decide)).symm
      cEA := wordCut _ _ _ (δ 1) (𝟙 _) (R.face (δ 1)) (𝟙 _) inferInstance
        (isStronglyCocartesian_id _) (by decide) (by decide) (by decide)
      cEA_right := rfl
      cAE := wordCut _ _ _ (𝟙 _) (δ 0) (𝟙 _)
        (R.face (θ' := vertex 2) (δ 0) ≫ (R.zero h₀ (vertex 2) (vertex 1)).1)
        (isStronglyCocartesian_id _) (isStronglyCocartesian_comp _ inferInstance _)
        (by decide) (by decide) (by decide)
      cAE_left := rfl
      UA := partWord R ω (triangle 1 3 4)
      cUA := wordCut _ _ _ (δ 2) (δ 0) (R.face (δ 2)) (R.face (θ' := edge 3 4) (δ 0) ≫ D.k'.1)
        inferInstance (isStronglyCocartesian_comp _ inferInstance _)
        (by decide) (by decide) (by decide)
      κA := wordHom _ _ (σ 0) (D.k.1 ≫ R.face (σ 0) ≫ D.unitBefore.1) (by decide) (by decide)
      κA_left := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        have e₁ : R.face (ω := ω) (θ := edge 3 4) (θ' := triangle 3 3 4) (σ 0) ≫
            R.face (θ' := edge 3 3) (δ 2) = R.face (θ' := vertex 3) (δ 1) ≫ R.face (σ 0) :=
          R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
        have e₂ : D.k.1 ≫ R.face (θ' := vertex 3) (δ 1) ≫ D.j.1 = R.face (δ 1) :=
          R.hom_ext_zero h₀ (δ 1) inferInstance inferInstance
        simp only [Category.assoc]
        rw [D.unitBefore_two, reassoc_of% e₁, D.face_unit', reassoc_of% e₂]
      κA_right := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        simp only [Category.assoc]
        rw [reassoc_of% D.unitBefore_zero, reassoc_of% (face_comp_id (R := R) (ω := ω)
          (θ := edge 3 4) (θ' := triangle 3 3 4) (g := σ 0) (k := δ 0) (by decide) (by decide)
          (by decide)), D.k_k', Category.comp_id]
      μA := wordHom _ _ (δ 1) (R.face (δ 1)) (by decide) (by decide)
      μA_left := R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      μA_right := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.comp_id, ← Category.assoc]
        exact congrArg (· ≫ _) (R.face_comp (by decide) (by decide) (by decide) (by decide)).symm
      AV := partWord R ω (triangle 1 2 2)
      cAV := wordCut _ _ _ (δ 2) (δ 0) (R.face (δ 2)) (R.face (δ 0)) inferInstance inferInstance
        (by decide) (by decide) (by decide)
      νA := wordHom _ _ (δ 2) (R.face (θ' := triangle 1 2 4) (δ 2) ≫ D.counitAfter.1)
        (by decide) (by decide)
      νA_left := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.comp_id, Category.assoc, D.counitAfter_two]
        exact (R.face_comp (by decide) (by decide) (by decide) (by decide)).symm
      νA_right := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.assoc, Category.assoc, D.τ_one, D.counitAfter_zero, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ _) (R.face_comp_eq (by decide) (by decide) (by decide) (by decide)
      (by decide))
      υA := wordHom _ _ (σ 1) (R.face (σ 1)) (by decide) (by decide)
      υA_left := (Category.comp_id _).trans (face_comp_id (by decide) (by decide) (by decide)).symm
      υA_right := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        have e : (R.zero (ω := ω) h₀ (vertex 2) (vertex 1)).1 ≫ (R.zero h₀ _ (vertex 2)).1 = 𝟙 _ :=
          (h₀ _ _ (R.obj_part _) (R.obj_part _)).unique inferInstance (IsHomLift.id (R.obj_part _))
        rw [toUnit, Category.assoc, reassoc_of% e]
        exact R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      cocartesian_μA := by
        refine cocartesian_face (h := ?_)
        decide
      cocartesian_υA := by
        refine cocartesian_face (h := ?_)
        decide }
  refine ⟨t, fun {𝒳} _ {r} hr m => ?_⟩
  have := isIso_valueMap hr t.μA t.cocartesian_μA m
  have := isIso_valueMap hr t.υA t.cocartesian_υA m
  let k : partWord R ω (triangle 1 3 4) ⟶ partWord R ω (edge 1 2) :=
    wordHom _ _ (δ 1) (R.face (θ' := edge 1 4) (δ 1) ≫ D.cl.1) (by decide) (by decide)
  let l : partWord R ω (triangle 1 2 2) ⟶ partWord R ω (edge 1 2) :=
    wordHom _ _ (δ 1) (R.face (δ 1)) (by decide) (by decide)
  refine valueMap_triangle hr (k := k) (l := l) (WordHom.ext ?_)
    (WordHom.ext ?_) (WordHom.ext ?_) m
  · change (D.k.1 ≫ R.face (σ 0) ≫ D.unitBefore.1) ≫ R.face (δ 1) ≫ D.cl.1 = 𝟙 _
    simp only [Category.assoc]
    rw [reassoc_of% D.unitBefore_one, reassoc_of% (face_comp_id (R := R) (ω := ω)
      (θ := edge 3 4) (θ' := triangle 3 3 4) (g := σ 0) (k := δ 1) (by decide) (by decide)
      (by decide)), D.triangle_left]
  · exact face_comp_id (by decide) (by decide) (by decide)
  · change R.face (θ := δ 0) (θ' := triangle 1 3 4) (δ 1) ≫ R.face (δ 1) ≫ D.cl.1 =
      (R.face (θ := δ 0) (δ 2) ≫ D.counitAfter.1) ≫ R.face (δ 1)
    rw [Category.assoc, D.counitAfter_one, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (R.face_comp_eq (by decide) (by decide) (by decide) (by decide)
      (by decide))

/-- The triangle identity for the right adjoint. -/
theorem exists_leftTriangle :
    ∃ t : (D.pair h₀).LeftTriangle, ∀ {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜}
      (hr : IsTensored q r (ordinal 0) IsLastVertex) (m : (r ⋙ q).Fiber (ordinal 0)),
      haveI := isIso_valueMap hr t.μB t.cocartesian_μB m
      haveI := isIso_valueMap hr t.υB t.cocartesian_υB m
      valueMap hr t.κB (𝟙 m) ≫ inv (valueMap hr t.μB (𝟙 m)) ≫ valueMap hr t.νB (𝟙 m) ≫
        inv (valueMap hr t.υB (𝟙 m)) = 𝟙 _ := by
  let t : (D.pair h₀).LeftTriangle :=
    { BAB := partWord R ω (δ 4)
      c₁ := wordCut _ _ _ (mkOfSucc 0) (δ 0) (R.face (θ' := edge 0 1) (mkOfSucc 0) ≫ D.s.1)
        (R.face (δ 0)) (isStronglyCocartesian_comp _ inferInstance _) inferInstance
        (by decide) (by decide) (by decide)
      c₂ := wordCut _ _ _ (δ 3) (mkOfSucc 2) (R.face (δ 3)) (R.face (mkOfSucc 2))
        inferInstance inferInstance (by decide) (by decide) (by decide)
      assoc₁ := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [← Category.assoc]
        exact congrArg (· ≫ _) (R.face_comp (by decide) (by decide) (by decide) (by decide))
      assoc₂ := R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      assoc₃ := (R.face_comp (by decide) (by decide) (by decide) (by decide)).symm
      cBE := wordCut _ _ _ (𝟙 _) (δ 0) (𝟙 _)
        (R.face (θ' := vertex 3) (δ 0) ≫ (R.zero h₀ (vertex 3) (vertex 1)).1)
        (isStronglyCocartesian_id _) (isStronglyCocartesian_comp _ inferInstance _)
        (by decide) (by decide) (by decide)
      cBE_left := rfl
      cEB := wordCut _ _ _ (δ 1) (𝟙 _)
        (R.face (θ' := vertex 2) (δ 1) ≫ (R.zero h₀ (vertex 2) (vertex 1)).1) (𝟙 _)
        (isStronglyCocartesian_comp _ inferInstance _) (isStronglyCocartesian_id _)
        (by decide) (by decide) (by decide)
      cEB_right := rfl
      BU := partWord R ω (triangle 0 1 3)
      cBU := wordCut _ _ _ (δ 2) (δ 0) (R.face (θ' := edge 0 1) (δ 2) ≫ D.s.1) (R.face (δ 0))
        (isStronglyCocartesian_comp _ inferInstance _) inferInstance
        (by decide) (by decide) (by decide)
      κB := wordHom _ _ (σ 1) (D.s'.1 ≫ R.face (σ 1) ≫ D.unitAfter.1) (by decide) (by decide)
      κB_left := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        simp only [Category.assoc]
        rw [reassoc_of% D.unitAfter_two, reassoc_of% (face_comp_id (R := R) (ω := ω)
          (θ := edge 0 1) (θ' := triangle 0 1 1) (g := σ 1) (k := δ 2) (by decide) (by decide)
          (by decide)), D.s'_s, Category.comp_id]
      κB_right := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        have e₁ : R.face (ω := ω) (θ := edge 0 1) (θ' := triangle 0 1 1) (σ 1) ≫
            R.face (θ' := edge 1 1) (δ 0) = R.face (θ' := vertex 1) (δ 0) ≫ R.face (σ 0) :=
          R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
        have e₂ : D.s'.1 ≫ R.face (θ' := vertex 1) (δ 0) =
            R.face (θ' := vertex 3) (δ 0) ≫ (R.zero h₀ (vertex 3) (vertex 1)).1 :=
          R.hom_ext_zero h₀ (δ 0) inferInstance inferInstance
        simp only [Category.assoc]
        rw [D.unitAfter_zero, reassoc_of% e₁, reassoc_of% e₂]
      μB := wordHom _ _ (δ 2) (R.face (δ 2)) (by decide) (by decide)
      μB_left := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.comp_id, ← Category.assoc]
        exact congrArg (· ≫ _) (R.face_comp (by decide) (by decide) (by decide) (by decide)).symm
      μB_right := R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      VB := partWord R ω (triangle 2 2 3)
      cVB := wordCut _ _ _ (δ 2) (δ 0) (R.face (δ 2)) (R.face (δ 0)) inferInstance inferInstance
        (by decide) (by decide) (by decide)
      νB := wordHom _ _ (δ 1) (R.face (θ' := triangle 0 2 3) (δ 1) ≫ D.counitBefore.1)
        (by decide) (by decide)
      νB_left := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.assoc, D.counitBefore_two, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (R.face_comp_eq (by decide) (by decide) (by decide) (by decide)
      (by decide))
      νB_right := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        rw [Category.comp_id, Category.assoc, D.counitBefore_zero]
        exact (R.face_comp (by decide) (by decide) (by decide) (by decide)).symm
      υB := wordHom _ _ (σ 0) (R.face (σ 0)) (by decide) (by decide)
      υB_left := by
        dsimp only [pair, wordCut, wordHom, partWord, word]
        have e : (R.zero (ω := ω) h₀ (vertex 2) (vertex 1)).1 ≫ (R.zero h₀ _ (vertex 2)).1 = 𝟙 _ :=
          (h₀ _ _ (R.obj_part _) (R.obj_part _)).unique inferInstance (IsHomLift.id (R.obj_part _))
        rw [toUnit, Category.assoc, reassoc_of% e]
        exact R.face_comp_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      υB_right := (Category.comp_id _).trans (face_comp_id (by decide) (by decide) (by decide)).symm
      cocartesian_μB := by
        refine cocartesian_face (h := ?_)
        decide
      cocartesian_υB := by
        refine cocartesian_face (h := ?_)
        decide }
  refine ⟨t, fun {𝒳} _ {r} hr m => ?_⟩
  have := isIso_valueMap hr t.μB t.cocartesian_μB m
  have := isIso_valueMap hr t.υB t.cocartesian_υB m
  let k : partWord R ω (triangle 0 1 3) ⟶ partWord R ω (edge 2 3) :=
    wordHom _ _ (δ 1) (R.face (θ' := edge 0 3) (δ 1) ≫ D.cr.1) (by decide) (by decide)
  let l : partWord R ω (triangle 2 2 3) ⟶ partWord R ω (edge 2 3) :=
    wordHom _ _ (δ 1) (R.face (δ 1)) (by decide) (by decide)
  refine valueMap_triangle hr (k := k) (l := l) (WordHom.ext ?_)
    (WordHom.ext ?_) (WordHom.ext ?_) m
  · change (D.s'.1 ≫ R.face (σ 1) ≫ D.unitAfter.1) ≫ R.face (δ 1) ≫ D.cr.1 = 𝟙 _
    have e : D.ru.1 ≫ D.cr.1 = D.s.1 := by
      rw [← Category.comp_id (D.ru.1 ≫ D.cr.1), ← D.s'_s, Category.assoc,
        reassoc_of% D.triangle_right]
    simp only [Category.assoc]
    rw [reassoc_of% D.unitAfter_one, reassoc_of% (face_comp_id (R := R) (ω := ω)
      (θ := edge 0 1) (θ' := triangle 0 1 1) (g := σ 1) (k := δ 1) (by decide) (by decide)
      (by decide)), e, D.s'_s]
  · exact face_comp_id (by decide) (by decide) (by decide)
  · change R.face (θ := δ 4) (θ' := triangle 0 1 3) (δ 2) ≫ R.face (δ 1) ≫ D.cr.1 =
      (R.face (θ := δ 4) (δ 1) ≫ D.counitBefore.1) ≫ R.face (δ 1)
    rw [Category.assoc, D.counitBefore_one, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (R.face_comp_eq (by decide) (by decide) (by decide) (by decide)
      (by decide))

end DualCells

variable (R)

include h₀ in
/-- **Adjoint arrows act by adjoint functors.** -/
theorem nonempty_adjunction {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf Y ω η ε) {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜}
    (hr : IsTensored q r (ordinal 0) IsLastVertex) :
    Nonempty (act hr (DualCells.partWord R ω (edge 2 3)) ⊣
      act hr (DualCells.partWord R ω (edge 1 2))) := by
  obtain ⟨D⟩ := R.nonempty_dualCells h
  obtain ⟨tA, hA⟩ := D.exists_rightTriangle h₀
  obtain ⟨tB, hB⟩ := D.exists_leftTriangle h₀
  exact ⟨(D.pair h₀).adjunction hr tA tB (hA hr) (hB hr)⟩

end Supplements.CellReading

end
