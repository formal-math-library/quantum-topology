import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionDual
import Canon.Lemmas.InfinityCat.DualWords.CellDuality

/-!
# The dual pair of words of an adjunction

The arrows of an adjunction, read over the objects of `Δᵒᵖ`, give a dual pair of words: the words of
the two adjoints, with the unit and the counit between their composites and empty words.

## Main definitions and results

* `Supplements.CellReading.IsTrivialAtZero`: there is one arrow between two objects over `[0]`.
* `Supplements.CellReading.DualCells.pair`: the dual pair.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat InfinityCat.DualWords
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction (ordinal IsLastVertex)
open SimplexCategory (δ σ mkOfSucc)

noncomputable section

namespace Supplements.CellReading

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {𝒜 : Type w} [Category.{v} 𝒜]
  {hY : ∀ k, IsSegalSpace (Y.obj k)} {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} (R : CellReading hY q)

variable (q) in
/-- There is exactly one arrow over the identity between two objects over `[0]`. -/
def IsTrivialAtZero : Prop :=
  ∀ x y : 𝒜, q.obj x = ordinal 0 → q.obj y = ordinal 0 →
    ∃! f : x ⟶ y, q.IsHomLift (𝟙 (ordinal 0)) f

variable (h₀ : IsTrivialAtZero q)

section Zero

variable {N : ℕ} {ω : ((Y _⦋N⦌) _⦋0⦌) _⦋0⦌}

/-- The arrow between two vertices. -/
def zero (a b : (⦋0⦌ : SimplexCategory) ⟶ ⦋N⦌) : R.Over ω a b :=
  ⟨_, (h₀ (R.part ω a) (R.part ω b) (R.obj_part a) (R.obj_part b)).exists.choose_spec⟩

include h₀ in
/-- Arrows to a vertex over the same map are equal. -/
theorem hom_ext_zero {m : ℕ} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {a : (⦋0⦌ : SimplexCategory) ⟶ ⦋N⦌} (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌)
    {φ ψ : R.part ω θ ⟶ R.part ω a} (hφ : q.IsHomLift (ordHom g) φ)
    (hψ : q.IsHomLift (ordHom g) ψ) : φ = ψ := by
  have hc := R.isStronglyCocartesian_face (ω := ω) g (rfl : g ≫ θ = _)
  have key : ∀ χ : R.part ω θ ⟶ R.part ω a, q.IsHomLift (ordHom g) χ →
      ∃ χ', q.IsHomLift (𝟙 (ordinal 0)) χ' ∧ R.face (ω := ω) g (rfl : g ≫ θ = _) ≫ χ' = χ :=
    fun χ _ => ⟨Functor.IsStronglyCocartesian.map q (ordHom g) (R.face g rfl)
      (Category.comp_id (ordHom g)).symm χ, inferInstance,
      Functor.IsStronglyCocartesian.fac q (ordHom g) _ _ _⟩
  obtain ⟨φ', hφ', rfl⟩ := key φ hφ
  obtain ⟨ψ', hψ', rfl⟩ := key ψ hψ
  rw [(h₀ _ _ (R.obj_part _) (R.obj_part a)).unique hφ' hψ']

end Zero

/-- A strongly cocartesian arrow, followed by an isomorphism over the identity. -/
theorem isStronglyCocartesian_comp {S T : (DeltaN.{u} 1)ᵒᵖ} {f : S ⟶ T} {a b c : 𝒜} (φ : a ⟶ b)
    (hφ : q.IsStronglyCocartesian f φ) (ψ : b ⟶ c) [q.IsHomLift (𝟙 T) ψ] [IsIso ψ] :
    q.IsStronglyCocartesian f (φ ≫ ψ) := by
  have : q.IsStronglyCocartesian (𝟙 T) ψ := Functor.IsStronglyCocartesian.of_isIso _ _ _
  have : q.IsStronglyCocartesian (f ≫ 𝟙 T) (φ ≫ ψ) := inferInstance
  rwa [Category.comp_id] at this

/-- A strongly cocartesian arrow after an isomorphism over the identity. -/
theorem isStronglyCocartesian_comp' {S T : (DeltaN.{u} 1)ᵒᵖ} {f : S ⟶ T} {a b c : 𝒜} (φ : a ⟶ b)
    [q.IsHomLift (𝟙 S) φ] [IsIso φ] (ψ : b ⟶ c) (hψ : q.IsStronglyCocartesian f ψ) :
    q.IsStronglyCocartesian f (φ ≫ ψ) := by
  have : q.IsStronglyCocartesian (𝟙 S) φ := Functor.IsStronglyCocartesian.of_isIso _ _ _
  have : q.IsStronglyCocartesian (𝟙 S ≫ f) (φ ≫ ψ) := inferInstance
  rwa [Category.id_comp] at this

namespace DualCells

variable {R} {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} (D : R.DualCells ω)

instance : IsIso D.τ.1 := ⟨D.τ'.1, D.τ_τ', D.τ'_τ⟩

instance : IsIso D.s.1 := ⟨D.s'.1, D.s_s', D.s'_s⟩

instance : IsIso D.k.1 := ⟨D.k'.1, D.k_k', D.k'_k⟩

instance : IsIso D.k'.1 := ⟨D.k.1, D.k'_k, D.k_k'⟩

instance isIso_zero {N : ℕ} {ω : ((Y _⦋N⦌) _⦋0⦌) _⦋0⦌} (a b : (⦋0⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    IsIso (R.zero (ω := ω) h₀ a b).1 :=
  ⟨(R.zero h₀ b a).1,
    (h₀ _ _ (R.obj_part a) (R.obj_part a)).unique inferInstance (IsHomLift.id (R.obj_part a)),
    (h₀ _ _ (R.obj_part b) (R.obj_part b)).unique inferInstance (IsHomLift.id (R.obj_part b))⟩

variable (R ω) in
/-- The word of a part of the 4-simplex. -/
abbrev partWord {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋4⦌) :
    Word q (ordinal 0) IsLastVertex :=
  word (R.part ω θ) (R.obj_part θ)

/-- The arrow to a part is strongly cocartesian over its image. -/
theorem cocartesian_face {m n : ℕ} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋4⦌}
    {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋4⦌} {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌} {h : g ≫ θ = θ'} :
    q.IsStronglyCocartesian (q.map (R.face (ω := ω) g h)) (R.face (ω := ω) g h) :=
  isStronglyCocartesian_map_self (ordHom g) _

variable (R ω) in
/-- The unit object, from the empty word. -/
def toUnit : R.part ω (vertex 1) ⟶ R.part ω (edge 2 2) :=
  (R.zero h₀ (vertex 1) (vertex 2)).1 ≫ R.face (σ 0)

/-- It is strongly cocartesian. -/
instance isStronglyCocartesian_toUnit :
    q.IsStronglyCocartesian (ordHom (σ (0 : Fin 1))) (toUnit R h₀ ω) :=
  isStronglyCocartesian_comp' _ _ inferInstance

/-- The dual pair of the words of the two adjoints. -/
def pair : DualPair q (ordinal 0) IsLastVertex (partWord R ω (edge 1 2))
    (partWord R ω (edge 2 3)) where
  E := partWord R ω (vertex 1)
  empty := rfl
  AB := partWord R ω (triangle 1 2 3)
  cAB := wordCut _ _ _ (δ 2) (δ 0) (R.face (δ 2)) (R.face (δ 0)) inferInstance inferInstance
    (by decide) (by decide) (by decide)
  BA := partWord R ω (triangle 0 1 2)
  cBA := wordCut _ _ _ (δ 2) (δ 0) (R.face (δ 2) ≫ D.s.1) (R.face (δ 0))
    (isStronglyCocartesian_comp _ inferInstance _) inferInstance
    (by decide) (by decide) (by decide)
  U := partWord R ω (edge 1 3)
  κ := wordHom _ _ (σ 0) (R.face (σ 0) ≫ D.unit.1) rfl rfl
  μ := wordHom _ _ (δ 1) (R.face (δ 1)) (by decide) (by decide)
  cocartesian_μ := by
    refine cocartesian_face (h := ?_)
    decide
  V := partWord R ω (edge 2 2)
  ν := wordHom _ _ (δ 1) (R.face (δ 1) ≫ D.counit.1) (by decide) (by decide)
  υ := wordHom _ _ (σ 0) (toUnit R h₀ ω) rfl rfl
  cocartesian_υ := isStronglyCocartesian_map_self (ordHom (σ (0 : Fin 1))) (toUnit R h₀ ω)

end DualCells

end Supplements.CellReading

end
