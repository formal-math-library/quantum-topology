import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs

/-!
# Chains over an operation with the module as output

Over an operation with the module as output the chains for all outputs are those on the curve.

## Main results

* `LanglandsStatement.ModuleChainFibre.eq_of_toOperationObj_eq`: Operations with the module as
  output are equal when they are so as operations.
* `LanglandsStatement.ModuleChainFibre.ofCurve_curveObj`: the chains over an operation with the
  module as output are those on the curve.
* `LanglandsStatement.ModuleChainFibre.exists_strictInverse`: a functor that is full, faithful and
  bijective on objects has a strict inverse.
* `LanglandsStatement.ModuleChainFibre.exists_toCurve`: the chains over an operation with the module
  as output are those on the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke

namespace LanglandsStatement.ModuleChainFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (ρ : ModuleOperation.{u + 1})

/-- The operation of a chain for any output. -/
abbrev operation : HeckeChain χ hχ ⥤ HeckeOperation.{u} :=
  HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _

/-- Operations with the module as output are equal when they are so as operations. -/
theorem eq_of_toOperationObj_eq {σ τ : ModuleOperation.{u + 1}}
    (h : σ.toOperationObj = τ.toOperationObj) : σ = τ := by
  obtain ⟨σ₁, σ₂, σ₃⟩ := σ
  obtain ⟨τ₁, τ₂, τ₃⟩ := τ
  simp only [ModuleOperation.toOperationObj] at h
  cases h
  rfl

/-- A chain on the curve over an operation, as one for any output. -/
def ofCurve : (rootedCurveFibre L ρ).obj ⥤ (operation χ hχ).Fiber ρ.toOperationObj where
  obj a := ⟨.left a.1, congrArg ModuleOperation.toOperationObj a.2⟩
  map {a b} φ := ⟨(Collage.inclLeft (P := partMaps χ hχ)).map φ.1,
    IsHomLift.of_fac' _ _ _ (congrArg ModuleOperation.toOperationObj a.2)
      (congrArg ModuleOperation.toOperationObj b.2) (by
        have e : ModuleOperation.toOperation.map ((rootedCurveBase L).map φ.1).1 =
            eqToHom (congrArg ModuleOperation.toOperationObj (a.2.trans b.2.symm)) :=
          (congrArg ModuleOperation.toOperation.map (fiber_map_fst (rootedCurveBase L) φ)).trans
            (eqToHom_map ModuleOperation.toOperation _)
        exact Eq.trans e (by simp only [Category.id_comp]; exact (eqToHom_trans _ _).symm))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The chain on the curve of a chain over an operation with the module as output. -/
def curveObj : (operation χ hχ).Fiber ρ.toOperationObj → (rootedCurveFibre L ρ).obj
  | ⟨.left A, h⟩ => ⟨A, eq_of_toOperationObj_eq h⟩
  | ⟨.right (.inl B), h⟩ => ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  | ⟨.right (.inr s), h⟩ => ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

/-- **The chains over an operation with the module as output are those on the curve.** -/
theorem ofCurve_curveObj (z : (operation χ hχ).Fiber ρ.toOperationObj) :
    (ofCurve χ hχ ρ).obj (curveObj χ hχ ρ z) = z := by
  obtain ⟨A | B | s, h⟩ := z
  · rfl
  · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

instance : (ofCurve χ hχ ρ).Faithful where
  map_injective {_ _ φ ψ} h := by
    have e : ((ofCurve χ hχ ρ).map φ).1 = ((ofCurve χ hχ ρ).map ψ).1 := congrArg Subtype.val h
    exact Subtype.ext e

instance : (ofCurve χ hχ ρ).Full where
  map_surjective {a b} m := by
    have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
    have h : ((rootedCurveBase L).map (show a.1 ⟶ b.1 from m.1)).1 = eqToHom (a.2.trans b.2.symm) :=
      ModuleOperation.toOperation.map_injective ((fiber_map_fst (HeckeChain.toBase χ hχ) m).trans
        (eqToHom_map ModuleOperation.toOperation (a.2.trans b.2.symm)).symm)
    exact ⟨⟨m.1, IsHomLift.of_fac' _ _ _ a.2 b.2 (h.trans (by simp))⟩, rfl⟩

/-- A functor that is full, faithful and bijective on objects has a strict inverse. -/
theorem exists_strictInverse {D E : Type*} [Category* D] [Category* E] (I : D ⥤ E) [I.Full]
    [I.Faithful] (o : E → D) (h : ∀ e, I.obj (o e) = e) (h' : ∀ d, o (I.obj d) = d) :
    ∃ K : E ⥤ D, I ⋙ K = 𝟭 D ∧ K ⋙ I = 𝟭 E := by
  let K : E ⥤ D :=
    { obj := o
      map := fun {x y} m => I.preimage (eqToHom (h x) ≫ m ≫ eqToHom (h y).symm)
      map_id := fun x => I.map_injective (by simp)
      map_comp := fun f g => I.map_injective (by simp) }
  exact ⟨K, CategoryTheory.Functor.ext h' fun x y m => I.map_injective (by simp [K, eqToHom_map]),
    CategoryTheory.Functor.ext h fun x y m => by simp [K]⟩

/-- **The chains over an operation with the module as output are those on the curve.** -/
theorem exists_toCurve : ∃ K : (operation χ hχ).Fiber ρ.toOperationObj ⥤ (rootedCurveFibre L ρ).obj,
    ofCurve χ hχ ρ ⋙ K = 𝟭 _ ∧ K ⋙ ofCurve χ hχ ρ = 𝟭 _ :=
  exists_strictInverse _ (curveObj χ hχ ρ) (ofCurve_curveObj χ hχ ρ) fun _ => rfl

end LanglandsStatement.ModuleChainFibre

end
