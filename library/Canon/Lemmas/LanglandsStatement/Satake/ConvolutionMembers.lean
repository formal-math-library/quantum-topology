import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion

/-!
# The members of a convolution product

At every large level the member of a product `A ⊗ B` of the Satake category is the convolution of
members of `A` and `B`.

## Main definitions and results

* `LanglandsStatement.MatrixRealisation.HasConvolutionMembers`: the isomorphisms.
* `LanglandsStatement.MatrixRealisation.IsConvolutionProduct.hasConvolutionMembers`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory ClassicalLanglands DerivedGeometry
  LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [MonoidalCategory (ρ.SatakeCategory P)]

/-- For `a` and `b - a` large the member at level `b` of `A ⊗ B` is, in degree zero, the
convolution of the members of `A` at level `b` and of `B` at level `a`. -/
def HasConvolutionMembers : Prop :=
  letI := fun n => HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
  ∃ e : ∀ (A B : ρ.SatakeCategory P) (a b : ℕ),
      (DerivedCategory.singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ⟶
        ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a),
    ∀ A B, ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ → IsIso (e A B a b)

variable {ρ P}

attribute [local instance] HasDerivedCategory.standard

omit [IsAlgClosed k] in
/-- A member of a system that comes from an object of the derived category in degree zero. -/
private theorem nonempty_iso_of_system_iso {b : ℕ}
    {T : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)}
    (hT : StableSystem.start T ≤ b)
    {Y : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))}
    (hY : (DerivedCategory.singleFunctor _ 0).essImage Y)
    [∀ n, Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))]
    (i : T ≅ (StableSystemCat.ofLevel k _ b).obj ((DerivedCategory.homologyFunctor _ 0).obj Y)) :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj (StableSystem.obj T b) ≅ Y) := by
  have hc (n : ℕ) := ρ.isClosedImmersion_ambientInclusion n k
  have (n : ℕ) : (pushforwardDModule (ρ.ambientInclusion n k)).Faithful :=
    ⟨fun {A B} _ _ h => (bijective_map_pushforwardDModule _ A B).1 h⟩
  have (n : ℕ) : (pushforwardDModule (ρ.ambientInclusion n k)).Full :=
    ⟨fun {A B} => (bijective_map_pushforwardDModule _ A B).2⟩
  obtain ⟨M, ⟨j⟩⟩ := hY
  let H := DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) 0
  exact ⟨(DerivedCategory.singleFunctor _ 0).mapIso
    ((StableSystemCat.ofLevel k _ b).preimageIso (StableSystemCat.ofLevelObjIso T hT ≪≫ i) ≪≫
      H.mapIso j.symm ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M) ≪≫ j⟩

/-- **The members of a convolution product are convolutions.** -/
theorem IsConvolutionProduct.hasConvolutionMembers
    {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : ρ.IsConvolutionProduct P T) : ρ.HasConvolutionMembers P := by
  classical
  obtain ⟨⟨c, rfl⟩, -⟩ := h
  let := c.toMonoidalCategory
  have (n : ℕ) : Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :=
    ⟨SheafOfModules.unit _⟩
  choose N hN using c.isIso_product
  let p (A B : ρ.SatakeCategory P) (a b : ℕ) : Prop :=
    a ≥ N A B + StableSystem.start (A ⊗ B).obj ∧
      b ≥ a + (N A B + StableSystem.start (A ⊗ B).obj)
  have hi : ∀ A B a b, p A B a b → Nonempty
      ((DerivedCategory.singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ≅
        ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)) :=
    fun A B a b h => by
      obtain ⟨h₁, h₂⟩ := hN A B a b (by have := h.1; omega) (by have := h.2; omega)
      exact nonempty_iso_of_system_iso (by have := h.2; omega) h₁
        (@asIso _ _ _ _ (c.product A B a b) h₂)
  refine ⟨fun A B a b => if h : p A B a b then (hi A B a b h).some.hom else 0, fun A B =>
    ⟨N A B + StableSystem.start (A ⊗ B).obj, fun a b ha hb => ?_⟩⟩
  have h : p A B a b := ⟨ha, hb⟩
  beta_reduce
  rw [dif_pos h]
  infer_instance

end LanglandsStatement.MatrixRealisation

end
