/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.ClassDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.LanglandsSatake.Fibre.ExternalProjection

/-!
# Degrees of the classes on the windows

The classes of a universal pairing live on the parts of relative dimension `jetsDimension (2 b) + q`
of the composition of two windows, so the pairing lowers degrees by `jetsDimension (2 b)`; products
of classes on two windows add degrees and reflect them when the product with a class is injective.

## Main results

* `LanglandsSatake.exists_evenPairing_mem_codimensionClasses`
* `LanglandsSatake.exists_pairing_mem_degreeClasses`: the pairing on degrees.
* `LanglandsSatake.externalClasses_mem_degreeClasses`: products add degrees.
* `LanglandsSatake.mem_degreeClasses_of_externalClasses_mem`: injective products reflect them.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian MonoidalCategory TopologicalSpace AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section External

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [Smooth (X ⨯ Y).hom] {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {O : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
  (ι : O ⟶ ((externalProduct X Y).obj A).obj B) (x : ∀ n, Ext A M n) {y : ∀ n, Ext B N n}

/-- **The components of a product** with a class of one degree are the products of the
components. -/
theorem degreeProjection_externalClasses (e : ℤ) {e' : ℤ} (hy : y ∈ degreeClasses e' B N) :
    degreeProjection (e + e') O _
        (gradedPre ι (gradedComp (gradedMap ((externalProduct X Y).flip.obj B) x)
          (gradedMap ((externalProduct X Y).obj M) y))) =
      gradedPre ι (gradedComp
        (gradedMap ((externalProduct X Y).flip.obj B) (degreeProjection e A M x))
        (gradedMap ((externalProduct X Y).obj M) y)) :=
  (degreeProjection_gradedPre ι _).trans (congrArg (gradedPre ι)
    (degreeProjection_external (externalProduct X Y) externalProduct_map_clopenProjection_app
      externalProduct_obj_map_clopenProjection x e hy))

variable {x}

/-- **Products add degrees.** -/
theorem externalClasses_mem_degreeClasses {e e' : ℤ} (hx : x ∈ degreeClasses e A M)
    (hy : y ∈ degreeClasses e' B N) :
    gradedPre ι (gradedComp (gradedMap ((externalProduct X Y).flip.obj B) x)
        (gradedMap ((externalProduct X Y).obj M) y)) ∈ degreeClasses (e + e') O _ := by
  rw [mem_degreeClasses_iff, degreeProjection_externalClasses ι x e hy,
    mem_degreeClasses_iff.1 hx]

/-- **An injective product with a class of one degree reflects degrees.** -/
theorem mem_degreeClasses_of_externalClasses_mem {e e' : ℤ} (hy : y ∈ degreeClasses e' B N)
    (hinj : Function.Injective fun x : ∀ n, Ext A M n =>
      gradedPre ι (gradedComp (gradedMap ((externalProduct X Y).flip.obj B) x)
        (gradedMap ((externalProduct X Y).obj M) y)))
    (h : gradedPre ι (gradedComp (gradedMap ((externalProduct X Y).flip.obj B) x)
        (gradedMap ((externalProduct X Y).obj M) y)) ∈ degreeClasses (e + e') O _) :
    x ∈ degreeClasses e A M :=
  mem_degreeClasses_iff.2 <| hinj <|
    (degreeProjection_externalClasses ι x e hy).symm.trans (mem_degreeClasses_iff.1 h)

end External

section Pullback

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y)
  [PreservesFiniteLimits (transferBimodule g).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule g).sheafTensorOnSheaves]
  {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N O : SheafOfModules.{u} (differentialOperatorSheaf X)} {δ : ℕ}
  {z : ∀ n, Ext ((transferBimodule g).sheafTensorOnSheaves.obj M) N n}
  (a : O ⟶ (transferBimodule g).sheafTensorOnSheaves.obj A)

omit [CharZero k] in
/-- **Classes of the codimensions `δ + q` lower degrees by `δ`**, out of any source. -/
theorem pullbackClasses_mem_degreeClasses (hz : z ∈ codimensionClasses g δ M N) {e : ℤ}
    {x : ∀ n, Ext A M n} (hx : x ∈ degreeClasses e A M) :
    gradedComp (gradedPre a (gradedMap (transferBimodule g).sheafTensorOnSheaves x)) z ∈
      degreeClasses (e - δ) O N := by
  rw [mem_degreeClasses_iff, gradedPre_gradedComp, degreeProjection_gradedPre,
    degreeProjection_pullback_comp g hz, mem_degreeClasses_iff.1 hx]

end Pullback

section Windows

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X}
  [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  (h : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P)

include h

set_option maxHeartbeats 400000 in
-- the modules on the graph ambients are compared through the windows
/-- **The classes of a universal pairing have the codimensions of the composition** from some gap
between the levels on. -/
theorem exists_evenPairing_mem_codimensionClasses :
    ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c →
      evenPairing ψ A B a b c ∈ codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
        (windowObj ρ P (A ⊗ B) a c) (liftPair ρ P A B a b c) := by
  obtain ⟨n₀, h₀⟩ := h.exists_bijOn A B
  obtain ⟨n₁, h₁⟩ := exists_evenPairing_eq h A B
  obtain ⟨N, -, hN⟩ := exists_hasSatakeLevel ρ P (A ⊗ B)
  refine ⟨n₀ + n₁ + N, fun a b c hb hc => ?_⟩
  obtain ⟨hS, hV⟩ := hN c (by omega)
  have hmem := (h₀ a b c (by omega) (by omega) _ hS (hV.mono (by omega))).mapsTo
    (Set.mem_univ (𝟙 (StableSystem.obj (A ⊗ B).obj c)))
  have e : (modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map
      (𝟙 (StableSystem.obj (A ⊗ B).obj c))) = 𝟙 _ :=
    (congrArg _ ((graphLift ρ a c).map_id _)).trans ((modulePullback _).map_id _)
  have e' : gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map
      (𝟙 (StableSystem.obj (A ⊗ B).obj c)))) (ψ A B a b c) = ψ A B a b c := by
    rw [e, gradedPre_id]
  exact Set.mem_of_eq_of_mem ((h₁ a b c (by omega) (by omega)).trans e'.symm) hmem

/-- **The pairing lowers degrees by the dimension of the middle jets.** -/
theorem exists_pairing_mem_degreeClasses :
    ∃ n₀, ∀ a b c, a + n₀ ≤ b → b + n₀ ≤ c →
      ∀ [PreservesFiniteLimits (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves]
        [PreservesFiniteColimits (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves]
        {O : SheafOfModules.{u} (differentialOperatorSheaf
          (graphAmbient ρ b c ⨯ graphAmbient ρ a b))}
        {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))}
        (q : O ⟶ (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves.obj Z) {e : ℤ}
        {x : ∀ n, Ext Z (windowObj ρ P (A ⊗ B) a c) n}, x ∈ degreeClasses e Z _ →
        gradedComp (gradedPre q
            (gradedMap (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves x))
            (evenPairing ψ A B a b c) ∈
          degreeClasses (e - jetsDimension k H (2 * b)) O (liftPair ρ P A B a b c) := by
  obtain ⟨n₀, h₀⟩ := exists_evenPairing_mem_codimensionClasses h A B
  exact ⟨n₀, fun a b c hb hc _ _ _ _ q _ _ hx =>
    pullbackClasses_mem_degreeClasses _ q (h₀ a b c hb hc) hx⟩

end Windows

end LanglandsSatake

end
