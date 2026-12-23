import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Algebra
import Canon.Models.FurtherNotions.ModuliAlgebra.MomentMap

/-!
# The moduli algebra is the algebra of a gluing pattern

The moduli algebra of the surface of genus `g` with one disk removed, with the maps of the coend
algebra of its standard loops, is the algebra of the gluing pattern of this surface.

## Main results

* `FurtherNotions.ModuliAlgebra.loopHom`: the map of algebras that a loop gives.
* `FurtherNotions.ModuliAlgebra.isPatternAlgebra_moduliObject`: the moduli algebra is the algebra of the
  gluing pattern.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
open BraidedCategory FactorizationHomology.Bridge ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section General

variable {C : Type*} [Category C] [MonoidalCategory C] {E : C}

/-- The ordered product acts by multiplication in the way its factors do, the last first. -/
theorem iterAction_eq_orderedMap {M : C} [MonObj M] (x : ℕ → (E ⟶ M)) :
    ∀ k, AGS.iterAction (fun i => x i ▷ M ≫ μ[M]) k = orderedMap x k ▷ M ≫ μ[M]
  | 0 => (MonObj.one_mul M).symm
  | k + 1 => by
    have ih := iterAction_eq_orderedMap x k
    simp only [AGS.iterAction, orderedMap, GluingPattern.tensorPow, ih]
    rw [comp_whiskerRight_assoc, MonObj.mul_assoc, MonoidalCategory.tensorHom_def']
    calc _ = 𝟙 _ ⊗≫ GluingPattern.tensorPow E k ◁ x k ▷ M ⊗≫
          (GluingPattern.tensorPow E k ◁ μ[M] ≫ orderedMap x k ▷ M) ≫ μ[M] := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- A factor of a tensor power, followed by an ordered product. -/
theorem factorIncl_comp_orderedMap {M : C} [MonObj M] {u : 𝟙_ C ⟶ E} {x : ℕ → (E ⟶ M)} {n : ℕ}
    (h : ∀ i < n, u ≫ x i = η[M]) (p : Fin n) :
    AGS.factorIncl u n p ≫ orderedMap x n = x p :=
  eq_of_whiskerRight_mul <| by
    rw [comp_whiskerRight_assoc, ← iterAction_eq_orderedMap]
    exact AGS.factorIncl_comp_iterAction n
      (fun i hi => by rw [← comp_whiskerRight_assoc, h i hi, MonObj.one_mul]) p

/-- The two ordered products agree. -/
theorem leftProd_eq_orderedMap (M : Mon C) (x : ℕ → (E ⟶ M.X)) :
    ∀ n, leftProd M (fun i : Fin n => x i) = orderedMap x n
  | 0 => rfl
  | n + 1 => congrArg (fun t => (t ⊗ₘ x n) ≫ μ[M.X]) (leftProd_eq_orderedMap M x n)

end General

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]

/-- The map of a loop `a i` or `b i` is a map of algebras. -/
theorem loopMap_mul (hβ : IsRBraiding D) (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))
    (p : Fin (2 * g)) :
    F.one ≫ loopMap D (orderedLoop p) F = η[moduliObject D g] ∧
      F.mul ≫ loopMap D (orderedLoop p) F =
        (loopMap D (orderedLoop p) F ⊗ₘ loopMap D (orderedLoop p) F) ≫ μ[moduliObject D g] := by
  refine map_mul_of_isLoopFamily hβ ?_
  rw [funext (loopMat_loopMap (D := D) (F := F) (orderedLoop p))]
  exact isLoopFamily_onEntries _
    (FurtherTheory.CharacterVariety.isLoopFamily_loopMatrix (orderedLoop_mem_positiveLoops p))

variable [∀ Y : LocallyFiniteLusztigRep G ℂ q, (tensorLeft Y).IsLeftAdjoint]

/-- The map of algebras that a loop `a i` or `b i` gives. -/
def loopHom (hβ : IsRBraiding D) (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))
    (p : Fin (2 * g)) : (coendToOther F).toMon ⟶ Mon.mk (moduliObject D g) :=
  Mon.Hom.mk' (loopMap D (orderedLoop p) F) (loopMap_mul hβ F p).1 (loopMap_mul hβ F p).2

/-- **The moduli algebra is the algebra of the gluing pattern** of the standard graph, with the
maps of the loops. -/
theorem isPatternAlgebra_moduliObject (hβ : IsRBraiding D)
    (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) :
    Canon.IsPatternAlgebra (ofPattern (AGS.graphPattern g 0)) (coendToOther F)
      (Mon.mk (moduliObject D g)) (loopHom hβ F) where
  isIso_orderedProd := by
    obtain ⟨e, he⟩ := exists_iso_moduliObject hβ F g
    have h : (rebracket F.X (2 * g)).hom ≫ Canon.orderedProd (Mon.mk (moduliObject D g))
        (fun p : Fin (2 * g) => loopMap D (orderedLoop p) F) = e.hom.hom := by
      rw [rebracket_orderedProd]
      refine Eq.trans ?_ ((leftProd_eq_orderedMap (Mon.mk (moduliObject D g)) (surfaceMaps D g F)
        (2 * g)).trans he.symm)
      congr 1
      exact funext fun p => by rw [surfaceMaps, dif_pos p.2]
    have hi : IsIso ((rebracket F.X (2 * g)).hom ≫ Canon.orderedProd (Mon.mk (moduliObject D g))
        (fun p : Fin (2 * g) => loopMap D (orderedLoop p) F)) :=
      h ▸ inferInstanceAs (IsIso ((Mon.forget _).mapIso e).hom)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (rebracket F.X (2 * g)).hom _ _ hi
  exchange i j hij := by
    obtain ⟨e, he⟩ := exists_iso_moduliObject hβ F g
    have hx := GluingPatternAlgebraSanity.algebra_incl_cross F (AGS.graphPattern g 0) i j hij
    simp only [← FurtherTheory.AGS.factorIncl_eq] at hx
    obtain ⟨f, hf⟩ : ∃ f : Fin (2 * g) → (F.X ⟶ (AGS.graphAlgebra F g).X),
      f = AGS.factorIncl F.one (2 * g) := ⟨_, rfl⟩
    have h : ∀ p : Fin (2 * g), f p ≫ e.hom.hom = loopMap D (orderedLoop p) F := fun p => by
      rw [he, hf]
      refine (factorIncl_comp_orderedMap (fun i hi => ?_) p).trans ?_
      · rw [surfaceMaps, dif_pos hi]
        exact (loopMap_mul hβ F _).1
      · rw [surfaceMaps, dif_pos p.2]
    have hx' : (f j ⊗ₘ f i) ≫ μ[(AGS.graphAlgebra F g).X] =
        (AGS.graphPattern g 0).crossing F.linkedCrossing F.nestedCrossing i j ≫
          (f i ⊗ₘ f j) ≫ μ[(AGS.graphAlgebra F g).X] := hf ▸ hx
    have key := congrArg (· ≫ e.hom.hom) hx'
    simp only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, h] at key
    exact ⟨_, isCrossing_crossing F (AGS.graphPattern g 0) hij.ne, key⟩

end FurtherNotions.ModuliAlgebra

end
