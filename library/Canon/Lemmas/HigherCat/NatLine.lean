import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.EmptyBase
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.FreeMonoidNerve
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.NoAdjointGenerator

/-!
# The natural numbers as a discrete monoidal category

The natural numbers under addition, as a monoidal category with identity morphisms only, delooped:
the nerve in the first of two directions, constant in the second.  It is monoidal, but its generator
`1` has no dual, and has none in any completion either.

## Main results

* `HigherCat.NatLine.isKMonoidal`
* `HigherCat.NatLine.not_hasAdjoints`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.NatLine

open EmptyBase

/-- The delooping of the natural numbers, constant in the second direction. -/
abbrev space : NUpleSimplicialSpace.{0} (1 + 1) :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ nerve (SingleObj (Multiplicative ℕ)) ⋙
    SimplicialObject.const Type

/-- Its unique object, as a base. -/
def base : pointSpace (1 + 1) ⟶ space :=
  Functor.whiskerRight (G := pointPresheaf.{0} (1 + 1))
    (H := (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙
      nerve (SingleObj (Multiplicative ℕ)))
    { app := fun _ => ↾fun _ => (Functor.const _).obj (SingleObj.star _)
      naturality := fun _ _ _ => by ext; rfl }
    (SimplicialObject.const Type)

/-- The generator, the edge labelled by the number one. -/
def generator : space.obj (op (cellIndex (1 + 1) 1)) _⦋0⦌ :=
  (FreeMonoidNerve.ofSeq.{0} (r := 1) (d := op (cellIndex (1 + 1) 1))
    ⟨fun i => (i : ℕ), fun _ _ h => h⟩).down

/-- The space is monoidal. -/
theorem isKMonoidal : IsKMonoidal 1 0 space := by
  have hK : ∀ k : Fin 2 → SimplexCategory, SSet.KanComplex (space.obj (op k)) := fun k =>
    discrete_kanComplex _
  refine ⟨⟨?_, hK, fun i hi k => ?_, fun j hj k => ?_⟩, fun j hj i hi k => ?_⟩
  · exact NUpleSimplicialSpace.isNFoldSegal_extension (fun _ => discrete_kanComplex _)
      (isNFoldSegal_ofSimplicial_nerve (SingleObj (Multiplicative ℕ)))
  · obtain rfl : i = 1 := Fin.ext (by have := i.isLt; change (i : ℕ) = 1; omega)
    have e : sliceFunctor (1 : Fin 2) (zeroAfter 1 k) ⋙
        Pi.eval (fun _ : Fin 2 => SimplexCategory) 0 =
        (Functor.const _).obj (zeroAfter 1 k 0) := by
      rw [sliceFunctor, Functor.pi'_eval]
      exact if_neg (by decide)
    change IsCompleteSegalSpace ((sliceFunctor (1 : Fin 2) (zeroAfter 1 k) ⋙
      Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙
        nerve (SingleObj (Multiplicative ℕ)) ⋙ discrete)
    rw [e, show ((Functor.const SimplexCategory).obj (zeroAfter 1 k 0)).op ⋙
        nerve (SingleObj (Multiplicative ℕ)) ⋙ discrete = (Functor.const SimplexCategoryᵒᵖ).obj
          (discrete.obj ((nerve (SingleObj (Multiplicative ℕ))).obj (op (zeroAfter 1 k 0)))) from
      CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp]
    exact (isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex _)
  · obtain rfl : j = 0 := Fin.ext (by change (j : ℕ) = 0; omega)
    refine ⟨PUnit, { app := fun x => discrete.map (↾fun _ => PUnit.unit) }, fun x => ?_⟩
    refine (isWeakEquivalence_discrete_map_iff _).2 ⟨fun a b _ => ?_, fun _ => ⟨?_, rfl⟩⟩
    · exact @Subsingleton.elim _
        (nerveEquiv (C := SingleObj (Multiplicative ℕ))).subsingleton a b
    · exact (Functor.const _).obj (SingleObj.star _)
  · obtain rfl : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
    exact (isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨(nerveEquiv (C := SingleObj (Multiplicative ℕ))).unique⟩

/-- No completion of the space has adjoints: the number `1` has no negative. -/
theorem not_hasAdjoints {T₀ T : NUpleSimplicialSpace.{0} (1 + 1)} (i : space ⟶ T₀)
    (hi : ∀ K, IsWeakEquivalence (i.app K)) (hK₀ : ∀ K, SSet.KanComplex (T₀.obj K)) {c : T₀ ⟶ T}
    (hc : IsDwyerKanEquivalence c) (hT : IsKMonoidal 1 0 T) : ¬ HasAdjoints T := by
  let one : Multiplicative ℕ := Multiplicative.ofAdd 1
  refine @NoAdjointGenerator.not_hasAdjoints (nerve (SingleObj (Multiplicative ℕ)))
    (nerveEquiv (C := SingleObj (Multiplicative ℕ))).subsingleton
        ((Functor.const _).obj (SingleObj.star _))
    (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) one) (fun g => ?_)
    (fun t ht h => ?_) T₀ T i hi hK₀ c hc hT
  · refine ⟨ComposableArrows.mk₂ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
      (X₂ := SingleObj.star _) one (g.map (homOfLE (Fin.zero_le 1))), ?_, ?_⟩
    · exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    · exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  · have h₁ : @Eq (Multiplicative ℕ) (t.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) one :=
      congrArg (fun z : (nerve (SingleObj (Multiplicative ℕ))) _⦋1⦌ =>
        (z.map (homOfLE (Fin.zero_le 1)) : Multiplicative ℕ)) ht
    have h₂ : @Eq (Multiplicative ℕ) (t.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) 1 :=
      congrArg (fun z : (nerve (SingleObj (Multiplicative ℕ))) _⦋1⦌ =>
        (z.map (homOfLE (Fin.zero_le 1)) : Multiplicative ℕ)) h
    have h₃ := congrArg Multiplicative.toAdd (h₂.symm.trans (t.map_comp
      (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (1 : Fin 3) ≤ 2 by decide))))
    change (0 : ℕ) = Multiplicative.toAdd (α := ℕ) (t.map _) +
      Multiplicative.toAdd (α := ℕ) (t.map _) at h₃
    rw [h₁] at h₃
    change (0 : ℕ) = _ + 1 at h₃
    omega

end HigherCat.NatLine
