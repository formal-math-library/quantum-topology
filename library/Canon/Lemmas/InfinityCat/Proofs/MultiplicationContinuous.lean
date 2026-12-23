import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Rigid
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.TensorDualisable
import Canon.Lemmas.InfinityCat.Proofs.TensorClosure
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact

/-!
# The right adjoint of multiplication preserves colimits

Let `A` be compactly generated with compact unit and dualisable compact objects.  The exterior
products of compact objects generate `A ⊗ A`, and multiplication carries them to dualisable, so
compact, objects; if they are themselves compact, the right adjoint of multiplication preserves
small colimits.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, 9.1 and
Lemma 7.1.5.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.preservesSmallColimits_multiplication_rightAdjoint`:
  the statement.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

namespace SymmetricMonoidalInfinityCategory

variable {A B : SymmetricMonoidalInfinityCategory.{u}}

/-- A right adjoint of the multiplication preserves small colimits. -/
theorem preservesSmallColimits_multiplication_rightAdjoint
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{u}))
    (hu : ∀ x, A.IsUnitObject x → SSet.IsCardinalCompact.{w} ℵ₀ x)
    (hdual : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
      SSet.IsCardinalCompact.{w} ℵ₀ x → IsDualisable A.proj x)
    {i : Fin 2 → (A.total ⟶ B.total)} (hB : A.IsSelfTensorSquare.{w} B i)
    (hcpt : ∀ (hi : ∀ k, i k ≫ B.proj = A.proj) (T : (underlying B.proj : SSet.{u}) ⊗
      (underlying B.proj : SSet.{u}) ⟶ (underlying B.proj : SSet.{u})),
      B.IsTensorProduct T →
      IsStableTensorProduct.{w}
          ((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T) →
        ∀ a b, SSet.IsCardinalCompact.{w} ℵ₀ a → SSet.IsCardinalCompact.{w} ℵ₀ b →
          SSet.IsCardinalCompact.{w} ℵ₀
            (((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T).app _ (a, b)))
    {m : B.total ⟶ A.total} (hm : IsSymmetricMonoidalFunctor B A m)
    {R : underlyingQCat A ⟶ underlyingQCat B} (adj : Adjunction (underlyingFunctor hm) R) :
    SSet.PreservesSmallColimits.{w} R.hom := by
  obtain ⟨hBP, hi, T, hT, hP⟩ := hB
  obtain ⟨⟨_, hBp⟩, hBs⟩ := And.intro hBP.1.1 hBP.2
  obtain ⟨⟨_, hAp⟩, hAs⟩ := And.intro hA.1.1 hA.2
  obtain ⟨S, hS, hSc, hSgen⟩ := hgen.exists_generators
  let P : (underlying A.proj : SSet.{u}) ⊗ (underlying A.proj : SSet.{u}) ⟶
      (underlying B.proj : SSet.{u}) :=
    (underlyingMap (i 0) (hi 0).1 ⊗ₘ underlyingMap (i 1) (hi 1).1) ≫ T
  let Pq : TwoCells.timesQCat (underlyingQCat A) (underlyingQCat A) ⟶ underlyingQCat B :=
    ObjectProperty.homMk P
  have hPc : ∀ a ∈ S, ∀ b ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ (Pq.hom.app _ (a, b)) :=
    fun a ha b hb => hcpt (fun k => (hi k).1) T hT hP a b (hSc a ha) (hSc b hb)
  have hG := IsStableTensorProduct.forall_mem_smallColimitClosure (A := underlyingQCat A)
    (B := underlyingQCat A) (T := underlyingQCat B) (P := Pq) hP hAs hSgen hSgen hPc
  refine adj.preservesSmallColimits_of_detectsInvertible (S := P.app (op ⦋0⦌) '' (S ×ˢ S)) hBs hAs
    hBp.1 hAp.1 hBp.2.1 hAp.2.1 ?_ ?_ (DetectsInvertible.of_smallColimitClosure hG) S hSc
    (DetectsInvertible.of_smallColimitClosure hSgen)
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact hPc a ha b hb
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine Operators.isCardinalCompact_of_isDualisable hA.1 hu (Operators.isDualisable_map hm ?_)
    have e : P = lift (fst _ _ ≫ underlyingMap (i 0) (hi 0).1)
        (snd _ _ ≫ underlyingMap (i 1) (hi 1).1) ≫ T := by
      rw [lift_fst_comp_snd_comp]
    rw [e]
    exact Operators.isDualisable_app_lift_tensor hT _ _ _
      (Operators.isDualisable_map (hi 0) (hdual a (hSc a ha)))
      (Operators.isDualisable_map (hi 1) (hdual b (hSc b hb)))

end SymmetricMonoidalInfinityCategory

end InfinityCat
