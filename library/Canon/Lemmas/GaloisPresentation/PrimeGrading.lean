import Canon.TensorCat.Solvable
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.GradingCoarsen
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.MoritaRefl
import Canon.Lemmas.TensorCat.PrimeCyclicChain

/-!
# The last step of a cyclically nilpotent fusion category

A cyclically nilpotent fusion category that is not the category of vector spaces has a
faithful grading by the cyclic group with `p` elements, for some prime `p`, whose component of
degree `1` is solvable (it is cyclically nilpotent).

* `TensorCat.IsCyclicallyNilpotent.exists_grading_zmod`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- A cyclically nilpotent fusion category that is not the vector spaces has a faithful
grading by a cyclic group of prime order with solvable component of degree `1`. -/
theorem IsCyclicallyNilpotent.exists_grading_zmod
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] (h : IsCyclicallyNilpotent k D)
    (hvec : ¬ IsTensorEquivalent k D (FGModuleCat.{w} k)) :
    ∃ (p : ℕ) (_ : p.Prime) (γ : Grading (Multiplicative (ZMod p)) D),
      γ.IsFaithful ∧ IsSolvable k (γ.component 1).FullSubcategory := by
  cases h.isPrimeCyclicallyNilpotent with
  | vec _ h => exact absurd h hvec
  | extension _ D' G hG γ hγ hD h' =>
    classical
    have := Fintype.ofFinite G
    have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
    -- a group of prime order is the cyclic group with that number of elements
    have : Fact (Nat.card G).Prime := ⟨hG⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
    let π : G →* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv hcyc).symm.toMonoidHom
    have hπ : Function.Bijective π := (zmodCyclicMulEquiv hcyc).symm.bijective
    have hker : Subsingleton π.ker :=
      ⟨fun a b => Subtype.ext (hπ.1 (((MonoidHom.mem_ker).1 a.2).trans
        ((MonoidHom.mem_ker).1 b.2).symm))⟩
    refine ⟨Nat.card G, hG, γ.coarsen π, γ.coarsen_isFaithful π hγ hπ.2, ?_⟩
    -- the component of degree `1` is the same one, a cyclically nilpotent fusion category
    have hfus : IsFusion k ((γ.coarsen π).component 1).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k _
    have hnil : IsCyclicallyNilpotent k ((γ.coarsen π).component 1).FullSubcategory :=
      IsCyclicallyNilpotent.of_isTensorEquivalent k h'.isCyclicallyNilpotent
        ((hD.trans (γ.isTensorEquivalent_component_one_kernelGrading π)).trans
          (γ.kernelGrading π).isTensorEquivalent_component_one_of_subsingleton)
    exact ⟨hfus, _, inferInstance, inferInstance, inferInstance, inferInstance, hfus, hnil,
      IsMoritaEquivalent.refl_of_isFusion k _⟩

end TensorCat
