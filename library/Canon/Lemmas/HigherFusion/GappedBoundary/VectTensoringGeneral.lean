/-
Every linear category with finite colimits is tensored over finite-dimensional vector spaces.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleRightExact
import Canon.Lemmas.TensorCat.GradedCopower
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tensorings of finitely cocomplete linear categories by vector spaces

A `k`-linear category with finite colimits has finite direct sums, and a choice of a basis of
each finite-dimensional vector space `V` gives the functor `(m, V) ↦ ⨁ m`, one summand for each
basis vector, right exact and linear in each variable.

* `HigherFusion.exists_vectTensoring_of_hasFiniteColimits`.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [HasFiniteColimits M]

/-- The matrix of a linear map in the chosen bases, rows indexed by the basis of the source. -/
private noncomputable def chosenMatrix {V W : FGModuleCat.{w} k} (f : V ⟶ W) :
    Matrix (Free.ChooseBasisIndex k V) (Free.ChooseBasisIndex k W) k :=
  (LinearMap.toMatrix (Free.chooseBasis k V) (Free.chooseBasis k W) f.hom.hom).transpose

variable (k M) in
/-- A `k`-linear category with finite colimits has a tensoring by finite-dimensional vector
spaces: a functor, right exact and linear in each variable, that is isomorphic to the identity
at the one-dimensional space. -/
theorem exists_vectTensoring_of_hasFiniteColimits :
    ∃ T : M ⥤ FGModuleCat.{w} k ⥤ M, IsRightExactBilinear k T ∧
      Nonempty (T.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟭 M) := by
  classical
  have : HasFiniteBiproducts M := HasFiniteBiproducts.of_hasFiniteCoproducts
  let S : FGModuleCat.{w} k ⥤ M ⥤ M :=
    { obj := fun V => copower M (Free.ChooseBasisIndex k V)
      map := fun f => copowerMatrix (chosenMatrix f)
      map_id := fun V => by
        rw [← copowerMatrix_one (k := k)]
        exact congrArg copowerMatrix
          ((congrArg Matrix.transpose (LinearMap.toMatrix_id _)).trans Matrix.transpose_one)
      map_comp := fun {U V W} f g => by
        rw [← copowerMatrix_mul]
        exact congrArg copowerMatrix
          ((congrArg Matrix.transpose (LinearMap.toMatrix_comp (Free.chooseBasis k U)
            (Free.chooseBasis k V) (Free.chooseBasis k W) g.hom.hom f.hom.hom)).trans
              (Matrix.transpose_mul _ _)) }
  have hadd : S.Additive := ⟨fun {V W f g} => by
    change copowerMatrix _ = copowerMatrix _ + copowerMatrix _
    rw [← copowerMatrix_add]
    exact congrArg copowerMatrix ((congrArg Matrix.transpose
      (map_add (LinearMap.toMatrix (Free.chooseBasis k V) (Free.chooseBasis k W))
        f.hom.hom g.hom.hom)).trans (Matrix.transpose_add _ _))⟩
  have hlin : S.Linear k := ⟨fun {V W} f r => by
    change copowerMatrix _ = r • copowerMatrix _
    rw [← copowerMatrix_smul]
    exact congrArg copowerMatrix ((congrArg Matrix.transpose
      (map_smul (LinearMap.toMatrix (Free.chooseBasis k V) (Free.chooseBasis k W))
        r f.hom.hom)).trans (Matrix.transpose_smul _ _))⟩
  refine ⟨S.flip, ⟨fun m => ?_, fun V => ?_⟩, ?_⟩
  · have : (S.flip.obj m).Additive := ⟨fun {V W f g} => by
      change (S.map (f + g)).app m = (S.map f).app m + (S.map g).app m
      rw [S.map_add, NatTrans.app_add]⟩
    have : (S.flip.obj m).Linear k := ⟨fun {V W} f r => by
      change (S.map (r • f)).app m = r • (S.map f).app m
      rw [S.map_smul, NatTrans.app_smul]⟩
    have := fgModuleCat_isLocallyFinite (k := k)
    have := fgModuleCat_isSemisimple (k := k)
    exact isRightExactLinear_of_isSemisimple k _
  · exact ⟨inferInstanceAs (copower M _).Additive, inferInstanceAs ((copower M _).Linear k),
      preservesFiniteColimits_copower M _⟩
  · have hc : Fintype.card (Free.ChooseBasisIndex k (𝟙_ (FGModuleCat.{w} k))) = 1 :=
      (finrank_eq_card_chooseBasisIndex k _).symm.trans (finrank_self k)
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hc
    refine ⟨NatIso.ofComponents (fun m =>
      { hom := copowerProj i m
        inv := copowerIncl i m
        hom_inv_id := ?_
        inv_hom_id := copowerIncl_proj_self i m }) fun f => copower_map_proj i f⟩
    apply copower_hom_ext
    intro j
    rw [hi j, copowerIncl_proj_self_assoc]
    exact (Category.comp_id _).symm

end HigherFusion
