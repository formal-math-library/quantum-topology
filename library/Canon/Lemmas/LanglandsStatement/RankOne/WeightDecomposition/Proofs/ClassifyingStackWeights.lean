import Canon.DerivedGeometry.ClassifyingStack.Proofs
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.RelativeLocalization.OperatorSegal
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.DerivedWeights
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Sheaves on `pt/𝔾ₘ` split into weights

Sheaves on a classifying stack of the multiplicative group are the product over the integers of
sheaves on the point.

## Main results

* `DerivedGeometry.exists_qcoh_weight_decomposition`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- A constant family of equivalences is an equivalence of powers. -/
theorem IsEquivalence.pi_map {I : Type} {A B : SSet.{u}} {G : A ⟶ B} (h : IsEquivalence G) :
    IsEquivalence (Limits.Pi.map fun _ : I => G) := by
  obtain ⟨hA, hB, G', h₁, h₂⟩ := h
  refine ⟨inferInstance, inferInstance, Limits.Pi.map fun _ : I => G', ?_, ?_⟩
  · convert RelativeLocalization.areNaturallyEquivalent_pi
      (fun i : I => h₁.comp_left (Pi.π (fun _ : I => A) i)) using 1
    · ext i : 1
      simp
    · ext i : 1
      simp
  · convert RelativeLocalization.areNaturallyEquivalent_pi
      (fun i : I => h₂.comp_left (Pi.π (fun _ : I => B) i)) using 1
    · ext i : 1
      simp
    · ext i : 1
      simp

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The underlying infinity-categories of equivalent symmetric monoidal ones are equivalent. -/
theorem isEquivalence_underlyingMap_of_isEquivalence {P V : SSet.{u + 1}} {p : P ⟶ NFin.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} (hp : IsSymmetricMonoidal p) (hq : IsSymmetricMonoidal q)
    {F : P ⟶ V} (hF : F ≫ q = p) (h : InfinityCat.IsEquivalence F) :
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap F hF) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hp.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  exact (h.isEquivalenceOver hp.isCoCartesianFibration hq.isCoCartesianFibration hF
    ).isEquivalence_underlyingMap

/-- **Sheaves on a classifying stack of the multiplicative group are families, indexed by the
weights, of sheaves on the point.** -/
theorem exists_qcoh_weight_decomposition {Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) :
    ∃ Φ : ℤ → ((Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)),
      InfinityCat.IsEquivalence (Pi.lift Φ) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hT : InfinityCat.IsEquivalence (toAnimated k) := isEquivalence_toAnimated (k := k)
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) hT η
  obtain ⟨-, ⟨L, p, l, hp, hl, h⟩, ⟨L₀, p₀, l₀, hp₀, hl₀, h₀⟩, H⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k (AddMonoidAlgebra k ℤ)
  obtain ⟨F, -, -, J, -, -, ⟨hJ, hJe, -⟩, ⟨hF, -⟩, hFe, -, -⟩ :=
    H Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  have hM := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Φ, hΦ⟩ := h.exists_weight_decomposition h₀
  let ev := Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)
  have hev : InfinityCat.IsEquivalence ev :=
    Prestack.isEquivalence_evaluation_of_isStronglyInitial hM.1 _
      ((Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point _).1
        (isStronglyInitial_groundSemifree k))
  have hev' : (ev ≫ J) ≫ p₀ = Prestack.qcohProj (Prestack.point k) := by
    refine (Category.assoc ev J p₀).trans ?_
    exact (congrArg (ev ≫ ·) hJ.1).trans (Prestack.evaluation_proj _ _)
  have hE₀ := isEquivalence_underlyingMap_of_isEquivalence
    (Prestack.isSymmetricMonoidal_qcohProj hM _) hp₀ hev' (hev.comp hJe)
  have hE := isEquivalence_underlyingMap_of_isEquivalence
    (Prestack.isSymmetricMonoidal_qcohProj hM _) hp hF.1 hFe
  obtain ⟨hA, hB, G, h₁, h₂⟩ := hE₀
  have hG : InfinityCat.IsEquivalence G :=
    ⟨hB, hA, InfinityCat.underlyingMap (ev ≫ J) hev', h₂.symm, h₁.symm⟩
  refine ⟨fun χ => InfinityCat.underlyingMap F hF.1 ≫ Φ χ ≫ G, ?_⟩
  have key : Pi.lift (fun χ => InfinityCat.underlyingMap F hF.1 ≫ Φ χ ≫ G) =
      InfinityCat.underlyingMap F hF.1 ≫ Pi.lift Φ ≫ Limits.Pi.map fun _ : ℤ => G := by
    ext i : 1
    simp
  rw [key]
  exact hE.comp (hΦ.comp hG.pi_map)

end DerivedGeometry

end
