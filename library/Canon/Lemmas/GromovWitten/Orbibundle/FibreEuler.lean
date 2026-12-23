/-
The Euler class of a complex vector space with weights.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.FibreLine

/-!
# The Euler class of the vectors with weights

The homotopy quotient of the vectors with weights splits into those of lines.  So its Euler class is
the product of the weights times a power of the class of the coordinate.

## Main results

* `GromovWitten.of_borelEuler_pointBundle`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {m : ℕ} {w : Fin (m + 1 + 1) → ℕ} (hw : ∀ i, 0 < w i)

/-- The first coordinates. -/
def initMap : C(HomotopyQuotient Unit (pointBundle w hw).Total, HomotopyQuotient Unit
    (pointBundle (fun i : Fin (m + 1) => w i.castSucc) fun i => hw i.castSucc).Total) :=
  homotopyQuotientMap (P := (pointBundle w hw).Total) id
    ⟨fun v i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩ fun _ _ => rfl

/-- The last coordinate. -/
def lastMap : C(HomotopyQuotient Unit (pointBundle w hw).Total, HomotopyQuotient Unit
    (pointBundle (fun _ : Fin (0 + 1) => w (Fin.last _)) fun _ => hw _).Total) :=
  homotopyQuotientMap (P := (pointBundle w hw).Total) id
    ⟨fun v _ => v (Fin.last _), continuous_pi fun _ => continuous_apply (Fin.last _)⟩ fun _ _ => rfl

/-- The homotopy quotient splits. -/
theorem isSplit_pointBundle : OrbiAtlas.IsSplit (pointBundle w hw).borelAtlas
    (pointBundle (fun i : Fin (m + 1) => w i.castSucc) fun i => hw i.castSucc).borelAtlas
    (pointBundle (fun _ : Fin (0 + 1) => w (Fin.last _)) fun _ => hw _).borelAtlas
    (initMap hw) (lastMap hw) where
  exists_init i x := ⟨i, ⟨x.1, mem_univ _, mem_univ _⟩, fun _ => rfl⟩
  exists_last i x := ⟨i, ⟨x.1, mem_univ _, mem_univ _⟩, fun _ => rfl⟩

/-- The Euler class of a sum with a line. -/
theorem borelEuler_succ : (pointBundle w hw).borelEuler = cupProductB (LinearMap.mul ℂ ℂ)
    (pointBundle (fun i : Fin (m + 1) => w i.castSucc) fun i => hw i.castSucc).borelEuler
    (pointBundle (fun _ : Fin (0 + 1) => w (Fin.last _)) fun _ => hw _).borelEuler := by
  refine ((isSplit_pointBundle hw).euler_eq_cup (F := ℂ) (f₀ := .id _) (f₁ := .id _)
    (z₀ := Orbibundle.borelZero _) (z₁ := Orbibundle.borelZero _) (ContinuousMap.ext fun z => ?_)
    (ContinuousMap.ext fun z => ?_)).trans ?_
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
    rfl
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
    rfl
  · rw [singularCohomologyB.map_id, singularCohomologyB.map_id]
    rfl

omit hw in
/-- **The Euler class** of the vectors with weights. -/
theorem of_borelEuler_pointBundle : ∀ {m : ℕ} {w : Fin (m + 1) → ℕ} (hw : ∀ i, 0 < w i),
    ComplexCohomology.of (2 * (m + 1)) (pointBundle w hw).borelEuler =
      (∏ i, (w i : ℂ)) • parameter Unit ^ (m + 1)
  | 0, w, hw => by
    refine (congrArg (ComplexCohomology.of 2) (borelEuler_line hw)).trans ?_
    rw [Fin.prod_univ_one, map_smul]
    exact congrArg _ (pow_one (parameter Unit)).symm
  | m + 1, w, hw => by
    rw [borelEuler_succ, Fin.prod_univ_castSucc, pow_succ, ← smul_mul_smul_comm,
      ← of_borelEuler_pointBundle fun i => hw i.castSucc]
    refine (of_mul_of_eq _ _).symm.trans (congrArg _ ?_)
    refine (congrArg (ComplexCohomology.of 2) (borelEuler_line _)).trans ?_
    exact map_smul _ _ _

end GromovWitten
