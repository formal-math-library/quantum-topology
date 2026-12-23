/-
Surgery along a graph clasper in a summand is one in the sum along the side.
-/
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence

/-!
# The tensor product keeps `Y_k`-equivalence

The summands of a sum along the side keep their orientations, so an interior piece of a summand is
one of the sum, and surgery along a clasper in a summand is surgery along it in the sum.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.isYkSurgery_tensor_left`, `isYkSurgery_tensor_right`.
* `FurtherTheorems.FiniteTypeHomologySphere.ykEquivalent_tensor`.
-/

open Set Topology TopManifold Clasper FiniteTypeFoundations FiniteTypeFoundations.Cobordism

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

variable {g f h k l : ℕ} {M : Cobordism g f} {N : Cobordism h k} {P P' : Cobordism (g + h) (f + k)}

/-- **A `Y_l`-surgery on the left summand is one on the sum.** -/
theorem isYkSurgery_tensor_left {M' : Cobordism g f} (hY : M.IsYkSurgery l M')
    (hP : IsTensor M N P) (hP' : IsTensor M' N P') : P.IsYkSurgery l P' := by
  obtain ⟨i, j, hi, hj, hcov, hm, ht₁, ht₂, hb₁, hb₂, hs₁, hs₂⟩ := hP
  obtain ⟨Q, G, hc, ha, hk, U, κ, hκ, hs⟩ := hY
  obtain ⟨hiO, hio⟩ := preservesOn_left hi hcov hm ht₁
  refine ⟨Q.comp hiO hio, G, hc, ha, hk, U, κ, hκ, ?_⟩
  exact (isSurgeryRelBoundary_tensor hi hj hcov hm ht₁ ht₂ hb₁ hb₂ hs₁ hs₂ hP' hs
    (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → N.carrier) N.param)
    (fun _ _ _ => Q.map_notMem_range _) fun y => y.elim).reindex (Equiv.sumEmpty _ Empty).symm

/-- **A `Y_l`-surgery on the right summand is one on the sum.** -/
theorem isYkSurgery_tensor_right {N' : Cobordism h k} (hY : N.IsYkSurgery l N')
    (hP : IsTensor M N P) (hP' : IsTensor M N' P') : P.IsYkSurgery l P' := by
  obtain ⟨i, j, hi, hj, hcov, hm, ht₁, ht₂, hb₁, hb₂, hs₁, hs₂⟩ := hP
  obtain ⟨Q, G, hc, ha, hk, U, κ, hκ, hs⟩ := hY
  obtain ⟨hjO, hjo⟩ := preservesOn_right hj hcov hm ht₂
  refine ⟨Q.comp hjO hjo, G, hc, ha, hk, U, κ, hκ, ?_⟩
  exact (isSurgeryRelBoundary_tensor hi hj hcov hm ht₁ ht₂ hb₁ hb₂ hs₁ hs₂ hP'
    (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → M.carrier) M.param) hs
    (fun y => y.elim) fun _ _ _ => Q.map_notMem_range _).reindex (Equiv.emptySum Empty _).symm

/-- A sum with a fixed class on the right keeps `Y_l`-equivalence. -/
theorem ykEquivalent_tensor_right {a a' : CobordismClass g f} (ha : YkEquivalent l a a')
    (b : CobordismClass h k) : YkEquivalent l (a.tensor b) (a'.tensor b) := by
  obtain ⟨N, rfl⟩ := Quot.exists_rep b
  induction ha with
  | rel a a' hr =>
    obtain ⟨M, M', rfl, rfl, hY⟩ := hr
    obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
    obtain ⟨P', hP'⟩ := Cobordism.exists_isTensor M' N
    exact .rel _ _ ⟨P, P', (CobordismClass.tensor_mk hP).symm, (CobordismClass.tensor_mk hP').symm,
      isYkSurgery_tensor_left hY hP hP'⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A sum with a fixed class on the left keeps `Y_l`-equivalence. -/
theorem ykEquivalent_tensor_left (a : CobordismClass g f) {b b' : CobordismClass h k}
    (hb : YkEquivalent l b b') : YkEquivalent l (a.tensor b) (a.tensor b') := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep a
  induction hb with
  | rel b b' hr =>
    obtain ⟨N, N', rfl, rfl, hY⟩ := hr
    obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
    obtain ⟨P', hP'⟩ := Cobordism.exists_isTensor M N'
    exact .rel _ _ ⟨P, P', (CobordismClass.tensor_mk hP).symm, (CobordismClass.tensor_mk hP').symm,
      isYkSurgery_tensor_right hY hP hP'⟩
  | refl b => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Sums of `Y_l`-equivalent classes are `Y_l`-equivalent.** -/
theorem ykEquivalent_tensor {a a' : CobordismClass g f} {b b' : CobordismClass h k}
    (ha : YkEquivalent l a a') (hb : YkEquivalent l b b') :
    YkEquivalent l (a.tensor b) (a'.tensor b') :=
  Relation.EqvGen.trans _ _ _ (ykEquivalent_tensor_right ha b) (ykEquivalent_tensor_left a' hb)

end FurtherTheorems.FiniteTypeHomologySphere

end
