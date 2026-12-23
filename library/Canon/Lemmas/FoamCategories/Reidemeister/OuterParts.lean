/-
The parts of a chain map of diagrams over the choices at the outer crossings.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlChainMaps
import Canon.Lemmas.FoamCategories.Reidemeister.ThinPairs

/-!
# Parts of chain maps over outer choices

A chain map of diagrams that keeps the choices at the outer crossings has a part over each such
choice.  The parts are a natural map of the local complexes, and they commute with the local
differentials.

* `FoamCat.outerPart`: the part over one outer choice.
* `FoamCat.isNaturalMap_outerPart`: **the parts are a map of the local complexes.**

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.StateFamily FloerLinks

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Maps that commute with the components of two differentials commute with the differentials. -/
theorem sum_comm_of_square {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] {A : ι → Type*}
    {B : κ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (B i)] (c : ∀ i j, A i →ₗ[R] B j) (T : ∀ i i', A i →ₗ[R] A i')
    (T' : ∀ j j', B j →ₗ[R] B j')
    (h : ∀ i j' a, ∑ j, T' j j' (c i j a) = ∑ i', c i' j' (T i i' a)) (s : ℤ) (a : ∀ i, A i)
    (j' : κ) : ∑ i', c i' j' (∑ i, s • T i i' (a i)) = ∑ j, s • T' j j' (∑ i, c i j (a i)) := by
  simp only [map_sum, map_zsmul, ← Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ))]
  simp only [h]

variable {N p q q' : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {D' : DrawnDiagram} (hD' : ∀ x, D'.colour x = 1)
  (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings) (f : GradedChainMap N D D' 0)

/-- The part of a chain map over the outer choice `o`. -/
def outerPart (o : Fin p → Fin 2) :
    (∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N ℤ]
      ∀ l, StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l))) :=
  LinearMap.pi fun l' => ∑ l,
    f.component (splitState hD e (o, l)) (splitState hD' e' (o, l')) ∘ₗ LinearMap.proj l

/-- Its value. -/
theorem outerPart_apply (o : Fin p → Fin 2)
    (a : ∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) (l' : Fin q' → Fin 2) :
    outerPart hD e hD' e' f o a l' =
      ∑ l, f.component (splitState hD e (o, l)) (splitState hD' e' (o, l')) (a l) := by
  simp [outerPart]

/-- Its value at one choice. -/
theorem outerPart_single (o : Fin p → Fin 2) (l : Fin q → Fin 2)
    (a : StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) (l' : Fin q' → Fin 2) :
    outerPart hD e hD' e' f o
        (Pi.single (M := fun l => StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) l a) l' =
      f.component (splitState hD e (o, l)) (splitState hD' e' (o, l')) a := by
  rw [outerPart_apply, Finset.sum_eq_single l (fun m _ hm => by
    rw [Pi.single_eq_of_ne hm, map_zero]) (by simp), Pi.single_eq_same]

variable {f} (he : ∀ x, (e x : ℕ) = finSumFinEquiv x) (he' : ∀ x, (e' x : ℕ) = finSumFinEquiv x)
  (hf : ∀ o o' l l', o ≠ o' →
    f.component (splitState hD e (o, l)) (splitState hD' e' (o', l')) = 0)
include he he' hf

/-- The equation of a chain map between two choices. -/
theorem sum_splitTransition_component (o o' : Fin p → Fin 2) (l : Fin q → Fin 2)
    (l'' : Fin q' → Fin 2) (a : StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) :
    ∑ l', splitTransition hD' e' N ℤ (o, l') (o', l'')
        (f.component (splitState hD e (o, l)) (splitState hD' e' (o, l')) a) =
      ∑ m, f.component (splitState hD e (o', m)) (splitState hD' e' (o', l''))
        (splitTransition hD e N ℤ (o, l) (o', m) a) := by
  classical
  have h := LinearMap.congr_fun (Sweep.sum_transition_component f (splitState hD e (o, l))
    (splitState hD' e' (o', l''))) a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply] at h
  rw [← (splitState hD' e').sum_comp, ← (splitState hD e).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_eq_single o (fun u _ hu => Finset.sum_eq_zero fun l' _ => by
      rw [hf o u l l' hu.symm, LinearMap.zero_apply, map_zero]) (by simp),
    Finset.sum_eq_single o' (fun u _ hu => Finset.sum_eq_zero fun l' _ => by
      rw [hf u o' l' l'' hu, LinearMap.zero_apply]) (by simp)] at h
  simpa only [splitTransition, splitSign_eq_one hD e he, splitSign_eq_one hD' e' he', one_mul,
    one_smul] using h

-- the state spaces are slow to unify
set_option maxHeartbeats 600000 in
/-- **The parts of a chain map are a map of the local complexes.** -/
theorem isNaturalMap_outerPart
    (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c))) :
    IsNaturalMap (localFamily hD e N ℤ) (localFamily hD' e' N ℤ) 0 (outerPart hD e hD' e' f) ∧
      ∀ o a, outerPart hD e hD' e' f o ((localFamily hD e N ℤ).diff o a) =
        (localFamily hD' e' N ℤ).diff o (outerPart hD e hD' e' f o a) := by
  classical
  refine ⟨⟨fun o l l' a => ?_, fun o o' a => funext fun l'' => ?_⟩, fun o a => funext fun l'' => ?_⟩
  · rw [outerPart_single]
    refine ⟨fun hne => ?_, fun j hj => component_mem_part f _ _ hj⟩
    rw [Sweep.component_eq_zero f fun h => hne ?_, LinearMap.zero_apply]
    rw [stateDegree_splitState hD e N ℤ, stateDegree_splitState hD' e' N ℤ] at h
    have : outerDegree e' o = outerDegree e o :=
      congrArg Neg.neg (Finset.sum_congr rfl fun c _ => by simp only [crossingSign, hsign])
    rw [add_zero]
    exact add_left_cancel (h.trans (congrArg (· + (localFamily hD e N ℤ).deg l) this.symm))
  · have same : ∀ (F : DrawnDiagram) (n : ℕ) (hF : ∀ x, F.colour x = 1)
        (s : Fin p ⊕ Fin n ≃ Fin F.numCrossings) l l', l' ≠ l → o ≠ o' →
        splitTransition hF s N ℤ (o, l) (o', l') = 0 := fun F n hF s l l' h h' => by
      by_contra hne
      exact (splitTransition_ne_zero hF s hne).1.elim h' fun q => h q.symm
    have zero : ∀ (F : DrawnDiagram) (n : ℕ) (hF : ∀ x, F.colour x = 1)
        (s : Fin p ⊕ Fin n ≃ Fin F.numCrossings) l, splitTransition hF s N ℤ (o, l) (o, l) = 0 :=
      fun F n hF s l => by
        by_contra hne
        exact absurd (splitTransition_ne_zero hF s hne).2 (by omega)
    show outerPart hD e hD' e' f o' (fun l => splitTransition hD e N ℤ (o, l) (o', l) (a l)) l'' =
      splitTransition hD' e' N ℤ (o, l'') (o', l'') (outerPart hD e hD' e' f o a l'')
    rw [outerPart_apply, outerPart_apply, map_sum]
    by_cases ho : o = o'
    · subst ho
      exact (Finset.sum_eq_zero fun l _ => by rw [zero, LinearMap.zero_apply, map_zero]).trans
        (Finset.sum_eq_zero fun l _ => by rw [zero, LinearMap.zero_apply]).symm
    · refine Finset.sum_congr rfl fun l _ => ?_
      have h := sum_splitTransition_component hD e hD' e' he he' hf o o' l l'' (a l)
      rwa [Finset.sum_eq_single l'' (fun l' _ hl => by
          rw [same _ _ hD' e' _ _ hl.symm ho, LinearMap.zero_apply]) (by simp),
        Finset.sum_eq_single l (fun l' _ hl => by
          rw [same _ _ hD e _ _ hl ho, LinearMap.zero_apply, map_zero]) (by simp), eq_comm] at h
  · have diff : ∀ (F : DrawnDiagram) (n : ℕ) (hF : ∀ x, F.colour x = 1)
        (s : Fin p ⊕ Fin n ≃ Fin F.numCrossings) b l', (localFamily hF s N ℤ).diff o b l' =
          ∑ l, outerParity o • splitTransition hF s N ℤ (o, l) (o, l') (b l) :=
      fun F n hF s b l' => by
        unfold localFamily
        exact diff_ofMatrix_apply
          (M := fun o l => StateSpace N ℤ (F.resolution (splitState hF s (o, l)))) _ _ _ _ o b l'
    have key := sum_comm_of_square (R := SymPoly N ℤ)
      (A := fun l => StateSpace N ℤ (D.resolution (splitState hD e (o, l))))
      (B := fun l => StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l))))
      (fun l l' => f.component (splitState hD e (o, l)) (splitState hD' e' (o, l')))
      (fun l m => splitTransition hD e N ℤ (o, l) (o, m))
      (fun l' l'' => splitTransition hD' e' N ℤ (o, l') (o, l''))
      (sum_splitTransition_component hD e hD' e' he he' hf o o) (outerParity o) a l''
    rw [outerPart_apply, diff]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans
      (key.trans (Finset.sum_congr rfl fun m _ => ?_))
    · rw [diff]
    · rw [outerPart_apply]

end FoamCat

end
