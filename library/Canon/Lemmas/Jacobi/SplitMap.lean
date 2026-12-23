import Canon.Lemmas.Combinatorics.PermutationSplit
import Canon.Lemmas.Jacobi.SplitSumSTU
import Canon.Lemmas.Jacobi.SymmetrizationInjective
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Symmetrization commutes with splitting

Splitting the components of a diagram in two gives, for every bilinear map on a space of diagrams
without link relations, a linear map on this space. Placing the free legs of a colour on a
strand in all orders and splitting is the same as splitting and placing the legs of each part in
all orders, since every pair of orders of the two parts is induced equally often.

## Main definitions and results

* `Jacobi.TangleSpace.splitMap β`: the linear map given by the split sums of a bilinear map.
* `Jacobi.TangleSpace.splitMap_symmetrizationAt`,
  `Jacobi.TangleSpace.splitMap_symmetrizationAlong`: symmetrization commutes with splitting.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

section Split

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind} {M : Type*} [AddCommGroup M]
  [Module k M]

/-- The linear map that sends a diagram to its split sum for a bilinear map. -/
def splitMap (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M) : TangleSpace k κ →ₗ[k] M :=
  lift (splitSum β) (fun _ _ h => splitSum_iso β h)
    (fun D v i j hij => splitSum_swapSlots β D v i j hij)
    (fun D v w hD hvw => splitSum_ihx β D v w hD hvw)
    (fun D s l₁ l₂ p q hpq hs hl => splitSum_stu β D s l₁ l₂ p q hpq hs hl)
    (fun _ s _ hs _ => absurd hs (hκ s))

/-- The split map on a diagram is its split sum. -/
theorem splitMap_of (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M) (D : TangleDiagram S) :
    splitMap hκ β (of k κ D) = splitSum β D :=
  lift_of _ _ _ _ _ _ D

/-- A linear map after the split sums of a bilinear map gives the split sums of the composite. -/
theorem map_splitMap {N : Type*} [AddCommGroup N] [Module k N]
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M) (f : M →ₗ[k] N)
    (x : TangleSpace k κ) : f (splitMap hκ β x) = splitMap hκ (β.compr₂ f) x := by
  refine LinearMap.congr_fun (f := f.comp (splitMap hκ β)) (hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, splitMap_of, splitMap_of]
  unfold splitSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · exact map_zero f

end Split

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ κ' : S → SiteKind}
  {M : Type*} [AddCommGroup M] [Module k M]

omit [CharZero k] in
/-- A part of a diagram with the legs at a site reordered is the part with its legs at this
site reordered. -/
theorem of_part_setLegs (D : TangleDiagram S) (s : S) {l : List D.L} (hl : l.Perm (D.legs s))
    (c : D.V ⊕ D.L → Fin 2) (h : D.IsNodeColoring c) (h' : (D.setLegs s l).IsNodeColoring c)
    (i : Fin 2) :
    of k κ ((D.setLegs s l).part c h' i) =
      of k κ ((D.part c h i).setLegs s
        (List.toSubtype (fun a : D.L => c (Sum.inr a) = i) l)) := by
  refine of_iso (D := (D.part c h i).setLegs s (List.toSubtype _ l))
    (E := (D.setLegs s l).part c h' i)
    (Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun t => ?_)
  · have e : ∀ y, halfEdgeEquiv (Equiv.refl (D.part c h i).V) (Equiv.refl (D.part c h i).L) y =
        y := by
      rintro (⟨v, j⟩ | a) <;> rfl
    refine (congrArg ((D.setLegs s l).part c h' i).graph.pair (e x)).trans ?_
    refine Eq.trans ?_ (e ((D.part c h i).graph.pair x)).symm
    have hincl : ∀ y, D.partIncl (fun a => c a = i) y =
        (D.setLegs s l).partIncl (fun a => c a = i) y := by
      rintro (⟨v, j⟩ | a) <;> rfl
    apply (D.partIncl_injective fun a => c a = i)
    exact (hincl _).trans <|
      ((D.setLegs s l).partIncl_restrictGraph_pair (fun a => c a = i) (h'.isPart i) x).trans <|
      (congrArg D.graph.pair (hincl x).symm).trans
        (D.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) x).symm
  · refine SiteKind.SameLegs.of_eq _ ?_
    refine Eq.trans ?_ (List.map_id _).symm
    by_cases ht : t = s
    · subst ht
      rw [setLegs_legs_self (D.part c h i) (l := List.toSubtype _ l) (hl.filterMap _)]
      exact congrArg (List.filterMap _) (setLegs_legs_self D hl)
    · exact (congrArg (List.filterMap _) (setLegs_legs_of_ne D l ht)).trans
        (setLegs_legs_of_ne (D.part c h i) (List.toSubtype _ l) ht).symm

/-- **Symmetrization at a colour commutes with splitting**: the colour is placed on an interval
or on a circle. -/
theorem splitMap_symmetrizationAt_of_placed (s : S)
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (hno' : ∀ t, κ' t ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ' →ₗ[k] TangleSpace k κ' →ₗ[k] M) (x : TangleSpace k κ) :
    splitMap hno' β (symmetrizationAt k s κ κ' hs hκ x) =
      splitMap hno (β.compl₁₂ (symmetrizationAt k s κ κ' hs hκ)
        (symmetrizationAt k s κ κ' hs hκ)) x := by
  refine LinearMap.congr_fun
    (f := (splitMap hno' β).comp (symmetrizationAt k s κ κ' hs hκ))
    (hom_ext fun D => ?_) x
  have hval : ∀ E : TangleDiagram S, symmetrizationAt k s κ κ' hs hκ (of k κ E) =
      ((E.numLegs s).factorial : k)⁻¹ •
        ((E.legs s).permutations.map fun p => of k κ' (E.setLegs s p)).sum :=
    fun E => lift_of _ _ _ _ _ _ E
  rw [LinearMap.comp_apply, hval, splitMap_of, map_smul, map_list_sum, List.map_map]
  simp only [Function.comp_def, splitMap_of, splitSum]
  have key : ∀ p ∈ (D.legs s).permutations,
      (∑ c : (D.setLegs s p).V ⊕ (D.setLegs s p).L → Fin 2,
        if h : (D.setLegs s p).IsNodeColoring c then
          β (of k κ' ((D.setLegs s p).part c h 0)) (of k κ' ((D.setLegs s p).part c h 1)) else 0) =
      ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
        β (of k κ' ((D.part c h 0).setLegs s
            (List.toSubtype (fun a : D.L => c (Sum.inr a) = 0) p)))
          (of k κ' ((D.part c h 1).setLegs s
            (List.toSubtype (fun a : D.L => c (Sum.inr a) = 1) p))) else 0 := fun p hp => by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : D.IsNodeColoring c
    · have h' : (D.setLegs s p).IsNodeColoring c := h
      rw [dif_pos h', dif_pos h, of_part_setLegs D s (List.mem_permutations.mp hp) c h h',
        of_part_setLegs D s (List.mem_permutations.mp hp) c h h']
    · rw [dif_neg h, dif_neg (show ¬ (D.setLegs s p).IsNodeColoring c from h)]
  rw [List.map_congr_left key, ← List.sum_toFinset _ (List.nodup_permutations _ (D.legs_nodup s)),
    Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : D.IsNodeColoring c
  · simp only [dif_pos h]
    rw [List.sum_toFinset _ (List.nodup_permutations _ (D.legs_nodup s)),
      LinearMap.compl₁₂_apply, hval, hval]
    have h01 : ∀ a : D.L, c (Sum.inr a) = 1 ↔ ¬ c (Sum.inr a) = 0 := fun a => by
      rcases Fin.exists_fin_two.mp ⟨c (Sum.inr a), rfl⟩ with e | e <;> simp [e]
    refine (List.average_permutations_split (K := k) _ _ h01 (D.legs_nodup s)
      (fun a b => β (of k κ' ((D.part c h 0).setLegs s a))
        (of k κ' ((D.part c h 1).setLegs s b)))).trans ?_
    have hlin : ∀ (L₁ : List (D.part c h 0).L → TangleSpace k κ') (y : TangleSpace k κ')
        (Ls : List (List (D.part c h 0).L)),
        β ((Ls.map L₁).sum) y = (Ls.map fun a => β (L₁ a) y).sum := fun L₁ y Ls => by
      induction Ls with
      | nil => simp
      | cons a Ls ih => simp [ih]
    rw [map_smul β, LinearMap.smul_apply, map_smul, hlin, smul_smul]
    refine congrArg₂ (· • ·) rfl ?_
    simp only [map_list_sum, List.map_map, Function.comp_def]
    rfl
  · simp only [dif_neg h, Finset.sum_const_zero, smul_zero]

/-- **Symmetrization at a colour onto an interval commutes with splitting.** -/
theorem splitMap_symmetrizationAt (s : S) (hs : κ s = SiteKind.asterisk ∧
      κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (hno' : ∀ t, κ' t ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ' →ₗ[k] TangleSpace k κ' →ₗ[k] M) (x : TangleSpace k κ) :
    splitMap hno' β (symmetrizationAt k s κ κ' (Or.inl hs) hκ x) =
      splitMap hno (β.compl₁₂ (symmetrizationAt k s κ κ' (Or.inl hs) hκ)
        (symmetrizationAt k s κ κ' (Or.inl hs) hκ)) x :=
  splitMap_symmetrizationAt_of_placed s (Or.inl hs) hκ hno hno' β x

omit [CharZero k] [DecidableEq S] in
/-- Transporting along an equality of kinds commutes with splitting. -/
theorem splitMap_castKinds {κ'' : S → SiteKind} (e : κ = κ'')
    (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (hno' : ∀ t, κ'' t ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ'' →ₗ[k] TangleSpace k κ'' →ₗ[k] M) (x : TangleSpace k κ) :
    splitMap hno' β (castKinds k e x) =
      splitMap hno (β.compl₁₂ (castKinds k e) (castKinds k e)) x := by
  subst e
  rfl

omit [CharZero k] [DecidableEq S] in
/-- Precomposing twice in both arguments of a bilinear map. -/
theorem compl₁₂_comp {T : Type} {ρ : T → SiteKind} {U : Type} {σ : U → SiteKind}
    (β : TangleSpace k σ →ₗ[k] TangleSpace k σ →ₗ[k] M)
    (f : TangleSpace k κ →ₗ[k] TangleSpace k σ) (g : TangleSpace k ρ →ₗ[k] TangleSpace k κ) :
    (β.compl₁₂ f f).compl₁₂ g g = β.compl₁₂ (f.comp g) (f.comp g) :=
  LinearMap.ext₂ fun _ _ => rfl

/-- **The composite of the symmetrization maps at several colours commutes with splitting.** -/
theorem splitMap_symmetrizationOver (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) (l : List S)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup)
    (β : TangleSpace k (strandKinds κ l) →ₗ[k] TangleSpace k (strandKinds κ l) →ₗ[k] M)
    (x : TangleSpace k κ) :
    splitMap (strandKinds_ne_circledAsterisk hno l) β (symmetrizationOver k κ l h hl x) =
      splitMap hno (β.compl₁₂ (symmetrizationOver k κ l h hl) (symmetrizationOver k κ l h hl))
        x := by
  induction l with
  | nil =>
    have e : symmetrizationOver k κ ([] : List S) h hl = LinearMap.id :=
      symmetrizationOver.eq_1 k κ h hl
    have e2 : ∀ γ : TangleSpace k (strandKinds κ ([] : List S)) →ₗ[k]
        TangleSpace k (strandKinds κ ([] : List S)) →ₗ[k] M,
        γ.compl₁₂ LinearMap.id LinearMap.id = γ := fun γ => LinearMap.ext₂ fun _ _ => rfl
    rw [e]
    exact congrArg (fun γ => splitMap hno γ x) (e2 β).symm
  | cons s l ih =>
    have hs : strandKinds κ l s = SiteKind.asterisk ∧
        strandKinds κ (s :: l) s = SiteKind.interval :=
      ⟨(strandKinds_of_notMem κ (List.nodup_cons.mp hl).1).trans (h s List.mem_cons_self),
        Function.update_self _ _ _⟩
    have hoff : ∀ t, t ≠ s → strandKinds κ (s :: l) t = strandKinds κ l t :=
      fun _ ht => Function.update_of_ne ht _ _
    have hl' := (List.nodup_cons.mp hl).2
    have h' : ∀ t ∈ l, κ t = SiteKind.asterisk := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have e : symmetrizationOver k κ (s :: l) h hl =
        (symmetrizationAt k s (strandKinds κ l) (strandKinds κ (s :: l)) (Or.inl hs) hoff).comp
          (symmetrizationOver k κ l h' hl') := by
      rw [symmetrizationOver.eq_2]
    rw [e, LinearMap.comp_apply, ← compl₁₂_comp,
      splitMap_symmetrizationAt s hs hoff (strandKinds_ne_circledAsterisk hno l)
        (strandKinds_ne_circledAsterisk hno (s :: l)) β,
      ih h' hl']

/-- **The symmetrization map along a list of colours commutes with splitting.** -/
theorem splitMap_symmetrizationAlong (l : List S) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)
    (hno' : ∀ t, κ' t ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ' →ₗ[k] TangleSpace k κ' →ₗ[k] M) (x : TangleSpace k κ) :
    splitMap hno' β (symmetrizationAlong k l κ κ' hl h hκ x) =
      splitMap hno (β.compl₁₂ (symmetrizationAlong k l κ κ' hl h hκ)
        (symmetrizationAlong k l κ κ' hl h hκ)) x := by
  rw [symmetrizationAlong, LinearMap.comp_apply,
    splitMap_castKinds (strandKinds_eq h hκ) (strandKinds_ne_circledAsterisk hno l) hno' β,
    splitMap_symmetrizationOver hno l _ hl, compl₁₂_comp]

end TangleSpace

end Jacobi
