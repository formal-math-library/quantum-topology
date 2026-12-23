/-
An invariant of homology cylinders under surgeries along claspers with several nodes.
-/
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder
import Canon.Lemmas.FurtherTheory.HomologyCylinders.BottomExtension
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SurgeryTransport
import Canon.Lemmas.FundamentalGroup.Heisenberg

/-!
# Flat bundles and surgeries along claspers with several nodes

Surgeries on homology cylinders along connected graph claspers with at least two nodes keep the flat
bundles over the boundary, with a structure group of class two, that extend to the cylinder.  With
three nodes this holds for class three.

## Main results

* `FiniteTypeFoundations.YkEquivalent.eq_of_zero`: there are no surgeries without nodes.
* `FiniteTypeFoundations.YkEquivalent.extendsTo_iff`,
  `FiniteTypeFoundations.YkEquivalent.extendsTo_iff_three`: the invariants.
-/

open FiniteTypeFoundations
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-- In a group of class two the third term of the lower central series is trivial. -/
theorem lowerCentralSeries_two_eq_bot {H : Type*} [Group H] (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) :
    (⊤ : Subgroup H).lowerCentralSeries 2 = ⊥ := by
  have h : (⊤ : Subgroup H).lowerCentralSeries 1 ≤ Subgroup.center H := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    exact fun a _ b _ => Subgroup.mem_center_iff.2 fun c =>
      (commutatorElement_eq_one_iff_commute.1 (hH a b c)).symm
  exact Subgroup.lowerCentralSeries_succ_eq_bot ⊤ h

/-- The integral Heisenberg group has class two. -/
theorem commutator_commutator_heisenberg (a b c : HeisenbergInt) : ⁅⁅a, b⁆, c⁆ = 1 := by
  simp only [commutatorElement_def]
  ext <;> simp [HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c,
    HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c, HeisenbergInt.one_a,
    HeisenbergInt.one_b, HeisenbergInt.one_c]
  ring

end FurtherTheory.HomologyCylinders

namespace FiniteTypeFoundations

open FurtherTheory.HomologyCylinders

/-- An allowable graph clasper has a node, so `Y_0`-equivalent classes are equal. -/
theorem YkEquivalent.eq_of_zero {g f : ℕ} {a b : CobordismClass g f} (h : YkEquivalent 0 a b) :
    a = b := by
  induction h with
  | rel a b h =>
    obtain ⟨M, N, -, -, P, G, hG, hA, hn, -⟩ := h
    exact (Clasper.GraphClasper.not_isAllowable_of_numNodes_eq_zero hn hG.nonempty hA).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- If the surgeries along claspers with `k` nodes keep the representations in a nilpotent group,
then `Y_k`-equivalence of homology cylinders keeps the flat bundles over the boundary, with this
structure group, that extend to the cylinder. -/
theorem YkEquivalent.extendsTo_iff_of_exists_transport {g k : ℕ} (hg : 1 ≤ g) {H : Type} [Group H]
    {m : ℕ} (hH : (⊤ : Subgroup H).lowerCentralSeries m = ⊥)
    (hk : ∀ K L : Cobordism g g, K.IsYkSurgery k L → ∀ t : PathTransport K.carrier H,
      ∃ t' : PathTransport L.carrier H, t'.comap L.param = t.comap K.param)
    {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (h : YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ N))
    (θ : PathTransport (modelSurface g g) H) : ExtendsTo θ M ↔ ExtendsTo θ N := by
  have hmk : ∀ {L L' : Cobordism g g}, (Quot.mk _ L : CobordismClass g g) = Quot.mk _ L' →
      (ExtendsTo θ L ↔ ExtendsTo θ L') := fun h =>
    ⟨fun hL => hL.of_equivalent (Cobordism.equivalent_of_mk_eq h),
      fun hL => hL.of_equivalent (Cobordism.equivalent_of_mk_eq h.symm)⟩
  have key : ∀ a b : CobordismClass g g, YkEquivalent k a b → YkEquivalent k (Quot.mk _ M) a →
      ∀ K L : Cobordism g g, Quot.mk _ K = a → Quot.mk _ L = b →
        (ExtendsTo θ K ↔ ExtendsTo θ L) := fun a b hab => by
    induction hab with
    | rel a b hab =>
      intro ha K L hK hL
      obtain ⟨K', L', rfl, rfl, hs⟩ := hab
      rw [hmk hK, hmk hL]
      exact extendsTo_iff_of_forall hg (YkEquivalent.isHomologyCylinder ha hM)
        (YkEquivalent.isHomologyCylinder (.trans _ _ _ ha (.rel _ _ ⟨K', L', rfl, rfl, hs⟩)) hM)
        hH (fun θ ⟨t, ht⟩ => ht ▸ hk _ _ hs t) θ
    | refl => exact fun _ K L hK hL => hmk (hK.trans hL.symm)
    | symm _ _ hab ih =>
      exact fun hb K L hK hL => (ih (.trans _ _ _ hb (.symm _ _ hab)) L K hL hK).symm
    | trans _ b _ hab _ ih ih' =>
      intro ha K L hK hL
      obtain ⟨I, hI⟩ := Quot.exists_rep b
      exact (ih ha K I hK hI).trans (ih' (.trans _ _ _ ha hab) I L hI hL)
  exact key _ _ h (.refl _) M N rfl rfl

/-- **An invariant of `Y_k`-equivalence** of homology cylinders for `k ≥ 2`: the flat bundles over
the boundary, with a structure group of class two, that extend to the cylinder. -/
theorem YkEquivalent.extendsTo_iff {g k : ℕ} (hg : 1 ≤ g) (hk : 2 ≤ k) {H : Type} [Group H]
    (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (h : YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ N))
    (θ : PathTransport (modelSurface g g) H) : ExtendsTo θ M ↔ ExtendsTo θ N :=
  h.extendsTo_iff_of_exists_transport hg (lowerCentralSeries_two_eq_bot hH)
    (fun _ _ hs t => hs.exists_transport hk hH t) hM θ

/-- **An invariant of `Y_k`-equivalence** of homology cylinders for `k ≥ 3`: the flat bundles over
the boundary, with a structure group of class three, that extend to the cylinder. -/
theorem YkEquivalent.extendsTo_iff_three {g k : ℕ} (hg : 1 ≤ g) (hk : 3 ≤ k) {H : Type} [Group H]
    (hH : (⊤ : Subgroup H).lowerCentralSeries 3 = ⊥) {M N : Cobordism g g}
    (hM : M.IsHomologyCylinder)
    (h : YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ N))
    (θ : PathTransport (modelSurface g g) H) : ExtendsTo θ M ↔ ExtendsTo θ N :=
  h.extendsTo_iff_of_exists_transport hg hH (fun _ _ hs t => hs.exists_transport_three hk hH t) hM θ

end FiniteTypeFoundations

end
