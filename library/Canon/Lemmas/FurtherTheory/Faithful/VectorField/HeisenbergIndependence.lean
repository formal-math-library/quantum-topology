/-
Independence of the values of one-forms at a Heisenberg representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.CyclicCover
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPoint
import Mathlib.SetTheory.Cardinal.Free

/-!
# Independence at a Heisenberg representation

At a Heisenberg representation, the coordinate lines are permuted by a character that is trivial on
all generators but one. The covering that belongs to this character is cyclic, and the phases of the
entries of the matrices in the representation are unitary characters of its group.

## Main results

* `apply_conjNormal`: the unitary characters of the group of the covering do not distinguish the
  conjugates of the other generator of the handle.
* `IsHeisenberg.exists_countable`: most points have finitely many partners on the covering, and the
  values at these points of the one-forms with the phases of an entry off the diagonal are
  independent.
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {k : Fin g}

/-- The commutator of the generators of a handle. -/
def handleCommutator (i : Fin g) : RelatorGroup g :=
  ⁅(PresentedGroup.of (i, 0) : RelatorGroup g), (PresentedGroup.of (i, 1) : RelatorGroup g)⁆

/-- The product of the commutators of the handles is trivial. -/
theorem prod_handleCommutator (g : ℕ) :
    (List.ofFn fun i : Fin g => handleCommutator i).prod = 1 := by
  have h1 := congrArg (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)}) (mk_surfaceWord g)
  rw [PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))),
    Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn] at h1
  rw [h1]
  congr 2

variable {ε : RelatorGroup g →* Circle}

/-- A unitary character of the group of a covering is trivial on the commutator of the one handle
that is not in the group. -/
theorem apply_eq_one_of_handleCommutator (hε : ∀ x, x ≠ (k, 1) → ε (PresentedGroup.of x) = 1)
    (ψ : ε.ker →* Circle) (c : ε.ker) (hc : c = handleCommutator k) : ψ c = 1 := by
  let κ : Fin g → ε.ker := fun i => ⟨handleCommutator i, by
    rw [MonoidHom.mem_ker, handleCommutator, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, mul_comm]⟩
  have h1 : (List.ofFn κ).prod = 1 := by
    refine Subtype.ext ?_
    rw [← Subgroup.subtype_apply, map_list_prod, List.map_ofFn]
    exact prod_handleCommutator g
  have h2 : ∏ i, ψ (κ i) = 1 := by
    rw [← List.prod_ofFn, ← map_one ψ, ← h1, map_list_prod, List.map_ofFn]
    rfl
  rw [Finset.prod_eq_single k (fun i _ hi => ?_) (by simp)] at h2
  · rw [← h2]
    exact congrArg ψ (Subtype.ext hc)
  · have h3 : ∀ l, ε (PresentedGroup.of (i, l)) = 1 := fun l => hε _ fun h => hi congr(($h).1)
    have h4 : κ i = ⁅(⟨PresentedGroup.of (i, 0), h3 0⟩ : ε.ker),
        (⟨PresentedGroup.of (i, 1), h3 1⟩ : ε.ker)⁆ := rfl
    rw [h4, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- Unitary characters of the group of a covering do not distinguish the conjugates of the other
generator of that handle. -/
theorem apply_conjNormal (hε : ∀ x, x ≠ (k, 1) → ε (PresentedGroup.of x) = 1) {a : ε.ker}
    (ha : (a : RelatorGroup g) = PresentedGroup.of (k, 0)) (t : RelatorGroup g)
    (ψ : ε.ker →* Circle) : ψ (MulAut.conjNormal t a) = ψ a := by
  let T : Subgroup (RelatorGroup g) :=
    { carrier := {t | ∀ ψ : ε.ker →* Circle, ψ (MulAut.conjNormal t a) = ψ a}
      one_mem' := fun ψ => by simp
      mul_mem' := fun {s t} hs ht ψ => by
        rw [map_mul, MulAut.mul_apply, ← hs ψ]
        exact ht (ψ.comp (MulAut.conjNormal s).toMonoidHom)
      inv_mem' := fun {t} ht ψ => by
        have h1 := ht (ψ.comp (MulAut.conjNormal t⁻¹).toMonoidHom)
        refine h1.symm.trans ?_
        change ψ (MulAut.conjNormal t⁻¹ (MulAut.conjNormal t a)) = _
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] }
  refine PresentedGroup.generated_by _ T (fun x ψ => ?_) t ψ
  by_cases hx : x = (k, 1)
  · have h1 := apply_eq_one_of_handleCommutator hε ψ
      (a * (MulAut.conjNormal (PresentedGroup.of x : RelatorGroup g) a)⁻¹) (by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, ha, hx, handleCommutator,
          commutatorElement_def]
        group)
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1.symm
  · have h1 : MulAut.conjNormal (PresentedGroup.of x : RelatorGroup g) a =
        ⟨PresentedGroup.of x, hε x hx⟩ * a * (⟨PresentedGroup.of x, hε x hx⟩ : ε.ker)⁻¹ :=
      Subtype.ext (MulAut.conjNormal_apply _ _)
    rw [h1, map_mul, map_mul, map_inv, mul_comm (ψ _) (ψ a), mul_inv_cancel_right]

/-- **Independence at a Heisenberg representation**: most points `x` have finitely many partners on
the covering that belongs to the coordinate lines, and the values at these points of the one-forms
with the phases of the entry `(i, j)` are independent. -/
theorem IsHeisenberg.exists_countable [NeZero n] {ρ : IrreducibleRep g n d} (hρ : IsHeisenberg k ρ)
    (hg : 2 ≤ g) (hd : IsUnit d) {ι : RelatorGroup g →* SL(2, ℝ)} (h : IsProperCocompact ι)
    {H : Subgroup (RelatorGroup g)} {i j : Fin n} (hij : i ≠ j)
    (hH : ∀ γ, γ ∈ H ↔ rotationHom n (k, 1) γ i = i) {t : RelatorGroup g}
    (ht : rotationHom n (k, 1) t j = i) {F : H →* Circle}
    (hF : ∀ w (hw : PresentedGroup.mk _ w ∈ H),
      (F ⟨_, hw⟩ : ℂ) = ρ.holonomy w i i * conj (ρ.holonomy w j j)) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ x ∈ upperHalfPlaneSet, x ∉ B → ∀ R : Set ℂ, x ∈ R →
      (∀ y ∈ R, y ∈ upperHalfPlaneSet ∧ IsPartner (ι.comp H.subtype) (ι t) x y) →
      ∃ S : Finset ℂ, ↑S ⊆ R ∧ (∀ y ∈ R, ∃ z ∈ S, ∃ γ, moebius (ι.comp H.subtype γ) z = y) ∧
        ∀ c : ℂ → ℂ, (∀ ψ ∈ phaseForms (ι.comp H.subtype) F, ∑ z ∈ S, c z * ψ z = 0) →
          ∀ z ∈ S, c z = 0 := by
  set e := exponentSum (g := g) n (k, 1) with he
  have hrot : ∀ γ i j, rotationHom n (k, 1) γ i = j ↔
      ZMod.finEquiv n i + (e γ).toAdd = ZMod.finEquiv n j := fun γ i j => by
    rw [← finEquiv_rotationHom, (ZMod.finEquiv n).injective.eq_iff]
  let ε : RelatorGroup g →* Circle := (ZMod.toCircle (N := n)).toMonoidHom.comp e
  have hε : ∀ γ, ε γ = 1 ↔ (e γ).toAdd = 0 := fun γ => by
    rw [← ZMod.injective_toCircle.eq_iff, AddChar.map_zero_eq_one]
    rfl
  obtain rfl : H = ε.ker := Subgroup.ext fun γ => by
    rw [hH, hrot, MonoidHom.mem_ker, hε, add_eq_left]
  have : ε.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := e.ker) fun γ hγ =>
    (hε γ).2 (by rw [MonoidHom.mem_ker.1 hγ]; rfl)
  have hfin : Module.finrank ℂ (differentials ι) = g := finrank_differentials h
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := differentials ι) (by omega)
  obtain ⟨ω₀, hω₀⟩ := exists_ne (0 : differentials ι)
  obtain ⟨ω₁, hω⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by omega) hω₀
  set δ := ZMod.finEquiv n i - ZMod.finEquiv n j with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 ((ZMod.finEquiv n).injective.ne hij)
  have htδ : (e t).toAdd = δ := by rw [hδ, ← (hrot t j i).1 ht, add_sub_cancel_left]
  have hFa : ∀ γ : ε.ker, F γ = ZMod.toCircle (d * (exponentSum n (k, 0) γ.1).toAdd * δ) := by
    rintro ⟨γ, hγ⟩
    induction γ using PresentedGroup.induction_on with
    | H w => exact Circle.ext ((hF w hγ).trans (hρ.holonomy_mul_conj ((hε _).1 hγ) i j))
  have hA : ∀ x, x ≠ (k, 1) → ε (PresentedGroup.of x) = 1 := fun x hx => by
    rw [hε, he, exponentSum_of, if_neg hx, toAdd_one]
  let A : ε.ker := ⟨PresentedGroup.of (k, 0), hA _ (by simp)⟩
  have hFA : F A ≠ 1 := fun h0 => hδ0 (by
    rw [hFa, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := n)), ZMod.injective_toCircle.eq_iff,
      exponentSum_of, if_pos rfl, toAdd_ofAdd, mul_one] at h0
    exact hd.mul_right_eq_zero.1 h0)
  have : Countable (RelatorGroup g) := (PresentedGroup.mk_surjective _).countable
  refine exists_countable_of_character h (fun γ z hz hγ => eq_one_of_moebius_eq_self h
    (fun _ => isOfFinOrder_relatorGroup hg) hz hγ) hω (fun h0 => hδ0 (htδ ▸ (hε t).1 h0))
    (fun h0 => hFA (by rw [h0, MonoidHom.one_apply])) fun τ hτ => ?_
  have hδ2 : δ + δ = 0 := by
    have h1 := (hε _).1 τ.2
    rwa [hτ, map_mul, toAdd_mul, htδ] at h1
  refine ⟨?_, fun γ => ?_, A, apply_conjNormal hA rfl t, hFA⟩
  · rw [hFa, hτ, MonoidHom.map_mul, toAdd_mul, mul_add, add_mul, ← mul_add, hδ2, mul_zero,
      AddChar.map_zero_eq_one]
  · rw [hFa, hFa, MulAut.conjNormal_apply, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_inv,
      mul_comm (exponentSum _ _ t), mul_inv_cancel_right, ← AddChar.map_add_eq_mul, ← mul_add, hδ2,
      mul_zero, AddChar.map_zero_eq_one]

end FurtherTheory.Faithful
