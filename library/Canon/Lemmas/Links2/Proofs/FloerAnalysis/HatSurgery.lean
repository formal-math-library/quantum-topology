/-
The two groups that model the hat Floer homology of large surgeries agree.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.KnotFloer.HatCone.HookRank

/-!
# The hook complex as the part of `A⁺ₛ` killed by `U`

Officially the hat group of a knot complex at the label `s` is the homology of the subquotient
complex spanned by the levels `max (i, j - s) = 0`.  The proofs use the homology of the part of
`A⁺ₛ` killed by the variable `U` instead.  A chain of the subquotient complex, extended by zero, is
a chain of `A⁺ₛ` killed by `U`, and this is an isomorphism of complexes.

## Main results

* `Published2.Links.HatSurgery.hatEquiv`: the two groups are isomorphic.
* `Published2.Links.HatSurgery.hatEquiv_homologyMk`: the isomorphism extends a cycle by zero.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone
  KnotFloer.HatCone

namespace Published2.Links.HatSurgery

variable {G : Type*} (C : KnotComplex G) (s : ℤ)

/-- The official hook complex of `C` at `s`. -/
abbrev hookComplex : GradedUComplex (G × ℤ) :=
  region C (hookRegion s) (ordConnected_hookRegion s)

/-- A chain of the hook complex as a chain of `A⁺ₛ`, extended by zero. -/
def extend : (hookComplex C s).Chain →ₗ[ZMod 2] (aComplex C s).Chain :=
  projection LinearMap.id _ _

/-- The chains of `A⁺ₛ` that come from the hook complex are killed by `U`. -/
theorem U_extend (v : (hookComplex C s).Chain) : (aTower C s).U (extend C s v) = 0 := by
  refine Finsupp.ext fun p => ?_
  have h0 : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s) := p.2
  have hq : (p.1.1, p.1.2 + 1) ∈ (aComplex C s).basis :=
    show (0 : ℤ) ≤ max (p.1.2 + 1) (p.1.2 + 1 + C.alexander p.1.1 - s) by omega
  rw [Finsupp.zero_apply]
  refine (HatCone.projection_shift_apply (extend C s v) ⟨_, hq⟩ p
    (Prod.ext rfl (add_sub_cancel_right _ _).symm)).trans ?_
  refine mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ => ?_
  have h1 : max a.1.2 (a.1.2 + C.alexander a.1.1 - s) = 0 := a.2
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ha
  simp only at e1 e2
  rw [e1] at h1
  omega

/-- Extension by zero keeps the differential. -/
theorem extend_differential (v : (hookComplex C s).Chain) :
    extend C s ((hookComplex C s).differential v) = (aTower C s).d (extend C s v) :=
  LinearMap.congr_fun (projection_id_comm (C := C) (S := hookRegion s) (T := aRegion s)
    fun p hp r hr hle => by
      simp only [hookRegion, aRegion, Set.mem_ofPred_eq] at hp hr ⊢
      have := Prod.le_def.1 hle
      omega) v

/-- Extension by zero is injective. -/
theorem extend_injective : Function.Injective (extend C s) :=
  projection_id_injective_of_subset fun _ hp => le_of_eq (Eq.symm hp)

/-- Every chain of `A⁺ₛ` killed by `U` comes from the hook complex. -/
theorem exists_extend_eq {x : (aComplex C s).Chain} (hx : (aTower C s).U x = 0) :
    ∃ v, extend C s v = x :=
  ⟨projection LinearMap.id _ _ x, projection_id_projection_id x fun p hp => by
    have h1 := eq_neg_max_of_killed hx hp
    show max p.1.2 (p.1.2 + C.alexander p.1.1 - s) = 0
    omega⟩

/-- **The hook complex is the part of `A⁺ₛ` killed by `U`**, by extension by zero. -/
def chainEquiv : (hookComplex C s).Chain ≃ₗ[ZMod 2] LinearMap.ker (aTower C s).U :=
  LinearEquiv.ofBijective ((extend C s).codRestrict _ (U_extend C s))
    ⟨fun _ _ h => extend_injective C s (congrArg Subtype.val h),
      fun x => (exists_extend_eq C s x.2).imp fun _ h => Subtype.ext h⟩

/-- The isomorphism of the complexes keeps the differential. -/
theorem chainEquiv_differential :
    (chainEquiv C s).toLinearMap ∘ₗ (hookComplex C s).differential =
      killedPart (aTower C s).commute ∘ₗ (chainEquiv C s).toLinearMap :=
  LinearMap.ext fun v => Subtype.ext (extend_differential C s v)

/-- **The official hat group is that of the proofs**, for every knot complex and every label. -/
def hatEquiv : hatSurgeryHomology C s ≃ₗ[ZMod 2] hatSpace C s :=
  homologyEquivOfEquiv (chainEquiv C s) (chainEquiv_differential C s)

/-- The isomorphism takes the class of a cycle of the hook complex to that of its extension by
zero. -/
theorem hatEquiv_homologyMk (v : LinearMap.ker (hookComplex C s).differential) :
    hatEquiv C s (homologyMk _ v) = hatClass (extend C s v) (U_extend C s v)
      (by rw [← extend_differential, v.2, map_zero]) :=
  rfl

end Published2.Links.HatSurgery

end
