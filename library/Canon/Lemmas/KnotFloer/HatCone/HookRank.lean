/-
The hat space of `A⁺ₛ` is the homology of the hook.
-/
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.ALG.Staircase
import Canon.Lemmas.KnotFloer.HatCone.HatFunctionals
import Canon.Lemmas.KnotFloer.HatCone.NuNonpositive
import Canon.Lemmas.KnotFloer.PlusCone.TauBound

/-!
# The hook as the part of `A⁺ₛ` killed by `U`

The levels of the hook `max (i, j - s) = 0` are those of `A⁺ₛ` whose translate by `U` leaves it, so
its complex is the part of `A⁺ₛ` killed by `U` and has the homology `hatSpace C s`.

## Main results

* `KnotFloer.HatCone.regionRank_hook_eq_finrank`
-/

noncomputable section

open Finsupp Module HeegaardFloer FloerAnalysis

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G}

/-- **The hook has the homology of the part of `A⁺ₛ` killed by `U`.** -/
theorem regionRank_hook_eq_finrank (s : ℤ) :
    regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = finrank (ZMod 2) (hatSpace C s) := by
  classical
  set S : Set (ℤ × ℤ) := {p | max p.1 (p.2 - s) = 0} with hS
  have hsub : regionBasis C.alexander S ⊆ (aComplex C s).basis := fun p hp => le_of_eq hp.symm
  let f := projection LinearMap.id (regionBasis C.alexander S) (aComplex C s).basis
  have hcomm : ∀ v, f (regionDifferential C S v) = (aTower C s).d (f v) :=
    LinearMap.congr_fun (projection_id_comm (C := C) (S := S) (T := aRegion s)
      fun p hp r hr hle => by
      simp only [hS, aRegion, Set.mem_ofPred_eq] at hp hr ⊢
      have := Prod.le_def.1 hle
      omega)
  have hinj : Function.Injective f := projection_id_injective_of_subset hsub
  have hkill : ∀ v, (aTower C s).U (f v) = 0 := fun v => by
    refine Finsupp.ext fun p => ?_
    have h0 : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s) := p.2
    have hq : (p.1.1, p.1.2 + 1) ∈ (aComplex C s).basis :=
      show (0 : ℤ) ≤ max (p.1.2 + 1) (p.1.2 + 1 + C.alexander p.1.1 - s) by omega
    rw [Finsupp.zero_apply]
    refine (HatCone.projection_shift_apply (f v) ⟨_, hq⟩ p
      (Prod.ext rfl (add_sub_cancel_right _ _).symm)).trans ?_
    refine mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ => ?_
    have h1 : max a.1.2 (a.1.2 + C.alexander a.1.1 - s) = 0 := a.2
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ha
    simp only at e1 e2
    rw [e1] at h1
    omega
  let e : (regionBasis C.alexander S →₀ ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (aTower C s).U :=
    LinearEquiv.ofBijective (f.codRestrict _ hkill)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun x => ⟨projection LinearMap.id _ _ x.1,
        Subtype.ext (projection_id_projection_id x.1 fun p hp => by
          have h1 := eq_neg_max_of_killed x.2 hp
          show max p.1.2 (p.1.2 + C.alexander p.1.1 - s) = 0
          omega)⟩⟩
  refine (Submodule.Quotient.equiv _ _ ((e.submoduleMap
    (LinearMap.ker (regionDifferential C S))).trans
    (LinearEquiv.ofEq _ _ ?_)) ?_).finrank_eq
  · ext x
    refine ⟨?_, fun hx => ⟨e.symm x, hinj ?_, e.apply_symm_apply x⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact Subtype.ext ((hcomm v).symm.trans ((congrArg f hv).trans (map_zero f)))
    · refine (hcomm (e.symm x)).trans ?_
      rw [map_zero, show f (e.symm x) = x.1 from congrArg Subtype.val (e.apply_symm_apply x)]
      exact congrArg Subtype.val hx
  · ext x
    constructor
    · rintro ⟨v, ⟨w, hw⟩, rfl⟩
      exact ⟨e w, Subtype.ext ((hcomm w).symm.trans (congrArg f hw))⟩
    · rintro ⟨u, hu⟩
      refine ⟨⟨regionDifferential C S (e.symm u), ?_⟩, ⟨e.symm u, rfl⟩, ?_⟩
      · refine hinj ((hcomm _).trans ?_)
        rw [hcomm, map_zero]
        exact (aTower C s).d_sq _
      · refine Subtype.ext (Subtype.ext ((hcomm _).trans ?_))
        rw [show f (e.symm u) = u.1 from congrArg Subtype.val (e.apply_symm_apply u)]
        exact congrArg Subtype.val hu

end KnotFloer.HatCone

end
