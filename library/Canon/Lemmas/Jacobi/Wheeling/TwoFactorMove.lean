import Canon.Lemmas.Jacobi.Wheeling.ContractSites
import Canon.Lemmas.Jacobi.Wheeling.ModuleAssembly

/-!
# Moving the legs of a colour by struts

Let diagrams on a set of sites `T`, with a plain colour `a`, be read on a larger set of sites in
two ways that differ at `a` only, at two plain colours `e a` and `e₂ a`, and let `u` be a further
plain colour. The contractions of `u` with `e₂ a`, applied to `n` struts from `e a` to `u`,
divided by `n!`, times a diagram read in the second way, add up to the diagram read in the first
way: the exponential of the strut carries the legs over.

## Main statements

* `Jacobi.TangleSpace.sum_contract_struts_mul_embedSites_eq`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {T : Type} [DecidableEq T] (κT : T → SiteKind)
  {e e₂ : T → S} {r r₂ : S → Option T} (h : Function.IsPartialInv e r)
  (h₂ : Function.IsPartialInv e₂ r₂) (he : ∀ s, κ (e s) = κT s) (he₂ : ∀ s, κ (e₂ s) = κT s)
  {u : S} {a : T} (hu : κ u = SiteKind.asterisk) (ha : κT a = SiteKind.asterisk)
  (hau : e a ≠ u) (hee₂ : ∀ s, s ≠ a → e s = e₂ s) (hr₂u : r₂ u = none)
  (hr₂a : r₂ (e a) = none)

include h hee₂ hr₂u hr₂a in
/-- The contraction of `u` and `e₂ a` on `n` struts from `e a` to `u` times a diagram `W` read
along `e₂`: `n!` times `W` read along `e` when `W` has `n` legs at `a`, and zero otherwise. -/
theorem contract_struts_mul_embedSites_eq (W : TangleDiagram T) (n : ℕ) :
    contract κ u (e₂ a) hu ((he₂ a).trans ha)
        (of k κ (struts (e a) u hau n) * embedSites k κT κ h₂ he₂ (of k κT W))
      = if n = W.numLegs a then (n.factorial : k) • embedSites k κT κ h he (of k κT W)
        else 0 := by
  have hne : e₂ a ≠ e a := fun hh => by
    have h1 := (h₂ a (e a)).mpr hh
    rw [hr₂a] at h1
    cases h1
  have hne' : e₂ a ≠ u := fun hh => by
    have h1 := (h₂ a u).mpr hh
    rw [hr₂u] at h1
    cases h1
  rw [embedSites_of, embedSites_of, contract_of_struts_mul_of κ hau hu ((he₂ a).trans ha) hne hne'
    (W.embedSites h₂) (W.embedSites_legs_of_eq_none h₂ hr₂u)
    (W.embedSites_legs_of_eq_none h₂ hr₂a) n, W.embedSites_numLegs_apply h₂ a]
  by_cases hn : n = W.numLegs a
  · subst hn
    rw [if_pos rfl, if_pos rfl]
    have hlegs : (W.embedSites h₂).legs (e₂ a) = W.legs a := W.embedSites_legs_apply h₂ a
    refine (congrArg (fun L : List W.L => (L.permutations.map fun l =>
      of k κ ((W.embedSites h₂).moveLegs (e₂ a) (e a) l)).sum) hlegs).trans ?_
    have hterm : ∀ l ∈ (W.legs a).permutations,
        of k κ ((W.embedSites h₂).moveLegs (e₂ a) (e a) l) = of k κ (W.embedSites h) := by
      intro l hl
      have hp := List.mem_permutations.mp hl
      refine (of_iso (iso_moveLegs_embedSites κ W h₂ h rfl hee₂ hr₂a hp)).symm.trans
        (of_iso (Iso.embedSites h he ?_))
      refine Iso.of_sameLegs rfl (fun s => ?_) ..
      by_cases hs : s = a
      · subst hs
        exact SiteKind.SameLegs.of_nodup (Or.inl ha) ((W.setLegs s l).legs_nodup s)
          (W.legs_nodup s) fun x =>
            ((List.Perm.of_eq (setLegs_legs_self W hp)).trans hp).mem_iff
      · exact SiteKind.SameLegs.of_eq _ (setLegs_legs_of_ne W l hs)
    refine (congrArg List.sum (List.map_congr_left hterm)).trans ?_
    have hlen : ((W.legs a).permutations.map fun _ => of k κ (W.embedSites h))
        = List.replicate (W.numLegs a).factorial (of k κ (W.embedSites h)) :=
      (List.map_const' ..).trans (congrArg (fun m => List.replicate m _)
        (List.length_permutations _))
    exact ((congrArg List.sum hlen).trans (List.sum_replicate _ _)).trans
      (Nat.cast_smul_eq_nsmul k _ _).symm
  · rw [if_neg hn, if_neg (fun hh => hn hh.symm)]

include h hee₂ hr₂u hr₂a in
/-- **Moving the legs of a colour by struts.** The contractions of `u` and `e₂ a` on `n` struts
from `e a` to `u`, divided by `n!`, times a combination read along `e₂` with at most `N` legs at
`a`, add up over `n ≤ N` to the combination read along `e`. -/
theorem sum_contract_struts_mul_embedSites_eq {N : ℕ} {w : TangleSpace k κT}
    (hw : w ∈ legsLE k κT a N) :
    ∑ n ∈ Finset.range (N + 1), (n.factorial : k)⁻¹ •
        contract κ u (e₂ a) hu ((he₂ a).trans ha)
          (of k κ (struts (e a) u hau n) * embedSites k κT κ h₂ he₂ w)
      = embedSites k κT κ h he w := by
  set Θ := contract (k := k) κ u (e₂ a) hu ((he₂ a).trans ha)
  have key : legsLE k κT a N ≤ LinearMap.eqLocus
      (∑ n ∈ Finset.range (N + 1), (n.factorial : k)⁻¹ •
        (Θ ∘ₗ LinearMap.mulLeft k (of k κ (struts (e a) u hau n)) ∘ₗ embedSites k κT κ h₂ he₂))
      (embedSites k κT κ h he) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have hstr := fun n => contract_struts_mul_embedSites_eq k κ κT h h₂ he he₂ hu ha hau hee₂
      hr₂u hr₂a W n
    rw [Finset.sum_eq_single (W.numLegs a)]
    · rw [hstr, if_pos rfl, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    · intro n _ hn
      rw [hstr, if_neg hn, smul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  have hsum := LinearMap.mem_eqLocus.mp (key hw)
  rw [LinearMap.sum_apply] at hsum
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] using hsum

end TangleSpace

end Jacobi

end
