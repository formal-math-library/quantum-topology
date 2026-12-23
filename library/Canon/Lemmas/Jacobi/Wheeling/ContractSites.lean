import Canon.Lemmas.Jacobi.Wheeling.ContractStrut
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Jacobi.SymmetrizationAt

/-!
# Contracting struts with a diagram on some of the sites

Let the diagrams on a set of sites `T`, with a plain colour `a`, be read on a larger set of sites
`S` in two ways: with the legs of colour `a` at a plain colour `e a` of `S`, and with these legs
on a strand `z` of `S`, the other sites going to the same sites. The contraction of a colour `y`
with the colour `e a` takes `n` struts from `z` to `y`, followed by a diagram `W` on `T` read in
the first way, to `n!` times the symmetrization of `W` at `a`, read in the second way, when `W`
has `n` legs of colour `a`, and to zero otherwise.

## Main statements

* `Jacobi.TangleDiagram.iso_moveLegs_embedSites`: moving the legs of the colour `e a` of an
  embedded diagram to the strand gives the diagram embedded in the second way.
* `Jacobi.TangleSpace.contract_struts_mul_embedSites`: the contraction of struts with an
  embedded diagram is a multiple of its symmetrization.
-/

noncomputable section

namespace Jacobi

open Function

namespace TangleDiagram

variable {S T : Type} [DecidableEq S] [DecidableEq T] {e e' : T → S} {r r' : S → Option T}

/-- Moving the legs of the colour `e a` of a diagram on the sites `T`, read on the sites `S`
along `e`, to a site `z` outside the range of `e`, in the order `l`, gives the diagram with its
legs at `a` listed in the order `l`, read along the injection `e'` that sends `a` to `z` and
agrees with `e` elsewhere. -/
theorem iso_moveLegs_embedSites (κ : S → SiteKind) (W : TangleDiagram T)
    (h : IsPartialInv e r) (h' : IsPartialInv e' r') {a : T} {z : S} (hza : e' a = z)
    (hee' : ∀ s, s ≠ a → e' s = e s) (hrz : r z = none) {l : List W.L}
    (hl : l.Perm (W.legs a)) :
    Iso κ ((W.embedSites h).moveLegs (e a) z l) ((W.setLegs a l).embedSites h') := by
  have htz : e a ≠ z := fun hh => by
    have h1 := (h a z).mpr hh
    rw [hrz] at h1
    cases h1
  have hinj : ∀ s s', e s = e s' → s = s' := fun s s' hss' => by
    have h1 := (h s (e s')).mpr hss'
    rw [(h s' (e s')).mpr rfl] at h1
    exact (Option.some.inj h1).symm
  refine ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _,
    fun u => SiteKind.SameLegs.of_eq _ ?_⟩
  have hid : ∀ L : List W.L, L.map (Equiv.refl W.L) = L := fun L => by
    rw [Equiv.coe_refl, List.map_id]
  refine Eq.trans ?_ (hid _).symm
  by_cases hu : u = z
  · subst hu
    have h1 : ((W.setLegs a l).embedSites h').legs (e' a) = l :=
      ((W.setLegs a l).embedSites_legs_apply h' a).trans (setLegs_legs_self W hl)
    have h2 : ((W.embedSites h).moveLegs (e a) u l).legs u = l :=
      (W.embedSites h).moveLegs_legs_self htz (W.embedSites_legs_of_eq_none h hrz)
        (hl.trans (List.Perm.of_eq (W.embedSites_legs_apply h a).symm))
    rw [h2, ← hza]
    exact h1
  · rw [(W.embedSites h).moveLegs_legs_of_ne (e a) hu l]
    cases hr' : r' u with
    | none =>
      rw [(W.setLegs a l).embedSites_legs_of_eq_none h' hr']
      split_ifs with hua
      · rfl
      · cases hr : r u with
        | none => exact (W.embedSites_legs_of_eq_none h hr).symm
        | some s =>
          have hes : e s = u := (h s u).mp hr
          have hsa : s ≠ a := fun hh => hua (by rw [← hes, hh])
          have h1 := (h' s u).mpr ((hee' s hsa).trans hes)
          rw [hr'] at h1
          cases h1
    | some s =>
      have hes' : e' s = u := (h' s u).mp hr'
      have hsa : s ≠ a := fun hh => hu (by rw [← hes', hh, hza])
      have hes : e s = u := (hee' s hsa).symm.trans hes'
      have hua : u ≠ e a := fun hh => hsa (hinj s a (hes.trans hh))
      rw [if_neg hua, ← hes', (W.setLegs a l).embedSites_legs_apply h' s,
        setLegs_legs_of_ne W l hsa, hes', ← hes, W.embedSites_legs_apply h s]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {T : Type} [DecidableEq T] (κT κT' : T → SiteKind)
  {e e' : T → S} {r r' : S → Option T} (h : IsPartialInv e r) (h' : IsPartialInv e' r')
  (he : ∀ s, κ (e s) = κT s) (he' : ∀ s, κ (e' s) = κT' s)
  {z y : S} {a : T} (hzy : z ≠ y) (hy : κ y = SiteKind.asterisk)
  (ha : κT a = SiteKind.asterisk) (ha' : κT' a = SiteKind.interval)
  (hκT' : ∀ s, s ≠ a → κT' s = κT s)

/-- **Contracting struts with a diagram on some of the sites.** Let the diagrams on `T` be read
on `S` along `e`, with the legs of the plain colour `a` at the colour `e a`, and along `e'`,
which sends `a` to the strand `z` and agrees with `e` elsewhere, and let `y` and `z` lie outside
the range of `e`. The contraction of `y` with `e a` takes the product of `n` struts from `z` to
`y` with the class of a diagram `W` on `T`, read along `e`, to `n!` times the symmetrization of
`W` at `a`, read along `e'`, when `W` has `n` legs of colour `a`, and to zero otherwise. -/
theorem contract_struts_mul_embedSites (hza : e' a = z) (hee' : ∀ s, s ≠ a → e' s = e s)
    (hry : r y = none) (hrz : r z = none) (W : TangleDiagram T) (n : ℕ) :
    contract κ y (e a) hy ((he a).trans ha)
        (of k κ (struts z y hzy n) * embedSites k κT κ h he (of k κT W))
      = if n = W.numLegs a then
          (n.factorial : k) • embedSites k κT' κ h' he'
            (symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT' (of k κT W))
        else 0 := by
  have htz : e a ≠ z := fun hh => by
    have h1 := (h a z).mpr hh
    rw [hrz] at h1
    cases h1
  have hty : e a ≠ y := fun hh => by
    have h1 := (h a y).mpr hh
    rw [hry] at h1
    cases h1
  rw [embedSites_of, contract_of_struts_mul_of κ hzy hy ((he a).trans ha) htz hty
    (W.embedSites h) (W.embedSites_legs_of_eq_none h hry) (W.embedSites_legs_of_eq_none h hrz) n,
    W.embedSites_numLegs_apply h a]
  by_cases hn : n = W.numLegs a
  · subst hn
    rw [if_pos rfl, if_pos rfl]
    have hsym : symmetrizationAt k a κT κT' (Or.inl ⟨ha, ha'⟩) hκT' (of k κT W)
        = ((W.numLegs a).factorial : k)⁻¹ •
          ((W.legs a).permutations.map fun l => of k κT' (W.setLegs a l)).sum :=
      lift_of _ _ _ _ _ _ W
    rw [hsym, map_smul, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul, map_list_sum,
      List.map_map]
    have hlegs : (W.embedSites h).legs (e a) = W.legs a := W.embedSites_legs_apply h a
    refine (congrArg (fun L : List W.L => (L.permutations.map fun l =>
      of k κ ((W.embedSites h).moveLegs (e a) z l)).sum) hlegs).trans ?_
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    exact (of_iso (iso_moveLegs_embedSites κ W h h' hza hee' hrz
      (List.mem_permutations.mp hl))).symm.trans
      (embedSites_of k κT' κ h' he' (W.setLegs a l)).symm
  · rw [if_neg hn, if_neg (fun hh => hn hh.symm)]

end TangleSpace

end Jacobi

end
