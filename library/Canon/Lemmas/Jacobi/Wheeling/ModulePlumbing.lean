import Canon.Lemmas.Jacobi.Wheeling.ModuleReduction
import Canon.Lemmas.Jacobi.Wheeling.Place
import Canon.Lemmas.Jacobi.Wheeling.RootSite
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# Link relations, strands and the connected sum

The maps used to pass between the spaces of diagrams of the module form of the Wheeling theorem
commute with each other: imposing link relations at plain colours commutes with the
symmetrization onto a strand and with the connected sum along a strand, and the connected sum
along a strand with the closure of a diagram on one strand is the stacking product with that
diagram placed at the strand.

## Main results

* `Jacobi.toLinked_symmetrizationAt`: imposing link relations commutes with the symmetrization
  at another colour.
* `Jacobi.TangleSpace.toLinked_connSum`: imposing link relations commutes with the connected
  sum.
* `Jacobi.TangleSpace.connSum_closeIntervalAt_eq_placeAt_mul`: the connected sum along a strand
  is a stacking product.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- Inserting a diagram on one strand into the strand `z` of a diagram is stacking the diagram
placed at `z` before it. -/
theorem unionAt_eq_placeAt_stack (z : S) (C : TangleDiagram Unit) (D : TangleDiagram S) :
    unionAt z C D = (C.placeAt z).stack D := by
  refine mk_legs_congr _ (funext fun s => ?_) ..
  change (if s = z then (C.legs ()).map Sum.inl else []) ++ (D.legs s).map Sum.inr =
    ((C.placeAt z).legs s).map Sum.inl ++ (D.legs s).map Sum.inr
  by_cases hs : s = z
  · subst hs
    rw [if_pos rfl, placeAt_legs_self]
    rfl
  · rw [if_neg hs, placeAt_legs_of_ne z C hs]
    rfl

section embedSites

open Function

variable {S T : Type} [DecidableEq S] [DecidableEq T] {e : T → S} {r : S → Option T}

/-- Listing the legs at a site in another order commutes with the passage to a larger set of
sites. -/
theorem iso_embedSites_setLegs (κ : S → SiteKind) (D : TangleDiagram T) (h : IsPartialInv e r)
    (t : T) (l : List D.L) :
    Iso κ ((D.embedSites h).setLegs (e t) l) ((D.setLegs t l).embedSites h) :=
  Iso.of_same (V := D.V) (L := D.L) rfl
    (fun s => by
      change (r s).elim [] (Function.update D.legs t (D.reorder t l)) =
        Function.update (fun s => (r s).elim [] D.legs) (e t) ((D.embedSites h).reorder (e t) l) s
      have hre : (D.embedSites h).reorder (e t) l = D.reorder t l := by
        unfold reorder
        rw [embedSites_legs_apply]
        rfl
      rw [hre]
      cases hr : r s with
      | none =>
        have hs : s ≠ e t := fun hs => by
          rw [hs, (h t (e t)).mpr rfl] at hr
          cases hr
        rw [Function.update_of_ne hs, hr]
        rfl
      | some t' =>
        obtain rfl := (h t' s).mp hr
        by_cases ht : t' = t
        · subst ht
          rw [Function.update_self]
          change Function.update D.legs t' (D.reorder t' l) t' = _
          rw [Function.update_self]
        · have hne : e t' ≠ e t := fun he => ht (h.injective he)
          rw [Function.update_of_ne hne, hr]
          change Function.update D.legs t (D.reorder t l) t' = D.legs t'
          rw [Function.update_of_ne ht]) ..

/-- A diagram on one strand placed at a strand `t`, on a larger set of sites, is the diagram
placed at the strand `e t`. -/
theorem iso_embedSites_placeAt (κ : S → SiteKind) (h : IsPartialInv e r) (t : T)
    (C : TangleDiagram Unit) : Iso κ (C.placeAt (e t)) ((C.placeAt t).embedSites h) :=
  Iso.of_same (V := C.V) (L := C.L) rfl
    (fun s => by
      change (r s).elim [] (C.placeAt t).legs = (C.placeAt (e t)).legs s
      cases hr : r s with
      | none =>
        have hs : s ≠ e t := fun hs => by
          rw [hs, (h t (e t)).mpr rfl] at hr
          cases hr
        rw [placeAt_legs_of_ne (e t) C hs]
        rfl
      | some t' =>
        obtain rfl := (h t' s).mp hr
        by_cases ht : t' = t
        · subst ht
          rw [placeAt_legs_self]
          exact placeAt_legs_self t' C
        · have hne : e t' ≠ e t := fun he => ht (h.injective he)
          rw [placeAt_legs_of_ne (e t) C hne]
          exact placeAt_legs_of_ne t C ht) ..

end embedSites

end TangleDiagram

namespace TangleSpace

open TangleDiagram

section connSum

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]

/-- Imposing link relations at some plain colours commutes with the connected sum with a closed
diagram along a component of the skeleton. -/
theorem toLinked_connSum (κ κ' : S → SiteKind)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk)) (s : S)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle) (c : ClosedSpace k)
    (x : TangleSpace k κ) :
    toLinked κ κ' h (connSum k κ s hs c x) = connSum k κ' s hs' c (toLinked κ κ' h x) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D => rw [connSum_of_of, toLinked_of, toLinked_of, connSum_of_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

variable (k) (κ : S → SiteKind) (z : S) (hz : κ z = SiteKind.interval)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The connected sum along the strand `z` with the closure of a diagram on one strand is the
stacking product with that diagram placed at `z`. -/
theorem connSum_closeIntervalAt_eq_placeAt_mul
    (c : TangleSpace k (fun _ : Unit => SiteKind.interval)) (x : TangleSpace k κ) :
    connSum k κ z (Or.inl hz)
        (closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
          (fun t ht => absurd (Subsingleton.elim t ()) ht) c) x =
      placeAt k κ z hz c * x := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D =>
      rw [closeIntervalAt_of, connSum_of_of, placeAt_of, of_mul_of, unionAt_eq_placeAt_stack]
    | hadd x y hx hy => rw [map_add, hx, hy, mul_add]
    | hsmul r x hx => rw [map_smul, hx, mul_smul_comm]
  | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, add_mul]
  | hsmul r a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, map_smul, smul_mul_assoc]

end connSum

section embedSites

open Function

variable (k : Type*) [CommRing k] {S T : Type} [DecidableEq S] [DecidableEq T]
  (κT : T → SiteKind) (κ : S → SiteKind) {e : T → S} {r : S → Option T} (h : IsPartialInv e r)
  (hκ : ∀ t, κ (e t) = κT t)

/-- The connected sum with a closed diagram along a component of the skeleton commutes with the
passage to a larger set of sites. -/
theorem embedSites_connSum [Invertible (2 : k)] (t : T)
    (ht : κT t = SiteKind.interval ∨ κT t = SiteKind.circle)
    (ht' : κ (e t) = SiteKind.interval ∨ κ (e t) = SiteKind.circle) (c : ClosedSpace k)
    (x : TangleSpace k κT) :
    embedSites k κT κ h hκ (connSum k κT t ht c x) =
      connSum k κ (e t) ht' c (embedSites k κT κ h hκ x) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D =>
      rw [connSum_of_of, embedSites_of, embedSites_of, connSum_of_of]
      exact of_iso (iso_embedSites_unionAt κ h t C D)
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul a x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul a b hb => simp only [map_smul, LinearMap.smul_apply, hb]

/-- A diagram on one strand placed at a strand `t` and passed to a larger set of sites is the
diagram placed at the strand `e t`. -/
theorem embedSites_placeAt (t : T) (ht : κT t = SiteKind.interval)
    (ht' : κ (e t) = SiteKind.interval)
    (c : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    embedSites k κT κ h hκ (placeAt k κT t ht c) = placeAt k κ (e t) ht' c := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    rw [placeAt_of, embedSites_of, placeAt_of]
    exact of_iso (iso_embedSites_placeAt κ h t C)
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul a b hb => simp only [map_smul, hb]

end embedSites

end TangleSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}

/-- Imposing link relations at some plain colours other than `s` commutes with the
symmetrization at `s`: the legs at `s` are placed on the same component of the skeleton in the
same orders. -/
theorem toLinked_symmetrizationAt {κ κ₁ κ' κ₁' : S → SiteKind}
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk))
    (h₁ : ∀ t, κ₁' t = κ₁ t ∨ (κ₁ t = SiteKind.asterisk ∧ κ₁' t = SiteKind.circledAsterisk))
    (hs : (κ s = SiteKind.asterisk ∧ κ₁ s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ₁ s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ₁ t = κ t)
    (hs' : (κ' s = SiteKind.asterisk ∧ κ₁' s = SiteKind.interval) ∨
      ((κ' s = SiteKind.asterisk ∨ κ' s = SiteKind.circledAsterisk) ∧ κ₁' s = SiteKind.circle))
    (hκ' : ∀ t, t ≠ s → κ₁' t = κ' t) (x : TangleSpace k κ) :
    toLinked κ₁ κ₁' h₁ (symmetrizationAt k s κ κ₁ hs hκ x) =
      symmetrizationAt k s κ' κ₁' hs' hκ' (toLinked κ κ' h x) := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    have h1 : symmetrizationAt k s κ κ₁ hs hκ (of k κ D) =
        ((D.numLegs s).factorial : k)⁻¹ •
          ((D.legs s).permutations.map fun l => of k κ₁ (D.setLegs s l)).sum :=
      lift_of _ _ _ _ _ _ D
    have h2 : symmetrizationAt k s κ' κ₁' hs' hκ' (of k κ' D) =
        ((D.numLegs s).factorial : k)⁻¹ •
          ((D.legs s).permutations.map fun l => of k κ₁' (D.setLegs s l)).sum :=
      lift_of _ _ _ _ _ _ D
    rw [toLinked_of, h1, h2, map_smul, map_list_sum, List.map_map]
    congr 2
    exact List.map_congr_left fun l _ => toLinked_of κ₁ κ₁' h₁ _
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

end Jacobi

end
