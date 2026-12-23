import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.FuseSum
import Canon.Lemmas.Jacobi.Wheeling.ColouredWheel
import Canon.Lemmas.Jacobi.Wheeling.LegSpan

/-!
# Moving all the legs of a plain colour to another plain colour

For two plain free colours `c ≠ c'` of a space of Jacobi diagrams, the map `recolourAll` sends a
diagram to the diagram in which all the legs of colour `c` have been given the colour `c'`: the
substitution `c ↦ c'`. It is multiplicative for the stacking product, it fixes the diagrams
without legs of colour `c`, and it intertwines the sums of all mergings of the legs of two
colours as the substitution suggests.

## Main definitions

* `Jacobi.TangleSpace.recolourAll κ c c' hc hc' hcc'`: the map on the space of diagrams.
-/

noncomputable section

namespace Jacobi

section lists

variable {α : Type*} [DecidableEq α]

/-- Dropping a leg `q` from a filtered list does not depend on whether the filter keeps `q`. -/
theorem filterMap_filter_congr_of_ne (q : α) {P P' : α → Bool}
    (h : ∀ a, a ≠ q → P a = P' a) (l : List α) :
    (l.filter P).filterMap (fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none)
      = (l.filter P').filterMap
          fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none := by
  rw [List.filterMap_filter, List.filterMap_filter]
  refine List.filterMap_congr fun a _ => ?_
  by_cases ha : a ≠ q
  · rw [h a ha]
  · rw [dif_neg ha]
    split_ifs <;> rfl

/-- After a leg `q` is dropped, the list of legs after a move does not depend on whether `q`
belongs to the set of moved legs. -/
theorem movedLegs_filterMap_congr (b c : Prop) [Decidable b] [Decidable c] (q : α)
    {T T' : Finset α} (h : ∀ a, a ≠ q → (a ∈ T ↔ a ∈ T')) (l m : List α) :
    (movedLegs b c T l m).filterMap
        (fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none)
      = (movedLegs b c T' l m).filterMap
          fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none := by
  unfold movedLegs
  rw [List.filterMap_append, List.filterMap_append]
  congr 1
  · exact filterMap_filter_congr_of_ne q (fun a ha => by simp [h a ha]) l
  · split_ifs
    · exact filterMap_filter_congr_of_ne q (fun a ha => by simp [h a ha]) m
    · rfl

/-- When all the legs are moved, the first site keeps none of its legs and the second site
receives all the legs of the first. -/
theorem movedLegs_univ [Fintype α] (b c : Prop) [Decidable b] [Decidable c] (l m : List α) :
    movedLegs b c Finset.univ l m = (if b then [] else l) ++ if c then m else [] := by
  unfold movedLegs
  by_cases hb : b <;> by_cases hc : c <;> simp [hb, hc]

end lists

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The legs at a site once all the legs at `c` have been moved to `c'`. -/
theorem recolourLegs_univ (D : TangleDiagram S) (c c' u : S) :
    D.recolourLegs c c' Finset.univ u
      = (if u = c then [] else D.legs u) ++ if u = c' then D.legs c else [] :=
  movedLegs_univ ..

/-- A leg lies at the site `u` after all the legs at `c` have been moved to `c'` when it was at
`u ≠ c`, or when `u = c'` and it was at `c`. -/
theorem mem_recolour_univ_legs (D : TangleDiagram S) (c c' u : S) (a : D.L) :
    a ∈ (D.recolour c c' Finset.univ).legs u ↔
      (u ≠ c ∧ a ∈ D.legs u) ∨ (u = c' ∧ a ∈ D.legs c) := by
  change a ∈ D.recolourLegs c c' Finset.univ u ↔ _
  rw [mem_recolourLegs]
  simp only [Finset.mem_univ, and_true]
  tauto

/-- Moving legs of a diagram without legs at the first site changes nothing. -/
theorem recolour_of_legs_eq_nil (D : TangleDiagram S) {x : S} (y : S) (h : D.legs x = [])
    (T : Finset D.L) : D.recolour x y T = D := by
  cases D with
  | mk V L graph legs h1 h2 h3 h4 =>
    refine mk_legs_congr _ (funext fun s => ?_) ..
    change movedLegs (s = x) (s = y) T (legs s) (legs x) = legs s
    have hx : legs x = [] := h
    unfold movedLegs
    by_cases hs : s = x
    · subst hs
      rw [hx]
      split_ifs <;> rfl
    · rw [hx]
      simp [hs]

/-- Merging two legs commutes with moving all the legs at one site to another site. -/
theorem recolour_univ_fuse (D : TangleDiagram S) (x y : S) (p q : D.L) (hpq : p ≠ q) :
    (D.fuse p q hpq).recolour x y Finset.univ = (D.recolour x y Finset.univ).fuse p q hpq := by
  refine (recolour_fuse D x y p q hpq Finset.univ).trans ?_
  exact mk_legs_congr _ (funext fun s =>
    movedLegs_filterMap_congr (s = x) (s = y) q (fun a ha => by simp [ha]) (D.legs s)
      (D.legs x)) ..

/-- Renaming the legs commutes with moving all the legs at one site to another site. -/
theorem recolour_univ_permLegs (D : TangleDiagram S) (x y : S) (σ : Equiv.Perm D.L) :
    (D.permLegs σ).recolour x y Finset.univ = (D.recolour x y Finset.univ).permLegs σ := by
  exact (congrArg ((D.permLegs σ).recolour x y) (Finset.map_univ_equiv σ).symm).trans
    (recolour_permLegs D x y Finset.univ σ)

/-- Moving the ends at `c` of the struts from `c` to `d` to the colour `c'` gives the struts
from `c'` to `d`. -/
theorem iso_struts_recolour_univ_left (κ : S → SiteKind) {c c' d : S} (hcc' : c ≠ c')
    (hcd : c ≠ d) (hc'd : c' ≠ d) (n : ℕ) :
    Iso κ (struts c' d hc'd n) ((struts c d hcd n).recolour c c' Finset.univ) := by
  refine Iso.of_sameLegs rfl (fun u => SiteKind.SameLegs.of_eq _ ?_) ..
  refine (recolourLegs_univ (struts c d hcd n) c c' u).trans ?_
  change ((if u = c then [] else
      if u = c then (List.finRange n).map Sum.inl else
        if u = d then (List.finRange n).map Sum.inr else []) ++
      if u = c' then (if c = c then (List.finRange n).map Sum.inl else
        if c = d then (List.finRange n).map Sum.inr else []) else [] : List (Fin n ⊕ Fin n))
    = if u = c' then (List.finRange n).map Sum.inl else
        if u = d then (List.finRange n).map Sum.inr else []
  by_cases h1 : u = c
  · subst h1
    simp [hcc', hcd]
  · by_cases h2 : u = c'
    · subst h2
      simp [h1, hc'd]
    · simp [h1, h2]

/-- Moving all the legs of colour `c` of a wheel with coloured legs to the plain colour `c'`
gives the wheel in which `c'` is substituted for `c` in the colouring. -/
theorem iso_colouredWheel_recolour_univ {κ : S → SiteKind} {c c' : S}
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') {n : ℕ} (f : Fin n → S) :
    Iso κ (colouredWheel fun i => if f i = c then c' else f i)
      ((colouredWheel f).recolour c c' Finset.univ) := by
  refine Iso.of_sameLegs rfl (fun u => ?_) ..
  by_cases hu : u = c'
  · subst hu
    refine SiteKind.SameLegs.of_nodup (Or.inl hc')
      (((colouredWheel f).recolour c u Finset.univ).legs_nodup u)
      ((colouredWheel fun i => if f i = c then u else f i).legs_nodup u) fun a => ?_
    refine (mem_recolour_univ_legs (colouredWheel f) c u u a).trans
      (Iff.trans ?_ (mem_colouredWheel_legs (fun i => if f i = c then u else f i) u a).symm)
    refine (or_congr (and_congr Iff.rfl (mem_colouredWheel_legs f u a))
      (and_congr Iff.rfl (mem_colouredWheel_legs f c a))).trans ?_
    by_cases h : f a = c
    · simp [h]
    · simp [h, Ne.symm hcc']
  · refine SiteKind.SameLegs.of_eq _ ?_
    refine (recolourLegs_univ (colouredWheel f) c c' u).trans ?_
    rw [if_neg hu, List.append_nil]
    by_cases huc : u = c
    · subst huc
      rw [if_pos rfl]
      refine (colouredWheel_legs_eq_nil (fun i => if f i = u then c' else f i) (s := u)
        fun i => ?_).symm
      split_ifs with h
      · exact Ne.symm hu
      · exact h
    · rw [if_neg huc]
      change (List.finRange n).filter (fun i => f i = u)
        = (List.finRange n).filter (fun i => (if f i = c then c' else f i) = u)
      refine List.filter_congr fun i _ => ?_
      by_cases h : f i = c
      · simp [h, Ne.symm huc, Ne.symm hu]
      · simp [h]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)

/-- The substitution of the plain colour `c'` for another plain colour `c`: the class of a
diagram goes to the class of the diagram in which all the legs of colour `c` have been moved to
the colour `c'`, after the legs already there. -/
def recolourAll (c c' : S) (hc : κ c = SiteKind.asterisk) (hc' : κ c' = SiteKind.asterisk)
    (_ : c ≠ c') : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => of k κ (D.recolour c c' Finset.univ))
    (fun D E h => by
      obtain ⟨g, -, hT⟩ := h.exists_recolour (x := c) (y := c') (Or.inl hc) (Or.inl hc')
      have h1 := hT Finset.univ
      rw [Finset.map_univ_equiv] at h1
      exact of_iso h1)
    (fun D v _ _ hij => of_swapSlots (D.recolour c c' Finset.univ) v hij)
    (fun D _ _ hD hvw => of_ihx (D.recolour c c' Finset.univ) hD hvw)
    (fun D s l₁ l₂ p q hpq hs hl => by
      have hsc : s ≠ c := by
        rintro rfl
        rcases hs with hs | hs <;> rw [hs] at hc <;> cases hc
      have hsc' : s ≠ c' := by
        rintro rfl
        rcases hs with hs | hs <;> rw [hs] at hc' <;> cases hc'
      rw [recolour_univ_fuse, recolour_univ_permLegs]
      exact of_stu (D.recolour c c' Finset.univ) hpq hs
        ((D.recolourLegs_of_ne Finset.univ hsc hsc').trans hl))
    (fun D s ℓ hs hℓ => by
      have hsc : s ≠ c := by
        rintro rfl
        rw [hs] at hc
        cases hc
      have hsc' : s ≠ c' := by
        rintro rfl
        rw [hs] at hc'
        cases hc'
      have hlegs : (D.recolour c c' Finset.univ).legs s = D.legs s :=
        D.recolourLegs_of_ne Finset.univ hsc hsc'
      have h2 : ∑ v : {v : D.L // v ≠ ℓ},
          (if v.1 ∈ D.legs s then of k κ ((D.recolour c c' Finset.univ).fuse v.1 ℓ v.2) else 0)
            = 0 := by
        have h := of_link (k := k) (κ := κ) (D.recolour c c' Finset.univ) hs (hlegs.symm ▸ hℓ)
        rw [hlegs] at h
        exact h
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h2
      by_cases hv : v.1 ∈ D.legs s
      · rw [if_pos hv, if_pos hv, recolour_univ_fuse]
      · rw [if_neg hv, if_neg hv])

variable {κ}

/-- The substitution on the class of a diagram. -/
@[simp]
theorem recolourAll_of {c c' : S} (hc : κ c = SiteKind.asterisk) (hc' : κ c' = SiteKind.asterisk)
    (hcc' : c ≠ c') (D : TangleDiagram S) :
    recolourAll (k := k) κ c c' hc hc' hcc' (of k κ D) = of k κ (D.recolour c c' Finset.univ) :=
  lift_of _ _ _ _ _ _ D

/-- The substitution of `c'` for `c` fixes the combinations of diagrams without legs of the
colour `c`. -/
theorem recolourAll_eq_self {c c' : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') {x : TangleSpace k κ}
    (hx : x ∈ legSpan κ (fun n => n c = 0)) : recolourAll κ c c' hc hc' hcc' x = x := by
  refine Submodule.span_induction (p := fun x _ => recolourAll κ c c' hc hc' hcc' x = x)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [recolourAll_of, recolour_of_legs_eq_nil D c' (List.length_eq_zero_iff.mp hD)]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, ha]

/-- The substitution of `c'` for `c` on the class of the struts from `c` to another colour. -/
theorem recolourAll_of_struts_left {c c' d : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') (hcd : c ≠ d) (hc'd : c' ≠ d) (n : ℕ) :
    recolourAll κ c c' hc hc' hcc' (of k κ (struts c d hcd n)) = of k κ (struts c' d hc'd n) := by
  rw [recolourAll_of]
  exact of_iso (iso_struts_recolour_univ_left κ hcc' hcd hc'd n)

/-- The substitution of `c'` for `c` on the class of a wheel with coloured legs substitutes in
the colouring. -/
theorem recolourAll_of_colouredWheel {c c' : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') {n : ℕ} (f : Fin n → S) :
    recolourAll κ c c' hc hc' hcc' (of k κ (colouredWheel f))
      = of k κ (colouredWheel fun i => if f i = c then c' else f i) := by
  rw [recolourAll_of]
  exact of_iso (iso_colouredWheel_recolour_univ hc' hcc' f)

/-- A term of the sum of all mergings on the diagram with all the legs of colour `c` moved to
`c'` is the substitution of the term of the original diagram for the same two legs, at the
colours that they have there. -/
theorem fuseTerm_recolour_univ {c c' : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') (D : TangleDiagram S) {s r s' r' : S}
    {v q : D.L} (hv : v ∈ D.legs s) (hq : q ∈ D.legs r)
    (hv' : v ∈ (D.recolour c c' Finset.univ).legs s')
    (hq' : q ∈ (D.recolour c c' Finset.univ).legs r') :
    fuseTerm k κ s' r' (D.recolour c c' Finset.univ) v q
      = recolourAll κ c c' hc hc' hcc' (fuseTerm k κ s r D v q) := by
  by_cases h : v = q
  · subst h
    have e1 : fuseTerm k κ s' r' (D.recolour c c' Finset.univ) v v = 0 :=
      dif_neg (not_not.mpr rfl)
    have e2 : fuseTerm k κ s r D v v = 0 := dif_neg (not_not.mpr rfl)
    rw [e1, e2, map_zero]
  · rw [fuseTerm_of_ne D h hv hq, recolourAll_of, recolour_univ_fuse]
    exact fuseTerm_of_ne (D.recolour c c' Finset.univ) h hv' hq'

section algebra

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The substitution of a plain colour for another one is multiplicative for the stacking
product. -/
theorem recolourAll_mul {c c' : S} (hc : κ c = SiteKind.asterisk) (hc' : κ c' = SiteKind.asterisk)
    (hcc' : c ≠ c') (x y : TangleSpace k κ) :
    recolourAll κ c c' hc hc' hcc' (x * y)
      = recolourAll κ c c' hc hc' hcc' x * recolourAll κ c c' hc hc' hcc' y := by
  induction x using induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      rw [of_mul_of, recolourAll_of, recolourAll_of, recolourAll_of, of_mul_of,
        ← of_iso (iso_recolour_stack D E c c' (Or.inl hc') Finset.univ Finset.univ),
        Finset.univ_disjSum_univ]
      rfl
    | hadd y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
  | hadd x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

/-- The sum of all mergings of the legs of two colours commutes with the substitution of `c'`
for `c`, when neither colour is `c` or `c'`. -/
theorem fuseSum_recolourAll {c c' s q : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') (hs : κ s = SiteKind.asterisk)
    (hq : κ q = SiteKind.asterisk) (hsc : s ≠ c) (hsc' : s ≠ c') (hqc : q ≠ c) (hqc' : q ≠ c')
    (x : TangleSpace k κ) :
    fuseSum κ s q hs hq (recolourAll κ c c' hc hc' hcc' x)
      = recolourAll κ c c' hc hc' hcc' (fuseSum κ s q hs hq x) := by
  induction x using induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    rw [recolourAll_of, fuseSum_of, fuseSum_of]
    change (∑ b : D.L, ∑ a : D.L, fuseTerm k κ s q (D.recolour c c' Finset.univ) a b)
      = recolourAll κ c c' hc hc' hcc' (∑ b : D.L, ∑ a : D.L, fuseTerm k κ s q D a b)
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ D.legs s
    · by_cases hb : b ∈ D.legs q
      · exact fuseTerm_recolour_univ hc hc' hcc' D ha hb
          ((mem_recolour_univ_legs D c c' s a).mpr (Or.inl ⟨hsc, ha⟩))
          ((mem_recolour_univ_legs D c c' q b).mpr (Or.inl ⟨hqc, hb⟩))
      · rw [fuseTerm_of_notMem_right D hb, map_zero]
        refine fuseTerm_of_notMem_right (D.recolour c c' Finset.univ) fun h => ?_
        rcases (mem_recolour_univ_legs D c c' q b).mp h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hb h
        · exact hqc' h
    · rw [fuseTerm_of_notMem_left D ha, map_zero]
      refine fuseTerm_of_notMem_left (D.recolour c c' Finset.univ) fun h => ?_
      rcases (mem_recolour_univ_legs D c c' s a).mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact ha h
      · exact hsc' h
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- After the substitution of `c'` for `c`, the sum of all mergings of the legs of colour `c'`
into the legs of a third colour is the substitution of the sum of all mergings of the legs of
the colours `c` and `c'`. -/
theorem fuseSum_recolourAll_right {c c' s : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') (hs : κ s = SiteKind.asterisk)
    (hsc : s ≠ c) (hsc' : s ≠ c') (x : TangleSpace k κ) :
    fuseSum κ s c' hs hc' (recolourAll κ c c' hc hc' hcc' x)
      = recolourAll κ c c' hc hc' hcc' (fuseSum κ s c hs hc x + fuseSum κ s c' hs hc' x) := by
  induction x using induction_on with
  | h0 => simp only [map_zero, add_zero]
  | hof D =>
    rw [recolourAll_of, fuseSum_of, fuseSum_of, fuseSum_of]
    change (∑ b : D.L, ∑ a : D.L, fuseTerm k κ s c' (D.recolour c c' Finset.univ) a b)
      = recolourAll κ c c' hc hc' hcc' ((∑ b : D.L, ∑ a : D.L, fuseTerm k κ s c D a b)
        + ∑ b : D.L, ∑ a : D.L, fuseTerm k κ s c' D a b)
    rw [← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add]
    by_cases ha : a ∈ D.legs s
    · have ha' : a ∈ (D.recolour c c' Finset.univ).legs s :=
        (mem_recolour_univ_legs D c c' s a).mpr (Or.inl ⟨hsc, ha⟩)
      by_cases hb : b ∈ D.legs c
      · have hb2 : b ∉ D.legs c' := fun h => D.legs_disjoint c c' hcc' hb h
        rw [fuseTerm_of_notMem_right D hb2, map_zero, add_zero]
        exact fuseTerm_recolour_univ hc hc' hcc' D ha hb ha'
          ((mem_recolour_univ_legs D c c' c' b).mpr (Or.inr ⟨rfl, hb⟩))
      · rw [fuseTerm_of_notMem_right D hb, map_zero, zero_add]
        by_cases hb2 : b ∈ D.legs c'
        · exact fuseTerm_recolour_univ hc hc' hcc' D ha hb2 ha'
            ((mem_recolour_univ_legs D c c' c' b).mpr (Or.inl ⟨Ne.symm hcc', hb2⟩))
        · rw [fuseTerm_of_notMem_right D hb2, map_zero]
          refine fuseTerm_of_notMem_right (D.recolour c c' Finset.univ) fun h => ?_
          rcases (mem_recolour_univ_legs D c c' c' b).mp h with ⟨-, h⟩ | ⟨-, h⟩
          · exact hb2 h
          · exact hb h
    · have e1 : fuseTerm k κ s c D a b = 0 := fuseTerm_of_notMem_left D ha
      have e2 : fuseTerm k κ s c' D a b = 0 := fuseTerm_of_notMem_left D ha
      rw [e1, e2, map_zero, add_zero]
      refine fuseTerm_of_notMem_left (D.recolour c c' Finset.univ) fun h => ?_
      rcases (mem_recolour_univ_legs D c c' s a).mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact ha h
      · exact hsc' h
  | hadd x y hx hy =>
    simp only [map_add, hx, hy]
    exact add_add_add_comm _ _ _ _
  | hsmul r x hx => simp only [map_smul, hx, ← smul_add]

/-- After the substitution of `c'` for `c`, the sum of all mergings of the legs of a third
colour into the legs of colour `c'` is the substitution of the sum of all mergings into the legs
of the colours `c` and `c'`. -/
theorem fuseSum_recolourAll_left {c c' q : S} (hc : κ c = SiteKind.asterisk)
    (hc' : κ c' = SiteKind.asterisk) (hcc' : c ≠ c') (hq : κ q = SiteKind.asterisk)
    (hqc : q ≠ c) (hqc' : q ≠ c') (x : TangleSpace k κ) :
    fuseSum κ c' q hc' hq (recolourAll κ c c' hc hc' hcc' x)
      = recolourAll κ c c' hc hc' hcc' (fuseSum κ c q hc hq x + fuseSum κ c' q hc' hq x) := by
  induction x using induction_on with
  | h0 => simp only [map_zero, add_zero]
  | hof D =>
    rw [recolourAll_of, fuseSum_of, fuseSum_of, fuseSum_of]
    change (∑ b : D.L, ∑ a : D.L, fuseTerm k κ c' q (D.recolour c c' Finset.univ) a b)
      = recolourAll κ c c' hc hc' hcc' ((∑ b : D.L, ∑ a : D.L, fuseTerm k κ c q D a b)
        + ∑ b : D.L, ∑ a : D.L, fuseTerm k κ c' q D a b)
    rw [← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add]
    by_cases hb : b ∈ D.legs q
    · have hb' : b ∈ (D.recolour c c' Finset.univ).legs q :=
        (mem_recolour_univ_legs D c c' q b).mpr (Or.inl ⟨hqc, hb⟩)
      by_cases ha : a ∈ D.legs c
      · have ha2 : a ∉ D.legs c' := fun h => D.legs_disjoint c c' hcc' ha h
        rw [fuseTerm_of_notMem_left D ha2, map_zero, add_zero]
        exact fuseTerm_recolour_univ hc hc' hcc' D ha hb
          ((mem_recolour_univ_legs D c c' c' a).mpr (Or.inr ⟨rfl, ha⟩)) hb'
      · rw [fuseTerm_of_notMem_left D ha, map_zero, zero_add]
        by_cases ha2 : a ∈ D.legs c'
        · exact fuseTerm_recolour_univ hc hc' hcc' D ha2 hb
            ((mem_recolour_univ_legs D c c' c' a).mpr (Or.inl ⟨Ne.symm hcc', ha2⟩)) hb'
        · rw [fuseTerm_of_notMem_left D ha2, map_zero]
          refine fuseTerm_of_notMem_left (D.recolour c c' Finset.univ) fun h => ?_
          rcases (mem_recolour_univ_legs D c c' c' a).mp h with ⟨-, h⟩ | ⟨-, h⟩
          · exact ha2 h
          · exact ha h
    · have e1 : fuseTerm k κ c q D a b = 0 := fuseTerm_of_notMem_right D hb
      have e2 : fuseTerm k κ c' q D a b = 0 := fuseTerm_of_notMem_right D hb
      rw [e1, e2, map_zero, add_zero]
      refine fuseTerm_of_notMem_right (D.recolour c c' Finset.univ) fun h => ?_
      rcases (mem_recolour_univ_legs D c c' q b).mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hb h
      · exact hqc' h
  | hadd x y hx hy =>
    simp only [map_add, hx, hy]
    exact add_add_add_comm _ _ _ _
  | hsmul r x hx => simp only [map_smul, hx, ← smul_add]

end algebra

end TangleSpace

end Jacobi

end
