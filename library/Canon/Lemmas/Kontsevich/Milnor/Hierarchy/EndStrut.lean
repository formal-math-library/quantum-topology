/-
Chord diagrams with located feet: a chord to the extra strand at the start or at the end.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Keyed

/-!
# Located chords with a chord to the extra strand at the start or at the end

Let a family of chords on `m` strands and the extra strand `*` be located by sites and keys
(`Kontsevich.Milnor.keyedClass`), and let one of its chords join the strand `j` to `*`.  If the
two feet of this chord have the least keys of their sites, the diagram of the family is the chord
from `j` to `*` stacked on the diagram of the other chords; if they have the largest keys, it is
the diagram of the other chords stacked on that chord.

## Main definitions

* `Kontsevich.Milnor.IsStrutInsertion`: a located family of chords is another located family
  together with one more chord, from a strand to `*`.

## Main results

* `IsStrutInsertion.keyedClass_eq_strut_stack`: the new chord comes first on its two sites.
* `IsStrutInsertion.keyedClass_eq_stack_strut`: the new chord comes last on its two sites.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi TangleDiagram

variable {ι ι' K K' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [LinearOrder K] [LinearOrder K'] {m : ℕ}

/-- The feet of a family of chords that consists of the chords `g i` and one more chord `i₀`:
the two feet of the chord `i₀` and the feet of the other chords. -/
def strutFoot (g : ι' → ι) (i₀ : ι) : Fin 2 ⊕ ι' × Bool → ι × Bool :=
  Sum.elim (fun c => (i₀, decide (c = 1))) fun y => (g y.1, y.2)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The foot on a site of the new chord, from the strand `j` to `*`, if there is one. -/
theorem eq_of_mem_map_strutFoot {g : ι' → ι} {i₀ : ι} {j : Fin m} {s : Fin m ⊕ Unit}
    {x : ι × Bool} (hx : x ∈ ((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl)) :
    (s = Sum.inl j ∧ x = (i₀, false)) ∨ (s = Sum.inr () ∧ x = (i₀, true)) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rcases s with i | u
  · rw [Forest.strut_legs_inl] at hc
    by_cases hi : i = j
    · rw [if_pos hi, List.mem_singleton] at hc
      subst hc
      exact Or.inl ⟨congrArg Sum.inl hi, by simp [strutFoot]⟩
    · rw [if_neg hi] at hc
      simp at hc
  · rw [Forest.strut_legs_inr, List.mem_singleton] at hc
    subst hc
    exact Or.inr ⟨rfl, by simp [strutFoot]⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The new chord has at most one foot on a site. -/
theorem pairwise_map_strutFoot (g : ι' → ι) (i₀ : ι) (j : Fin m) (s : Fin m ⊕ Unit)
    (R : ι × Bool → ι × Bool → Prop) :
    (((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl)).Pairwise R := by
  rcases s with i | u
  · rw [Forest.strut_legs_inl]
    split_ifs <;> simp
  · rw [Forest.strut_legs_inr]
    simp

/-- The located family of chords `(site, key)` is the located family `(site', key')` together
with one more chord `i₀`, from the strand `j` to the extra strand `*`: the other chords are the
chords `g i`, with the sites of `site'` and with keys in the order of `key'` on each site. -/
structure IsStrutInsertion (site : ι × Bool → Fin m ⊕ Unit) (key : ι × Bool → K)
    (site' : ι' × Bool → Fin m ⊕ Unit) (key' : ι' × Bool → K') (g : ι' → ι) (i₀ : ι)
    (j : Fin m) : Prop where
  /-- Different chords of the smaller family are different chords of the larger one. -/
  injective : Function.Injective g
  /-- The chords of the smaller family are the chords other than the new one. -/
  range : ∀ i, i ∈ Set.range g ↔ i ≠ i₀
  /-- The first foot of the new chord lies on the strand `j`. -/
  site_false : site (i₀, false) = Sum.inl j
  /-- The second foot of the new chord lies on `*`. -/
  site_true : site (i₀, true) = Sum.inr ()
  /-- The feet of the other chords lie on the same sites. -/
  site_map : ∀ x : ι' × Bool, site (g x.1, x.2) = site' x
  /-- The feet of the other chords on a site are met in the same order. -/
  key_map : ∀ x y : ι' × Bool, site' x = site' y → key' x ≤ key' y →
    key (g x.1, x.2) ≤ key (g y.1, y.2)

namespace IsStrutInsertion

variable {site : ι × Bool → Fin m ⊕ Unit} {key : ι × Bool → K}
  {site' : ι' × Bool → Fin m ⊕ Unit} {key' : ι' × Bool → K'} {g : ι' → ι} {i₀ : ι} {j : Fin m}
  (h : IsStrutInsertion site key site' key' g i₀ j)

include h

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- For an insertion of a strut, the feet of the new chord and of the other chords are all the feet,
each once. -/
theorem strutFoot_bijective : Function.Bijective (strutFoot g i₀) := by
  constructor
  · rintro (c | y) (c' | y') e
    · fin_cases c <;> fin_cases c' <;> simp [strutFoot] at e ⊢
    · have e1 : i₀ = g y'.1 := congrArg Prod.fst e
      exact absurd e1.symm ((h.range _).mp ⟨_, rfl⟩)
    · have e1 : g y.1 = i₀ := congrArg Prod.fst e
      exact absurd e1 ((h.range _).mp ⟨_, rfl⟩)
    · have e1 : g y.1 = g y'.1 := congrArg Prod.fst e
      have e2 : y.2 = y'.2 := by
        have := congrArg Prod.snd e
        exact this
      exact congrArg Sum.inr (Prod.ext (h.injective e1) e2)
  · rintro ⟨i, b⟩
    by_cases hi : i = i₀
    · subst hi
      cases b
      · exact ⟨Sum.inl 0, by simp [strutFoot]⟩
      · exact ⟨Sum.inl 1, by simp [strutFoot]⟩
    · obtain ⟨i', rfl⟩ := (h.range i).mpr hi
      exact ⟨Sum.inr (i', b), rfl⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
/-- The feet of the larger family on a site are the feet of the new chord and the feet of the
smaller family on the site. -/
theorem site_eq_iff (s : Fin m ⊕ Unit) (x : ι × Bool) :
    site x = s ↔ x ∈ ((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl) ∨
      x ∈ (keyedLegs site' key' s).map (strutFoot g i₀ ∘ Sum.inr) := by
  obtain ⟨i, b⟩ := x
  by_cases hi : i = i₀
  · subst hi
    have hnot : (i, b) ∉ (keyedLegs site' key' s).map (strutFoot g i ∘ Sum.inr) := by
      intro hx
      obtain ⟨y, -, hy⟩ := List.mem_map.mp hx
      have hy' : g y.1 = i := congrArg Prod.fst hy
      exact (h.range _).mp ⟨_, rfl⟩ hy'
    rw [or_iff_left hnot]
    cases b
    · rw [h.site_false]
      rcases s with i' | u
      · rw [Forest.strut_legs_inl]
        by_cases hi : i' = j
        · subst hi
          simp [strutFoot]
        · rw [if_neg hi]
          simp [Ne.symm hi]
      · rw [Forest.strut_legs_inr]
        simp [strutFoot]
    · rw [h.site_true]
      rcases s with i' | u
      · rw [Forest.strut_legs_inl]
        split_ifs <;> simp [strutFoot]
      · rw [Forest.strut_legs_inr]
        simp [strutFoot]
  · obtain ⟨i', rfl⟩ := (h.range i).mpr hi
    have hnot : (g i', b) ∉ ((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl) := by
      intro hx
      obtain ⟨c, -, hc⟩ := List.mem_map.mp hx
      have hc' : i₀ = g i' := congrArg Prod.fst hc
      exact hi hc'.symm
    rw [or_iff_right hnot, h.site_map (i', b), List.mem_map]
    constructor
    · intro hs
      exact ⟨(i', b), mem_keyedLegs.mpr hs, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : strutFoot g i₀ (Sum.inr y) = strutFoot g i₀ (Sum.inr (i', b)) := hyx
      rw [← Sum.inr_injective (h.strutFoot_bijective.1 hyx')]
      exact mem_keyedLegs.mp hy

omit [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
/-- The lists of the feet of the new chord and of the feet of the smaller family on a site have
no repetition and no common member. -/
theorem nodup_append (s : Fin m ⊕ Unit) :
    (((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl) ++
      (keyedLegs site' key' s).map (strutFoot g i₀ ∘ Sum.inr)).Nodup := by
  refine List.Nodup.append ?_ ?_ ?_
  · exact ((Forest.strut j).legs_nodup s).map
      (h.strutFoot_bijective.1.comp Sum.inl_injective)
  · exact (nodup_keyedLegs site' key' s).map (h.strutFoot_bijective.1.comp Sum.inr_injective)
  · intro x hx hx'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, hy⟩ := List.mem_map.mp hx'
    exact Sum.inr_ne_inl (h.strutFoot_bijective.1 hy)

omit [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
/-- The feet of the smaller family on a site are met in the same order in the larger family. -/
theorem pairwise_map (s : Fin m ⊕ Unit) :
    ((keyedLegs site' key' s).map (strutFoot g i₀ ∘ Sum.inr)).Pairwise
      fun a b => key a ≤ key b := by
  rw [List.pairwise_map]
  exact (pairwise_keyedLegs site' key' s).imp_of_mem fun {x y} hx hy hxy =>
    h.key_map x y ((mem_keyedLegs.mp hx).trans (mem_keyedLegs.mp hy).symm) hxy

omit [DecidableEq ι] [DecidableEq ι'] in
/-- If the feet of the new chord have the least keys of their sites, the feet of the larger
family on a site are the foot of the new chord followed by the feet of the smaller family. -/
theorem keyedLegs_eq_strut_append (hkey : KeyInj site key)
    (h0 : ∀ x, site x = Sum.inl j → key (i₀, false) ≤ key x)
    (h1 : ∀ x, site x = Sum.inr () → key (i₀, true) ≤ key x) (s : Fin m ⊕ Unit) :
    keyedLegs site key s = ((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl) ++
      (keyedLegs site' key' s).map (strutFoot g i₀ ∘ Sum.inr) := by
  refine (eq_keyedLegs hkey (h.nodup_append s) (fun x => ?_) ?_).symm
  · rw [List.mem_append]
    exact (h.site_eq_iff s x).symm
  · rw [List.pairwise_append]
    refine ⟨pairwise_map_strutFoot g i₀ j s _, h.pairwise_map s, fun x hx z hz => ?_⟩
    have hz' : site z = s := (h.site_eq_iff s z).mpr (Or.inr hz)
    rcases eq_of_mem_map_strutFoot hx with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · exact h0 z (hz'.trans hs)
    · exact h1 z (hz'.trans hs)

omit [DecidableEq ι] [DecidableEq ι'] in
/-- If the feet of the new chord have the largest keys of their sites, the feet of the larger
family on a site are the feet of the smaller family followed by the foot of the new chord. -/
theorem keyedLegs_eq_append_strut (hkey : KeyInj site key)
    (h0 : ∀ x, site x = Sum.inl j → key x ≤ key (i₀, false))
    (h1 : ∀ x, site x = Sum.inr () → key x ≤ key (i₀, true)) (s : Fin m ⊕ Unit) :
    keyedLegs site key s = (keyedLegs site' key' s).map (strutFoot g i₀ ∘ Sum.inr) ++
      ((Forest.strut j).legs s).map (strutFoot g i₀ ∘ Sum.inl) := by
  refine (eq_keyedLegs hkey ?_ (fun x => ?_) ?_).symm
  · exact (List.perm_append_comm.nodup_iff).mp (h.nodup_append s)
  · rw [List.mem_append, or_comm]
    exact (h.site_eq_iff s x).symm
  · rw [List.pairwise_append]
    refine ⟨h.pairwise_map s, pairwise_map_strutFoot g i₀ j s _, fun z hz x hx => ?_⟩
    have hz' : site z = s := (h.site_eq_iff s z).mpr (Or.inr hz)
    rcases eq_of_mem_map_strutFoot hx with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · exact h0 z (hz'.trans hs)
    · exact h1 z (hz'.trans hs)

variable (k : Type*) [CommRing k]

/-- **A chord to `*` at the start.**  If the feet of the new chord have the least keys of their
sites, the class of the larger family is the chord from the strand `j` to `*` stacked on the
class of the smaller family. -/
theorem keyedClass_eq_strut_stack (hkey : KeyInj site key)
    (h0 : ∀ x, site x = Sum.inl j → key (i₀, false) ≤ key x)
    (h1 : ∀ x, site x = Sum.inr () → key (i₀, true) ≤ key x) :
    keyedClass k (Forest.starKinds m) site key =
      TangleSpace.stack k (Forest.starKinds m) (Forest.starKinds_free m)
        (Forest.strutClass k m j) (keyedClass k (Forest.starKinds m) site' key') := by
  unfold keyedClass
  rw [legsClass_eq _ (isLegsOf_keyedLegs site key), legsClass_eq _ (isLegsOf_keyedLegs site' key'),
    Forest.strutClass, TangleSpace.stack_of_of]
  refine TangleSpace.of_iso (Iso.of_pair
    (D := (Forest.strut j).stack (legsDiagram (isLegsOf_keyedLegs site' key')))
    (E := legsDiagram (isLegsOf_keyedLegs site key)) (Equiv.emptySum Empty (Fin 0))
    (Equiv.ofBijective _ h.strutFoot_bijective) (fun x => ?_) fun s => ?_)
  · obtain ⟨x, rfl⟩ := (Diagram.sumEquiv Empty (Fin 0) (Fin 2) (ι' × Bool)).surjective x
    rcases x with (⟨v, _⟩ | c) | (⟨v, _⟩ | y)
    · exact v.elim
    · refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.emptySum Empty (Fin 0))
        (Equiv.ofBijective _ h.strutFoot_bijective))
        (stack_pair_inl (Forest.strut j) (legsDiagram (isLegsOf_keyedLegs site' key'))
          (Sum.inr c)).symm)
      fin_cases c <;> rfl
    · exact v.elim0
    · exact (congrArg (halfEdgeEquiv (Equiv.emptySum Empty (Fin 0))
        (Equiv.ofBijective _ h.strutFoot_bijective))
        (stack_pair_inr (Forest.strut j) (legsDiagram (isLegsOf_keyedLegs site' key'))
          (Sum.inr y))).symm
  · refine SiteKind.SameLegs.of_eq _ ?_
    change keyedLegs site key s = _
    rw [h.keyedLegs_eq_strut_append hkey h0 h1 s]
    exact (List.map_append.trans (congrArg₂ (· ++ ·) List.map_map List.map_map)).symm

/-- **A chord to `*` at the end.**  If the feet of the new chord have the largest keys of their
sites, the class of the larger family is the class of the smaller family stacked on the chord
from the strand `j` to `*`. -/
theorem keyedClass_eq_stack_strut (hkey : KeyInj site key)
    (h0 : ∀ x, site x = Sum.inl j → key x ≤ key (i₀, false))
    (h1 : ∀ x, site x = Sum.inr () → key x ≤ key (i₀, true)) :
    keyedClass k (Forest.starKinds m) site key =
      TangleSpace.stack k (Forest.starKinds m) (Forest.starKinds_free m)
        (keyedClass k (Forest.starKinds m) site' key') (Forest.strutClass k m j) := by
  unfold keyedClass
  rw [legsClass_eq _ (isLegsOf_keyedLegs site key), legsClass_eq _ (isLegsOf_keyedLegs site' key'),
    Forest.strutClass, TangleSpace.stack_of_of]
  refine TangleSpace.of_iso (Iso.of_pair
    (D := (legsDiagram (isLegsOf_keyedLegs site' key')).stack (Forest.strut j))
    (E := legsDiagram (isLegsOf_keyedLegs site key)) (Equiv.sumEmpty (Fin 0) Empty)
    ((Equiv.sumComm _ _).trans (Equiv.ofBijective _ h.strutFoot_bijective))
    (fun x => ?_) fun s => ?_)
  · obtain ⟨x, rfl⟩ := (Diagram.sumEquiv (Fin 0) Empty (ι' × Bool) (Fin 2)).surjective x
    rcases x with (⟨v, _⟩ | y) | (⟨v, _⟩ | c)
    · exact v.elim0
    · exact (congrArg (halfEdgeEquiv (Equiv.sumEmpty (Fin 0) Empty)
        ((Equiv.sumComm _ _).trans (Equiv.ofBijective _ h.strutFoot_bijective)))
        (stack_pair_inl (legsDiagram (isLegsOf_keyedLegs site' key')) (Forest.strut j)
          (Sum.inr y))).symm
    · exact v.elim
    · refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumEmpty (Fin 0) Empty)
        ((Equiv.sumComm _ _).trans (Equiv.ofBijective _ h.strutFoot_bijective)))
        (stack_pair_inr (legsDiagram (isLegsOf_keyedLegs site' key')) (Forest.strut j)
          (Sum.inr c)).symm)
      fin_cases c <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    change keyedLegs site key s = _
    rw [h.keyedLegs_eq_append_strut hkey h0 h1 s]
    have key₂ : ∀ (A : List (ι' × Bool)) (B : List (Fin 2)),
        (A.map Sum.inl ++ B.map Sum.inr).map ((Equiv.sumComm (ι' × Bool) (Fin 2)).trans
          (Equiv.ofBijective _ h.strutFoot_bijective)) =
        A.map (strutFoot g i₀ ∘ Sum.inr) ++ B.map (strutFoot g i₀ ∘ Sum.inl) := by
      intro A B
      rw [List.map_append, List.map_map, List.map_map]
      rfl
    exact (key₂ _ _).symm

end IsStrutInsertion

end Milnor

end Kontsevich

end
