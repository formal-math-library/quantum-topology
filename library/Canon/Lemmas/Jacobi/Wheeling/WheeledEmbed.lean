/-
The wheeled symmetrization of a diagram on some of the colours.
-/
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# The wheeled symmetrization and the passage to more colours

An open diagram whose legs have colours among `n` of `m` colours, numbered in their order, has
the same wheeled symmetrization as the diagram with `n` colours, placed on the `n` strands: the
wheeling maps at the other colours fix it, because only the unit term of the wheels element
acts on a diagram without legs of that colour, and the other strands have nothing to reorder.

## Main results

* `Jacobi.TangleDiagram.reorderings_map_embedSites`: the reorderings at some sites of a diagram
  on these sites.
* `Jacobi.symmetrization_embedSites`: the symmetrization map commutes with the passage to more
  sites.
* `Jacobi.wheeledSymmetrization_embedSites`: the wheeled symmetrization commutes with the passage
  to more colours along an increasing map.
-/

noncomputable section

namespace Jacobi

open Function

namespace TangleDiagram

variable {S T : Type} [DecidableEq S] [DecidableEq T] {e : T → S} {r : S → Option T}

/-- Listing the legs at a site in another order commutes with the passage to more sites, as an
equality of diagrams. -/
theorem setLegs_embedSites (D : TangleDiagram T) (h : IsPartialInv e r) (t : T) (l : List D.L) :
    (D.embedSites h).setLegs (e t) l = (D.setLegs t l).embedSites h := by
  have hre : (D.embedSites h).reorder (e t) l = D.reorder t l := by
    unfold reorder
    rw [embedSites_legs_apply]
    rfl
  refine mk_legs_congr D.graph (funext fun s => ?_) _ _ _ _ _ _ _
  change Function.update (fun s => (r s).elim [] D.legs) (e t)
      ((D.embedSites h).reorder (e t) l) s = (r s).elim [] (Function.update D.legs t (D.reorder t l))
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
      exact (Function.update_self t' (D.reorder t' l) D.legs).symm
    · rw [Function.update_of_ne fun he => ht (h.injective he), hr]
      exact (Function.update_of_ne ht (D.reorder t l) D.legs).symm

/-- The reorderings at some sites of a diagram on these sites, passed to more sites. -/
theorem reorderings_map_embedSites (D : TangleDiagram T) (h : IsPartialInv e r) (l : List T) :
    (D.embedSites h).reorderings (l.map e) =
      (D.reorderings l).map fun E => E.embedSites h := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, reorderings_cons, ih, List.flatMap_map, reorderings_cons, List.map_flatMap]
    refine List.flatMap_congr fun E _ => ?_
    rw [List.map_map]
    have hlegs : (E.embedSites h).legs (e t) = E.legs t := E.embedSites_legs_apply h t
    rw [hlegs]
    exact List.map_congr_left fun p _ => setLegs_embedSites E h t p

omit [DecidableEq T] in
/-- Sites outside the range of an embedding contribute nothing to the reorderings. -/
theorem reorderings_append_embedSites (D : TangleDiagram T) (h : IsPartialInv e r) (l : List S) :
    ∀ rest : List S, (∀ s ∈ rest, r s = none) →
      (D.embedSites h).reorderings (rest ++ l) = (D.embedSites h).reorderings l
  | [], _ => rfl
  | s :: rest, hrest => by
    rw [List.cons_append, reorderings_cons_of_numLegs_le_one _ _ _ (by
      rw [numLegs, embedSites_legs_of_eq_none D h (hrest s List.mem_cons_self)]
      exact Nat.zero_le 1)]
    exact reorderings_append_embedSites D h l rest fun t ht =>
      hrest t (List.mem_cons_of_mem _ ht)

end TangleDiagram

open TangleSpace GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

section symmetrization

variable {S T : Type} [DecidableEq S] [DecidableEq T] {e : T → S} {r : S → Option T}

/-- **The symmetrization map commutes with the passage to more sites**: the lists of sites
differ, up to their order, by sites outside the range of the embedding. -/
theorem symmetrization_embedSites {κT κT' : T → SiteKind} {κ κ' : S → SiteKind}
    (h : IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t) (hκ' : ∀ t, κ' (e t) = κT' t)
    {l : List S} {lT : List T} {rest : List S} (hl : l.Nodup) (hlT : lT.Nodup)
    (hperm : l.Perm (rest ++ lT.map e)) (hrest : ∀ s ∈ rest, r s = none)
    (h1 : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (h2 : ∀ s, s ∉ l → κ' s = κ s)
    (h1T : ∀ t ∈ lT, κT t = SiteKind.asterisk ∧ κT' t = SiteKind.interval)
    (h2T : ∀ t, t ∉ lT → κT' t = κT t) (x : TangleSpace k κT) :
    symmetrization k l κ κ' hl h1 h2 (embedSites k κT κ h hκ x) =
      embedSites k κT' κ' h hκ' (symmetrization k lT κT κT' hlT h1T h2T x) := by
  induction x using induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [embedSites_of, symmetrization_of, symmetrization_of, map_smul, map_list_sum, List.map_map]
    have hcoef : (l.map fun s => (((D.embedSites h).numLegs s).factorial : k)⁻¹).prod =
        (lT.map fun t => ((D.numLegs t).factorial : k)⁻¹).prod := by
      rw [(hperm.map _).prod_eq, List.map_append, List.prod_append,
        List.prod_eq_one fun a ha => ?_, one_mul, List.map_map]
      · refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
        rw [comp_apply, TangleDiagram.embedSites_numLegs_apply]
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
        rw [TangleDiagram.numLegs,
          TangleDiagram.embedSites_legs_of_eq_none D h (hrest s hs)]
        simp
    have hsum : (((D.embedSites h).reorderings l).map fun E => of k κ' E).sum =
        ((D.reorderings lT).map fun E => of k κ' (E.embedSites h)).sum := by
      rw [((TangleDiagram.reorderings_perm _ hperm).map _).sum_eq,
        TangleDiagram.reorderings_append_embedSites D h _ rest hrest,
        TangleDiagram.reorderings_map_embedSites, List.map_map]
      rfl
    rw [hcoef, hsum]
    refine congrArg (_ • ·) (congrArg List.sum (List.map_congr_left fun E _ => ?_))
    exact (embedSites_of k κT' κ' h hκ' E).symm

end symmetrization

section wheeling

variable {S T : Type} {e : T → S} {r : S → Option T}

/-- The wheeling map at a colour outside the range of an embedding fixes the embedded
diagrams. -/
theorem wheelingMap_embedSites_of_eq_none (κT : T → SiteKind) (κ : S → SiteKind)
    (h : IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t) {s : S} (hr : r s = none)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (x : TangleSpace k κT) :
    wheelingMap k s hs (embedSites k κT κ h hκ x) = embedSites k κT κ h hκ x := by
  induction x using induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    have h0 : (D.embedSites h).numLegs s = 0 := by
      rw [TangleDiagram.numLegs, TangleDiagram.embedSites_legs_of_eq_none D h hr]
      rfl
    rw [embedSites_of, wheelingMap_of, h0, zero_add, Finset.sum_range_one,
      component_zero_wheelsElement, diffOp_one_eq_id, LinearMap.id_apply]

/-- The wheeling maps at equal lists of colours are the same. -/
theorem wheelingOver_congr {κT : T → SiteKind} {l l' : List T} (he : l = l')
    (hl : ∀ t ∈ l, κT t = SiteKind.asterisk ∨ κT t = SiteKind.circledAsterisk)
    (hl' : ∀ t ∈ l', κT t = SiteKind.asterisk ∨ κT t = SiteKind.circledAsterisk) :
    wheelingOver k κT l hl = wheelingOver k κT l' hl' := by
  subst he
  rfl

/-- The wheeling maps at the colours of a list, on the embedded diagrams, are those at the
colours in the range of the embedding. -/
theorem wheelingOver_embedSites (κT : T → SiteKind) (κ : S → SiteKind) (h : IsPartialInv e r)
    (hκ : ∀ t, κ (e t) = κT t) :
    ∀ (l : List S) (hl : ∀ s ∈ l, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
      (hlT : ∀ t ∈ l.filterMap r, κT t = SiteKind.asterisk ∨ κT t = SiteKind.circledAsterisk)
      (x : TangleSpace k κT),
      wheelingOver k κ l hl (embedSites k κT κ h hκ x) =
        embedSites k κT κ h hκ (wheelingOver k κT (l.filterMap r) hlT x)
  | [], _, _, _ => rfl
  | s :: l, hl, hlT, x => by
    have hmem : ∀ t ∈ l.filterMap r, t ∈ (s :: l).filterMap r := fun t ht => by
      obtain ⟨a, ha, hat⟩ := List.mem_filterMap.mp ht
      exact List.mem_filterMap.mpr ⟨a, List.mem_cons_of_mem _ ha, hat⟩
    rw [wheelingOver_cons, LinearMap.comp_apply,
      wheelingOver_embedSites κT κ h hκ l _ (fun t ht => hlT t (hmem t ht))]
    obtain ⟨o, hr⟩ : ∃ o, r s = o := ⟨_, rfl⟩
    cases o with
    | none =>
      rw [wheelingMap_embedSites_of_eq_none k κT κ h hκ hr,
        wheelingOver_congr k (List.filterMap_cons_none hr) hlT fun t ht => hlT t (hmem t ht)]
    | some t =>
      obtain rfl := (h t s).mp hr
      have ht : t ∈ (e t :: l).filterMap r :=
        List.mem_filterMap.mpr ⟨e t, List.mem_cons_self, hr⟩
      have hl' : ∀ u ∈ t :: l.filterMap r,
          κT u = SiteKind.asterisk ∨ κT u = SiteKind.circledAsterisk := fun u hu =>
        hlT u (by rwa [List.filterMap_cons_some hr])
      rw [← embedSites_wheelingMap κT κ h hκ t (hlT t ht),
        wheelingOver_congr k (List.filterMap_cons_some hr) hlT hl']
      rfl

end wheeling

/-- An increasing map between finite ordinals lists its range in increasing order. -/
theorem filterMap_finRange_of_strictMono {n m : ℕ} {e : Fin n → Fin m}
    {r : Fin m → Option (Fin n)} (h : IsPartialInv e r) (he : StrictMono e) :
    (List.finRange m).filterMap r = List.finRange n := by
  have hs : ((List.finRange m).filterMap r).Pairwise (· < ·) := by
    rw [List.pairwise_filterMap]
    refine (List.pairwise_lt_finRange m).imp fun {a a'} haa' b hb b' hb' => ?_
    rw [← (h b a).mp hb, ← (h b' a').mp hb'] at haa'
    exact he.lt_iff_lt.mp haa'
  refine List.Perm.eq_of_pairwise' hs (List.pairwise_lt_finRange n) ?_
  refine (List.perm_ext_iff_of_nodup hs.nodup (List.nodup_finRange n)).mpr fun t => ?_
  simp only [List.mem_filterMap, List.mem_finRange, true_and, iff_true]
  exact ⟨e t, (h t (e t)).mpr rfl⟩

/-- **The wheeled symmetrization commutes with the passage to more colours** along an increasing
map of the colours. -/
theorem wheeledSymmetrization_embedSites {n m : ℕ} {e : Fin n → Fin m}
    {r : Fin m → Option (Fin n)} (h : IsPartialInv e r) (he : StrictMono e)
    (x : TangleSpace k (colourKinds n)) :
    wheeledSymmetrization k m
        (embedSites k (colourKinds n) (colourKinds m) h (fun _ => rfl) x) =
      embedSites k (fun _ : Fin n => SiteKind.interval) (fun _ : Fin m => SiteKind.interval) h
        (fun _ => rfl) (wheeledSymmetrization k n x) := by
  rw [wheeledSymmetrization, LinearMap.comp_apply,
    wheelingOver_embedSites k (colourKinds n) (colourKinds m) h (fun _ => rfl) (List.finRange m) _
      fun _ _ => Or.inl rfl]
  rw [wheelingOver_congr (κT := colourKinds n) k (filterMap_finRange_of_strictMono h he) _
    fun _ _ => Or.inl rfl]
  refine symmetrization_embedSites k h (fun _ => rfl) (fun _ => rfl)
    (rest := (List.finRange m).filter fun s => (r s).isNone) _ (List.nodup_finRange n) ?_
    (fun s hs => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hs).2) _ _
    (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) _
  refine (List.filter_append_perm (fun s => (r s).isNone) (List.finRange m)).symm.trans
    (List.Perm.append_left _ ?_)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _)
    ((List.nodup_finRange n).map h.injective)).mpr fun s => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map]
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (fun hn : r s = none => by simp [hn] at hs)
    exact ⟨t, (h t s).mp ht⟩
  · rintro ⟨t, rfl⟩
    simp [(h t (e t)).mpr rfl]

end Jacobi

end
