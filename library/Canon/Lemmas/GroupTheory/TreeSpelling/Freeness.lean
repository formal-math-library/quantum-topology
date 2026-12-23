/-
The Freiheitssatz for groups acting on trees.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Family
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The Freiheitssatz for groups acting on trees

Let a group act on a tree, freely on the edges, with locally indicable stabilisers of the
vertices.  The normal closure of an element that fixes no vertex then acts freely on the vertices:
for the tree of a free product this is the Freiheitssatz for one-relator products of locally
indicable groups.  Also, the group itself is locally indicable.

## Main results

* `TreeSpelling.FreeTree.exists_axis`: an element without fixed vertex has an axis.
* `TreeSpelling.FreeTree.stabilizer_inf_normalClosure`: the Freiheitssatz.
* `TreeSpelling.FreeTree.isLocallyIndicable`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V]

/-- A member of a normal closure is a product of finitely many conjugates of the generator and
their inverses. -/
theorem exists_finset_of_mem_normalClosure {r u : G}
    (hu : u ∈ Subgroup.normalClosure ({r} : Set G)) :
    ∃ S : Finset G, S.Nonempty ∧
      u ∈ Subgroup.closure ((fun x => x * r * x⁻¹) '' (S : Set G)) := by
  classical
  induction hu using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, rfl, ha⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨c, hc⟩ := isConj_iff.1 ha
    exact ⟨{c}, singleton_nonempty c, Subgroup.subset_closure ⟨c, by simp, hc⟩⟩
  | one => exact ⟨{1}, singleton_nonempty _, one_mem _⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨S, hS, ha⟩ := iha
    obtain ⟨S', -, hb⟩ := ihb
    refine ⟨S ∪ S', hS.mono subset_union_left, mul_mem ?_ ?_⟩
    · exact Subgroup.closure_mono (Set.image_mono (by simp)) ha
    · exact Subgroup.closure_mono (Set.image_mono (by simp)) hb
  | inv a _ iha =>
    obtain ⟨S, hS, ha⟩ := iha
    exact ⟨S, hS, inv_mem ha⟩

namespace FreeTree

variable (T : FreeTree G E V)

/-- Consecutive edges of a walk meet. -/
theorem tail_getElem_succ {x y : V} {l : List (E × Bool)} (hl : IsEdgeWalk T.ends x l y) (j : ℕ)
    (hj : j + 1 < l.length) : T.tail (l[j + 1]) = T.head (l[j]) := by
  induction l generalizing x j with
  | nil => simp at hj
  | cons s l ih =>
    cases j with
    | zero =>
      cases l with
      | nil => simp at hj
      | cons t l => exact hl.2.1
    | succ j => exact ih hl.2 j (by simpa using hj)

/-- **A reduced walk to the image of its start gives an axis**, if it does not turn back there. -/
theorem exists_axis_of_walk {r : G} {x : V} {p : List (E × Bool)}
    (hw : IsEdgeWalk T.ends x p (r • x)) (hred : IsReducedWalk p) (hne : p ≠ [])
    (hturn : r • (p.head hne).1 ≠ (p.getLast hne).1) :
    ∃ A : Axis T r, A.period = p.length ∧ ∀ (j : ℕ) (hj : j < p.length), A.dart j = p[j] := by
  classical
  have hlen : 0 < p.length := List.length_pos_of_ne_nil hne
  obtain ⟨s, p', hsp⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨q, t, hqt⟩ : ∃ q t, p = q ++ [t] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  have htail : T.tail s = x := (hsp ▸ hw : IsEdgeWalk T.ends x (s :: p') (r • x)).1
  have hhead : T.head t = r • x := by
    obtain ⟨z, -, h₁, h₂⟩ := IsEdgeWalk.append_iff.1 (hqt ▸ hw)
    exact h₂
  replace hturn : r • s.1 ≠ t.1 := by
    simpa [hsp] using (show r • (p.head hne).1 ≠ t.1 by
      rwa [show p.getLast hne = t by simp [hqt]] at hturn)
  set l := p.length
  let g : ℕ → E × Bool := fun j => p.getD j s
  have hg : ∀ j (hj : j < l), g j = p[j] := fun j hj => List.getD_eq_getElem _ _ hj
  have hg0 : g 0 = s := by simp [g, hsp]
  have hgl : g (l - 1) = t := by
    rw [hg _ (by omega), ← List.getLast_eq_getElem hne]
    simp [hqt]
  let dart : ℤ → E × Bool := fun i => moveDart (r ^ (i / (l : ℤ))) (g (i % (l : ℤ)).toNat)
  have hsucc : ∀ i : ℤ,
      ((i % (l : ℤ)).toNat + 1 < l ∧ (i + 1) / (l : ℤ) = i / (l : ℤ) ∧
        ((i + 1) % (l : ℤ)).toNat = (i % (l : ℤ)).toNat + 1) ∨
      ((i % (l : ℤ)).toNat = l - 1 ∧ (i + 1) / (l : ℤ) = i / (l : ℤ) + 1 ∧
        ((i + 1) % (l : ℤ)).toNat = 0) := by
    intro i
    have h₁ := Int.emod_nonneg i (b := (l : ℤ)) (by omega)
    have h₂ := Int.emod_lt_of_pos i (b := (l : ℤ)) (by omega)
    have h₃ := Int.emod_add_mul_ediv i (l : ℤ)
    by_cases h : (i % (l : ℤ)).toNat + 1 < l
    · refine .inl ⟨h, ?_, ?_⟩
      · rw [Int.ediv_eq_iff_of_pos (by omega)]
        constructor <;> nlinarith [Int.toNat_of_nonneg h₁]
      · rw [show (i + 1) % (l : ℤ) = i % (l : ℤ) + 1 by
          rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]]
        omega
    · refine .inr ⟨by omega, ?_, ?_⟩
      · rw [Int.ediv_eq_iff_of_pos (by omega)]
        constructor <;> nlinarith [Int.toNat_of_nonneg h₁]
      · rw [← Int.emod_add_emod, show i % (l : ℤ) + 1 = (l : ℤ) by omega, Int.emod_self]
        rfl
  refine ⟨⟨l, hlen, dart, fun i => ?_, fun i => ?_, fun i => ?_⟩, rfl, fun j hj => ?_⟩
  · show T.tail (moveDart _ _) = T.head (moveDart _ _)
    rw [T.tail_moveDart, T.head_moveDart]
    rcases hsucc i with ⟨h, hd, hm⟩ | ⟨h, hd, hm⟩
    · rw [hd, hm, hg _ h, hg _ (by omega)]
      congr 1
      exact T.tail_getElem_succ hw _ h
    · rw [hd, hm, hg0, h, hgl, hhead, htail, zpow_add_one, mul_smul]
  · show (moveDart _ _).1 ≠ (moveDart _ _).1
    rw [moveDart_fst, moveDart_fst]
    rcases hsucc i with ⟨h, hd, hm⟩ | ⟨h, hd, hm⟩
    · rw [hd, hm, hg _ h, hg _ (by omega)]
      intro heq
      have hn := T.nodup_of_isReducedWalk hw hred
      have hne' := (List.nodup_iff_injective_getElem.1 hn).ne
        (a₁ := ⟨(i % (l : ℤ)).toNat + 1, by simpa using h⟩)
        (a₂ := ⟨(i % (l : ℤ)).toNat, by simp; omega⟩) (by simp)
      exact hne' (by simpa using MulAction.injective _ heq)
    · rw [hd, hm, hg0, h, hgl, zpow_add_one, mul_smul]
      exact fun heq => hturn (MulAction.injective _ heq)
  · show moveDart r (moveDart _ _) = moveDart _ _
    rw [← moveDart_mul, Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl,
      Int.ediv_self (by omega), zpow_add_one, ← (Commute.refl r).zpow_right (i / (l : ℤ)) |>.eq]
  · show moveDart _ _ = _
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zpow_zero, moveDart_one, Int.toNat_natCast, hg _ hj]

/-- **An element that fixes no vertex has an axis.** -/
theorem exists_axis {r : G} (hr : ∀ v : V, r • v ≠ v) (v : V) : Nonempty (Axis T r) := by
  classical
  have hex : ∃ n, ∃ x, (T.path x (r • x)).length = n := ⟨_, v, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  set p := T.path x (r • x) with hp
  have hne : p ≠ [] := path_ne_nil (T := T) (Ne.symm (hr x))
  obtain ⟨s, p', hsp⟩ := List.exists_cons_of_ne_nil hne
  have hlen : 0 < p.length := List.length_pos_of_ne_nil hne
  have hw := T.path_walk x (r • x)
  rw [← hp] at hw
  have htail : T.tail s = x := (hsp ▸ hw : IsEdgeWalk T.ends x (s :: p') (r • x)).1
  obtain ⟨q, t, hqt⟩ : ∃ q t, p = q ++ [t] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  have hhead : T.head t = r • x := by
    obtain ⟨z, -, h₁, h₂⟩ := IsEdgeWalk.append_iff.1 (hqt ▸ hw)
    exact h₂
  have hturn : r • s.1 ≠ t.1 := by
    intro heq
    cases p' with
    | nil =>
      have : [s] = q ++ [t] := hsp.symm.trans hqt
      obtain ⟨rfl, rfl⟩ : q = [] ∧ s = t := by
        cases q with
        | nil => simpa using this
        | cons a q => simp at this
      exact hr x (by rw [T.free r s.1 heq, one_smul])
    | cons s' p'' =>
      obtain ⟨q', rfl⟩ : ∃ q', q = s :: q' := by
        have h := hsp.symm.trans hqt
        cases q with
        | nil => simp at h
        | cons a q' => exact ⟨q', by simp at h; rw [h.1]⟩
      have hb : t.2 = !s.2 := by
        have h₁ : T.ends t.1 t.2 = r • T.ends s.1 (!s.2) := by
          rw [show T.ends s.1 (!s.2) = x from htail]; exact hhead
        rw [← T.ends_smul, heq] at h₁
        have h₂ := congrArg (T.colour t.1) h₁
        rwa [T.colour_self, T.colour_self] at h₂
      obtain ⟨z, hq, hz, -⟩ := IsEdgeWalk.append_iff.1 (hqt ▸ hw)
      have hz' : z = r • T.head s := by
        rw [← hz, FreeTree.head, ← T.ends_smul, heq, hb, Bool.not_not]
      subst hz'
      have hred : IsReducedWalk q' := by
        have hn := T.path_nodup x (r • x)
        rw [← hp, hqt, List.map_append, List.map_cons] at hn
        exact (List.nodup_cons.1 hn.of_append_left).2.isChain
      refine Nat.find_min hex (show q'.length < Nat.find hex from ?_) ⟨T.head s, ?_⟩
      · rw [← hx, hqt]; simp
      · rw [← eq_path hq.2 hred]
  obtain ⟨A, -, -⟩ := T.exists_axis_of_walk hw (T.path_reduced x (r • x)) hne (by
    rw [show p.getLast hne = t by simp [hqt], show p.head hne = s by simp [hsp]]
    exact hturn)
  exact ⟨A⟩

/-- **The Freiheitssatz.**  An element with an axis has a normal closure that acts freely on the
vertices. -/
theorem eq_one_of_mem_normalClosure {w : G} (A : Axis T w)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) {u : G}
    (hu : u ∈ Subgroup.normalClosure ({w} : Set G)) {v : V} (hv : u • v = v) : u = 1 := by
  classical
  obtain ⟨r, B, k, -, hwr, -, hB⟩ := A.exists_primitive
  have hu' : u ∈ Subgroup.normalClosure ({r} : Set G) :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
      (hwr ▸ pow_mem (Subgroup.subset_normalClosure (Set.mem_singleton r)) k)) hu
  obtain ⟨S, hS, hmem⟩ := exists_finset_of_mem_normalClosure hu'
  obtain ⟨hfg, R, F, hpts, -, hs⟩ := exists_family B hB hloc hS {v} rfl
  have hsp := F.special_eq_empty hfg hloc hs
  exact F.core.eq_one_of_smul_eq (hpts v (mem_singleton_self v)) (by simp [hsp]) hmem hv

include T in
/-- **The Freiheitssatz for the stabilisers.**  The normal closure of an element without fixed
vertex meets no stabiliser. -/
theorem stabilizer_inf_normalClosure
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) {r : G}
    (hr : ∀ v : V, r • v ≠ v) (v : V) :
    MulAction.stabilizer G v ⊓ Subgroup.normalClosure ({r} : Set G) = ⊥ := by
  obtain ⟨A⟩ := T.exists_axis hr v
  exact (Subgroup.eq_bot_iff_forall _).2 fun u hu =>
    T.eq_one_of_mem_normalClosure A hloc hu.2 hu.1

include T in
/-- A group that acts on a tree, freely on the edges, with locally indicable stabilisers of the
vertices is locally indicable. -/
theorem isLocallyIndicable [Nonempty V]
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) : IsLocallyIndicable G := by
  classical
  intro H hfg hne
  by_contra! hno
  have hzero : ∀ θ : ↥H → ℚ, (∀ a b, θ (a * b) = θ a + θ b) → θ = 0 := fun θ hadd => by
    by_contra hθ
    obtain ⟨ψ, hψ, -⟩ := Axis.exists_intChar hfg hadd hθ
    exact hψ (hno ψ)
  obtain ⟨v⟩ := ‹Nonempty V›
  by_cases hfix : ∀ h ∈ H, h • v = v
  · obtain ⟨ψ, hψ⟩ := (hloc v).exists_hom hfix hfg hne
    exact hψ (hno ψ)
  push Not at hfix
  obtain ⟨h, hh, hhv⟩ := hfix
  obtain ⟨C, hCv, hCp⟩ := exists_core T hfg (v := v) (pts := {h • v})
    ⟨_, mem_singleton_self _, hhv⟩
  obtain ⟨e₀, he₀⟩ := C.nonempty
  let L : LoopSystem Empty Empty (EdgeClass H E) ↥C.verts :=
    { loop := id
      next := Equiv.refl _
      loop_next := fun p => p.elim
      exists_iterate := fun p => p.elim
      loop_surjective := fun p => p.elim
      edge := fun p => p.elim
      vert := fun p => p.elim
      dir := fun p => p.elim
      ends := fun q b => if hm : T.endClass H q b ∈ C.verts then ⟨_, hm⟩ else ⟨_, hCv⟩
      ends_start := fun p => p.elim
      ends_finish := fun p => p.elim
      special := univ.filter fun q => q.1 ∈ C.special
      no_backtrack := fun p => p.elim
      leE := fun p => p.elim
      totalE := fun p => p.elim
      transE := fun p => p.elim
      antisymmE := fun p => p.elim
      leV := fun p => p.elim
      totalV := fun p => p.elim
      transV := fun p => p.elim
      antisymmV := fun p => p.elim
      compatible := fun p => p.elim
      exists_top := fun p => p.elim
      exists_bot := fun p => p.elim }
  have hLends : ∀ {e : E} (he : cls H e ∈ C.edges) (b : Bool),
      L.ends (cls H e) b = ⟨cls H (T.ends e b), C.ends_mem_verts he b⟩ := by
    intro e he b
    show dite _ _ _ = _
    rw [dif_pos (by rw [endClass_cls]; exact C.ends_mem_verts he b)]
    rfl
  have hdown : ∀ (x y : V) (hx : cls H x ∈ C.verts) (hy : cls H y ∈ C.verts) (l : List (E × Bool)),
      IsEdgeWalk T.ends x l y → (∀ s ∈ l, cls H s.1 ∈ C.edges) →
      IsEdgeWalk L.ends ⟨cls H x, hx⟩ (l.map fun s => (cls H s.1, s.2)) ⟨cls H y, hy⟩ := by
    intro x y hx hy l
    induction l generalizing x with
    | nil => intro hw _; obtain rfl : x = y := hw; rfl
    | cons s l ih =>
      intro hw hl
      have hs := hl s List.mem_cons_self
      refine ⟨?_, ?_⟩
      · rw [hLends hs]; exact Subtype.ext (congrArg (cls H) hw.1)
      · rw [hLends hs]
        exact ih _ _ hw.2 fun t ht => hl t (List.mem_cons_of_mem _ ht)
  have hadm : L.Admissible (∅ : Finset Empty) C.edges :=
    { mem := fun p => p.elim
      connects := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        induction x using Quotient.inductionOn' with | h x => ?_
        induction y using Quotient.inductionOn' with | h y => ?_
        have hp := C.convex x y hx hy
        have hw := T.path_walk x y
        revert hp hw hx
        generalize T.path x y = l
        induction l generalizing x with
        | nil =>
          intro hx _ hw
          obtain rfl : x = y := hw
          exact .refl
        | cons t l ih =>
          intro hx hp hw
          have ht : cls H t.1 ∈ C.edges := hp _ List.mem_cons_self
          refine .head ⟨cls H t.1, ht, t.2, ?_, hLends ht t.2⟩ (ih _ (C.ends_mem_verts ht t.2)
            (fun e he => hp e (List.mem_cons_of_mem _ he)) hw.2)
          rw [hLends ht]
          exact Subtype.ext (congrArg (cls H) hw.1)
      card_le := by
        have hc := C.card_le hfg hloc (fun i : Empty => i.elim) fun θ hadd _ => hzero θ hadd
        have hsp : L.special.card = C.special.card := by
          rw [show L.special = C.special.subtype (· ∈ C.verts) from by ext q; simp [L],
            card_subtype, filter_true_of_mem]
          exact fun q hq => (mem_filter.1 hq).1
        rw [hsp, Fintype.card_coe]
        simpa using hc }
  have : Nonempty (EdgeClass H E) := ⟨e₀⟩
  have : Nonempty ↥C.verts := ⟨⟨_, hCv⟩⟩
  have hsp : C.special = ∅ := eq_empty_of_forall_notMem fun q hq => by
    have hm : (⟨q, (mem_filter.1 hq).1⟩ : ↥C.verts) ∈ L.special := by simp [L, hq]
    rw [hadm.special_eq_empty] at hm
    exact notMem_empty _ hm
  have hmem : cls H (h • v) ∈ C.verts := hCp _ (mem_singleton_self _)
  have hpE : ∀ s ∈ T.path v (h • v), cls H s.1 ∈ C.edges := fun s hs =>
    C.convex _ _ hCv hmem _ (List.mem_map_of_mem hs)
  have hwalk := hdown v (h • v) hCv hmem _ (T.path_walk _ _) hpE
  have heq : (⟨cls H (h • v), hmem⟩ : ↥C.verts) = ⟨cls H v, hCv⟩ := Subtype.ext (cls_smul hh v)
  rw [heq] at hwalk
  have hnil := hadm.walk_eq hwalk (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact hpE t ht)
    ?_ (m := []) rfl (by simp) List.isChain_nil
  · exact path_ne_nil (T := T) (Ne.symm hhv) (List.map_eq_nil_iff.1 hnil)
  · rw [List.isChain_map]
    have hw := T.path_walk v (h • v)
    have hr := T.path_reduced v (h • v)
    revert hw hr hpE
    generalize T.path v (h • v) = l
    generalize h • v = y
    generalize v = x
    intro hpE hw hr
    induction l generalizing x with
    | nil => exact List.isChain_nil
    | cons a l ih =>
      cases l with
      | nil => exact List.isChain_singleton _
      | cons b l =>
        obtain ⟨hab, hr'⟩ := List.isChain_cons_cons.1 hr
        refine List.isChain_cons_cons.2 ⟨fun hcon => hab ?_,
          ih _ (fun t ht => hpE t (List.mem_cons_of_mem _ ht)) hw.2 hr'⟩
        obtain ⟨hc, hd⟩ := Prod.ext_iff.1 hcon
        obtain ⟨k, hk, hke⟩ := cls_eq_iff.1 hc
        change b.2 = !a.2 at hd
        have hz : T.ends b.1 a.2 = T.ends a.1 a.2 := by
          rw [← hw.2.1, hd, Bool.not_not]
        have hk1 : k = 1 := by
          refine C.eq_one_of_smul_eq (C.ends_mem_verts (hpE a List.mem_cons_self) a.2)
            (by simp [hsp]) hk ?_
          rw [← T.ends_smul, hke, hz]
        rw [hk1, one_smul] at hke
        exact hke

end FreeTree

end TreeSpelling
