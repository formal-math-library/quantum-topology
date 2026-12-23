import Canon.Lemmas.Jacobi.Wheeling.Place
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.DiffOpUnion

/-!
# Gluing an open diagram onto struts

Let `n` struts run from a strand `z` of the skeleton to a colour `x`. Gluing all legs of an open
diagram `C` to the ends of the struts at `x` gives, when `C` has exactly `n` legs, the diagram
`C` with its legs placed on the strand `z` in some order, and each order arises from exactly one
way of gluing. With fewer or more than `n` legs either nothing can be glued or an end of a strut
stays at `x`. Hence the operator of `C` at `x`, applied to the `n` struts and followed by the
projection onto the diagrams without legs at `x`, is the sum of all orderings of the legs of `C`
along the strand when `C` has `n` legs, and zero otherwise.

## Main statements

* `Jacobi.Diagram.glue_eq_map_of_reach`: a gluing is presented by any graph whose edges are
  realised by chains of glued edges.
* `Jacobi.TangleDiagram.iso_glueInto_strutEmb`: gluing `C` onto struts along a numbering of its
  legs gives `C` with its legs on the strand in the order of the numbering.
* `Jacobi.TangleDiagram.legFree_diffOp_struts`: the sum of all orderings.
-/

/-- The sum of a function over the orderings of a list without repetition that contains all
elements of a type is its sum over the numberings of the type. -/
theorem List.sum_map_permutations_eq_sum_equiv {α M : Type*} [AddCommMonoid M] [Fintype α]
    [DecidableEq α] {l₀ : List α} (hnd : l₀.Nodup) (hall : ∀ a, a ∈ l₀) {n : ℕ}
    (hn : l₀.length = n) (F : List α → M) :
    (l₀.permutations.map F).sum = ∑ σ : Fin n ≃ α, F (List.ofFn σ) := by
  rw [← List.sum_toFinset F (List.nodup_permutations l₀ hnd)]
  symm
  refine Finset.sum_bij (fun σ _ => List.ofFn σ) (fun σ _ => ?_) (fun σ _ τ _ h => ?_)
    (fun l hl => ?_) (fun σ _ => rfl)
  · rw [List.mem_toFinset, List.mem_permutations]
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective) hnd).mpr fun a => ?_
    refine ⟨fun _ => hall a, fun _ => ?_⟩
    rw [List.mem_ofFn]
    exact ⟨σ.symm a, σ.apply_symm_apply a⟩
  · exact Equiv.ext (congrFun (List.ofFn_injective h))
  · rw [List.mem_toFinset, List.mem_permutations] at hl
    have hlen : l.length = n := hl.length_eq.trans hn
    have hlnd : l.Nodup := hl.nodup_iff.mpr hnd
    subst hlen
    have hsurj : Function.Surjective l.get := fun a => by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hl.mem_iff.mpr (hall a))
      exact ⟨i, hi⟩
    refine ⟨Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp hlnd, hsurj⟩,
      Finset.mem_univ _, ?_⟩
    exact List.ofFn_get l

namespace Jacobi

namespace Diagram

/-- A gluing presented by reachability. Let `m` be an involution of the legs of a graph `G`, and
let `R` be a graph whose half-edges are in bijection `e` with the half-edges of `G` that `m` does
not move. If the two halves of every edge of `R` are joined in `G` by a chain of edges and glued
legs, then `G` glued along `m` is the graph `R`. -/
theorem glue_eq_map_of_reach {V L W M : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    [Finite V] (G : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l) (h : G.GlueValid m)
    (R : Diagram W M) (e : HalfEdge W M ≃ HalfEdge V {l : L // m l = l})
    (hreach : ∀ a, G.Reach m (glueIncl m (e a)) (glueIncl m (e (R.pair a)))) :
    G.glue m h = R.map e := by
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  rw [map_pair_apply]
  apply glueIncl_injective m
  rw [glueIncl_glue_pair]
  exact G.glueEnd_eq_of_reach hm (legMap_glueIncl m _) (legMap_glueIncl m _)
    (fun heq => R.pair_ne a (e.injective (glueIncl_injective m heq))) (hreach a)

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} [DecidableEq S] (C : TangleDiagram Unit) (z x : S) (hzx : z ≠ x) {n : ℕ}
  (β : C.L ≃ Fin n)

/-- The way of gluing the legs of the open diagram `C` to the ends of `n` struts at their second
site that a numbering `β` of the legs gives: the leg `l` is glued to the end of the strut
`β l`. -/
def strutEmb : C.L ↪ (struts z x hzx n).L where
  toFun l := (Sum.inr (β l) : Fin n ⊕ Fin n)
  inj' _ _ h := β.injective (Sum.inr_injective h)

/-- The matching of a numbering glues a leg of `C` to the end of its strut. -/
theorem matching_strutEmb_inl (l : C.L) :
    matching (C.strutEmb z x hzx β) (Sum.inl l) = Sum.inr (Sum.inr (β l)) :=
  rfl

/-- The matching of a numbering glues the end of a strut at the second site to its leg of
`C`. -/
theorem matching_strutEmb_inr_inr (j : Fin n) :
    matching (C.strutEmb z x hzx β) (Sum.inr (Sum.inr j)) = Sum.inl (β.symm j) := by
  have h := matching_inr_apply (C.strutEmb z x hzx β) (β.symm j)
  have h2 : C.strutEmb z x hzx β (β.symm j) = Sum.inr j :=
    congrArg Sum.inr (β.apply_symm_apply j)
  rwa [h2] at h

/-- The matching of a numbering leaves the ends of the struts at the first site alone. -/
theorem matching_strutEmb_inr_inl (i : Fin n) :
    matching (C.strutEmb z x hzx β) (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inl i) :=
  matching_inr_of_not_exists _ (by rintro ⟨l, hl⟩; exact Sum.inr_ne_inl hl)

/-- The end of the strut `i` at the first site, as a leg that stays after the gluing. -/
def strutLeg (i : Fin n) :
    {y : C.L ⊕ (struts z x hzx n).L // matching (C.strutEmb z x hzx β) y = y} :=
  ⟨Sum.inr (Sum.inl i), C.matching_strutEmb_inr_inl z x hzx β i⟩

/-- The legs that stay after the open diagram `C` is glued onto the struts along a numbering
`β` are the ends of the struts at the first site: the leg `l` of `C` corresponds to the end of
the strut `β l`. -/
noncomputable def strutLegEquiv :
    C.L ≃ {y : C.L ⊕ (struts z x hzx n).L // matching (C.strutEmb z x hzx β) y = y} :=
  Equiv.ofBijective (fun l => C.strutLeg z x hzx β (β l)) (by
    constructor
    · intro a b h
      exact β.injective (Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h)))
    · rintro ⟨l | i | j, hy⟩
      · exact absurd hy (by rw [matching_strutEmb_inl]; exact Sum.inr_ne_inl)
      · exact ⟨β.symm i, Subtype.ext (by
          change (Sum.inr (Sum.inl (β (β.symm i))) : C.L ⊕ (struts z x hzx n).L) = _
          rw [β.apply_symm_apply])⟩
      · exact absurd hy (by rw [matching_strutEmb_inr_inr]; exact Sum.inl_ne_inr))

/-- In the disjoint union of `C` and the struts, a half-edge of `C`, read among the half-edges
that stay after the gluing, is joined to the same half-edge of `C`: a leg of `C` is joined to the
far end of its strut. -/
theorem reach_strutLegEquiv (a : HalfEdge C.V C.L) :
    (C.graph.sum (struts z x hzx n).graph).Reach (matching (C.strutEmb z x hzx β))
      (glueIncl (matching (C.strutEmb z x hzx β))
        (halfEdgeEquiv (Equiv.sumEmpty C.V Empty).symm (C.strutLegEquiv z x hzx β) a))
      (sumEquiv C.V (struts z x hzx n).V C.L (struts z x hzx n).L (Sum.inl a)) := by
  rcases a with ⟨v, i⟩ | l
  · exact Reach.refl _ _ _
  · have h1 : (C.graph.sum (struts z x hzx n).graph).pair (Sum.inr (Sum.inr (Sum.inl (β l))))
        = Sum.inr (Sum.inr (Sum.inr (β l))) :=
      sum_pair_inr C.graph (struts z x hzx n).graph (Sum.inr (Sum.inl (β l)))
    have h2 : legMap (V := C.V ⊕ (struts z x hzx n).V) (matching (C.strutEmb z x hzx β))
        (Sum.inr (Sum.inr (Sum.inr (β l)))) = Sum.inr (Sum.inl l) := by
      rw [legMap_inr, matching_strutEmb_inr_inr, β.symm_apply_apply]
    have s1 := reach_pair (C.graph.sum (struts z x hzx n).graph)
      (matching (C.strutEmb z x hzx β)) (Sum.inr (Sum.inr (Sum.inl (β l))))
    rw [h1] at s1
    have s2 := reach_legMap (C.graph.sum (struts z x hzx n).graph)
      (matching (C.strutEmb z x hzx β)) (Sum.inr (Sum.inr (Sum.inr (β l))))
    rw [h2] at s2
    exact s1.trans s2

/-- The graph obtained by gluing the open diagram `C` onto the struts along a numbering of its
legs is the graph of `C`, with each leg replaced by the far end of its strut. -/
theorem glue_strutEmb
    (h : (C.graph.sum (struts z x hzx n).graph).GlueValid (matching (C.strutEmb z x hzx β))) :
    (C.graph.sum (struts z x hzx n).graph).glue (matching (C.strutEmb z x hzx β)) h
      = C.graph.map
          (halfEdgeEquiv (Equiv.sumEmpty C.V Empty).symm (C.strutLegEquiv z x hzx β)) := by
  have hm := matching_matching (C.strutEmb z x hzx β)
  refine glue_eq_map_of_reach _ hm h C.graph _ fun a => ?_
  refine (C.reach_strutLegEquiv z x hzx β a).trans (Reach.trans ?_
    ((C.reach_strutLegEquiv z x hzx β (C.graph.pair a)).symm hm))
  have h1 := reach_pair (C.graph.sum (struts z x hzx n).graph)
    (matching (C.strutEmb z x hzx β))
    (sumEquiv C.V (struts z x hzx n).V C.L (struts z x hzx n).L (Sum.inl a))
  rwa [sum_pair_inl] at h1

/-- The open diagram `C` can be glued onto the struts along every numbering of its legs. -/
theorem glueAdmissible_strutEmb :
    C.GlueAdmissible (struts z x hzx n) (C.strutEmb z x hzx β) := by
  have hm := matching_matching (C.strutEmb z x hzx β)
  have hv := (C.graph.sum (struts z x hzx n).graph).glueValid_of_involutive hm
  refine ⟨hv, ?_, ?_⟩
  · refine (glueProper_iff_reach _ hm).mpr ?_
    rintro (l | i | j)
    · exact ⟨_, legMap_glueIncl _ _,
        (C.reach_strutLegEquiv z x hzx β (Sum.inr l)).symm hm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl i)),
        congrArg Sum.inr (C.matching_strutEmb_inr_inl z x hzx β i), Reach.refl _ _ _⟩
    · refine ⟨Sum.inr (Sum.inr (Sum.inl j)),
        congrArg Sum.inr (C.matching_strutEmb_inr_inl z x hzx β j), ?_⟩
      have h1 : (C.graph.sum (struts z x hzx n).graph).pair (Sum.inr (Sum.inr (Sum.inr j)))
          = Sum.inr (Sum.inr (Sum.inl j)) :=
        sum_pair_inr C.graph (struts z x hzx n).graph (Sum.inr (Sum.inr j))
      have s1 := reach_pair (C.graph.sum (struts z x hzx n).graph)
        (matching (C.strutEmb z x hzx β)) (Sum.inr (Sum.inr (Sum.inr j)))
      rwa [h1] at s1
  · rw [C.glue_strutEmb z x hzx β hv]
    exact (forall_exists_linked_map_iff C.graph _ _).mpr C.linked_leg

/-- The numbering of the legs, read backwards, lists all legs of the open diagram. -/
theorem ofFn_symm_perm_legs : (List.ofFn β.symm).Perm (C.legs ()) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr β.symm.injective)
    (C.legs_nodup ())).mpr fun a => ⟨fun _ => C.mem_legs_unit a, fun _ => ?_⟩
  rw [List.mem_ofFn]
  exact ⟨β a, β.symm_apply_apply a⟩

/-- The legs that stay at the first site of the struts after the gluing along a numbering are
the ends of all struts, in their order. -/
theorem legs_glueInto_strutEmb_left
    (h : C.GlueAdmissible (struts z x hzx n) (C.strutEmb z x hzx β)) :
    (C.glueInto (struts z x hzx n) (C.strutEmb z x hzx β) h).legs z
      = (List.finRange n).map (C.strutLeg z x hzx β) := by
  have h1 : ∀ F : (struts z x hzx n).L → Option
      {y : C.L ⊕ (struts z x hzx n).L // matching (C.strutEmb z x hzx β) y = y},
      ((struts z x hzx n).legs z).filterMap F
        = (List.finRange n).filterMap fun i => F (Sum.inl i) :=
    fun F => (congrArg (List.filterMap F) (struts_legs_left z x hzx n)).trans List.filterMap_map
  refine (h1 _).trans (List.filterMap_eq_map_iff_forall_eq_some.mpr fun i _ => ?_)
  exact dif_pos (C.matching_strutEmb_inr_inl z x hzx β i)

/-- No leg stays at the other sites after the gluing along a numbering. -/
theorem legs_glueInto_strutEmb_of_ne
    (h : C.GlueAdmissible (struts z x hzx n) (C.strutEmb z x hzx β)) {s : S} (hs : s ≠ z) :
    (C.glueInto (struts z x hzx n) (C.strutEmb z x hzx β) h).legs s = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun l hl => ?_
  by_cases hx : s = x
  · subst hx
    have hl' : l ∈ (List.finRange n).map (Sum.inr : Fin n → Fin n ⊕ Fin n) :=
      (struts_legs_right z s hzx n) ▸ hl
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl'
    exact dif_neg (by
      have h1 := C.matching_strutEmb_inr_inr z s hzx β j
      intro h2
      exact Sum.inl_ne_inr (h1.symm.trans h2))
  · have hl' : l ∈ ([] : List (Fin n ⊕ Fin n)) := (struts_legs_of_ne z x hzx n hs hx) ▸ hl
    exact absurd hl' List.not_mem_nil

/-- Gluing the open diagram `C` onto `n` struts from the strand `z` along a numbering `β` of its
legs gives the diagram `C` with its legs placed on the strand, the leg numbered `i` at the
place `i`. -/
theorem iso_glueInto_strutEmb (κ : S → SiteKind)
    (h : C.GlueAdmissible (struts z x hzx n) (C.strutEmb z x hzx β)) :
    Iso κ ((C.setLegs () (List.ofFn β.symm)).placeAt z)
      (C.glueInto (struts z x hzx n) (C.strutEmb z x hzx β) h) := by
  refine ⟨(Equiv.sumEmpty C.V Empty).symm, C.strutLegEquiv z x hzx β,
    C.glue_strutEmb z x hzx β h.fst, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  by_cases hs : s = z
  · subst hs
    have hsrc : ((C.setLegs () (List.ofFn β.symm)).placeAt s).legs s = List.ofFn β.symm :=
      (placeAt_legs_self s _).trans (setLegs_legs_self _ (C.ofFn_symm_perm_legs β))
    refine (C.legs_glueInto_strutEmb_left s x hzx β h).trans
      (Eq.trans ?_ (congrArg (List.map (C.strutLegEquiv s x hzx β)) hsrc).symm)
    rw [List.ofFn_eq_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    exact congrArg (C.strutLeg s x hzx β) (β.apply_symm_apply i).symm
  · have hsrc : ((C.setLegs () (List.ofFn β.symm)).placeAt z).legs s = [] :=
      placeAt_legs_of_ne z _ hs
    exact (C.legs_glueInto_strutEmb_of_ne z x hzx β h hs).trans
      (congrArg (List.map (C.strutLegEquiv z x hzx β)) hsrc).symm

omit [DecidableEq S] in
/-- An open diagram has as many legs at its site as it has legs. -/
theorem numLegs_unit : C.numLegs () = Fintype.card C.L := by
  have h : (C.legs ()).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun l => List.mem_toFinset.mpr (C.mem_legs_unit l)
  rw [numLegs, ← List.toFinset_card_of_nodup (C.legs_nodup ()), h, Finset.card_univ]

/-- Different numberings glue the legs in different ways. -/
theorem strutEmb_injective :
    Function.Injective fun β : C.L ≃ Fin n => C.strutEmb z x hzx β := fun _ _ h =>
  Equiv.ext fun l => Sum.inr_injective (congrArg (fun φ : C.L ↪ (struts z x hzx n).L => φ l) h)

/-- When the open diagram `C` has `n` legs, every way of gluing all its legs to ends of `n`
struts at their second site comes from a numbering of the legs. -/
theorem exists_strutEmb_eq (hn : Fintype.card C.L = n) (φ : C.L ↪ (struts z x hzx n).L)
    (hφ : ∀ l, φ l ∈ (struts z x hzx n).legs x) :
    ∃ β : C.L ≃ Fin n, C.strutEmb z x hzx β = φ := by
  have h1 : ∀ l, ∃ j : Fin n, φ l = Sum.inr j := fun l => by
    have h2 : φ l ∈ (List.finRange n).map (Sum.inr : Fin n → Fin n ⊕ Fin n) :=
      (struts_legs_right z x hzx n) ▸ hφ l
    obtain ⟨j, -, hj⟩ := List.mem_map.mp h2
    exact ⟨j, hj.symm⟩
  choose b hb using h1
  have hinj : Function.Injective b := fun a a' h => φ.injective (by rw [hb, hb, h])
  have hbij : Function.Bijective b :=
    (Fintype.bijective_iff_injective_and_card b).mpr ⟨hinj, by rw [hn, Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective b hbij, DFunLike.ext _ _ fun l => (hb l).symm⟩

/-- **Gluing onto struts.** Let `n` struts run from the site `z` to the free colour `x`. The
operator of an open diagram `C` at `x`, applied to the struts and followed by the projection
onto the diagrams without legs at `x`, is the sum over all orderings of the legs of `C` of the
diagram `C` with its legs placed at `z` in that order when `C` has `n` legs, and zero
otherwise. -/
theorem legFree_diffOp_struts (k : Type*) [CommRing k] (κ : S → SiteKind)
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk) (n : ℕ) :
    TangleSpace.legFree κ x hx (C.diffOp k κ x (struts z x hzx n)) =
      if n = Fintype.card C.L then
        ((C.legs ()).permutations.map fun l =>
          TangleSpace.of k κ ((C.setLegs () l).placeAt z)).sum
      else 0 := by
  classical
  have hnum : (struts z x hzx n).numLegs x = n :=
    (congrArg List.length (struts_legs_right z x hzx n)).trans
      ((List.length_map _).trans List.length_finRange)
  unfold diffOp
  rw [map_sum]
  by_cases hn : n = Fintype.card C.L
  · rw [if_pos hn, List.sum_map_permutations_eq_sum_equiv (C.legs_nodup ()) C.mem_legs_unit
      (C.numLegs_unit.trans hn.symm)]
    refine Eq.trans (Eq.symm ?_) (Fintype.sum_bijective Equiv.symm Equiv.symm_bijective
      (fun β : C.L ≃ Fin n =>
        TangleSpace.of k κ ((C.setLegs () (List.ofFn β.symm)).placeAt z)) _ fun β => rfl)
    refine Fintype.sum_of_injective (fun β : C.L ≃ Fin n => C.strutEmb z x hzx β)
      (C.strutEmb_injective z x hzx) _ _ (fun φ hφ => ?_) fun β => ?_
    · split_ifs with h
      · obtain ⟨β, hβ⟩ := C.exists_strutEmb_eq z x hzx hn.symm φ h.1
        exact absurd ⟨β, hβ⟩ hφ
      · exact map_zero _
    · have hadm := C.glueAdmissible_strutEmb z x hzx β
      have hmem : ∀ l, C.strutEmb z x hzx β l ∈ (struts z x hzx n).legs x := fun l =>
        (struts_legs_right z x hzx n) ▸
          (List.mem_map.mpr ⟨β l, List.mem_finRange _, rfl⟩ :
            (Sum.inr (β l) : Fin n ⊕ Fin n) ∈ (List.finRange n).map Sum.inr)
      rw [dif_pos ⟨hmem, hadm⟩, TangleSpace.legFree_of, if_pos]
      · exact (TangleSpace.of_iso (C.iso_glueInto_strutEmb z x hzx β κ hadm)).symm
      · rw [numLegs, C.legs_glueInto_strutEmb_of_ne z x hzx β hadm (Ne.symm hzx)]
        rfl
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun φ _ => ?_
    split_ifs with h
    · rw [TangleSpace.legFree_of, if_neg]
      intro h0
      have h1 := numLegs_glueInto C (struts z x hzx n) φ x h.1 h.2
      rw [h0, hnum, zero_add] at h1
      exact hn h1.symm
    · exact map_zero _

end TangleDiagram

end Jacobi
