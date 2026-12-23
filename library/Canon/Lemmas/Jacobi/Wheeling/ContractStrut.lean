import Canon.Lemmas.Jacobi.Wheeling.Contract
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.Jacobi.Wheeling.RecolourAll

/-!
# Contracting struts with a diagram

Let `n` struts run from a site `z` to a colour `y`, and let `U` be a diagram without legs at
`y` and at `z`. Joining the ends of the struts at `y` to the legs of `U` of a colour `t` gives,
when `U` has exactly `n` legs of colour `t`, the diagram `U` with these legs moved to the site
`z` in some order, and each order arises from `n!` ways of joining, one for each numbering of
the joining edges. Hence the contraction of `y` with `t` takes the struts followed by `U` to the
sum of all orderings along `z` of the legs of `U` of colour `t`.

## Main statements

* `Jacobi.TangleDiagram.iso_glueInto_contractEmb`: the joined diagram.
* `Jacobi.TangleSpace.contract_of_struts_stack`: the sum of all orderings.
-/

/-- The sum of a function over the orderings of a list without repetition is its sum over the
numberings of the entries of the list. -/
theorem List.sum_map_permutations_eq_sum_equiv_subtype {α M : Type*} [AddCommMonoid M]
    [DecidableEq α] {l₀ : List α} (hnd : l₀.Nodup) {n : ℕ} (hn : l₀.length = n)
    (F : List α → M) :
    (l₀.permutations.map F).sum
      = ∑ β : Fin n ≃ {a : α // a ∈ l₀}, F (List.ofFn fun j => (β j).1) := by
  have h := List.sum_map_permutations_eq_sum_equiv (α := {a : α // a ∈ l₀}) (l₀ := l₀.attach)
    (List.nodup_attach.mpr hnd) (fun a => List.mem_attach l₀ a)
    (List.length_attach.trans hn) (fun l => F (l.map Subtype.val))
  have h2 : l₀.permutations = l₀.attach.permutations.map (List.map Subtype.val) := by
    rw [List.map_permutations, List.attach_map_subtype_val]
  rw [h2, List.map_map]
  refine h.trans (Finset.sum_congr rfl fun β _ => ?_)
  rw [List.map_ofFn]
  rfl

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

/-- The legs of a stacked diagram at a site: those of the first factor, then those of the
second. -/
theorem stack_legs_eq {S : Type} (D E : TangleDiagram S) (u : S) :
    (D.stack E).legs u = (D.legs u).map (Sum.inl : D.L → (D.stack E).L)
      ++ (E.legs u).map (Sum.inr : E.L → (D.stack E).L) :=
  rfl

variable {S : Type} [DecidableEq S] (U : TangleDiagram S) (z y t : S) (hzy : z ≠ y) {n : ℕ}
  (σ : Equiv.Perm (Fin n)) (β : Fin n ≃ {l : U.L // l ∈ U.legs t})

/-- The way of joining the ends of `n` struts at their second site to the legs of colour `t` of
a diagram `U` placed after them, by `n` numbered edges, that a permutation `σ` and a numbering
`β` of the legs give: the edge `i` joins the end of the strut `σ i` to the leg `β (σ i)`. -/
def contractEmb : (openStruts n).L ↪ ((struts z y hzy n).stack U).L where
  toFun := Sum.elim (fun i => Sum.inl (Sum.inr (σ i))) (fun i => Sum.inr (β (σ i)).1)
  inj' := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (σ.injective (Sum.inr_injective (Sum.inl_injective h)))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr
        (σ.injective (β.injective (Subtype.ext (Sum.inr_injective h))))

/-- The first end of a joining edge is glued to the end of its strut. -/
theorem matching_contractEmb_inl_inl (i : Fin n) :
    matching (U.contractEmb z y t hzy σ β) (Sum.inl (Sum.inl i))
      = Sum.inr (Sum.inl (Sum.inr (σ i))) :=
  rfl

/-- The second end of a joining edge is glued to its leg. -/
theorem matching_contractEmb_inl_inr (i : Fin n) :
    matching (U.contractEmb z y t hzy σ β) (Sum.inl (Sum.inr i))
      = Sum.inr (Sum.inr (β (σ i)).1) :=
  rfl

/-- The ends of the struts at the first site are not glued. -/
theorem matching_contractEmb_inr_inl_inl (j : Fin n) :
    matching (U.contractEmb z y t hzy σ β) (Sum.inr (Sum.inl (Sum.inl j)))
      = Sum.inr (Sum.inl (Sum.inl j)) :=
  matching_inr_of_not_exists _ (by
    rintro ⟨i | i, hl⟩
    · exact Sum.inr_ne_inl (Sum.inl_injective hl)
    · exact Sum.inr_ne_inl hl)

/-- The end of a strut at the second site is glued to the first end of its joining edge. -/
theorem matching_contractEmb_inr_inl_inr (j : Fin n) :
    matching (U.contractEmb z y t hzy σ β) (Sum.inr (Sum.inl (Sum.inr j)))
      = Sum.inl (Sum.inl (σ.symm j)) := by
  have h := matching_inr_apply (U.contractEmb z y t hzy σ β) (Sum.inl (σ.symm j))
  have h2 : U.contractEmb z y t hzy σ β (Sum.inl (σ.symm j)) = Sum.inl (Sum.inr j) :=
    congrArg (fun i => Sum.inl (Sum.inr i)) (σ.apply_symm_apply j)
  rwa [h2] at h

/-- A leg of colour `t` is glued to the second end of its joining edge. -/
theorem matching_contractEmb_inr_inr_of_mem {l : U.L} (hl : l ∈ U.legs t) :
    matching (U.contractEmb z y t hzy σ β) (Sum.inr (Sum.inr l))
      = Sum.inl (Sum.inr (σ.symm (β.symm ⟨l, hl⟩))) := by
  have h := matching_inr_apply (U.contractEmb z y t hzy σ β)
    (Sum.inr (σ.symm (β.symm ⟨l, hl⟩)))
  have h2 : U.contractEmb z y t hzy σ β (Sum.inr (σ.symm (β.symm ⟨l, hl⟩))) = Sum.inr l := by
    change Sum.inr (β (σ (σ.symm (β.symm ⟨l, hl⟩)))).1 = _
    rw [σ.apply_symm_apply, β.apply_symm_apply]
  rwa [h2] at h

/-- The legs of the other colours are not glued. -/
theorem matching_contractEmb_inr_inr_of_notMem {l : U.L} (hl : l ∉ U.legs t) :
    matching (U.contractEmb z y t hzy σ β) (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inr l) :=
  matching_inr_of_not_exists _ (by
    rintro ⟨i | i, hi⟩
    · exact Sum.inl_ne_inr hi
    · exact hl ((Sum.inr_injective hi) ▸ (β (σ i)).2))

/-- The end of the strut `j` at the first site, as a leg that stays after the joining. -/
def contractLegLeft (j : Fin n) :
    {x : (openStruts n).L ⊕ ((struts z y hzy n).stack U).L //
      matching (U.contractEmb z y t hzy σ β) x = x} :=
  ⟨Sum.inr (Sum.inl (Sum.inl j)), U.matching_contractEmb_inr_inl_inl z y t hzy σ β j⟩

/-- A leg of `U` of another colour, as a leg that stays after the joining. -/
def contractLegRight (l : U.L) (hl : l ∉ U.legs t) :
    {x : (openStruts n).L ⊕ ((struts z y hzy n).stack U).L //
      matching (U.contractEmb z y t hzy σ β) x = x} :=
  ⟨Sum.inr (Sum.inr l), U.matching_contractEmb_inr_inr_of_notMem z y t hzy σ β hl⟩

/-- The legs that stay after the joining, as the legs of `U`: a leg of colour `t` corresponds
to the end at the first site of the strut it is joined to, and the other legs stay. -/
def contractLegEquiv :
    U.L ≃ {x : (openStruts n).L ⊕ ((struts z y hzy n).stack U).L //
      matching (U.contractEmb z y t hzy σ β) x = x} :=
  Equiv.ofBijective (fun l => if hl : l ∈ U.legs t then
      U.contractLegLeft z y t hzy σ β (β.symm ⟨l, hl⟩)
    else U.contractLegRight z y t hzy σ β l hl) (by
    constructor
    · intro a b h
      by_cases ha : a ∈ U.legs t <;> by_cases hb : b ∈ U.legs t
      · simp only [dif_pos ha, dif_pos hb] at h
        have h1 : β.symm ⟨a, ha⟩ = β.symm ⟨b, hb⟩ :=
          Sum.inl_injective (Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h)))
        exact congrArg Subtype.val (β.symm.injective h1)
      · simp only [dif_pos ha, dif_neg hb] at h
        exact absurd (Sum.inr_injective (congrArg Subtype.val h)) Sum.inl_ne_inr
      · simp only [dif_neg ha, dif_pos hb] at h
        exact absurd (Sum.inr_injective (congrArg Subtype.val h)) Sum.inr_ne_inl
      · simp only [dif_neg ha, dif_neg hb] at h
        exact Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h))
    · rintro ⟨(i | i) | (j | j) | l, hx⟩
      · exact absurd hx (by rw [matching_contractEmb_inl_inl]; exact Sum.inr_ne_inl)
      · exact absurd hx (by rw [matching_contractEmb_inl_inr]; exact Sum.inr_ne_inl)
      · refine ⟨(β j).1, (dif_pos (β j).2).trans ?_⟩
        exact Subtype.ext (congrArg
          (fun i => (Sum.inr (Sum.inl (Sum.inl i)) :
            (openStruts n).L ⊕ ((struts z y hzy n).stack U).L))
          (β.symm_apply_apply j))
      · exact absurd hx (by rw [matching_contractEmb_inr_inl_inr]; exact Sum.inl_ne_inr)
      · by_cases hl : l ∈ U.legs t
        · exact absurd hx (by
            rw [U.matching_contractEmb_inr_inr_of_mem z y t hzy σ β hl]
            exact Sum.inl_ne_inr)
        · exact ⟨l, dif_neg hl⟩)

/-- The leg that corresponds to a leg of colour `t`. -/
theorem contractLegEquiv_of_mem {l : U.L} (hl : l ∈ U.legs t) :
    U.contractLegEquiv z y t hzy σ β l = U.contractLegLeft z y t hzy σ β (β.symm ⟨l, hl⟩) :=
  dif_pos hl

/-- The leg that corresponds to a leg of another colour. -/
theorem contractLegEquiv_of_notMem {l : U.L} (hl : l ∉ U.legs t) :
    U.contractLegEquiv z y t hzy σ β l = U.contractLegRight z y t hzy σ β l hl :=
  dif_neg hl

/-- The vertices of the joined diagram are those of `U`. -/
def contractVertexEquiv (n : ℕ) :
    U.V ≃ (openStruts n).V ⊕ ((struts z y hzy n).stack U).V :=
  (Equiv.emptySum Empty U.V).symm.trans (Equiv.emptySum Empty (Empty ⊕ U.V)).symm

/-- In the disjoint union of the joining edges, the struts and `U`, a half-edge of `U`, read
among the half-edges that stay after the joining, is joined to the same half-edge of `U`: a leg
of colour `t` is joined to the far end of its strut. -/
theorem reach_contractLegEquiv (a : HalfEdge U.V U.L) :
    ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).Reach
      (matching (U.contractEmb z y t hzy σ β))
      (glueIncl (matching (U.contractEmb z y t hzy σ β))
        (halfEdgeEquiv (U.contractVertexEquiv z y hzy n) (U.contractLegEquiv z y t hzy σ β) a))
      (sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V (openStruts n).L
        ((struts z y hzy n).stack U).L
        (Sum.inr (sumEquiv (struts z y hzy n).V U.V (struts z y hzy n).L U.L (Sum.inr a)))) := by
  rcases a with ⟨v, i⟩ | l
  · exact Reach.refl _ _ _
  · by_cases hl : l ∈ U.legs t
    · have h0 : halfEdgeEquiv (U.contractVertexEquiv z y hzy n)
          (U.contractLegEquiv z y t hzy σ β) (Sum.inr l)
          = Sum.inr (U.contractLegLeft z y t hzy σ β (β.symm ⟨l, hl⟩)) :=
        congrArg Sum.inr (U.contractLegEquiv_of_mem z y t hzy σ β hl)
      rw [h0]
      have h1 : ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).pair
          (Sum.inr (Sum.inr (Sum.inl (Sum.inl (β.symm ⟨l, hl⟩)))))
          = Sum.inr (Sum.inr (Sum.inl (Sum.inr (β.symm ⟨l, hl⟩)))) :=
        (sum_pair_inr (openStruts n).graph ((struts z y hzy n).stack U).graph
          (Sum.inr (Sum.inl (Sum.inl (β.symm ⟨l, hl⟩))))).trans
          (congrArg (fun x => sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V
            (openStruts n).L ((struts z y hzy n).stack U).L (Sum.inr x))
            (stack_pair_inl (struts z y hzy n) U (Sum.inr (Sum.inl (β.symm ⟨l, hl⟩)))))
      have h2 : legMap (V := (openStruts n).V ⊕ ((struts z y hzy n).stack U).V)
          (matching (U.contractEmb z y t hzy σ β))
          (Sum.inr (Sum.inr (Sum.inl (Sum.inr (β.symm ⟨l, hl⟩)))))
          = Sum.inr (Sum.inl (Sum.inl (σ.symm (β.symm ⟨l, hl⟩)))) := by
        rw [legMap_inr, matching_contractEmb_inr_inl_inr]
        rfl
      have h3 : ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).pair
          (Sum.inr (Sum.inl (Sum.inl (σ.symm (β.symm ⟨l, hl⟩)))))
          = Sum.inr (Sum.inl (Sum.inr (σ.symm (β.symm ⟨l, hl⟩)))) :=
        sum_pair_inl (openStruts n).graph ((struts z y hzy n).stack U).graph
          (Sum.inr (Sum.inl (σ.symm (β.symm ⟨l, hl⟩))))
      have h4 : legMap (V := (openStruts n).V ⊕ ((struts z y hzy n).stack U).V)
          (matching (U.contractEmb z y t hzy σ β))
          (Sum.inr (Sum.inl (Sum.inr (σ.symm (β.symm ⟨l, hl⟩)))))
          = Sum.inr (Sum.inr (Sum.inr l)) := by
        rw [legMap_inr, matching_contractEmb_inl_inr, σ.apply_symm_apply, β.apply_symm_apply]
        rfl
      have s1 := reach_pair ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
        (matching (U.contractEmb z y t hzy σ β))
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl (β.symm ⟨l, hl⟩)))))
      rw [h1] at s1
      have s2 := reach_legMap ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
        (matching (U.contractEmb z y t hzy σ β))
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr (β.symm ⟨l, hl⟩)))))
      rw [h2] at s2
      have s3 := reach_pair ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
        (matching (U.contractEmb z y t hzy σ β))
        (Sum.inr (Sum.inl (Sum.inl (σ.symm (β.symm ⟨l, hl⟩)))))
      rw [h3] at s3
      have s4 := reach_legMap ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
        (matching (U.contractEmb z y t hzy σ β))
        (Sum.inr (Sum.inl (Sum.inr (σ.symm (β.symm ⟨l, hl⟩)))))
      rw [h4] at s4
      exact ((s1.trans s2).trans s3).trans s4
    · have h1 : halfEdgeEquiv (U.contractVertexEquiv z y hzy n)
          (U.contractLegEquiv z y t hzy σ β) (Sum.inr l)
          = Sum.inr (U.contractLegRight z y t hzy σ β l hl) :=
        congrArg Sum.inr (U.contractLegEquiv_of_notMem z y t hzy σ β hl)
      rw [h1]
      exact Reach.refl _ _ _

/-- The graph obtained by the joining is the graph of `U`, with each leg of colour `t` replaced
by the far end of its strut. -/
theorem glue_contractEmb
    (h : ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).GlueValid
      (matching (U.contractEmb z y t hzy σ β))) :
    ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).glue
        (matching (U.contractEmb z y t hzy σ β)) h
      = U.graph.map (halfEdgeEquiv (U.contractVertexEquiv z y hzy n)
          (U.contractLegEquiv z y t hzy σ β)) := by
  have hm := matching_matching (U.contractEmb z y t hzy σ β)
  refine glue_eq_map_of_reach _ hm h U.graph _ fun a => ?_
  refine (U.reach_contractLegEquiv z y t hzy σ β a).trans (Reach.trans ?_
    ((U.reach_contractLegEquiv z y t hzy σ β (U.graph.pair a)).symm hm))
  have h1 := reach_pair ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
    (matching (U.contractEmb z y t hzy σ β))
    (sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V (openStruts n).L
      ((struts z y hzy n).stack U).L
      (Sum.inr (sumEquiv (struts z y hzy n).V U.V (struts z y hzy n).L U.L (Sum.inr a))))
  have e : ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).pair
      (sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V (openStruts n).L
        ((struts z y hzy n).stack U).L
        (Sum.inr (sumEquiv (struts z y hzy n).V U.V (struts z y hzy n).L U.L (Sum.inr a))))
      = sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V (openStruts n).L
        ((struts z y hzy n).stack U).L
        (Sum.inr (sumEquiv (struts z y hzy n).V U.V (struts z y hzy n).L U.L
          (Sum.inr (U.graph.pair a)))) :=
    (sum_pair_inr (openStruts n).graph ((struts z y hzy n).stack U).graph _).trans
      (congrArg (fun x => sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V
        (openStruts n).L ((struts z y hzy n).stack U).L (Sum.inr x))
        (stack_pair_inr (struts z y hzy n) U a))
  rwa [e] at h1

/-- The end of a strut at the second site is joined to its end at the first site. -/
theorem reach_contractEmb_strut (j : Fin n) :
    ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).Reach
      (matching (U.contractEmb z y t hzy σ β))
      (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) (Sum.inr (Sum.inr (Sum.inl (Sum.inl j)))) := by
  have h1 : ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).pair
      (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
      = Sum.inr (Sum.inr (Sum.inl (Sum.inl j))) :=
    (sum_pair_inr (openStruts n).graph ((struts z y hzy n).stack U).graph
      (Sum.inr (Sum.inl (Sum.inr j)))).trans
      (congrArg (fun x => sumEquiv (openStruts n).V ((struts z y hzy n).stack U).V
        (openStruts n).L ((struts z y hzy n).stack U).L (Sum.inr x))
        (stack_pair_inl (struts z y hzy n) U (Sum.inr (Sum.inr j))))
  have s1 := reach_pair ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
    (matching (U.contractEmb z y t hzy σ β)) (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
  rwa [h1] at s1

/-- The joining of the struts to the legs of colour `t` of `U` along a permutation and a
numbering is admissible. -/
theorem glueAdmissible_contractEmb :
    (openStruts n).GlueAdmissible ((struts z y hzy n).stack U)
      (U.contractEmb z y t hzy σ β) := by
  have hm := matching_matching (U.contractEmb z y t hzy σ β)
  have hv := ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).glueValid_of_involutive
    hm
  have hfix : ∀ j : Fin n, legMap (V := (openStruts n).V ⊕ ((struts z y hzy n).stack U).V)
      (matching (U.contractEmb z y t hzy σ β)) (Sum.inr (Sum.inr (Sum.inl (Sum.inl j))))
      = Sum.inr (Sum.inr (Sum.inl (Sum.inl j))) := fun j =>
    congrArg Sum.inr (U.matching_contractEmb_inr_inl_inl z y t hzy σ β j)
  have hfirst : ∀ i : Fin n,
      ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).Reach
        (matching (U.contractEmb z y t hzy σ β))
        (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inr (Sum.inr (Sum.inl (Sum.inl (σ i))))) := by
    intro i
    have s1 := reach_legMap ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
      (matching (U.contractEmb z y t hzy σ β)) (Sum.inr (Sum.inl (Sum.inl i)))
    exact s1.trans (U.reach_contractEmb_strut z y t hzy σ β (σ i))
  refine ⟨hv, ?_, ?_⟩
  · refine (glueProper_iff_reach _ hm).mpr ?_
    rintro ((i | i) | (j | j) | l)
    · exact ⟨_, hfix (σ i), hfirst i⟩
    · refine ⟨_, hfix (σ i), Reach.trans ?_ (hfirst i)⟩
      have s1 := reach_pair ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph)
        (matching (U.contractEmb z y t hzy σ β)) (Sum.inr (Sum.inl (Sum.inr i)))
      have h1 : ((openStruts n).graph.sum ((struts z y hzy n).stack U).graph).pair
          (Sum.inr (Sum.inl (Sum.inr i))) = Sum.inr (Sum.inl (Sum.inl i)) :=
        sum_pair_inl (openStruts n).graph ((struts z y hzy n).stack U).graph
          (Sum.inr (Sum.inr i))
      rwa [h1] at s1
    · exact ⟨_, hfix j, Reach.refl _ _ _⟩
    · exact ⟨_, hfix j, U.reach_contractEmb_strut z y t hzy σ β j⟩
    · exact ⟨_, legMap_glueIncl _ _,
        (U.reach_contractLegEquiv z y t hzy σ β (Sum.inr l)).symm hm⟩
  · rw [U.glue_contractEmb z y t hzy σ β hv]
    exact (forall_exists_linked_map_iff U.graph _ _).mpr U.linked_leg

/-- The diagram `U` with its legs of the colour `t` moved to the site `z`, after the legs
already there, and the legs at `z` then listed in the order `l`; the graph and the other sites
are unchanged. It is used for a site `z` without legs of `U` and a reordering `l` of the legs
of colour `t`: then the legs at `z` are the legs of colour `t`, in the order `l`. -/
def moveLegs (U : TangleDiagram S) (t z : S) (l : List U.L) : TangleDiagram S :=
  (U.recolour t z Finset.univ).setLegs z l

/-- The legs of the moved diagram at the site they are moved to. -/
theorem moveLegs_legs_self (U : TangleDiagram S) {t z : S} (htz : t ≠ z) (hUz : U.legs z = [])
    {l : List U.L} (hl : l.Perm (U.legs t)) : (U.moveLegs t z l).legs z = l := by
  have hperm : l.Perm ((U.recolour t z Finset.univ).legs z) := by
    have h := U.recolourLegs_univ t z z
    rw [if_neg (Ne.symm htz), if_pos rfl, hUz, List.nil_append] at h
    exact hl.trans (List.Perm.of_eq h.symm)
  exact setLegs_legs_self _ hperm

/-- The legs of the moved diagram at another site: none at the colour `t`. -/
theorem moveLegs_legs_of_ne (U : TangleDiagram S) (t : S) {z u : S} (hu : u ≠ z)
    (l : List U.L) : (U.moveLegs t z l).legs u = if u = t then [] else U.legs u := by
  have h := U.recolourLegs_univ t z u
  rw [if_neg hu, List.append_nil] at h
  exact (setLegs_legs_of_ne _ _ hu).trans h

/-- A numbering of the legs of colour `t` lists them all. -/
theorem ofFn_val_perm_legs {S : Type} (U : TangleDiagram S) (t : S) {n : ℕ}
    (β : Fin n ≃ {l : U.L // l ∈ U.legs t}) : (List.ofFn fun j => (β j).1).Perm (U.legs t) := by
  refine (List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr fun a b h => β.injective (Subtype.ext h)) (U.legs_nodup t)).mpr
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact (β j).2
  · rw [List.mem_ofFn]
    exact ⟨β.symm ⟨a, ha⟩, by rw [β.apply_symm_apply]⟩

/-- The legs that stay at the first site of the struts after the joining are the ends of all
struts, in their order, when `U` has no legs there. -/
theorem legs_glueInto_contractEmb_left (hUz : U.legs z = [])
    (h : (openStruts n).GlueAdmissible ((struts z y hzy n).stack U)
      (U.contractEmb z y t hzy σ β)) :
    ((openStruts n).glueInto ((struts z y hzy n).stack U) (U.contractEmb z y t hzy σ β) h).legs z
      = (List.finRange n).map (U.contractLegLeft z y t hzy σ β) := by
  have e : ((struts z y hzy n).stack U).legs z
      = (List.finRange n).map fun i => Sum.inl (Sum.inl i) := by
    rw [stack_legs_eq, hUz, List.map_nil, List.append_nil]
    exact (congrArg (List.map Sum.inl) (struts_legs_left z y hzy n)).trans List.map_map
  have h1 : ∀ F : ((struts z y hzy n).stack U).L → Option
      {x : (openStruts n).L ⊕ ((struts z y hzy n).stack U).L //
        matching (U.contractEmb z y t hzy σ β) x = x},
      (((struts z y hzy n).stack U).legs z).filterMap F
        = (List.finRange n).filterMap fun i => F (Sum.inl (Sum.inl i)) :=
    fun F => (congrArg (List.filterMap F) e).trans List.filterMap_map
  refine (h1 _).trans (List.filterMap_eq_map_iff_forall_eq_some.mpr fun i _ => ?_)
  exact dif_pos (U.matching_contractEmb_inr_inl_inl z y t hzy σ β i)

/-- The legs that stay at another site after the joining are the legs of `U` there, and none
at the colour `t`. -/
theorem legs_glueInto_contractEmb_of_ne (hUy : U.legs y = [])
    (h : (openStruts n).GlueAdmissible ((struts z y hzy n).stack U)
      (U.contractEmb z y t hzy σ β)) {u : S} (hu : u ≠ z) :
    ((openStruts n).glueInto ((struts z y hzy n).stack U) (U.contractEmb z y t hzy σ β) h).legs u
      = (if u = t then [] else U.legs u).map (U.contractLegEquiv z y t hzy σ β) := by
  have hsplit : ∀ F : ((struts z y hzy n).stack U).L → Option
      {x : (openStruts n).L ⊕ ((struts z y hzy n).stack U).L //
        matching (U.contractEmb z y t hzy σ β) x = x},
      (((struts z y hzy n).stack U).legs u).filterMap F
        = (((struts z y hzy n).legs u).map
            (Sum.inl : (struts z y hzy n).L → ((struts z y hzy n).stack U).L)).filterMap F
          ++ (U.legs u).filterMap fun l => F (Sum.inr l) :=
    fun F => (congrArg (List.filterMap F) (stack_legs_eq (struts z y hzy n) U u)).trans
      (List.filterMap_append.trans (congrArg (_ ++ ·) List.filterMap_map))
  refine (hsplit _).trans ?_
  have hleft : (((struts z y hzy n).legs u).map
      (Sum.inl : (struts z y hzy n).L → ((struts z y hzy n).stack U).L)).filterMap
      (fun l => if hl : matching (U.contractEmb z y t hzy σ β) (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : {x : (openStruts n).L ⊕ ((struts z y hzy n).stack U).L //
          matching (U.contractEmb z y t hzy σ β) x = x}) else none) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    by_cases huy : u = y
    · subst huy
      have hb' : b ∈ (List.finRange n).map (Sum.inr : Fin n → Fin n ⊕ Fin n) :=
        (struts_legs_right z u hzy n) ▸ hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb'
      exact dif_neg (by
        have h1 := U.matching_contractEmb_inr_inl_inr z u t hzy σ β j
        intro h2
        exact Sum.inl_ne_inr (h1.symm.trans h2))
    · have hb' : b ∈ ([] : List (Fin n ⊕ Fin n)) := (struts_legs_of_ne z y hzy n hu huy) ▸ hb
      exact absurd hb' List.not_mem_nil
  rw [hleft, List.nil_append]
  by_cases hut : u = t
  · subst hut
    rw [if_pos rfl, List.map_nil]
    refine List.filterMap_eq_nil_iff.mpr fun l hl => ?_
    exact dif_neg (by
      have h1 := U.matching_contractEmb_inr_inr_of_mem z y u hzy σ β hl
      intro h2
      exact Sum.inl_ne_inr (h1.symm.trans h2))
  · rw [if_neg hut]
    refine List.filterMap_eq_map_iff_forall_eq_some.mpr fun l hl => ?_
    have hlt : l ∉ U.legs t := fun h' => U.legs_disjoint u t hut hl h'
    refine (dif_pos (U.matching_contractEmb_inr_inr_of_notMem z y t hzy σ β hlt)).trans ?_
    rw [U.contractLegEquiv_of_notMem z y t hzy σ β hlt]
    rfl

/-- Joining the struts to the legs of colour `t` of `U` along a permutation `σ` and a numbering
`β` gives the diagram `U` with these legs moved to the first site of the struts, the leg
numbered `j` at the place `j`. -/
theorem iso_glueInto_contractEmb (κ : S → SiteKind) (htz : t ≠ z) (hUy : U.legs y = [])
    (hUz : U.legs z = [])
    (h : (openStruts n).GlueAdmissible ((struts z y hzy n).stack U)
      (U.contractEmb z y t hzy σ β)) :
    Iso κ (U.moveLegs t z (List.ofFn fun j => (β j).1))
      ((openStruts n).glueInto ((struts z y hzy n).stack U) (U.contractEmb z y t hzy σ β) h) := by
  refine ⟨U.contractVertexEquiv z y hzy n, U.contractLegEquiv z y t hzy σ β,
    U.glue_contractEmb z y t hzy σ β h.fst, fun u => SiteKind.SameLegs.of_eq _ ?_⟩
  by_cases hu : u = z
  · subst hu
    have hsrc : (U.moveLegs t u (List.ofFn fun j => (β j).1)).legs u
        = List.ofFn fun j => (β j).1 :=
      U.moveLegs_legs_self htz hUz (U.ofFn_val_perm_legs t β)
    refine (U.legs_glueInto_contractEmb_left u y t hzy σ β hUz h).trans
      (Eq.trans ?_ (congrArg (List.map (U.contractLegEquiv u y t hzy σ β)) hsrc).symm)
    rw [List.ofFn_eq_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    refine ((U.contractLegEquiv_of_mem u y t hzy σ β (β j).2).trans ?_).symm
    exact congrArg (U.contractLegLeft u y t hzy σ β) (β.symm_apply_apply j)
  · exact (U.legs_glueInto_contractEmb_of_ne z y t hzy σ β hUy h hu).trans
      (congrArg (List.map (U.contractLegEquiv z y t hzy σ β))
        (U.moveLegs_legs_of_ne t hu _)).symm

/-- Different pairs of a permutation and a numbering give different ways of joining. -/
theorem contractEmb_injective :
    Function.Injective fun p : Equiv.Perm (Fin n) × (Fin n ≃ {l : U.L // l ∈ U.legs t}) =>
      U.contractEmb z y t hzy p.1 p.2 := by
  rintro ⟨σ, β⟩ ⟨σ', β'⟩ h
  have h1 : σ = σ' := Equiv.ext fun i => by
    have h' := congrArg
      (fun φ : (openStruts n).L ↪ ((struts z y hzy n).stack U).L => φ (Sum.inl i)) h
    exact Sum.inr_injective (Sum.inl_injective h')
  subst h1
  have h2 : β = β' := Equiv.ext fun j => by
    have h' := congrArg
      (fun φ : (openStruts n).L ↪ ((struts z y hzy n).stack U).L => φ (Sum.inr (σ.symm j))) h
    have h'' : (β (σ (σ.symm j))).1 = (β' (σ (σ.symm j))).1 := Sum.inr_injective h'
    rw [σ.apply_symm_apply] at h''
    exact Subtype.ext h''
  rw [h2]

/-- When `U` has `n` legs of colour `t` and none at the second site of the struts, every way of
joining the `n` ends of the struts there to legs of colour `t` by `n` numbered edges comes from
a permutation and a numbering. -/
theorem exists_contractEmb_eq (htz : t ≠ z) (hty : t ≠ y) (hUy : U.legs y = [])
    (hn : U.numLegs t = n) (φ : (openStruts n).L ↪ ((struts z y hzy n).stack U).L)
    (hφ : ∀ l, φ l ∈ ((struts z y hzy n).stack U).legs
      ((Sum.elim (fun _ => y) fun _ => t : (openStruts n).L → S) l)) :
    ∃ (σ : Equiv.Perm (Fin n)) (β : Fin n ≃ {l : U.L // l ∈ U.legs t}),
      U.contractEmb z y t hzy σ β = φ := by
  have h1 : ∀ i : Fin n, ∃ j : Fin n, φ (Sum.inl i) = Sum.inl (Sum.inr j) := fun i => by
    have h : φ (Sum.inl i) ∈ ((struts z y hzy n).stack U).legs y := hφ (Sum.inl i)
    rw [stack_legs_eq, hUy, List.map_nil, List.append_nil] at h
    obtain ⟨b, hb, hb'⟩ := List.mem_map.mp h
    have hb2 : b ∈ (List.finRange n).map (Sum.inr : Fin n → Fin n ⊕ Fin n) :=
      (struts_legs_right z y hzy n) ▸ hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb2
    exact ⟨j, hb'.symm⟩
  have h2 : ∀ i : Fin n, ∃ l : {l : U.L // l ∈ U.legs t}, φ (Sum.inr i) = Sum.inr l.1 :=
    fun i => by
    have h : φ (Sum.inr i) ∈ ((struts z y hzy n).stack U).legs t := hφ (Sum.inr i)
    rw [stack_legs_eq, struts_legs_of_ne z y hzy n htz hty, List.map_nil, List.nil_append] at h
    obtain ⟨l, hl, hl'⟩ := List.mem_map.mp h
    exact ⟨⟨l, hl⟩, hl'.symm⟩
  choose s hs using h1
  choose τ hτ using h2
  have hsinj : Function.Injective s := fun a b h =>
    Sum.inl_injective (φ.injective (by rw [hs, hs, h]))
  have hτinj : Function.Injective τ := fun a b h =>
    Sum.inr_injective (φ.injective (by rw [hτ, hτ, h]))
  have hsbij : Function.Bijective s := Finite.injective_iff_bijective.mp hsinj
  have hcard : Fintype.card {l : U.L // l ∈ U.legs t} = n := by
    rw [Fintype.card_of_subtype (U.legs t).toFinset (fun l => List.mem_toFinset),
      List.toFinset_card_of_nodup (U.legs_nodup t)]
    exact hn
  have hτbij : Function.Bijective τ :=
    (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτinj, by rw [Fintype.card_fin, hcard]⟩
  refine ⟨Equiv.ofBijective s hsbij,
    (Equiv.ofBijective s hsbij).symm.trans (Equiv.ofBijective τ hτbij), ?_⟩
  refine DFunLike.ext _ _ ?_
  rintro (i | i)
  · exact (hs i).symm
  · change Sum.inr ((Equiv.ofBijective τ hτbij) ((Equiv.ofBijective s hsbij).symm
      ((Equiv.ofBijective s hsbij) i))).1 = φ (Sum.inr i)
    rw [Equiv.symm_apply_apply]
    exact (hτ i).symm

/-- **Joining struts to a diagram.** Let `n` struts run from the site `z` to the colour `y`, and
let `U` be a diagram without legs at `z` and `y`, with `n` legs of a third colour `t`. The sum
of all ways of joining the ends of the struts at `y` to the legs of colour `t` of `U` by `n`
numbered edges is `n!` times the sum, over all orderings of these legs, of the diagram `U` with
these legs moved to `z` in that order. -/
theorem strutSum_struts_stack (k : Type*) [CommRing k] (κ : S → SiteKind) (htz : t ≠ z)
    (hty : t ≠ y) (hUy : U.legs y = []) (hUz : U.legs z = []) (hn : U.numLegs t = n) :
    strutSum k κ y t n ((struts z y hzy n).stack U)
      = n.factorial • ((U.legs t).permutations.map fun l =>
          TangleSpace.of k κ (U.moveLegs t z l)).sum := by
  classical
  rw [List.sum_map_permutations_eq_sum_equiv_subtype (U.legs_nodup t) hn]
  have hcount : ∑ p : Equiv.Perm (Fin n) × (Fin n ≃ {l : U.L // l ∈ U.legs t}),
      TangleSpace.of k κ (U.moveLegs t z (List.ofFn fun j => (p.2 j).1))
      = n.factorial • ∑ β : Fin n ≃ {l : U.L // l ∈ U.legs t},
        TangleSpace.of k κ (U.moveLegs t z (List.ofFn fun j => (β j).1)) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_const (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (∑ β : Fin n ≃ {l : U.L // l ∈ U.legs t},
        TangleSpace.of k κ (U.moveLegs t z (List.ofFn fun j => (β j).1)))).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcount]
  unfold strutSum glueSum
  symm
  refine Fintype.sum_of_injective
    (fun p : Equiv.Perm (Fin n) × (Fin n ≃ {l : U.L // l ∈ U.legs t}) =>
      U.contractEmb z y t hzy p.1 p.2)
    (U.contractEmb_injective z y t hzy) _ _ (fun φ hφ => ?_) fun p => ?_
  · split_ifs with h
    · obtain ⟨σ, β, hσβ⟩ := U.exists_contractEmb_eq z y t hzy htz hty hUy hn φ h.1
      exact absurd ⟨(σ, β), hσβ⟩ hφ
    · rfl
  · have hadm := U.glueAdmissible_contractEmb z y t hzy p.1 p.2
    have hmem : ∀ l, U.contractEmb z y t hzy p.1 p.2 l ∈ ((struts z y hzy n).stack U).legs
        ((Sum.elim (fun _ => y) fun _ => t : (openStruts n).L → S) l) := by
      rintro (i | i)
      · change (Sum.inl (Sum.inr (p.1 i)) : ((struts z y hzy n).stack U).L)
          ∈ ((struts z y hzy n).stack U).legs y
        rw [stack_legs_eq]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨Sum.inr (p.1 i), ?_, rfl⟩)
        exact (struts_legs_right z y hzy n) ▸
          (List.mem_map.mpr ⟨p.1 i, List.mem_finRange _, rfl⟩ :
            (Sum.inr (p.1 i) : Fin n ⊕ Fin n) ∈ (List.finRange n).map Sum.inr)
      · change (Sum.inr (p.2 (p.1 i)).1 : ((struts z y hzy n).stack U).L)
          ∈ ((struts z y hzy n).stack U).legs t
        rw [stack_legs_eq]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, (p.2 (p.1 i)).2, rfl⟩)
    rw [dif_pos ⟨hmem, hadm⟩]
    exact (TangleSpace.of_iso
      (U.iso_glueInto_contractEmb z y t hzy p.1 p.2 κ htz hUy hUz hadm)).symm

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)

/-- **Contracting struts with a diagram.** Let `n` struts run from the site `z` to the plain
colour `y`, and let `U` be a diagram without legs at `z` and `y`. The contraction of `y` with a
third plain colour `t` takes the struts followed by `U` to the sum, over all orderings of the
legs of `U` of colour `t`, of the diagram `U` with these legs moved to `z` in that order, when
`U` has `n` such legs, and to zero otherwise. -/
theorem contract_of_struts_stack {z y t : S} (hzy : z ≠ y) (hy : κ y = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (htz : t ≠ z) (hty : t ≠ y) (U : TangleDiagram S)
    (hUy : U.legs y = []) (hUz : U.legs z = []) (n : ℕ) :
    contract κ y t hy ht (of k κ ((struts z y hzy n).stack U))
      = if U.numLegs t = n then
          ((U.legs t).permutations.map fun l => of k κ (U.moveLegs t z l)).sum
        else 0 := by
  have hny : ((struts z y hzy n).stack U).numLegs y = n := by
    have h1 : (struts z y hzy n).numLegs y = n :=
      (congrArg List.length (struts_legs_right z y hzy n)).trans
        ((List.length_map _).trans List.length_finRange)
    have h2 : U.numLegs y = 0 := congrArg List.length hUy
    rw [numLegs_stack_eq_add, Pi.add_apply, h1, h2, add_zero]
  have hnt : ((struts z y hzy n).stack U).numLegs t = U.numLegs t := by
    have h1 : (struts z y hzy n).numLegs t = 0 :=
      congrArg List.length (struts_legs_of_ne z y hzy n htz hty)
    rw [numLegs_stack_eq_add, Pi.add_apply, h1, zero_add]
  rw [contract_of, hny, hnt]
  by_cases hn : U.numLegs t = n
  · rw [if_pos hn, if_pos hn.symm, strutSum_struts_stack U z y t hzy k κ htz hty hUy hUz hn,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [if_neg hn, if_neg (fun h => hn h.symm)]

/-- Contracting struts with a diagram, in the stacking algebra: the contraction of `y` with `t`
takes the product of `n` struts from `z` to `y` with the class of a diagram `U` without legs at
`z` and `y` to the sum of the classes of `U` with its legs of colour `t` moved to `z` in all
orders when there are `n` of them, and to zero otherwise. -/
theorem contract_of_struts_mul_of
    [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {z y t : S}
    (hzy : z ≠ y) (hy : κ y = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk) (htz : t ≠ z)
    (hty : t ≠ y) (U : TangleDiagram S) (hUy : U.legs y = []) (hUz : U.legs z = []) (n : ℕ) :
    contract κ y t hy ht (of k κ (struts z y hzy n) * of k κ U)
      = if U.numLegs t = n then
          ((U.legs t).permutations.map fun l => of k κ (U.moveLegs t z l)).sum
        else 0 := by
  rw [of_mul_of]
  exact contract_of_struts_stack κ hzy hy ht htz hty U hUy hUz n

end TangleSpace

end Jacobi

end
