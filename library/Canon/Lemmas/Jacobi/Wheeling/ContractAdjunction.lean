import Canon.Lemmas.Jacobi.Wheeling.Adjunction
import Canon.Lemmas.Jacobi.Wheeling.Contract
import Canon.Lemmas.Jacobi.Wheeling.DoublingDiffOp
import Canon.Lemmas.Jacobi.Wheeling.Kernel
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The adjunction for the contraction of two colours

The contraction `Jacobi.TangleSpace.contract` of two plain colours `s` and `t` joins every leg
of colour `s` to a leg of colour `t` by an edge, in all possible ways. This file proves that it
turns the disjoint union with an open diagram at one of the two colours into the diagrammatic
differential operator at the other one:

* `Jacobi.TangleSpace.contract_union`: `Θ (c ⊔_s f) = Θ (∂^t_c f)`;
* `Jacobi.TangleSpace.contract_comm`: the contraction of `s` and `t` is that of `t` and `s`;
* `Jacobi.TangleSpace.contract_union_right`: `Θ (c ⊔_t f) = Θ (∂^s_c f)`;
* `Jacobi.TangleSpace.contract_colourHom_mul`, `Jacobi.TangleSpace.contract_colourHom_mul_right`:
  the same for the stacking product with the image of `c` under the colour map.

On diagrams: the `N` numbered struts that are glued to the disjoint union of an open diagram `W`
at `s` and a diagram `F` are glued first to `W`, which uses one strut for each leg of `W` and
turns `W` into an open diagram with the same legs, to be glued to `F` at `t`; the other struts
are then glued to the result.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type}

section strutEnd

variable (W : TangleDiagram Unit) {N n : ℕ} (j : W.L ↪ Fin N)
  (e : Fin n ≃ {i : Fin N // ∀ w, j w ≠ i})

/-- The way of gluing the legs of the open diagram `W` to first ends of `N` struts that an
injection `j` into the struts gives: the leg `w` is glued to the first end of the strut
`j w`. -/
def strutEndEmb : W.L ↪ (openStruts N).L where
  toFun w := (Sum.inl (j w) : Fin N ⊕ Fin N)
  inj' _ _ h := j.injective (Sum.inl_injective h)

/-- The matching glues the first end of the strut of a leg of `W` to this leg. -/
theorem matching_strutEndEmb_inr_inl (w : W.L) :
    matching (W.strutEndEmb j) (Sum.inr (Sum.inl (j w))) = Sum.inl w :=
  matching_inr_apply (W.strutEndEmb j) w

/-- The matching leaves the first ends of the struts without a leg of `W` alone. -/
theorem matching_strutEndEmb_inr_inl_of_forall {i : Fin N} (hi : ∀ w, j w ≠ i) :
    matching (W.strutEndEmb j) (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inl i) :=
  matching_inr_of_not_exists _ (by rintro ⟨w, hw⟩; exact hi w (Sum.inl_injective hw))

/-- The matching leaves the second ends of the struts alone. -/
theorem matching_strutEndEmb_inr_inr (i : Fin N) :
    matching (W.strutEndEmb j) (Sum.inr (Sum.inr i)) = Sum.inr (Sum.inr i) :=
  matching_inr_of_not_exists _ (by rintro ⟨w, hw⟩; exact Sum.inl_ne_inr hw)

/-- The legs that stay after the open diagram `W` is glued to first ends of `N` struts, for an
enumeration `e` of the struts without a leg of `W`: both ends of these struts, and the second
ends of the struts of the legs of `W`. -/
def strutEndLegEquiv :
    (openStruts n).L ⊕ W.L ≃
      {y : W.L ⊕ (openStruts N).L // matching (W.strutEndEmb j) y = y} :=
  Equiv.ofBijective
    (fun x => match x with
      | Sum.inl (Sum.inl i) =>
        ⟨Sum.inr (Sum.inl (e i).1), W.matching_strutEndEmb_inr_inl_of_forall j (e i).2⟩
      | Sum.inl (Sum.inr i) => ⟨Sum.inr (Sum.inr (e i).1), W.matching_strutEndEmb_inr_inr j _⟩
      | Sum.inr w => ⟨Sum.inr (Sum.inr (j w)), W.matching_strutEndEmb_inr_inr j _⟩)
    (by
      constructor
      · rintro ((a | a) | a) ((b | b) | b) h
        · have h1 := Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h))
          rw [e.injective (Subtype.ext h1)]
        · exact absurd (Sum.inr_injective (congrArg Subtype.val h)) Sum.inl_ne_inr
        · exact absurd (Sum.inr_injective (congrArg Subtype.val h)) Sum.inl_ne_inr
        · exact absurd (Sum.inr_injective (congrArg Subtype.val h)) Sum.inr_ne_inl
        · have h1 := Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h))
          rw [e.injective (Subtype.ext h1)]
        · have h1 := Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h))
          exact absurd h1.symm ((e a).2 b)
        · exact absurd (Sum.inr_injective (congrArg Subtype.val h)) Sum.inr_ne_inl
        · have h1 := Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h))
          exact absurd h1 ((e b).2 a)
        · have h1 := Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h))
          rw [j.injective h1]
      · rintro ⟨w | i | i, hy⟩
        · exact absurd hy Sum.inr_ne_inl
        · have hi : ∀ w, j w ≠ i := by
            intro w hw
            rw [← hw, matching_strutEndEmb_inr_inl] at hy
            exact Sum.inl_ne_inr hy
          refine ⟨Sum.inl (Sum.inl (e.symm ⟨i, hi⟩)), Subtype.ext ?_⟩
          change (Sum.inr (Sum.inl (e (e.symm ⟨i, hi⟩)).1) : W.L ⊕ (openStruts N).L) = _
          rw [e.apply_symm_apply]
        · by_cases hi : ∀ w, j w ≠ i
          · refine ⟨Sum.inl (Sum.inr (e.symm ⟨i, hi⟩)), Subtype.ext ?_⟩
            change (Sum.inr (Sum.inr (e (e.symm ⟨i, hi⟩)).1) : W.L ⊕ (openStruts N).L) = _
            rw [e.apply_symm_apply]
          · obtain ⟨w, hw⟩ := not_forall.mp hi
            obtain rfl := not_not.mp hw
            exact ⟨Sum.inr w, rfl⟩)

/-- In the disjoint union of `W` and the `N` struts, a half-edge of `W`, read among the
half-edges that stay after the gluing, is joined to the same half-edge of `W`: a leg of `W` is
joined to the second end of its strut. -/
theorem reach_strutEndLegEquiv (a : HalfEdge W.V W.L) :
    (W.graph.sum (openStruts N).graph).Reach (matching (W.strutEndEmb j))
      (glueIncl (matching (W.strutEndEmb j))
        (halfEdgeEquiv (Equiv.sumComm (openStruts n).V W.V) (W.strutEndLegEquiv j e)
          (sumEquiv (openStruts n).V W.V (openStruts n).L W.L (Sum.inr a))))
      (sumEquiv W.V (openStruts N).V W.L (openStruts N).L (Sum.inl a)) := by
  rcases a with ⟨v, i⟩ | w
  · exact Reach.refl _ _ _
  · have h1 : (W.graph.sum (openStruts N).graph).pair (Sum.inr (Sum.inr (Sum.inr (j w))))
        = Sum.inr (Sum.inr (Sum.inl (j w))) :=
      sum_pair_inr W.graph (openStruts N).graph (Sum.inr (Sum.inr (j w)))
    have h2 : legMap (V := W.V ⊕ (openStruts N).V) (matching (W.strutEndEmb j))
        (Sum.inr (Sum.inr (Sum.inl (j w)))) = Sum.inr (Sum.inl w) := by
      rw [legMap_inr, matching_strutEndEmb_inr_inl]
    have s1 := reach_pair (W.graph.sum (openStruts N).graph)
      (matching (W.strutEndEmb j)) (Sum.inr (Sum.inr (Sum.inr (j w))))
    rw [h1] at s1
    have s2 := reach_legMap (W.graph.sum (openStruts N).graph)
      (matching (W.strutEndEmb j)) (Sum.inr (Sum.inr (Sum.inl (j w))))
    rw [h2] at s2
    exact s1.trans s2

/-- The graph obtained by gluing the open diagram `W` to first ends of `N` struts is the graph
of the disjoint union of the struts without a leg of `W` and of `W`, each leg of `W` being
replaced by the second end of its strut. -/
theorem glue_strutEndEmb
    (h : (W.graph.sum (openStruts N).graph).GlueValid (matching (W.strutEndEmb j))) :
    (W.graph.sum (openStruts N).graph).glue (matching (W.strutEndEmb j)) h
      = ((openStruts n).graph.sum W.graph).map
          (halfEdgeEquiv (Equiv.sumComm (openStruts n).V W.V) (W.strutEndLegEquiv j e)) := by
  have hm := matching_matching (W.strutEndEmb j)
  refine glue_eq_map_of_reach _ hm h _ _ fun a => ?_
  obtain ⟨b, rfl⟩ := (sumEquiv (openStruts n).V W.V (openStruts n).L W.L).surjective a
  rcases b with (⟨v, _⟩ | i | i) | a
  · exact v.elim
  · rw [sum_pair_inl]
    have h1 : (W.graph.sum (openStruts N).graph).pair (Sum.inr (Sum.inr (Sum.inl (e i).1)))
        = Sum.inr (Sum.inr (Sum.inr (e i).1)) :=
      sum_pair_inr W.graph (openStruts N).graph (Sum.inr (Sum.inl (e i).1))
    have s1 := reach_pair (W.graph.sum (openStruts N).graph)
      (matching (W.strutEndEmb j)) (Sum.inr (Sum.inr (Sum.inl (e i).1)))
    rw [h1] at s1
    exact s1
  · rw [sum_pair_inl]
    have h1 : (W.graph.sum (openStruts N).graph).pair (Sum.inr (Sum.inr (Sum.inr (e i).1)))
        = Sum.inr (Sum.inr (Sum.inl (e i).1)) :=
      sum_pair_inr W.graph (openStruts N).graph (Sum.inr (Sum.inr (e i).1))
    have s1 := reach_pair (W.graph.sum (openStruts N).graph)
      (matching (W.strutEndEmb j)) (Sum.inr (Sum.inr (Sum.inr (e i).1)))
    rw [h1] at s1
    exact s1
  · rw [sum_pair_inr]
    refine (W.reach_strutEndLegEquiv j e a).trans (Reach.trans ?_
      ((W.reach_strutEndLegEquiv j e (W.graph.pair a)).symm hm))
    have h1 := reach_pair (W.graph.sum (openStruts N).graph) (matching (W.strutEndEmb j))
      (sumEquiv W.V (openStruts N).V W.L (openStruts N).L (Sum.inl a))
    rwa [sum_pair_inl] at h1

/-- An open diagram can be glued to first ends of struts along every injection of its legs
into the struts. -/
theorem glueAdmissible_strutEndEmb : W.GlueAdmissible (openStruts N) (W.strutEndEmb j) := by
  have hm := matching_matching (W.strutEndEmb j)
  have hv := (W.graph.sum (openStruts N).graph).glueValid_of_involutive hm
  refine ⟨hv, ?_, ?_⟩
  · refine (glueProper_iff_reach _ hm).mpr ?_
    rintro (w | i | i)
    · refine ⟨Sum.inr (Sum.inr (Sum.inr (j w))),
        congrArg Sum.inr (W.matching_strutEndEmb_inr_inr j (j w)), ?_⟩
      have h1 : (W.graph.sum (openStruts N).graph).pair (Sum.inr (Sum.inr (Sum.inl (j w))))
          = Sum.inr (Sum.inr (Sum.inr (j w))) :=
        sum_pair_inr W.graph (openStruts N).graph (Sum.inr (Sum.inl (j w)))
      have s1 := reach_legMap (W.graph.sum (openStruts N).graph)
        (matching (W.strutEndEmb j)) (Sum.inr (Sum.inl w))
      have s2 := reach_pair (W.graph.sum (openStruts N).graph)
        (matching (W.strutEndEmb j)) (Sum.inr (Sum.inr (Sum.inl (j w))))
      rw [h1] at s2
      exact s1.trans s2
    · refine ⟨Sum.inr (Sum.inr (Sum.inr i)),
        congrArg Sum.inr (W.matching_strutEndEmb_inr_inr j i), ?_⟩
      have h1 : (W.graph.sum (openStruts N).graph).pair (Sum.inr (Sum.inr (Sum.inl i)))
          = Sum.inr (Sum.inr (Sum.inr i)) :=
        sum_pair_inr W.graph (openStruts N).graph (Sum.inr (Sum.inl i))
      have s1 := reach_pair (W.graph.sum (openStruts N).graph)
        (matching (W.strutEndEmb j)) (Sum.inr (Sum.inr (Sum.inl i)))
      rwa [h1] at s1
    · exact ⟨Sum.inr (Sum.inr (Sum.inr i)),
        congrArg Sum.inr (W.matching_strutEndEmb_inr_inr j i), Reach.refl _ _ _⟩
  · obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ {i : Fin N // ∀ w, j w ≠ i}) :=
      ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
    rw [W.glue_strutEndEmb j e hv]
    exact (forall_exists_linked_map_iff ((openStruts n).graph.sum W.graph) _ _).mpr
      (unionAt () (openStruts n) W).linked_leg

end strutEnd

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

open Classical in
/-- The ways of gluing the disjoint union of two open diagrams that extend a given way `φ₂` of
gluing the second one add up to the ways of gluing the first one to the legs that stayed free,
when `φ₂` respects the sites and is admissible, and to zero otherwise. -/
theorem sum_glueInto_joinEmb (C₁ C₂ : TangleDiagram Unit) (A₁ : C₁.L → S) (A₂ : C₂.L → S)
    (D : TangleDiagram S) (φ₂ : C₂.L ↪ D.L) :
    ∑ φ₁ : C₁.L ↪ {x : C₂.L ⊕ D.L // matching φ₂ x = x},
        (if h : (∀ l, joinEmb φ₂ φ₁ l ∈ D.legs (Sum.elim A₁ A₂ l)) ∧
            (unionAt () C₁ C₂).GlueAdmissible D (joinEmb φ₂ φ₁) then
          TangleSpace.of k κ ((unionAt () C₁ C₂).glueInto D (joinEmb φ₂ φ₁) h.2)
        else 0)
      = if h : (∀ l, φ₂ l ∈ D.legs (A₂ l)) ∧ C₂.GlueAdmissible D φ₂ then
          C₁.glueSum k κ A₁ (C₂.glueInto D φ₂ h.2)
        else 0 := by
  by_cases h₂ : (∀ l, φ₂ l ∈ D.legs (A₂ l)) ∧ C₂.GlueAdmissible D φ₂
  · rw [dif_pos h₂]
    unfold glueSum
    refine Finset.sum_congr rfl fun φ₁ _ => ?_
    have hsite : (∀ l, joinEmb φ₂ φ₁ l ∈ D.legs (Sum.elim A₁ A₂ l))
        ↔ ∀ l, φ₁ l ∈ (C₂.glueInto D φ₂ h₂.2).legs (A₁ l) := by
      constructor
      · intro h l
        exact (mem_legs_glueInto_iff h₂.2 _ _).mpr (h (Sum.inl l))
      · rintro h (l | l)
        · exact (mem_legs_glueInto_iff h₂.2 _ _).mp (h l)
        · exact h₂.1 l
    exact dite_zero_congr (and_congr hsite (glueAdmissible_unionAt_iff φ₂ h₂.2 φ₁))
      fun h h' => TangleSpace.of_iso (k := k) (iso_glueInto_unionAt κ φ₂ h₂.2 φ₁ h.2 h'.2)
  · rw [dif_neg h₂]
    refine Finset.sum_eq_zero fun φ₁ _ => dif_neg ?_
    rintro ⟨hs, ha⟩
    exact h₂ ⟨fun l => hs (Sum.inr l), GlueAdmissible.of_unionAt ha⟩

/-- Gluing the disjoint union of two open diagrams, each leg at its site, is gluing the second
one and then the first one to legs that stayed free. -/
theorem glueSum_unionAt_left (C₁ C₂ : TangleDiagram Unit) (A₁ : C₁.L → S) (A₂ : C₂.L → S)
    (D : TangleDiagram S) :
    (unionAt () C₁ C₂).glueSum k κ (Sum.elim A₁ A₂) D
      = ∑ φ₂ : C₂.L ↪ D.L,
          if h : (∀ l, φ₂ l ∈ D.legs (A₂ l)) ∧ C₂.GlueAdmissible D φ₂ then
            C₁.glueSum k κ A₁ (C₂.glueInto D φ₂ h.2)
          else 0 := by
  conv_lhs => unfold glueSum
  refine (sum_joinEmb (L₁ := C₁.L) (L₂ := C₂.L) (M := D.L) _).trans ?_
  refine Finset.sum_congr rfl fun φ₂ _ => ?_
  rw [← sum_glueInto_joinEmb k κ C₁ C₂ A₁ A₂ D φ₂]
  exact Finset.sum_congr rfl fun φ₁ _ => dite_zero_congr Iff.rfl fun _ _ => rfl

/-- Gluing the open diagram obtained by gluing `W` to first ends of `N` struts, each remaining
end at its site, is gluing the disjoint union of the struts without a leg of `W` and of `W`,
with the legs of `W` at the site of the second ends. -/
theorem glueSum_glueInto_strutEndEmb (s t : S) (W : TangleDiagram Unit) {N n : ℕ}
    (j : W.L ↪ Fin N) (e : Fin n ≃ {i : Fin N // ∀ w, j w ≠ i})
    (h : W.GlueAdmissible (openStruts N) (W.strutEndEmb j)) (F : TangleDiagram S) :
    (W.glueInto (openStruts N) (W.strutEndEmb j) h).glueSum k κ
        (fun x => Sum.elim (fun _ => s) (fun _ => t) (freeLeg (W.strutEndEmb j) x)) F
      = (unionAt () (openStruts n) W).glueSum k κ
          (Sum.elim (Sum.elim (fun _ => s) fun _ => t) fun _ => t) F := by
  refine Eq.trans ?_ (glueSum_iso_left k κ (C := unionAt () (openStruts n) W)
    (C' := W.glueInto (openStruts N) (W.strutEndEmb j) h)
    (Equiv.sumComm (openStruts n).V W.V) (W.strutEndLegEquiv j e)
    (W.glue_strutEndEmb j e h.fst) _ F)
  refine congrArg (fun A => (W.glueInto (openStruts N) (W.strutEndEmb j) h).glueSum k κ A F)
    (funext fun x => ?_)
  obtain ⟨y, rfl⟩ := (W.strutEndLegEquiv j e).surjective x
  refine Eq.trans ?_ (congrArg (Sum.elim (Sum.elim (fun _ => s) fun _ => t) fun _ => t)
    ((W.strutEndLegEquiv j e).symm_apply_apply y).symm)
  rcases y with (i | i) | w <;> rfl

/-- The struts without a leg of `W` can be enumerated. -/
theorem exists_equiv_forall_ne (W : TangleDiagram Unit) {N n : ℕ}
    (hN : N = Fintype.card W.L + n) (j : W.L ↪ Fin N) :
    Nonempty (Fin n ≃ {i : Fin N // ∀ w, j w ≠ i}) := by
  have h1 : Fintype.card {i : Fin N // ¬ ∃ w, j w = i}
      = Fintype.card (Fin N) - Fintype.card {i : Fin N // ∃ w, j w = i} :=
    Fintype.card_subtype_compl _
  have h2 : Fintype.card {i : Fin N // ∃ w, j w = i} = Fintype.card W.L :=
    Fintype.card_eq.mpr ⟨(Equiv.ofInjective j j.injective).symm⟩
  have h3 : Fintype.card {i : Fin N // ∀ w, j w ≠ i}
      = Fintype.card {i : Fin N // ¬ ∃ w, j w = i} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_exists.symm)
  have h4 : Fintype.card {i : Fin N // ∀ w, j w ≠ i} = n := by
    rw [h3, h1, h2, Fintype.card_fin, hN]
    omega
  exact ⟨(Fintype.equivFinOfCardEq h4).symm⟩

/-- Exchanging the two ends of every strut: the struts glued with their first ends at `t` and
their second ends at `s` give the same sum as with first ends at `s` and second ends at `t`. -/
theorem strutSum_comm (s t : S) (n : ℕ) (D : TangleDiagram S) :
    strutSum k κ t s n D = strutSum k κ s t n D := by
  have hC : (openStruts n).graph = (openStruts n).graph.map
      (halfEdgeEquiv (Equiv.refl (openStruts n).V) (Equiv.sumComm (Fin n) (Fin n))) := by
    ext x
    rcases x with ⟨v, _⟩ | i | i
    · exact v.elim
    · rfl
    · rfl
  unfold strutSum
  refine Eq.trans ?_ (glueSum_iso_left k κ (C := openStruts n) (C' := openStruts n)
    (Equiv.refl _) (Equiv.sumComm (Fin n) (Fin n)) hC _ D)
  refine congrArg (fun A => (openStruts n).glueSum k κ A D) (funext ?_)
  rintro (i | i) <;> rfl

variable [DecidableEq S]

/-- Gluing an open diagram `E`, each leg at its site, into the disjoint union of an open diagram
`W` placed at `s` and a diagram `F`, when every way of gluing reaches all the legs of `W`: the
sum over the ways of gluing `W` into `E`, to legs whose site is `s`, of the sums over the ways of
gluing the result into `F`. -/
theorem glueSum_unionAt_right (E : TangleDiagram Unit) (A : E.L → S) (W : TangleDiagram Unit)
    (F : TangleDiagram S) (s : S)
    (h0 : ∀ φ : E.L ↪ W.L ⊕ F.L, (∀ l, φ l ∈ (unionAt s W F).legs (A l)) →
      ∀ w, ∃ l, φ l = Sum.inl w) :
    E.glueSum k κ A (unionAt s W F)
      = ∑ ψ : W.L ↪ E.L,
          if h : (∀ w, A (ψ w) = s) ∧ W.GlueAdmissible E ψ then
            (W.glueInto E ψ h.2).glueSum k κ (fun x => A (freeLeg ψ x)) F
          else 0 := by
  unfold glueSum
  refine (sum_chainEmb (L₂ := W.L) (L₃ := E.L) (L₄ := F.L) _ ?_).trans ?_
  · rintro φ ⟨w, hw⟩
    refine dif_neg fun h => ?_
    obtain ⟨l, hl⟩ := h0 φ h.1 w
    exact hw l hl
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    by_cases h₁ : (∀ w, A (ψ w) = s) ∧ W.GlueAdmissible E ψ
    · rw [dif_pos h₁]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hsite : (∀ l, chainEmb ψ χ l ∈ (unionAt s W F).legs (A l))
          ↔ ∀ x, χ x ∈ F.legs (A (freeLeg ψ x)) := by
        constructor
        · intro h x
          have h1 := h (freeLeg ψ x)
          rw [chainEmb_freeLeg] at h1
          exact (inr_mem_unionAt_legs s W F _ _).mp h1
        · intro h l
          by_cases hl : ∃ w, ψ w = l
          · obtain ⟨w, rfl⟩ := hl
            rw [chainEmb_apply]
            exact (inl_mem_unionAt_legs s W F w _).mpr (h₁.1 w)
          · have h1 : chainEmb ψ χ l
                = Sum.inr (χ ⟨Sum.inr l, matching_inr_of_not_exists ψ hl⟩) :=
              chainEmb_freeLeg ψ χ ⟨Sum.inr l, matching_inr_of_not_exists ψ hl⟩
            rw [h1]
            exact (inr_mem_unionAt_legs s W F _ _).mpr (h _)
      exact dite_zero_congr
        (and_congr hsite (glueAdmissible_chainEmb_iff s ψ h₁.2 χ))
        fun h h' => TangleSpace.of_iso (k := k) (iso_glueInto_chainEmb s κ ψ h₁.2 χ h.2 h'.2)
    · rw [dif_neg h₁]
      refine Finset.sum_eq_zero fun χ _ => dif_neg ?_
      rintro ⟨hsite, ha⟩
      refine h₁ ⟨fun w => ?_, GlueAdmissible.of_chainEmb s ha⟩
      have h1 : chainEmb ψ χ (ψ w) ∈ (unionAt s W F).legs (A (ψ w)) := hsite (ψ w)
      rw [chainEmb_apply] at h1
      exact (inl_mem_unionAt_legs s W F w _).mp h1

/-- The number of legs at `s` of the disjoint union of an open diagram, placed at `s`, and a
diagram. -/
theorem numLegs_unionAt_self (s : S) (W : TangleDiagram Unit) (F : TangleDiagram S) :
    (unionAt s W F).numLegs s = Fintype.card W.L + F.numLegs s := by
  change ((if s = s then (W.legs ()).map Sum.inl else []) ++ (F.legs s).map Sum.inr).length = _
  rw [if_pos rfl, List.length_append, List.length_map, List.length_map]
  exact congrArg (· + F.numLegs s) W.numLegs_unit

/-- The disjoint union with an open diagram placed at `s` keeps the number of legs at the other
sites. -/
theorem numLegs_unionAt_of_ne (s : S) (W : TangleDiagram Unit) (F : TangleDiagram S) {u : S}
    (hu : u ≠ s) : (unionAt s W F).numLegs u = F.numLegs u := by
  change ((if u = s then (W.legs ()).map Sum.inl else []) ++ (F.legs u).map Sum.inr).length = _
  rw [if_neg hu, List.nil_append, List.length_map]
  rfl

/-- When `N` struts are glued by their first ends to the `N` legs at `s` of the disjoint union
of an open diagram `W`, placed at `s`, and a diagram `F`, every leg of `W` is reached. -/
theorem exists_apply_eq_inl_of_forall_mem (s t : S) (W : TangleDiagram Unit)
    (F : TangleDiagram S) {N : ℕ} (hN : N = Fintype.card W.L + F.numLegs s)
    (φ : (openStruts N).L ↪ W.L ⊕ F.L)
    (hφ : ∀ l, φ l ∈ (unionAt s W F).legs (Sum.elim (fun _ => s) (fun _ => t) l)) (w : W.L) :
    ∃ l, φ l = Sum.inl w := by
  have hlen : ((unionAt s W F).legs s).length = N := (numLegs_unionAt_self s W F).trans hN.symm
  have hsub : (Finset.univ.image fun i : Fin N => φ (Sum.inl i))
      ⊆ ((unionAt s W F).legs s).toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hφ (Sum.inl i))
  have hcard : ((unionAt s W F).legs s).toFinset.card
      ≤ (Finset.univ.image fun i : Fin N => φ (Sum.inl i)).card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl_injective (φ.injective h)),
      Finset.card_univ, Fintype.card_fin,
      List.toFinset_card_of_nodup ((unionAt s W F).legs_nodup s), hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hw : (Sum.inl w : W.L ⊕ F.L) ∈ ((unionAt s W F).legs s).toFinset :=
    List.mem_toFinset.mpr ((inl_mem_unionAt_legs s W F w s).mpr rfl)
  rw [← heq] at hw
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hw
  exact ⟨Sum.inl i, hi⟩

/-- Joining `N` legs at `s` to `N` legs at `t` by numbered struts, in the disjoint union of an
open diagram `W` with `m` legs, placed at `s`, and a diagram `F` with `N - m` legs at `s`: each
of the ways of attaching the legs of `W` to struts gives the sum, over the ways of gluing `W` to
legs of `F` at `t`, of the ways of joining by the other `N - m` struts. -/
theorem strutSum_unionAt {s t : S} (hst : s ≠ t) (W : TangleDiagram Unit)
    (F : TangleDiagram S) {N n : ℕ} (hn : F.numLegs s = n) (hN : N = Fintype.card W.L + n) :
    strutSum k κ s t N (unionAt s W F)
      = N.descFactorial (Fintype.card W.L) • ∑ φ₂ : W.L ↪ F.L,
          if h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂ then
            strutSum k κ s t n (W.glueInto F φ₂ h.2)
          else 0 := by
  unfold strutSum
  rw [glueSum_unionAt_right k κ (openStruts N) _ W F s fun φ hφ w =>
    exists_apply_eq_inl_of_forall_mem s t W F (hN.trans (by rw [hn])) φ hφ w]
  have hinj : Function.Injective fun j : W.L ↪ Fin N => W.strutEndEmb j := by
    intro j j' h
    ext w
    exact congrArg Fin.val (Sum.inl_injective (DFunLike.congr_fun h w))
  refine Eq.trans (Fintype.sum_of_injective (fun j : W.L ↪ Fin N => W.strutEndEmb j) hinj
    (fun _ => ∑ φ₂ : W.L ↪ F.L,
      if h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂ then
        (openStruts n).glueSum k κ (Sum.elim (fun _ => s) fun _ => t) (W.glueInto F φ₂ h.2)
      else 0) _ ?_ ?_).symm ?_
  · intro ψ hψ
    refine dif_neg fun h => hψ ?_
    have h1 : ∀ w, ∃ i : Fin N, ψ w = Sum.inl i := by
      intro w
      have h2 := h.1 w
      rcases hw : ψ w with i | i
      · exact ⟨i, rfl⟩
      · rw [hw] at h2
        exact absurd h2.symm hst
    choose f hf using h1
    refine ⟨⟨f, fun a b hab => ψ.injective ((hf a).trans ((congrArg Sum.inl hab).trans
      (hf b).symm))⟩, ?_⟩
    ext w
    exact (hf w).symm
  · intro j
    obtain ⟨e⟩ := exists_equiv_forall_ne W hN j
    exact Eq.symm ((dif_pos ⟨fun w => rfl, W.glueAdmissible_strutEndEmb j⟩).trans
      ((glueSum_glueInto_strutEndEmb k κ s t W j e _ F).trans
        (glueSum_unionAt_left k κ (openStruts n) W _ _ F)))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

section contract

variable {k : Type*} [Field k] {S : Type} (κ : S → SiteKind) (s t : S)
  (hs : κ s = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)

/-- The contraction of the colours `s` and `t` is the contraction of `t` and `s`: the two ends
of every edge are exchanged. -/
theorem contract_comm : contract (k := k) κ s t hs ht = contract κ t s ht hs := by
  refine hom_ext fun D => ?_
  rw [contract_of, contract_of]
  by_cases h : D.numLegs s = D.numLegs t
  · rw [if_pos h, if_pos h.symm, ← h, strutSum_comm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

variable [DecidableEq S] [CharZero k]

/-- The adjunction for the contraction, on diagrams: contracting the disjoint union of an open
diagram `W`, placed at `s`, and a diagram `F` is the sum, over the ways of gluing `W` to legs of
`F` at `t`, of the contractions of the diagrams so obtained. -/
theorem contract_of_unionAt (hst : s ≠ t) (W : TangleDiagram Unit) (F : TangleDiagram S) :
    contract κ s t hs ht (of k κ (unionAt s W F))
      = ∑ φ₂ : W.L ↪ F.L,
          if h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂ then
            contract κ s t hs ht (of k κ (W.glueInto F φ₂ h.2))
          else 0 := by
  have h1 : ∀ (φ₂ : W.L ↪ F.L) (h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂),
      (W.glueInto F φ₂ h.2).numLegs s = F.numLegs s := fun φ₂ h =>
    numLegs_glueInto_of_ne W F φ₂ hst.symm h.1 h.2
  have h2 : ∀ (φ₂ : W.L ↪ F.L) (h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂),
      (W.glueInto F φ₂ h.2).numLegs t + Fintype.card W.L = F.numLegs t := fun φ₂ h =>
    numLegs_glueInto W F φ₂ t h.1 h.2
  rw [contract_of, numLegs_unionAt_self, numLegs_unionAt_of_ne s W F hst.symm]
  by_cases hc : Fintype.card W.L + F.numLegs s = F.numLegs t
  · rw [if_pos hc, strutSum_unionAt k κ hst W F rfl rfl, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ₂ _ => ?_
    by_cases h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂
    · have h3 := h1 φ₂ h
      have h4 := h2 φ₂ h
      rw [dif_pos h, dif_pos h, contract_of, if_pos (by omega), h3]
      congr 1
      have h5 := Nat.factorial_mul_descFactorial
        (Nat.le_add_right (Fintype.card W.L) (F.numLegs s))
      rw [Nat.add_sub_cancel_left] at h5
      have h6 : ((F.numLegs s).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h7 : ((Fintype.card W.L + F.numLegs s).factorial : k) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← h5, Nat.cast_mul] at h7 ⊢
      field_simp
    · rw [dif_neg h, dif_neg h, smul_zero]
  · rw [if_neg hc]
    refine (Finset.sum_eq_zero fun φ₂ _ => ?_).symm
    by_cases h : (∀ l, φ₂ l ∈ F.legs t) ∧ W.GlueAdmissible F φ₂
    · have h3 := h1 φ₂ h
      have h4 := h2 φ₂ h
      rw [dif_pos h, contract_of, if_neg (by omega)]
    · rw [dif_neg h]

variable [Invertible (2 : k)]

/-- The adjunction for the contraction: contracting the disjoint union of `f` with an element
`c` of the algebra of open diagrams, placed at the colour `s`, is contracting the result of the
diagrammatic differential operator of `c` at the other colour `t`: the legs of `c`, being of
colour `s`, are joined to legs of `f` of colour `t`. -/
theorem contract_union (hst : s ≠ t) (c : OpenSpace k) (f : TangleSpace k κ) :
    contract κ s t hs ht (union k κ s (Or.inl hs) c f)
      = contract κ s t hs ht (diffOp k t (Or.inl ht) c f) := by
  induction c using induction_on with
  | h0 => simp
  | hof W =>
    induction f using induction_on with
    | h0 => simp
    | hof F =>
      rw [union_of_of, diffOp_of_of, contract_of_unionAt κ s t hs ht hst,
        TangleDiagram.map_diffOp]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The adjunction for the contraction, at the second colour: contracting the disjoint union of
`f` with an element `c` of the algebra of open diagrams, placed at the colour `t`, is
contracting the result of the diagrammatic differential operator of `c` at the colour `s`. -/
theorem contract_union_right (hst : s ≠ t) (c : OpenSpace k) (f : TangleSpace k κ) :
    contract κ s t hs ht (union k κ t (Or.inl ht) c f)
      = contract κ s t hs ht (diffOp k s (Or.inl hs) c f) := by
  rw [contract_comm κ s t hs ht]
  exact contract_union κ t s ht hs hst.symm c f

variable [hκ : Fact (∀ u, κ u = SiteKind.interval ∨ κ u = SiteKind.asterisk)]

/-- The adjunction for the contraction, in the stacking algebra: contracting the product of the
image of `c` under the colour map of `s` with `f` is contracting the result of the diagrammatic
differential operator of `c` at the other colour `t`. -/
theorem contract_colourHom_mul (hst : s ≠ t) (c : OpenSpace k) (f : TangleSpace k κ) :
    contract κ s t hs ht (colourHom k κ s hs c * f)
      = contract κ s t hs ht (diffOp k t (Or.inl ht) c f) := by
  rw [← union_eq_colourHom_mul, contract_union κ s t hs ht hst]

/-- The adjunction for the contraction, in the stacking algebra, at the second colour:
contracting the product of the image of `c` under the colour map of `t` with `f` is contracting
the result of the diagrammatic differential operator of `c` at the colour `s`. -/
theorem contract_colourHom_mul_right (hst : s ≠ t) (c : OpenSpace k) (f : TangleSpace k κ) :
    contract κ s t hs ht (colourHom k κ t ht c * f)
      = contract κ s t hs ht (diffOp k s (Or.inl hs) c f) := by
  rw [← union_eq_colourHom_mul, contract_union_right κ s t hs ht hst]

end contract

end TangleSpace

end Jacobi

end
