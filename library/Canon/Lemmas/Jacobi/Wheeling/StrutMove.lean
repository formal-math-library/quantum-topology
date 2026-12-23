import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction
import Canon.Lemmas.Jacobi.Wheeling.ContractAntisymm
import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Mathlib.Data.Finset.Powerset

/-!
# Contracting with struts to a third colour moves legs to that colour

Let `x`, `t` and `q` be plain colours. When the colours `x` and `t` are contracted in the product
of a diagram `D` and one strut from `t` to `q`, the end of the strut at `t` is joined to a leg of
`D` at `x`, which thereby gets the colour `q`. So the contraction of the product is the sum,
over the legs of `D` at `x`, of the contractions of `D` with this leg moved to `q`. For `n`
struts this gives `n!` times the sum over the sets of `n` legs, and for the exponential of the
strut the contraction of the doubling of `D` that substitutes `x + q` for `x`.

## Main statements

* `Jacobi.TangleSpace.contract_of_stack_strut`: one strut.
* `Jacobi.TangleSpace.contract_of_mul_of_struts`: `n` struts.
* `Jacobi.TangleSpace.sum_contract_mul_of_struts`: the exponential, as a doubling.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type}

open Classical in
/-- One term of the sum of all ways of gluing the open diagram `C`, each leg at its site, into
`D`. -/
def glueTerm (k : Type*) [CommRing k] (κ : S → SiteKind) (C : TangleDiagram Unit) (A : C.L → S)
    (D : TangleDiagram S) (φ : C.L ↪ D.L) : TangleSpace k κ :=
  if h : (∀ l, φ l ∈ D.legs (A l)) ∧ C.GlueAdmissible D φ then
    TangleSpace.of k κ (C.glueInto D φ h.2)
  else 0

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The sum of all ways of gluing is the sum of its terms. -/
theorem glueSum_eq_sum_glueTerm (C : TangleDiagram Unit) (A : C.L → S) (D : TangleDiagram S) :
    C.glueSum k κ A D = ∑ φ : C.L ↪ D.L, glueTerm k κ C A D φ :=
  rfl

/-- A term of the sum does not change when the open diagram is renamed and the sites and the way
of gluing are carried along. -/
theorem glueTerm_congr_left {C C' : TangleDiagram Unit} (f : C.V ≃ C'.V) (g : C.L ≃ C'.L)
    (hgraph : C'.graph = C.graph.map (halfEdgeEquiv f g)) {A : C.L → S} {A' : C'.L → S}
    (hA : ∀ l, A' (g l) = A l) (D : TangleDiagram S) {φ : C.L ↪ D.L} {φ' : C'.L ↪ D.L}
    (hφ : ∀ l, φ' (g l) = φ l) :
    glueTerm k κ C' A' D φ' = glueTerm k κ C A D φ := by
  have hleg : (∀ l', φ' l' ∈ D.legs (A' l')) ↔ ∀ l, φ l ∈ D.legs (A l) := by
    rw [← g.forall_congr_right]
    refine forall_congr' fun l => ?_
    rw [hφ, hA]
  have hsame : ∀ t, (κ t).SameLegs (D.legs t) ((D.legs t).map (Equiv.refl D.L)) :=
    fun t => SiteKind.SameLegs.of_eq _ (by simp)
  exact (dite_zero_congr
    (and_congr hleg (glueAdmissible_iso_iff f g hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ φ' hφ))
    fun h h' => TangleSpace.of_iso (glueInto_iso f g hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ φ' hφ κ hsame h.2 h'.2))

/-- The open diagram of `n` struts beside one strut is the open diagram of `n + 1` struts. -/
theorem openStruts_succ_graph (n : ℕ) :
    (openStruts (n + 1)).graph = (unionAt () (openStruts n) (openStruts 1)).graph.map
      (halfEdgeEquiv (Equiv.sumEmpty Empty Empty) (strutsLegEquiv n 1)) := by
  ext a
  obtain ⟨b, rfl⟩ :=
    (halfEdgeEquiv (Equiv.sumEmpty Empty Empty) (strutsLegEquiv n 1)).surjective a
  refine Eq.trans ?_ (map_pair_apply _ _ b).symm
  rcases b with ⟨v | v, _⟩ | (i | i) | (i | i)
  · exact v.elim
  · exact v.elim
  all_goals rfl

/-- Renumbering the struts does not change the open diagram of struts. -/
theorem openStruts_graph_map (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (openStruts n).graph = (openStruts n).graph.map
      (halfEdgeEquiv (Equiv.refl Empty) (Equiv.sumCongr σ σ)) := by
  ext a
  obtain ⟨b, rfl⟩ := (halfEdgeEquiv (Equiv.refl Empty) (Equiv.sumCongr σ σ)).surjective a
  refine Eq.trans ?_ (map_pair_apply _ _ b).symm
  rcases b with ⟨v, _⟩ | i | i
  · exact v.elim
  · rfl
  · rfl

open Classical in
/-- The terms in which a given leg is glued to a given leg add up to the same when the open
diagram is renamed. -/
theorem sum_glueTerm_congr_left {C C' : TangleDiagram Unit} (f : C.V ≃ C'.V) (g : C.L ≃ C'.L)
    (hgraph : C'.graph = C.graph.map (halfEdgeEquiv f g)) {A : C.L → S} {A' : C'.L → S}
    (hA : ∀ l, A' (g l) = A l) (D : TangleDiagram S) {l₀ : C.L} {l₀' : C'.L} (hl : g l₀ = l₀')
    (e : D.L) :
    ∑ φ : C'.L ↪ D.L, (if φ l₀' = e then glueTerm k κ C' A' D φ else 0)
      = ∑ φ : C.L ↪ D.L, (if φ l₀ = e then glueTerm k κ C A D φ else 0) := by
  refine (Fintype.sum_equiv (Equiv.embeddingCongr g (Equiv.refl D.L)) _ _ fun φ => ?_).symm
  have hφ : ∀ l, (Equiv.embeddingCongr g (Equiv.refl D.L) φ) (g l) = φ l := fun l =>
    congrArg φ (g.symm_apply_apply l)
  rw [← hl]
  refine if_congr (iff_of_eq (congrArg (· = e) (hφ l₀).symm)) ?_ rfl
  exact (glueTerm_congr_left k κ f g hgraph hA D hφ).symm

variable [DecidableEq S] {x t q : S} (D : TangleDiagram S) (htq : t ≠ q)

/-- The end at the colour `t` of the strut that follows the diagram `D`. -/
def strutEnd : (D.stack (struts t q htq 1)).L :=
  (Sum.inr (Sum.inl 0) : D.L ⊕ (Fin 1 ⊕ Fin 1))

/-- The end at the colour `q` of the strut that follows the diagram `D`. -/
def strutFar : (D.stack (struts t q htq 1)).L :=
  (Sum.inr (Sum.inr 0) : D.L ⊕ (Fin 1 ⊕ Fin 1))

/-- The way of gluing one open strut into `D` followed by a strut from `t` to `q` that joins the
leg `ℓ` of `D` to the end at `t`. -/
def moveEmb (ℓ : D.L) : (openStruts 1).L ↪ (D.stack (struts t q htq 1)).L where
  toFun := Sum.elim (fun _ => Sum.inl ℓ) fun _ => D.strutEnd htq
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) a b)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) a b)

variable (ℓ : D.L)

/-- The legs of `D` and the end of the strut at `q`, where `ℓ` stands for that end. -/
def moveLeg (d : D.L) : (D.stack (struts t q htq 1)).L :=
  if d = ℓ then D.strutFar htq else Sum.inl d

/-- The gluing fixes the legs of `D` other than `ℓ` and the end of the strut at `q`. -/
theorem matching_moveEmb_moveLeg (d : D.L) :
    matching (D.moveEmb htq ℓ) (Sum.inr (D.moveLeg htq ℓ d)) = Sum.inr (D.moveLeg htq ℓ d) := by
  refine matching_inr_of_not_exists _ ?_
  rintro ⟨c | c, hc⟩
  · by_cases hd : d = ℓ
    · rw [show D.moveLeg htq ℓ d = D.strutFar htq from if_pos hd] at hc
      exact Sum.inl_ne_inr hc
    · rw [show D.moveLeg htq ℓ d = Sum.inl d from if_neg hd] at hc
      exact hd (Sum.inl_injective hc).symm
  · by_cases hd : d = ℓ
    · rw [show D.moveLeg htq ℓ d = D.strutFar htq from if_pos hd] at hc
      exact Sum.inl_ne_inr (Sum.inr_injective hc)
    · rw [show D.moveLeg htq ℓ d = Sum.inl d from if_neg hd] at hc
      exact Sum.inr_ne_inl hc

/-- The legs that stay after the strut end is joined to `ℓ` are the legs of `D`, the leg `ℓ`
standing for the end of the strut at `q`. -/
def moveLegEquiv :
    D.L ≃ {y : (openStruts 1).L ⊕ (D.stack (struts t q htq 1)).L //
      matching (D.moveEmb htq ℓ) y = y} :=
  Equiv.ofBijective (fun d => ⟨Sum.inr (D.moveLeg htq ℓ d), D.matching_moveEmb_moveLeg htq ℓ d⟩)
    (by
      constructor
      · intro a b h
        have h1 : D.moveLeg htq ℓ a = D.moveLeg htq ℓ b :=
          Sum.inr_injective (congrArg Subtype.val h)
        have e1 : ∀ d, d = ℓ → D.moveLeg htq ℓ d = D.strutFar htq := fun d hd => if_pos hd
        have e2 : ∀ d, d ≠ ℓ → D.moveLeg htq ℓ d = Sum.inl d := fun d hd => if_neg hd
        by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
        · exact ha.trans hb.symm
        · rw [e1 a ha, e2 b hb] at h1
          exact absurd h1 Sum.inr_ne_inl
        · rw [e2 a ha, e1 b hb] at h1
          exact absurd h1 Sum.inl_ne_inr
        · rw [e2 a ha, e2 b hb] at h1
          exact Sum.inl_injective h1
      · rintro ⟨y, hy⟩
        obtain ⟨w, rfl, hw⟩ := (matching_eq_self_iff _ y).mp hy
        rcases w with d | i | i
        · have hd : d ≠ ℓ := fun e => hw ⟨Sum.inl 0, congrArg Sum.inl e.symm⟩
          exact ⟨d, Subtype.ext (congrArg Sum.inr (if_neg hd))⟩
        · exact absurd ⟨Sum.inr 0, congrArg (fun j : Fin 1 => (Sum.inr (Sum.inl j) :
            D.L ⊕ (Fin 1 ⊕ Fin 1))) (Subsingleton.elim (α := Fin 1) 0 i)⟩ hw
        · exact ⟨ℓ, Subtype.ext (congrArg Sum.inr ((if_pos rfl).trans (congrArg
            (fun j : Fin 1 => (Sum.inr (Sum.inr j) : D.L ⊕ (Fin 1 ⊕ Fin 1)))
            (Subsingleton.elim (α := Fin 1) 0 i))))⟩)

/-- The vertices of the glued diagram are those of `D`. -/
def moveVertexEquiv : D.V ≃ (openStruts 1).V ⊕ (D.stack (struts t q htq 1)).V :=
  (Equiv.sumEmpty D.V Empty).symm.trans (Equiv.emptySum Empty (D.V ⊕ Empty)).symm

/-- A half-edge of `D` in the disjoint union of the open strut and of `D` followed by a
strut. -/
def moveIncl (a : HalfEdge D.V D.L) :
    HalfEdge ((openStruts 1).V ⊕ (D.stack (struts t q htq 1)).V)
      ((openStruts 1).L ⊕ (D.stack (struts t q htq 1)).L) :=
  sumEquiv (openStruts 1).V (D.stack (struts t q htq 1)).V (openStruts 1).L
    (D.stack (struts t q htq 1)).L
    (Sum.inr (sumEquiv D.V (struts t q htq 1).V D.L (struts t q htq 1).L (Sum.inl a)))

/-- A half-edge of `D`, read among the half-edges that stay after the gluing, is joined to the
same half-edge of `D`: the leg `ℓ` is joined to the end of the strut at `q`. -/
theorem reach_moveLegEquiv (a : HalfEdge D.V D.L) :
    ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).Reach
      (matching (D.moveEmb htq ℓ))
      (glueIncl (matching (D.moveEmb htq ℓ))
        (halfEdgeEquiv (D.moveVertexEquiv htq) (D.moveLegEquiv htq ℓ) a))
      (D.moveIncl htq a) := by
  rcases a with ⟨v, i⟩ | d
  · exact Reach.refl _ _ _
  · by_cases hd : d = ℓ
    · subst hd
      have hP := reach_pair ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph)
        (matching (D.moveEmb htq d))
      have hM := reach_legMap ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph)
        (matching (D.moveEmb htq d))
      have s1 := hP (Sum.inr (Sum.inr (D.strutFar htq)))
      rw [show ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).pair
          (Sum.inr (Sum.inr (D.strutFar htq))) = Sum.inr (Sum.inr (D.strutEnd htq)) from rfl] at s1
      have s2 := hM (Sum.inr (Sum.inr (D.strutEnd htq)))
      rw [legMap_inr, show matching (D.moveEmb htq d) (Sum.inr (D.strutEnd htq))
          = Sum.inl (Sum.inr 0) from matching_inr_apply (D.moveEmb htq d) (Sum.inr 0)] at s2
      have s3 := hP (Sum.inr (Sum.inl (Sum.inr 0)))
      rw [show ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).pair
          (Sum.inr (Sum.inl (Sum.inr 0))) = Sum.inr (Sum.inl (Sum.inl 0)) from rfl] at s3
      have s4 : ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).Reach
          (matching (D.moveEmb htq d)) (Sum.inr (Sum.inl (Sum.inl 0)))
          (D.moveIncl htq (Sum.inr d)) := hM (Sum.inr (Sum.inl (Sum.inl 0)))
      have e : (D.moveLegEquiv htq d d).1 = Sum.inr (D.strutFar htq) :=
        congrArg Sum.inr (if_pos rfl)
      refine Eq.mpr (congrArg (fun z => Reach _ _ z _) (congrArg Sum.inr e)) ?_
      exact ((s1.trans s2).trans s3).trans s4
    · have e : (D.moveLegEquiv htq ℓ d).1 = Sum.inr (Sum.inl d) :=
        congrArg Sum.inr (if_neg hd)
      refine Eq.mpr (congrArg (fun z => Reach _ _ z _) (congrArg Sum.inr e)) ?_
      exact Reach.refl _ _ _

/-- The graph obtained by joining the strut end to `ℓ` is the graph of `D`. -/
theorem glue_moveEmb
    (h : ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).GlueValid
      (matching (D.moveEmb htq ℓ))) :
    ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).glue
        (matching (D.moveEmb htq ℓ)) h
      = D.graph.map (halfEdgeEquiv (D.moveVertexEquiv htq) (D.moveLegEquiv htq ℓ)) := by
  have hm := matching_matching (D.moveEmb htq ℓ)
  refine glue_eq_map_of_reach _ hm h D.graph _ fun a => ?_
  refine (D.reach_moveLegEquiv htq ℓ a).trans (Reach.trans ?_
    ((D.reach_moveLegEquiv htq ℓ (D.graph.pair a)).symm hm))
  have h1 := reach_pair ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph)
    (matching (D.moveEmb htq ℓ)) (D.moveIncl htq a)
  have h2 : ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).pair (D.moveIncl htq a)
      = D.moveIncl htq (D.graph.pair a) := by
    exact (sum_pair_inr (openStruts 1).graph (D.stack (struts t q htq 1)).graph _).trans
      (congrArg (fun z => sumEquiv _ _ _ _ (Sum.inr z))
        (sum_pair_inl D.graph (struts t q htq 1).graph a))
  rwa [h2] at h1

/-- The strut end can be joined to every leg of `D`. -/
theorem glueAdmissible_moveEmb :
    (openStruts 1).GlueAdmissible (D.stack (struts t q htq 1)) (D.moveEmb htq ℓ) := by
  have hm := matching_matching (D.moveEmb htq ℓ)
  have hv := ((openStruts 1).graph.sum
    (D.stack (struts t q htq 1)).graph).glueValid_of_involutive hm
  have hr : ∀ d : D.L, ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).Reach
      (matching (D.moveEmb htq ℓ)) (D.moveIncl htq (Sum.inr d))
      (Sum.inr (Sum.inr (D.moveLeg htq ℓ d))) :=
    fun d => (D.reach_moveLegEquiv htq ℓ (Sum.inr d)).symm hm
  have hfix : ∀ d : D.L, legMap (V := (openStruts 1).V ⊕ (D.stack (struts t q htq 1)).V)
      (matching (D.moveEmb htq ℓ)) (Sum.inr (Sum.inr (D.moveLeg htq ℓ d)))
        = Sum.inr (Sum.inr (D.moveLeg htq ℓ d)) :=
    fun d => congrArg Sum.inr (D.matching_moveEmb_moveLeg htq ℓ d)
  refine ⟨hv, (glueProper_iff_reach _ hm).mpr ?_, ?_⟩
  · have hl := reach_legMap ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph)
      (matching (D.moveEmb htq ℓ))
    have hp := reach_pair ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph)
      (matching (D.moveEmb htq ℓ))
    have hC : ∀ c : (openStruts 1).L,
        ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).Reach
          (matching (D.moveEmb htq ℓ)) (Sum.inr (Sum.inl c)) (D.moveIncl htq (Sum.inr ℓ)) := by
      have h0 : ((openStruts 1).graph.sum (D.stack (struts t q htq 1)).graph).Reach
          (matching (D.moveEmb htq ℓ)) (Sum.inr (Sum.inl (Sum.inl 0)))
          (D.moveIncl htq (Sum.inr ℓ)) := hl (Sum.inr (Sum.inl (Sum.inl 0)))
      rintro (i | i) <;> rw [Subsingleton.elim (α := Fin 1) i 0]
      · exact h0
      · exact (hp (Sum.inr (Sum.inl (Sum.inr 0)))).trans h0
    rintro (c | d | i | i)
    · exact ⟨_, hfix ℓ, (hC c).trans (hr ℓ)⟩
    · exact ⟨_, hfix d, hr d⟩
    · rw [Subsingleton.elim (α := Fin 1) i 0]
      refine ⟨_, hfix ℓ, ?_⟩
      have h1 := hl (Sum.inr (Sum.inr (D.strutEnd htq)))
      rw [legMap_inr, show matching (D.moveEmb htq ℓ) (Sum.inr (D.strutEnd htq))
          = Sum.inl (Sum.inr 0) from matching_inr_apply (D.moveEmb htq ℓ) (Sum.inr 0)] at h1
      exact h1.trans ((hC _).trans (hr ℓ))
    · rw [Subsingleton.elim (α := Fin 1) i 0]
      have hfar : D.moveLeg htq ℓ ℓ = D.strutFar htq := if_pos rfl
      refine ⟨_, hfix ℓ, ?_⟩
      rw [hfar]
      exact Reach.refl _ _ _
  · rw [D.glue_moveEmb htq ℓ hv]
    exact (forall_exists_linked_map_iff D.graph _ _).mpr D.linked_leg

variable {κ}

/-- Joining the end at `t` of a strut from `t` to `q` to a leg `ℓ` of `D` at `x` gives `D` with
this leg moved to `q`. -/
theorem iso_glueInto_moveEmb (hx : κ x = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)
    (hxq : x ≠ q) (hxt : x ≠ t) (hℓ : ℓ ∈ D.legs x)
    (h : (openStruts 1).GlueAdmissible (D.stack (struts t q htq 1)) (D.moveEmb htq ℓ)) :
    Iso κ (D.recolour x q {ℓ})
      ((openStruts 1).glueInto (D.stack (struts t q htq 1)) (D.moveEmb htq ℓ) h) := by
  refine ⟨D.moveVertexEquiv htq, D.moveLegEquiv htq ℓ, D.glue_moveEmb htq ℓ h.fst, fun s => ?_⟩
  have hfree : ∀ d, freeLeg (D.moveEmb htq ℓ) (D.moveLegEquiv htq ℓ d) = D.moveLeg htq ℓ d :=
    fun d => rfl
  have hnot : ∀ u, u ≠ x → ℓ ∉ D.legs u := fun u hu h' => D.legs_disjoint u x hu h' hℓ
  by_cases hs : s = x ∨ s = q
  · have hmem : ∀ d, D.moveLegEquiv htq ℓ d ∈
          ((openStruts 1).glueInto (D.stack (struts t q htq 1)) (D.moveEmb htq ℓ) h).legs s ↔
        d ∈ (D.recolour x q {ℓ}).legs s := by
      intro d
      refine (mem_legs_glueInto_iff h s _).trans ?_
      rw [hfree]
      refine Iff.trans ?_ (D.mem_recolourLegs x q {ℓ} s d).symm
      by_cases hd : d = ℓ
      · subst hd
        rw [show D.moveLeg htq d d = D.strutFar htq from if_pos rfl]
        refine (inr_mem_stack_legs_iff D (struts t q htq 1) s (Sum.inr 0)).trans ?_
        rcases hs with rfl | rfl
        · refine iff_of_false ?_ ?_
          · rw [struts_legs_of_ne t q htq 1 hxt hxq]
            exact List.not_mem_nil
          · simp [hxq]
        · refine iff_of_true ?_ ?_
          · rw [struts_legs_right]
            exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩
          · simp [hℓ]
      · rw [show D.moveLeg htq ℓ d = Sum.inl d from if_neg hd]
        refine (inl_mem_stack_legs_iff D (struts t q htq 1) s d).trans ?_
        simp [hd]
    have hperm := (List.perm_ext_iff_of_nodup
      (((openStruts 1).glueInto (D.stack (struts t q htq 1)) (D.moveEmb htq ℓ) h).legs_nodup s)
      (((D.recolour x q {ℓ}).legs_nodup s).map (D.moveLegEquiv htq ℓ).injective)).mpr fun y => by
        obtain ⟨d, rfl⟩ := (D.moveLegEquiv htq ℓ).surjective y
        exact (hmem d).trans (List.mem_map_of_injective (D.moveLegEquiv htq ℓ).injective).symm
    rcases hs with rfl | rfl
    · rw [hx]
      exact hperm
    · rw [hq]
      exact hperm
  · rw [not_or] at hs
    refine SiteKind.SameLegs.of_eq _ ?_
    have hsrc : (D.recolour x q {ℓ}).legs s = D.legs s :=
      recolourLegs_of_ne D _ hs.1 hs.2
    rw [hsrc]
    change ((D.legs s).map Sum.inl ++ ((struts t q htq 1).legs s).map Sum.inr).filterMap _ = _
    refine List.filterMap_append.trans ?_
    have hright : ∀ F, (∀ i, F (Sum.inr (Sum.inl i) : D.L ⊕ (Fin 1 ⊕ Fin 1)) = none) →
        (((struts t q htq 1).legs s).map Sum.inr).filterMap F =
          ([] : List {y : (openStruts 1).L ⊕ (D.stack (struts t q htq 1)).L //
            matching (D.moveEmb htq ℓ) y = y}) := by
      intro F hF
      refine List.filterMap_eq_nil_iff.mpr fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      by_cases hst : s = t
      · subst hst
        rw [struts_legs_left] at hw
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
        exact hF i
      · rw [struts_legs_of_ne t q htq 1 hst hs.2] at hw
        exact absurd hw List.not_mem_nil
    refine (congrArg₂ (· ++ ·) rfl (hright _ fun i => dif_neg fun hfix => by
      rw [Subsingleton.elim (α := Fin 1) i 0] at hfix
      have h2 : matching (D.moveEmb htq ℓ) (Sum.inr (D.strutEnd htq)) = Sum.inl (Sum.inr 0) :=
        matching_inr_apply (D.moveEmb htq ℓ) (Sum.inr 0)
      exact Sum.inl_ne_inr (h2.symm.trans hfix))).trans
      ((List.append_nil _).trans (List.filterMap_map.trans ?_))
    refine List.filterMap_eq_map_iff_forall_eq_some.mpr fun d hd => ?_
    have hdℓ : d ≠ ℓ := fun e => hnot s hs.1 (e ▸ hd)
    have hd1 : D.moveLeg htq ℓ d = Sum.inl d := if_neg hdℓ
    refine (dif_pos (hd1 ▸ D.matching_moveEmb_moveLeg htq ℓ d)).trans (congrArg some ?_)
    exact Subtype.ext (congrArg Sum.inr hd1.symm)

/-- The ways of joining in which the last strut takes the end at `t` of the following strut add
up to the ways of joining in `D` with one leg at `x` moved to `q`. -/
theorem sum_glueTerm_last (hx : κ x = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)
    (hxq : x ≠ q) (hxt : x ≠ t) (n : ℕ) :
    ∑ φ : (openStruts (n + 1)).L ↪ (D.stack (struts t q htq 1)).L,
        (if φ (Sum.inr (Fin.last n)) = D.strutEnd htq then
          glueTerm k κ (openStruts (n + 1)) (Sum.elim (fun _ => x) fun _ => t)
            (D.stack (struts t q htq 1)) φ else 0)
      = ∑ ℓ ∈ (D.legs x).toFinset, strutSum k κ x t n (D.recolour x q {ℓ}) := by
  classical
  set F := D.stack (struts t q htq 1)
  have h1 := sum_glueTerm_congr_left k κ (C := unionAt () (openStruts n) (openStruts 1))
    (C' := openStruts (n + 1)) (Equiv.sumEmpty Empty Empty) (strutsLegEquiv n 1)
    (openStruts_succ_graph n)
    (A := Sum.elim (Sum.elim (fun _ : Fin n => x) fun _ => t)
      (Sum.elim (fun _ : Fin 1 => x) fun _ => t))
    (A' := Sum.elim (fun _ => x) fun _ => t)
    (by rintro ((i | i) | (i | i)) <;> rfl) F (l₀ := Sum.inr (Sum.inr 0))
    (l₀' := Sum.inr (Fin.last n)) (congrArg Sum.inr (Fin.ext rfl)) (D.strutEnd htq)
  refine h1.trans ((sum_joinEmb (L₁ := (openStruts n).L) (L₂ := (openStruts 1).L) (M := F.L) _).trans
    ?_)
  refine Eq.trans (Finset.sum_congr rfl fun φ₂ _ => ?_)
    (Eq.trans (Finset.sum_filter (fun φ₂ : (openStruts 1).L ↪ F.L =>
        φ₂ (Sum.inr 0) = D.strutEnd htq ∧ φ₂ (Sum.inl 0) ∈ F.legs x)
      fun φ₂ => if h : (openStruts 1).GlueAdmissible F φ₂ then
        strutSum k κ x t n ((openStruts 1).glueInto F φ₂ h) else 0).symm ?_)
  · by_cases he : φ₂ (Sum.inr 0) = D.strutEnd htq
    · refine (Finset.sum_congr rfl fun φ₁ _ => if_pos he).trans ?_
      refine Eq.trans ?_ ((sum_glueInto_joinEmb k κ (openStruts n) (openStruts 1)
        (Sum.elim (fun _ => x) fun _ => t) (Sum.elim (fun _ => x) fun _ => t) F φ₂).trans ?_)
      · exact Finset.sum_congr rfl fun φ₁ _ => dite_zero_congr Iff.rfl fun _ _ => rfl
      have hsites : (∀ l, φ₂ l ∈ F.legs (Sum.elim (fun _ => x) (fun _ => t) l)) ↔
          φ₂ (Sum.inl 0) ∈ F.legs x := by
        refine ⟨fun h => h (Sum.inl 0), ?_⟩
        rintro h (i | i) <;> rw [Subsingleton.elim (α := Fin 1) i 0]
        · exact h
        · rw [he]
          refine (inr_mem_stack_legs_iff D (struts t q htq 1) t (Sum.inl 0)).mpr ?_
          rw [struts_legs_left]
          exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩
      by_cases hs : φ₂ (Sum.inl 0) ∈ F.legs x
      · rw [if_pos ⟨he, hs⟩]
        exact dite_zero_congr ⟨fun h => h.2, fun h => ⟨hsites.mpr hs, h⟩⟩ fun _ _ => rfl
      · rw [if_neg fun h => hs h.2]
        exact dif_neg fun h => hs (hsites.mp h.1)
    · rw [if_neg fun h => he h.1]
      exact Finset.sum_eq_zero fun φ₁ _ => if_neg he
  · symm
    refine Finset.sum_bij (fun ℓ _ => D.moveEmb htq ℓ) (fun ℓ hℓ => ?_) (fun a _ b _ hab => ?_)
      (fun φ₂ hφ₂ => ?_) (fun ℓ hℓ => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
        (inl_mem_stack_legs_iff D (struts t q htq 1) x ℓ).mpr (List.mem_toFinset.mp hℓ)⟩
    · exact Sum.inl_injective (DFunLike.congr_fun hab (Sum.inl 0))
    · obtain ⟨-, he, hs⟩ := Finset.mem_filter.mp hφ₂
      rcases hφ : φ₂ (Sum.inl 0) with ℓ | w
      · rw [hφ] at hs
        refine ⟨ℓ, List.mem_toFinset.mpr ((inl_mem_stack_legs_iff D _ x ℓ).mp hs), ?_⟩
        ext l
        rcases l with i | i <;> rw [Subsingleton.elim (α := Fin 1) i 0]
        · exact hφ.symm
        · exact he.symm
      · rw [hφ] at hs
        have h' := (inr_mem_stack_legs_iff D (struts t q htq 1) x w).mp hs
        rw [struts_legs_of_ne t q htq 1 hxt hxq] at h'
        exact absurd h' List.not_mem_nil
    · rw [dif_pos (D.glueAdmissible_moveEmb htq ℓ)]
      exact (strutSum_iso k κ x t n (D.iso_glueInto_moveEmb htq ℓ hx hq hxq hxt
        (List.mem_toFinset.mp hℓ) (D.glueAdmissible_moveEmb htq ℓ))).symm

/-- Joining `n + 1` legs at `x` to `n + 1` legs at `t` in `D` followed by a strut from `t` to `q`,
when `D` has `n` legs at `t`: `n + 1` times the ways of joining in `D` with one leg at `x` moved
to `q`. -/
theorem strutSum_stack_strut (hx : κ x = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)
    (hxq : x ≠ q) (hxt : x ≠ t) {n : ℕ} (hn : D.numLegs t = n) :
    strutSum k κ x t (n + 1) (D.stack (struts t q htq 1))
      = (n + 1) • ∑ ℓ ∈ (D.legs x).toFinset, strutSum k κ x t n (D.recolour x q {ℓ}) := by
  classical
  set F := D.stack (struts t q htq 1)
  set γ := glueTerm k κ (openStruts (n + 1)) (Sum.elim (fun _ => x) fun _ => t) F
  have hsplit : ∀ φ : (openStruts (n + 1)).L ↪ F.L,
      γ φ = ∑ j : Fin (n + 1), if φ (Sum.inr j) = D.strutEnd htq then γ φ else 0 := by
    intro φ
    by_cases hs : ∀ l, φ l ∈ F.legs (Sum.elim (fun _ => x) (fun _ => t) l)
    · have hlen : (F.legs t).length = n + 1 := by
        refine (numLegs_stack D (struts t q htq 1) t).trans ?_
        exact congrArg₂ (· + ·) hn ((congrArg List.length (struts_legs_left t q htq 1)).trans
          ((List.length_map _).trans List.length_finRange))
      have hinj : Function.Injective fun j : Fin (n + 1) => φ (Sum.inr j) :=
        fun a b h => Sum.inr_injective (φ.injective h)
      have he : D.strutEnd htq ∈ F.legs t :=
        (inr_mem_stack_legs_iff D (struts t q htq 1) t (Sum.inl 0)).mpr (by
          rw [struts_legs_left]
          exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩)
      obtain ⟨j, hj⟩ := List.exists_apply_eq_of_injective_of_length_eq hinj (F.legs_nodup t) hlen
        (fun i => hs (Sum.inr i)) he
      rw [Finset.sum_eq_single j (fun i _ hij => if_neg fun h => hij (hinj (h.trans hj.symm)))
        (fun h => absurd (Finset.mem_univ j) h)]
      exact (if_pos hj).symm
    · have hz : γ φ = 0 := dif_neg fun h => hs h.1
      rw [hz]
      simp
  have hrelabel : ∀ j : Fin (n + 1),
      ∑ φ : (openStruts (n + 1)).L ↪ F.L, (if φ (Sum.inr j) = D.strutEnd htq then γ φ else 0)
        = ∑ φ : (openStruts (n + 1)).L ↪ F.L,
            (if φ (Sum.inr (Fin.last n)) = D.strutEnd htq then γ φ else 0) := by
    intro j
    exact (sum_glueTerm_congr_left k κ (C := openStruts (n + 1)) (C' := openStruts (n + 1))
      (Equiv.refl _) (Equiv.sumCongr (Equiv.swap j (Fin.last n)) (Equiv.swap j (Fin.last n)))
      (openStruts_graph_map (n + 1) _) (by rintro (i | i) <;> rfl) F (l₀ := Sum.inr j)
      (congrArg Sum.inr (Equiv.swap_apply_left j (Fin.last n))) (D.strutEnd htq)).symm
  have h0 : strutSum k κ x t (n + 1) F = ∑ φ, γ φ := rfl
  rw [h0, Finset.sum_congr rfl fun φ _ => hsplit φ, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => hrelabel j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  exact congrArg _ (D.sum_glueTerm_last k htq hx hq hxq hxt n)

/-- A moved leg leaves the first site. -/
theorem toFinset_legs_recolour_singleton (hxq : x ≠ q) (ℓ : D.L) :
    ((D.recolour x q {ℓ}).legs x).toFinset = (D.legs x).toFinset.erase ℓ := by
  refine Finset.ext fun (a : D.L) => ?_
  refine List.mem_toFinset.trans ((D.mem_recolourLegs x q {ℓ} x a).trans (Iff.trans ?_
    (Finset.mem_erase.trans (and_congr Iff.rfl List.mem_toFinset)).symm))
  simp [hxq, and_comm]
  exact Iff.rfl

/-- Moving a leg from `x` to `q` takes one leg away from `x`. -/
theorem numLegs_recolour_singleton (hxq : x ≠ q) {ℓ : D.L} (hℓ : ℓ ∈ D.legs x) :
    (D.recolour x q {ℓ}).numLegs x + 1 = D.numLegs x := by
  change ((D.recolour x q {ℓ}).legs x).length + 1 = (D.legs x).length
  have h1 : ((D.recolour x q {ℓ}).legs x).length = (D.legs x).length - 1 :=
    (List.toFinset_card_of_nodup ((D.recolour x q {ℓ}).legs_nodup x)).symm.trans
      ((congrArg Finset.card (toFinset_legs_recolour_singleton D hxq ℓ)).trans
        ((Finset.card_erase_of_mem (List.mem_toFinset.mpr hℓ)).trans
          (congrArg (· - 1) (List.toFinset_card_of_nodup (D.legs_nodup x)))))
  rw [h1]
  exact Nat.succ_pred_eq_of_pos (List.length_pos_of_mem hℓ)

/-- Moving one leg and then a set of other legs is moving all of them. -/
theorem iso_recolour_recolour (hx : κ x = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)
    (hxq : x ≠ q) (T : Finset D.L) :
    Iso κ ((D.recolour x q {ℓ}).recolour x q T) (D.recolour x q (insert ℓ T)) := by
  refine Iso.of_sameLegs rfl (fun s => ?_) ..
  by_cases hs : s = x ∨ s = q
  · have hperm : ((D.recolour x q (insert ℓ T)).legs s).Perm
        (((D.recolour x q {ℓ}).recolour x q T).legs s) := by
      refine (List.perm_ext_iff_of_nodup ((D.recolour x q (insert ℓ T)).legs_nodup s)
        (((D.recolour x q {ℓ}).recolour x q T).legs_nodup s)).mpr fun (a : D.L) => ?_
      change a ∈ D.recolourLegs x q (insert ℓ T) s ↔
        a ∈ (D.recolour x q {ℓ}).recolourLegs x q T s
      refine (D.mem_recolourLegs x q _ s a).trans (Iff.trans ?_
        ((D.recolour x q {ℓ}).mem_recolourLegs x q T s a).symm)
      change _ ↔ (a ∈ D.recolourLegs x q {ℓ} s ∧ _) ∨
        (_ ∧ a ∈ D.recolourLegs x q {ℓ} x ∧ _)
      rw [D.mem_recolourLegs, D.mem_recolourLegs]
      rcases hs with rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton, hxq, true_and, false_and, or_false]
        tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton, hxq, hxq.symm, true_and, false_and,
          not_false_eq_true, and_true, or_false]
        tauto
    rcases hs with rfl | rfl
    · rw [hx]
      exact hperm
    · rw [hq]
      exact hperm
  · rw [not_or] at hs
    refine SiteKind.SameLegs.of_eq _ ?_
    change D.recolourLegs x q (insert ℓ T) s = (D.recolour x q {ℓ}).recolourLegs x q T s
    rw [recolourLegs_of_ne D _ hs.1 hs.2, recolourLegs_of_ne (D.recolour x q {ℓ}) T hs.1 hs.2]
    exact (recolourLegs_of_ne D {ℓ} hs.1 hs.2).symm

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  {x t q : S} (hx : κ x = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)
  (hq : κ q = SiteKind.asterisk) (htq : t ≠ q) (hxq : x ≠ q) (hxt : x ≠ t)

include hq hxq hxt in
/-- **One strut.** The contraction of `x` and `t` in `D` followed by a strut from `t` to `q` is
the sum, over the legs of `D` at `x`, of the contractions of `D` with this leg moved to `q`. -/
theorem contract_of_stack_strut (D : TangleDiagram S) :
    contract (k := k) κ x t hx ht (of k κ (D.stack (struts t q htq 1)))
      = ∑ ℓ ∈ (D.legs x).toFinset, contract κ x t hx ht (of k κ (D.recolour x q {ℓ})) := by
  classical
  have hnx : (D.stack (struts t q htq 1)).numLegs x = D.numLegs x := by
    rw [numLegs_stack]
    change D.numLegs x + ((struts t q htq 1).legs x).length = _
    rw [struts_legs_of_ne t q htq 1 hxt hxq]
    rfl
  have hnt : (D.stack (struts t q htq 1)).numLegs t = D.numLegs t + 1 := by
    rw [numLegs_stack]
    exact congrArg (D.numLegs t + ·) ((congrArg List.length (struts_legs_left t q htq 1)).trans
      ((List.length_map _).trans List.length_finRange))
  have ht' : ∀ ℓ, (D.recolour x q {ℓ}).numLegs t = D.numLegs t := fun ℓ =>
    congrArg List.length (recolourLegs_of_ne D {ℓ} hxt.symm htq)
  rw [contract_of, hnx, hnt]
  by_cases h : D.numLegs x = D.numLegs t + 1
  · rw [if_pos h, h, strutSum_stack_strut k D htq hx hq hxq hxt rfl,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
      mul_comm ((D.numLegs t + 1 : ℕ) : k)⁻¹, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), mul_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hn : (D.recolour x q {ℓ}).numLegs x = D.numLegs t := by
      have := numLegs_recolour_singleton D hxq (List.mem_toFinset.mp hℓ)
      omega
    rw [contract_of, hn, ht', if_pos rfl]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun ℓ hℓ => ?_).symm
    rw [contract_of, ht', if_neg]
    have := numLegs_recolour_singleton D hxq (List.mem_toFinset.mp hℓ)
    omega

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

include hq hxq hxt in
/-- **`n` struts.** The contraction of `x` and `t` in `D` followed by `n` struts from `t` to `q`
is `n!` times the sum, over the sets of `n` legs of `D` at `x`, of the contractions of `D` with
these legs moved to `q`. -/
theorem contract_of_mul_of_struts (n : ℕ) (D : TangleDiagram S) :
    contract (k := k) κ x t hx ht (of k κ D * of k κ (struts t q htq n))
      = n.factorial • ∑ T ∈ (D.legs x).toFinset.powersetCard n,
          contract κ x t hx ht (of k κ (D.recolour x q T)) := by
  classical
  induction n generalizing D with
  | zero =>
    rw [of_struts_zero, mul_one, Finset.powersetCard_zero, Finset.sum_singleton, recolour_empty,
      Nat.factorial_zero, one_smul]
  | succ n ih =>
    rw [← of_struts_mul, ← mul_assoc, of_mul_of, of_mul_of,
      contract_of_stack_strut hx ht hq htq hxq hxt]
    refine (Finset.sum_bij (s := (D.legs x).toFinset)
      (t := ((D.stack (struts t q htq n)).legs x).toFinset)
      (fun ℓ _ => (Sum.inl ℓ : D.L ⊕ (struts t q htq n).L))
      (f := fun ℓ => contract (k := k) κ x t hx ht
        (of k κ ((D.stack (struts t q htq n)).recolour x q {Sum.inl ℓ})))
      (fun ℓ hℓ => List.mem_toFinset.mpr
        ((inl_mem_stack_legs_iff D (struts t q htq n) x ℓ).mpr (List.mem_toFinset.mp hℓ)))
      (fun a _ b _ h => Sum.inl_injective h) (fun b hb => ?_) fun _ _ => rfl).symm.trans ?_
    · rcases b with d | w
      · exact ⟨d, List.mem_toFinset.mpr
          ((inl_mem_stack_legs_iff D _ x d).mp (List.mem_toFinset.mp hb)), rfl⟩
      · have h' := (inr_mem_stack_legs_iff D (struts t q htq n) x w).mp (List.mem_toFinset.mp hb)
        rw [struts_legs_of_ne t q htq n hxt hxq] at h'
        exact absurd h' List.not_mem_nil
    have hstep : ∀ ℓ, contract (k := k) κ x t hx ht
        (of k κ ((D.stack (struts t q htq n)).recolour x q {Sum.inl ℓ}))
        = n.factorial • ∑ T ∈ ((D.legs x).toFinset.erase ℓ).powersetCard n,
            contract κ x t hx ht (of k κ (D.recolour x q (insert ℓ T))) := by
      intro ℓ
      have hiso : Iso κ ((D.recolour x q {ℓ}).stack (struts t q htq n))
          ((D.stack (struts t q htq n)).recolour x q {Sum.inl ℓ}) := by
        have h := iso_recolour_stack (κ := κ) D (struts t q htq n) x q (Or.inl hq) {ℓ} ∅
        rw [recolour_empty] at h
        convert h using 2
        exact congrArg _ (Finset.ext fun a => by rcases a with a | a <;> simp <;> exact Iff.rfl)
      refine (congrArg (contract κ x t hx ht)
        ((of_iso hiso).trans (of_mul_of k κ _ _).symm)).trans ((ih _).trans (congrArg _ ?_))
      refine Eq.trans (Finset.sum_congr (congrArg (Finset.powersetCard n)
        (toFinset_legs_recolour_singleton D hxq ℓ)) fun _ _ => rfl) ?_
      exact Finset.sum_congr rfl fun T _ => congrArg (contract κ x t hx ht)
        (of_iso (D.iso_recolour_recolour ℓ hx hq hxq T)).symm
    rw [Finset.sum_congr rfl fun ℓ _ => hstep ℓ, ← Finset.smul_sum, Nat.factorial_succ,
      mul_comm (n + 1), mul_smul]
    refine congrArg _ ?_
    rw [Finset.sum_sigma']
    refine Eq.trans (Finset.sum_bij'
        (t := ((D.legs x).toFinset.powersetCard (n + 1)).sigma fun U => U)
        (g := fun p => contract (k := k) κ x t hx ht (of k κ (D.recolour x q p.1)))
        (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩)
        ?_ ?_ ?_ ?_ fun _ _ => rfl) ?_
    · rintro ⟨ℓ, T⟩ h
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at h
      obtain ⟨hℓ, hT, hc⟩ := h
      have hℓT : ℓ ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hℓ (hT.trans (Finset.erase_subset _ _)), by
        rw [Finset.card_insert_of_notMem hℓT, hc]⟩, Finset.mem_insert_self _ _⟩
    · rintro ⟨U, ℓ⟩ h
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at h
      obtain ⟨⟨hU, hc⟩, hℓ⟩ := h
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨hU hℓ, Finset.erase_subset_erase ℓ hU, by
        rw [Finset.card_erase_of_mem hℓ, hc]; rfl⟩
    · rintro ⟨ℓ, T⟩ h
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at h
      have hℓT : ℓ ∉ T := fun h' => (Finset.mem_erase.mp (h.2.1 h')).1 rfl
      simp only [Finset.erase_insert hℓT]
    · rintro ⟨U, ℓ⟩ h
      rw [Finset.mem_sigma] at h
      simp only [Finset.insert_erase h.2]
    · rw [Finset.sum_sigma, Finset.smul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      exact (Finset.sum_const (contract (k := k) κ x t hx ht (of k κ (D.recolour x q U)))).trans
        (congrArg (· • _) (Finset.mem_powersetCard.mp hU).2)

include hq hxq hxt in
/-- **The exponential of the strut.** For a combination of diagrams with at most `N` legs at `x`,
the contractions with `n` struts from `t` to `q`, divided by `n!`, add up over `n ≤ N` to the
contraction of the doubling that substitutes `x + q` for `x`. -/
theorem sum_contract_mul_of_struts {N : ℕ} {f : TangleSpace k κ} (hf : f ∈ legsLE k κ x N) :
    ∑ n ∈ Finset.range (N + 1),
        (n.factorial : k)⁻¹ • contract κ x t hx ht (f * of k κ (struts t q htq n))
      = contract κ x t hx ht (doubling κ x q hx hq f) := by
  have key : legsLE k κ x N ≤ LinearMap.eqLocus
      (∑ n ∈ Finset.range (N + 1), (n.factorial : k)⁻¹ •
        (contract κ x t hx ht ∘ₗ LinearMap.mulRight k (of k κ (struts t q htq n))))
      (contract κ x t hx ht ∘ₗ doubling κ x q hx hq) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [doubling_of, map_sum, Finset.sum_powerset, List.toFinset_card_of_nodup (D.legs_nodup x)]
    have hterm : ∀ n, (n.factorial : k)⁻¹ •
        contract κ x t hx ht (of k κ D * of k κ (struts t q htq n))
        = ∑ T ∈ (D.legs x).toFinset.powersetCard n,
            contract κ x t hx ht (of k κ (D.recolour x q T)) := by
      intro n
      rw [contract_of_mul_of_struts hx ht hq htq hxq hxt, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
    rw [Finset.sum_congr rfl fun n _ => hterm n]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD)) fun n _ hn => ?_).symm
    rw [Finset.powersetCard_eq_empty.mpr, Finset.sum_empty]
    rw [List.toFinset_card_of_nodup (D.legs_nodup x)]
    have hlen : (D.legs x).length = D.numLegs x := rfl
    simp only [Finset.mem_range, not_lt] at hn
    omega
  simpa [LinearMap.sum_apply] using LinearMap.mem_eqLocus.mp (key hf)

end TangleSpace

end Jacobi

end
