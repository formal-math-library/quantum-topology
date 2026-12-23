import Canon.Lemmas.Jacobi.GlueFuse
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Jacobi.Union

/-!
# Diagrammatic differential operators respect the STU and link relations

The operator `∂_C` glues the legs of an open diagram `C` to legs of one free colour `s` of a
diagram `D`. This file shows that its value respects the STU relations of `D` on the components
of the skeleton and the link relations of `D`, on the colour `s` and on the other colours, so
that `∂_C` is defined on every space of diagrams in which `s` is a free colour.
-/

noncomputable section

namespace Jacobi

namespace Diagram

section relabel

variable {V W L : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype L]
  (G : Diagram V L) {m : L → L} (f : V ≃ W)

/-- Renaming the trivalent vertices does not change whether a matching of the legs is proper. -/
theorem glueProper_relabel_iff : (G.relabel f).GlueProper m ↔ G.GlueProper m :=
  glueProper_map_iff _ (legMap_sumCongr (m := m) (m' := m)
    (Equiv.prodCongr f (Equiv.refl (Fin 3))) (Equiv.refl L) (fun _ => rfl)) rfl G

/-- Gluing commutes with renaming the trivalent vertices. -/
theorem glue_relabel (h : G.GlueValid m) (h' : (G.relabel f).GlueValid m) :
    (G.relabel f).glue m h' = (G.glue m h).relabel f := by
  have key := glue_map_sumCongr (m := m) (m' := m) f (Equiv.refl L) (fun _ => rfl) G h h'
  have e : (Equiv.refl L).subtypeEquiv
      (fixed_iff_of_comm (m := m) (m' := m) (Equiv.refl L) (fun _ => rfl))
      = Equiv.refl {l : L // m l = l} := by
    ext x
    rfl
  rw [e] at key
  exact key

end relabel

end Diagram

namespace Space

open Diagram

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L] [Fintype L]

/-- The linear map on the spaces of graphs modulo AS and IHX that glues the legs along an
involution `m`: the class of a graph goes to the class of the glued graph, whose legs are the
legs that `m` fixes, and to zero if the gluing closes a circle without vertices. -/
def glueLegs (m : L → L) (hm : ∀ l, m (m l) = l) :
    Space R L →ₗ[R] Space R {l : L // m l = l} :=
  Space.lift
    (fun _ G => if G.GlueProper m then (G.glue m (glueValid_of_involutive G hm)).cls R else 0)
    (fun n G e => by
      by_cases h : G.GlueProper m
      · rw [if_pos h, if_pos ((glueProper_relabel_iff G e).mpr h),
          glue_relabel G e (glueValid_of_involutive G hm), cls_relabel]
      · rw [if_neg h, if_neg (fun h' => h ((glueProper_relabel_iff G e).mp h'))])
    (fun n G v i j hij => by
      have hiff : (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).GlueProper m ↔
          G.GlueProper m :=
        glueProper_map_iff _ (legMap_swap_inl_inl (v, i) (v, j)) rfl G
      by_cases h : G.GlueProper m
      · rw [if_pos h, if_pos (hiff.mpr h),
          glue_conj_swap G (v, i) (v, j) (glueValid_of_involutive G hm)]
        exact cls_swap_slots _ v hij
      · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), neg_zero])
    (fun n G v w hvw hG => by
      have hiff : ∀ j : Fin 3,
          (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).GlueProper m ↔
            G.GlueProper m :=
        fun j => glueProper_map_iff _ (legMap_swap_inl_inl (v, 2) (w, j)) rfl G
      by_cases h : G.GlueProper m
      · rw [if_pos h, if_pos ((hiff 1).mpr h), if_pos ((hiff 2).mpr h),
          glue_conj_swap G (v, 2) (w, 1) (glueValid_of_involutive G hm),
          glue_conj_swap G (v, 2) (w, 2) (glueValid_of_involutive G hm)]
        exact cls_ihx _ hvw (glue_pair_inl G _ hG)
      · rw [if_neg h, if_neg (fun h' => h ((hiff 1).mp h')),
          if_neg (fun h' => h ((hiff 2).mp h')), add_zero])

/-- The value of the gluing map on the class of a graph on any finite set of vertices. -/
theorem glueLegs_cls {V : Type*} [Fintype V] [DecidableEq V] (m : L → L) (hm : ∀ l, m (m l) = l)
    (G : Diagram V L) :
    glueLegs R m hm (G.cls R)
      = if G.GlueProper m then (G.glue m (glueValid_of_involutive G hm)).cls R else 0 := by
  rw [Diagram.cls, glueLegs, Space.lift_of]
  by_cases h : G.GlueProper m
  · rw [if_pos h, if_pos ((glueProper_relabel_iff G _).mpr h),
      glue_relabel G _ (glueValid_of_involutive G hm), cls_relabel]
  · rw [if_neg h, if_neg (fun h' => h ((glueProper_relabel_iff G _).mp h'))]

end Space

namespace TangleDiagram

open Diagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)
  (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

section stu

variable {p q : D.L} (hpq : p ≠ q)

/-- A leg of the diagram with two legs merged lies at a site exactly when it does in the
original diagram. -/
theorem mem_fuse_legs (t : S) (x : {l : D.L // l ≠ q}) :
    x ∈ (D.fuse p q hpq).legs t ↔ x.1 ∈ D.legs t := by
  change x ∈ (D.legs t).filterMap
    (fun a => if h : a ≠ q then some (⟨a, h⟩ : {l : D.L // l ≠ q}) else none) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hax⟩
    by_cases h : a ≠ q
    · rw [dif_pos h] at hax
      rw [← Option.some.inj hax]
      exact ha
    · rw [dif_neg h] at hax
      exact absurd hax (by simp)
  · intro hx
    exact ⟨x.1, hx, by rw [dif_pos x.2]⟩

/-- The term of STU for a gluing: when `p` and `q` follow each other on a component of the
skeleton and are not glued, the diagram glued after merging them is the difference of the glued
diagram and the diagram glued after exchanging them. -/
theorem of_glueInto_fuse_eq_sub {t : S} {l₁ l₂ : List D.L}
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂)
    (φ : C.L ↪ {l : D.L // l ≠ q}) (hφ : ∀ l, φ l ≠ ⟨p, hpq⟩)
    (h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)))
    (h' : C.GlueAdmissible (D.fuse p q hpq) φ)
    (h'' : C.GlueAdmissible (D.permLegs (Equiv.swap p q))
      (φ.trans (Function.Embedding.subtype _))) :
    TangleSpace.of k κ (C.glueInto (D.fuse p q hpq) φ h')
      = TangleSpace.of k κ (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h)
        - TangleSpace.of k κ (C.glueInto (D.permLegs (Equiv.swap p q))
            (φ.trans (Function.Embedding.subtype _)) h'') := by
  have hp := matching_trans_subtype_inr_left p q hpq φ hφ
  have hq := matching_trans_subtype_inr_right q φ
  have hpq' : (⟨Sum.inr p, hp⟩ : (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
      ≠ ⟨Sum.inr q, hq⟩ := fun e => hpq (Sum.inr_injective (congrArg Subtype.val e))
  obtain ⟨l₁', l₂', hl'⟩ := glueInto_legs_eq_append C D _ hp hq h hl
  have e1 := TangleSpace.of_iso (k := k) (glueInto_fuse_iso C D hpq φ hφ κ h h' hpq')
  have e2 := TangleSpace.of_stu (k := k) (κ := κ) _ hpq' ht hl'
  have e3 := TangleSpace.of_iso (k := k) (glueInto_permLegs_iso C D _ hp hq κ h h'')
  exact e1.trans (e2.trans (congrArg (fun x => _ - x) e3.symm))

end stu

/-- The operator `∂_C`, taken at a free colour `s`, respects the STU relations on the components
of the skeleton. -/
theorem diffOp_stu (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (t : S)
    (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    C.diffOp k κ s (D.fuse p q hpq)
      = C.diffOp k κ s D - C.diffOp k κ s (D.permLegs (Equiv.swap p q)) := by
  have hts : t ≠ s := by
    rintro rfl
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
  have hpt : p ∈ D.legs t := by rw [hl]; simp
  have hqt : q ∈ D.legs t := by rw [hl]; simp
  have hps : p ∉ D.legs s := fun h => D.legs_disjoint t s hts hpt h
  have hqs : q ∉ D.legs s := fun h => D.legs_disjoint t s hts hqt h
  have hperm : (D.permLegs (Equiv.swap p q)).legs s = D.legs s := by
    change (D.legs s).map (Equiv.swap p q) = D.legs s
    exact map_eq_self fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hps (h ▸ hx)) (fun h => hqs (h ▸ hx))
  classical
  have hF : C.diffOp k κ s (D.fuse p q hpq) = ∑ φ : C.L ↪ {l : D.L // l ≠ q},
      if h : (∀ l, φ l ∈ (D.fuse p q hpq).legs s) ∧ C.GlueAdmissible (D.fuse p q hpq) φ then
        TangleSpace.of k κ (C.glueInto (D.fuse p q hpq) φ h.2) else 0 := by
    unfold diffOp
    exact Finset.sum_congr rfl fun φ _ => by congr
  have hD : C.diffOp k κ s D = ∑ φ : C.L ↪ D.L,
      if h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ then
        TangleSpace.of k κ (C.glueInto D φ h.2) else 0 := by
    unfold diffOp
    exact Finset.sum_congr rfl fun φ _ => by congr
  have hP : C.diffOp k κ s (D.permLegs (Equiv.swap p q)) = ∑ φ : C.L ↪ D.L,
      if h : (∀ l, φ l ∈ (D.permLegs (Equiv.swap p q)).legs s) ∧
          C.GlueAdmissible (D.permLegs (Equiv.swap p q)) φ then
        TangleSpace.of k κ (C.glueInto (D.permLegs (Equiv.swap p q)) φ h.2) else 0 := by
    unfold diffOp
    exact Finset.sum_congr rfl fun φ _ => by congr
  rw [hF, hD, hP, ← Finset.sum_sub_distrib]
  refine Fintype.sum_of_injective
    (fun φ : C.L ↪ {l : D.L // l ≠ q} => φ.trans (Function.Embedding.subtype _)) ?_ _ _ ?_ ?_
  · intro a b hab
    ext l
    exact congrArg (fun f : C.L ↪ D.L => f l) hab
  · intro φ' hφ'
    have hex : ∃ l, φ' l = q := by
      by_contra hne
      exact hφ' ⟨⟨fun l => ⟨φ' l, fun h => hne ⟨l, h⟩⟩,
        fun a b hab => φ'.injective (congrArg Subtype.val hab)⟩, rfl⟩
    obtain ⟨l, hl⟩ := hex
    have h1 : ¬ ((∀ l, φ' l ∈ D.legs s) ∧ C.GlueAdmissible D φ') :=
      fun h => hqs (hl ▸ h.1 l)
    have h2 : ¬ ((∀ l, φ' l ∈ (D.permLegs (Equiv.swap p q)).legs s) ∧
        C.GlueAdmissible (D.permLegs (Equiv.swap p q)) φ') :=
      fun h => hqs (hl ▸ (hperm ▸ h.1 l))
    exact (congrArg₂ (fun a b => a - b) (dif_neg h1) (dif_neg h2)).trans
      (sub_zero (0 : TangleSpace k κ))
  · intro φ
    by_cases hlegs : ∀ l, (φ l).1 ∈ D.legs s
    · have hφ : ∀ l, φ l ≠ ⟨p, hpq⟩ := fun l h =>
        hps (by have := hlegs l; rwa [h] at this)
      have hadm := glueAdmissible_fuse_iff C D hpq φ hφ
      by_cases ha : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
      · have c1 : (∀ l, φ l ∈ (D.fuse p q hpq).legs s) ∧
            C.GlueAdmissible (D.fuse p q hpq) φ :=
          ⟨fun l => (mem_fuse_legs D hpq s _).mpr (hlegs l), hadm.mpr ha⟩
        have c2 : (∀ l, (φ.trans (Function.Embedding.subtype _)) l ∈ D.legs s) ∧
            C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)) := ⟨hlegs, ha⟩
        have c3 : (∀ l, (φ.trans (Function.Embedding.subtype _)) l
              ∈ (D.permLegs (Equiv.swap p q)).legs s) ∧
            C.GlueAdmissible (D.permLegs (Equiv.swap p q))
              (φ.trans (Function.Embedding.subtype _)) :=
          ⟨fun l => hperm ▸ hlegs l, ha⟩
        refine (dif_pos c1).trans
          ((of_glueInto_fuse_eq_sub C D k κ hpq ht hl φ hφ ha c1.2 c3.2).trans ?_)
        congr 1
        · symm
          exact dif_pos c2
        · symm
          exact dif_pos c3
      · have c1 : ¬ ((∀ l, φ l ∈ (D.fuse p q hpq).legs s) ∧
            C.GlueAdmissible (D.fuse p q hpq) φ) := fun h => ha (hadm.mp h.2)
        have c2 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l ∈ D.legs s) ∧
            C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))) := fun h => ha h.2
        have c3 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l
              ∈ (D.permLegs (Equiv.swap p q)).legs s) ∧
            C.GlueAdmissible (D.permLegs (Equiv.swap p q))
              (φ.trans (Function.Embedding.subtype _))) := fun h => ha h.2
        refine (dif_neg c1).trans ?_
        symm
        exact (congrArg₂ (fun a b => a - b) (dif_neg c2) (dif_neg c3)).trans
          (sub_zero (0 : TangleSpace k κ))
    · have c1 : ¬ ((∀ l, φ l ∈ (D.fuse p q hpq).legs s) ∧
          C.GlueAdmissible (D.fuse p q hpq) φ) :=
        fun h => hlegs fun l => (mem_fuse_legs D hpq s _).mp (h.1 l)
      have c2 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l ∈ D.legs s) ∧
          C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))) := fun h => hlegs h.1
      have c3 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l
            ∈ (D.permLegs (Equiv.swap p q)).legs s) ∧
          C.GlueAdmissible (D.permLegs (Equiv.swap p q))
            (φ.trans (Function.Embedding.subtype _))) :=
        fun h => hlegs fun l => hperm ▸ h.1 l
      refine (dif_neg c1).trans ?_
      symm
      exact (congrArg₂ (fun a b => a - b) (dif_neg c2) (dif_neg c3)).trans
        (sub_zero (0 : TangleSpace k κ))

end TangleDiagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

/-- A graph in which some trivalent vertex is not joined to a leg goes to zero in the space of
diagrams on a skeleton. -/
theorem ofGraph_cls_of_not_legLinked (D : TangleDiagram S) {V : Type} [Fintype V]
    [DecidableEq V] (G : Diagram V D.L) (h : ¬ G.LegLinked) : ofGraph κ D (G.cls k) = 0 := by
  have h' : ¬ (G.relabel (Fintype.equivFin V)).LegLinked :=
    fun h' => h ((legLinked_relabel_iff _).mp h')
  rw [Diagram.cls, ofGraph, Space.lift_of, dif_neg h']

end TangleSpace

namespace TangleDiagram

open Diagram

variable {S : Type} (C : TangleDiagram Unit) (k : Type*) [CommRing k] (κ : S → SiteKind)

open Classical in
/-- Gluing `C` into the diagrams that share the legs of `D'` is a linear function of the graph:
the class of the glued diagram, or zero if the gluing is not admissible, is the image of the
class of the disjoint union of the two graphs under the gluing map followed by the map that
places a graph on the legs of one glued diagram. -/
theorem ofGraph_glueLegs_cls_sum (D' : TangleDiagram S) (φ : C.L ↪ D'.L)
    (h₀ : C.GlueAdmissible D' φ) {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V D'.L)
    (hG : G.LegLinked) :
    TangleSpace.ofGraph κ (C.glueInto D' φ h₀)
        (Space.glueLegs k (matching φ) (matching_matching φ) ((C.graph.sum G).cls k))
      = if h : C.GlueAdmissible (D'.withGraph G hG) φ then
          TangleSpace.of k κ (C.glueInto (D'.withGraph G hG) φ h) else 0 := by
  classical
  have hv : (C.graph.sum G).GlueValid (matching φ) :=
    glueValid_of_involutive _ (matching_matching φ)
  rw [Space.glueLegs_cls]
  by_cases hP : (C.graph.sum G).GlueProper (matching φ)
  · rw [if_pos hP]
    by_cases hL : ((C.graph.sum G).glue (matching φ) hv).LegLinked
    · have h : C.GlueAdmissible (D'.withGraph G hG) φ := ⟨hv, hP, hL⟩
      rw [dif_pos h]
      exact TangleSpace.ofGraph_cls κ (C.glueInto D' φ h₀) _ hL
    · have h : ¬ C.GlueAdmissible (D'.withGraph G hG) φ := fun ⟨_, _, h3⟩ => hL h3
      rw [dif_neg h]
      exact TangleSpace.ofGraph_cls_of_not_legLinked κ (C.glueInto D' φ h₀) _ hL
  · have h : ¬ C.GlueAdmissible (D'.withGraph G hG) φ := fun ⟨_, h2, _⟩ => hP h2
    rw [if_neg hP, dif_neg h]
    exact map_zero _

variable (D : TangleDiagram S) (ℓ : D.L)

/-- The Kirchhoff law for the edge of `ℓ` in the space of graphs: the graphs in which `ℓ` is
merged into each of the other legs have classes with sum zero. -/
theorem sum_cls_fuse_graph [Invertible (2 : k)] :
    ∑ v : {v : D.L // v ≠ ℓ},
      (Diagram.cls k (D.fuse v.1 ℓ v.2).graph : Space k {l : D.L // l ≠ ℓ}) = 0 := by
  classical
  have hgraph : ∀ v : {v : D.L // v ≠ ℓ}, (D.fuse v.1 ℓ v.2).graph =
      ((D.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
        (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))) := by
    intro v
    rw [cutLeg, ofPerm_conj, ofPerm_conj, ← fuseEquiv_eq_cutEquiv]
    rfl
  have key := sum_cls_cutLeg_conj (R := k) D.graph ℓ Set.univ (fun _ _ _ _ => Set.mem_univ _)
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  rw [if_pos (Set.mem_univ _)]
  have e : (Diagram.cls k (D.fuse v.1 ℓ v.2).graph : Space k {l : D.L // l ≠ ℓ})
      = - Diagram.cls k
        ((D.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))) :=
    (congrArg (Diagram.cls k) (hgraph v)).trans
      (cls_swap_slots (R := k) _ none (i := 0) (j := 1) (by decide))
  exact (congrArg Neg.neg e).trans (neg_neg _)

/-- The Kirchhoff law for the edge of `ℓ`, next to a fixed graph. -/
theorem sum_cls_sum_fuse_graph [Invertible (2 : k)] :
    ∑ v : {v : D.L // v ≠ ℓ},
      (Diagram.cls k (C.graph.sum (D.fuse v.1 ℓ v.2).graph) :
        Space k (C.L ⊕ {l : D.L // l ≠ ℓ}))
        = 0 := by
  have h : ∀ v : {v : D.L // v ≠ ℓ},
      (Diagram.cls k (C.graph.sum (D.fuse v.1 ℓ v.2).graph) :
        Space k (C.L ⊕ {l : D.L // l ≠ ℓ}))
        = Space.union k (C.graph.cls k)
          (Diagram.cls k (D.fuse v.1 ℓ v.2).graph : Space k {l : D.L // l ≠ ℓ}) :=
    fun v => (Space.union_cls_cls k _ _).symm
  rw [Finset.sum_congr rfl fun v _ => h v, ← map_sum, sum_cls_fuse_graph, map_zero]

section gluedLeg

variable {C} {D}

/-- The leg of `D` that a leg of a diagram glued from `C` and `D` comes from. -/
def gluedLeg (φ : C.L ↪ D.L) (w : {x : C.L ⊕ D.L // matching φ x = x}) : D.L :=
  Sum.elim φ id w.1

/-- A leg of a glued diagram is the leg of `D` that it comes from. -/
theorem inr_gluedLeg (φ : C.L ↪ D.L) (w : {x : C.L ⊕ D.L // matching φ x = x}) :
    Sum.inr (gluedLeg φ w) = w.1 := by
  obtain ⟨y, hy, -⟩ := (matching_eq_self_iff φ w.1).mp w.2
  rw [gluedLeg, hy]
  rfl

/-- Distinct legs of a glued diagram come from distinct legs of `D`. -/
theorem gluedLeg_injective (φ : C.L ↪ D.L) : Function.Injective (gluedLeg φ) := fun a b h =>
  Subtype.ext (by rw [← inr_gluedLeg, ← inr_gluedLeg, h])

/-- A leg of a glued diagram lies at a site exactly when the leg of `D` that it comes from
does. -/
theorem mem_glueInto_legs (φ : C.L ↪ D.L) (h : C.GlueAdmissible D φ) (t : S)
    (w : {x : C.L ⊕ D.L // matching φ x = x}) :
    w ∈ (C.glueInto D φ h).legs t ↔ gluedLeg φ w ∈ D.legs t := by
  change w ∈ (D.legs t).filterMap (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
    some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, haw⟩
    by_cases hfix : matching φ (Sum.inr a) = Sum.inr a
    · rw [dif_pos hfix] at haw
      rw [← Option.some.inj haw]
      exact ha
    · rw [dif_neg hfix] at haw
      exact absurd haw (by simp)
  · intro hw
    have hfix : matching φ (Sum.inr (gluedLeg φ w)) = Sum.inr (gluedLeg φ w) := by
      rw [inr_gluedLeg]
      exact w.2
    refine ⟨gluedLeg φ w, hw, ?_⟩
    rw [dif_pos hfix]
    exact congrArg some (Subtype.ext (inr_gluedLeg φ w))

/-- Merging a leg into equal legs gives equal diagrams. -/
theorem fuse_congr_left (D : TangleDiagram S) {p p' q : D.L} (h : p = p') (hpq : p ≠ q)
    (hpq' : p' ≠ q) : D.fuse p q hpq = D.fuse p' q hpq' := by
  subst h
  rfl

end gluedLeg

section link

variable {k} (φ : C.L ↪ {l : D.L // l ≠ ℓ})

open Classical in
/-- For a family `A` of legs of `D` that are not glued: the sum, over the legs `v` in `A`, of the
diagrams glued after merging `ℓ` into `v`, is the sum, over the legs of the glued diagram that
come from `A`, of the glued diagram with `ℓ` merged into them; both vanish if the gluing is not
admissible. -/
theorem sum_of_glueInto_fuse (A : D.L → Prop) [DecidablePred A]
    (hA : ∀ v, A v → ∀ l, (φ l).1 ≠ v) :
    ∑ v : {v : D.L // v ≠ ℓ},
        (if A v.1 then
          (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
            TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
        else 0)
      = if h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)) then
          ∑ w : {w : {x : C.L ⊕ D.L // matching (φ.trans (Function.Embedding.subtype _)) x = x} //
              w ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩},
            (if A (gluedLeg _ w.1) then
              TangleSpace.of k κ ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
                w.1 ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ w.2)
            else 0)
        else 0 := by
  have hφ : ∀ v : {v : D.L // v ≠ ℓ}, A v.1 → ∀ l, φ l ≠ ⟨v.1, v.2⟩ :=
    fun v hv l h => hA v.1 hv l (congrArg Subtype.val h)
  by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
  · rw [dif_pos h]
    symm
    refine Fintype.sum_of_injective
      (fun w : {w : {x : C.L ⊕ D.L //
          matching (φ.trans (Function.Embedding.subtype _)) x = x} //
          w ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩} =>
        (⟨gluedLeg _ w.1, fun e => w.2 (Subtype.ext ((inr_gluedLeg _ w.1).symm.trans
          (congrArg Sum.inr e)))⟩ : {v : D.L // v ≠ ℓ})) ?_ _ _ ?_ ?_
    · intro a b hab
      exact Subtype.ext (gluedLeg_injective _ (congrArg Subtype.val hab))
    · intro v hv
      by_cases hAv : A v.1
      · exfalso
        apply hv
        have hfix := matching_trans_subtype_inr_left v.1 ℓ v.2 φ (hφ v hAv)
        exact ⟨⟨⟨Sum.inr v.1, hfix⟩, fun e => v.2 (Sum.inr_injective (congrArg Subtype.val e))⟩,
          rfl⟩
      · rw [if_neg hAv]
    · intro w
      by_cases hAw : A (gluedLeg _ w.1)
      · have hφw := hφ ⟨gluedLeg _ w.1, fun e => w.2 (Subtype.ext ((inr_gluedLeg _ w.1).symm.trans
          (congrArg Sum.inr e)))⟩ hAw
        have hadm := (glueAdmissible_fuse_iff C D _ φ hφw).mpr h
        rw [if_pos hAw, if_pos hAw, dif_pos hadm]
        have hp := matching_trans_subtype_inr_left (gluedLeg _ w.1) ℓ _ φ hφw
        have hpq' : (⟨Sum.inr (gluedLeg _ w.1), hp⟩ :
            (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
            ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ :=
          fun e => w.2 (Subtype.ext ((inr_gluedLeg _ w.1).symm.trans (congrArg Subtype.val e)))
        have e1 := TangleSpace.of_iso (k := k) (glueInto_fuse_iso C D _ φ hφw κ h hadm hpq')
        have e2 : (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
            ⟨Sum.inr (gluedLeg _ w.1), hp⟩
            ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ hpq'
            = (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse w.1
              ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ w.2 :=
          fuse_congr_left _ (Subtype.ext (inr_gluedLeg _ w.1)) _ _
        exact (congrArg (TangleSpace.of k κ) e2).symm.trans e1.symm
      · rw [if_neg hAw, if_neg hAw]
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hAv : A v.1
    · rw [if_pos hAv, dif_neg (fun h' => h ((glueAdmissible_fuse_iff C D v.2 φ (hφ v hAv)).mp h'))]
    · rw [if_neg hAv]

open Classical in
/-- The Kirchhoff law for the edge of `ℓ`, after gluing: the diagrams glued after merging `ℓ` into
each of the other legs of `D`, glued or not, have classes with sum zero, where the gluings that
are not admissible count as zero. -/
theorem sum_of_glueInto_fuse_eq_zero [Invertible (2 : k)] :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
        TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0) = 0 := by
  by_cases hex : ∃ v₀ : {v : D.L // v ≠ ℓ}, C.GlueAdmissible (D.fuse v₀.1 ℓ v₀.2) φ
  · obtain ⟨v₀, h₀⟩ := hex
    let Θ : Space k (C.L ⊕ {l : D.L // l ≠ ℓ}) →ₗ[k] TangleSpace k κ :=
      (TangleSpace.ofGraph κ (C.glueInto (D.fuse v₀.1 ℓ v₀.2) φ h₀) :
          Space k {x : C.L ⊕ {l : D.L // l ≠ ℓ} // matching φ x = x} →ₗ[k] TangleSpace k κ).comp
        (Space.glueLegs k (matching φ) (matching_matching φ))
    have key : ∀ v : {v : D.L // v ≠ ℓ},
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
        = Θ (Diagram.cls k (C.graph.sum (D.fuse v.1 ℓ v.2).graph) :
              Space k (C.L ⊕ {l : D.L // l ≠ ℓ})) :=
      fun v => (ofGraph_glueLegs_cls_sum C k κ (D.fuse v₀.1 ℓ v₀.2) φ h₀
        (D.fuse v.1 ℓ v.2).graph (D.fuse v.1 ℓ v.2).linked_leg).symm
    refine (Finset.sum_congr rfl fun v _ => key v).trans ?_
    exact (map_sum Θ _ _).symm.trans
      ((congrArg Θ (sum_cls_sum_fuse_graph C k D ℓ)).trans (map_zero Θ))
  · exact Finset.sum_eq_zero fun v _ => dif_neg (fun h => hex ⟨v, h⟩)

open Classical in
/-- The terms of a link relation of `D` for one way of gluing: when the legs of `C` are glued to
legs of the colour `s`, the diagrams glued after merging a leg `ℓ` of a colour with link
relations into the other legs of its colour have classes with sum zero. -/
theorem sum_of_glueInto_fuse_link [Invertible (2 : k)] {s t : S}
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t)
    (hφs : ∀ l, (φ l).1 ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
      else 0) = 0 := by
  -- the link relation of a glued diagram
  have hlink : ∀ h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)),
      ∑ w : {w : {x : C.L ⊕ D.L // matching (φ.trans (Function.Embedding.subtype _)) x = x} //
          w ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩},
        (if gluedLeg _ w.1 ∈ D.legs t then
          TangleSpace.of k κ ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
            w.1 ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ w.2)
        else 0) = 0 := by
    intro h
    have hℓ' : (⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ :
        (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
        ∈ (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).legs t :=
      (mem_glueInto_legs _ h t _).mpr hℓ
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_)
      (TangleSpace.of_link (k := k) (κ := κ) _ ht hℓ')
    exact if_congr (mem_glueInto_legs _ h t w.1).symm rfl rfl
  by_cases hts : t = s
  · subst hts
    -- the legs of the other colours are not glued
    have hother := sum_of_glueInto_fuse C κ D ℓ φ (k := k) (fun v => v ∉ D.legs t)
      (fun v hv l e => hv (e ▸ hφs l))
    have hother0 : ∑ v : {v : D.L // v ≠ ℓ},
        (if v.1 ∉ D.legs t then
          (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
            TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
        else 0) = 0 := by
      rw [hother]
      by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
      · rw [dif_pos h]
        have hall := TangleSpace.sum_fuse_eq_zero (k := k) (κ := κ)
          (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h)
          ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ Set.univ
          (fun _ _ _ _ => Set.mem_univ _)
        have hsplit := Finset.sum_add_distrib (s := Finset.univ)
          (f := fun w : {w : {x : C.L ⊕ D.L //
              matching (φ.trans (Function.Embedding.subtype _)) x = x} //
              w ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩} =>
            if gluedLeg _ w.1 ∈ D.legs t then
              TangleSpace.of k κ ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
                w.1 ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ w.2)
            else 0)
          (g := fun w : {w : {x : C.L ⊕ D.L //
              matching (φ.trans (Function.Embedding.subtype _)) x = x} //
              w ≠ ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩} =>
            if gluedLeg _ w.1 ∉ D.legs t then
              TangleSpace.of k κ ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
                w.1 ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ w.2)
            else 0)
        rw [hlink h, zero_add] at hsplit
        rw [← hsplit]
        refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) hall
        rw [if_pos (Set.mem_univ _)]
        by_cases hw : gluedLeg _ w.1 ∈ D.legs t
        · rw [if_pos hw, if_neg (not_not.mpr hw), add_zero]
        · rw [if_neg hw, if_pos hw, zero_add]
      · rw [dif_neg h]
    have hall := sum_of_glueInto_fuse_eq_zero C κ D ℓ φ (k := k)
    have hsplit := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun v : {v : D.L // v ≠ ℓ} =>
        if v.1 ∈ D.legs t then
          (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
            TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
        else 0)
      (g := fun v : {v : D.L // v ≠ ℓ} =>
        if v.1 ∉ D.legs t then
          (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
            TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
        else 0)
    rw [hother0, add_zero] at hsplit
    rw [← hsplit]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) hall
    by_cases hv : v.1 ∈ D.legs t
    · rw [if_pos hv, if_neg (not_not.mpr hv), add_zero]
    · rw [if_neg hv, if_pos hv, zero_add]
  · have hmain := sum_of_glueInto_fuse C κ D ℓ φ (k := k) (fun v => v ∈ D.legs t)
      (fun v hv l e => D.legs_disjoint t s hts hv (e ▸ hφs l))
    rw [hmain]
    by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
    · rw [dif_pos h]
      exact hlink h
    · rw [dif_neg h]

end link

end TangleDiagram

namespace TangleDiagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)
  (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

open Classical in
/-- The value of `∂_C` on a diagram with two legs merged, with the two conditions on a way of
gluing separated: the legs of `C` go to legs of the colour `s`, and the gluing is admissible. -/
theorem diffOp_fuse_eq (p q : D.L) (hpq : p ≠ q) :
    C.diffOp k κ s (D.fuse p q hpq) = ∑ φ : C.L ↪ {l : D.L // l ≠ q},
      (if ∀ l, (φ l).1 ∈ D.legs s then
        (if h : C.GlueAdmissible (D.fuse p q hpq) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse p q hpq) φ h) else 0)
      else 0) := by
  unfold diffOp
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hL : ∀ l, (φ l).1 ∈ D.legs s
  · have hL' : ∀ l, φ l ∈ (D.fuse p q hpq).legs s := fun l => (mem_fuse_legs D hpq s _).mpr (hL l)
    by_cases ha : C.GlueAdmissible (D.fuse p q hpq) φ
    · refine (dif_pos ⟨hL', ha⟩).trans ?_
      symm
      exact (if_pos hL).trans (dif_pos ha)
    · refine (dif_neg (fun h => ha h.2)).trans ?_
      symm
      exact (if_pos hL).trans (dif_neg ha)
  · refine (dif_neg (fun h => hL fun l => (mem_fuse_legs D hpq s _).mp (h.1 l))).trans ?_
    symm
    exact if_neg hL

/-- The operator `∂_C`, taken at a colour `s`, respects the link relations: those of the colour
`s` itself, if it carries link relations, and those of the other colours. -/
theorem diffOp_link [Invertible (2 : k)] (t : S) (ℓ : D.L)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then C.diffOp k κ s (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  classical
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then C.diffOp k κ s (D.fuse v.1 ℓ v.2) else 0)
      = ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
        (if ∀ l, (φ l).1 ∈ D.legs s then
          (if v.1 ∈ D.legs t then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
        else 0) := by
    intro v
    by_cases hv : v.1 ∈ D.legs t
    · rw [if_pos hv, diffOp_fuse_eq]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [if_pos hv]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun φ _ => ?_
      rw [if_neg hv, ite_self]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hL : ∀ l, (φ l).1 ∈ D.legs s
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => if_pos hL) ?_
    exact sum_of_glueInto_fuse_link C κ D ℓ φ ht hℓ hL
  · exact Finset.sum_eq_zero fun v _ => if_neg hL

end TangleDiagram

end Jacobi

end
