import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Lemmas.Jacobi.GlueInto
import Mathlib.Data.List.FinRange

/-!
# Joining the legs of two colours

The bipartite contraction of two plain colours `s` and `t`: the class of a diagram goes to the
sum, over all ways of joining every leg of colour `s` to a leg of colour `t` by an edge so that
no leg of these colours is left, of the classes of the diagrams so obtained. The edges are glued
in as the open diagram of parallel struts, so that the operator is a sum of glued diagrams as
the diagrammatic differential operators are, with a site for every leg of the glued diagram.

## Main definitions

* `Jacobi.TangleDiagram.openStruts`: parallel struts as an open diagram.
* `Jacobi.TangleDiagram.glueSum`: the sum of all ways of gluing an open diagram into a diagram,
  each of its legs to a leg at a prescribed site.
* `Jacobi.TangleSpace.contract`: the contraction of two plain colours.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

/-- The open diagram of `n` parallel struts: no trivalent vertices, the legs `Sum.inl i` and
`Sum.inr i` for `i < n`, and an edge joining `Sum.inl i` to `Sum.inr i` for every `i`. -/
def openStruts (n : ℕ) : TangleDiagram Unit where
  V := Empty
  L := Fin n ⊕ Fin n
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin n) (Fin n))
      pair_pair := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · rfl
        · rfl
      pair_ne := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)
        · exact fun h => Sum.inl_ne_inr (Sum.inr_injective h) }
  legs _ := (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr
  legs_nodup _ := by
    refine List.Nodup.append ((List.nodup_finRange n).map Sum.inl_injective)
      ((List.nodup_finRange n).map Sum.inr_injective) ?_
    intro a ha hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hb
    exact Sum.inr_ne_inl hj
  legs_disjoint u u' huu' := absurd (Subsingleton.elim u u') huu'
  legs_cover l := by
    refine ⟨(), ?_⟩
    rcases l with i | i
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  linked_leg v := v.elim

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)

open Classical in
/-- The sum of all ways of gluing the open diagram `C` into the diagram `D`, the leg `l` of `C`
to a leg of `D` placed at the site `A l`: the sum, over the injective maps `φ` from the legs of
`C` to the legs of `D` with `φ l` at the site `A l`, of the classes of the glued diagrams, where
only those gluings count that give a diagram with a leg on each connected component. For a
constant `A` this is `Jacobi.TangleDiagram.diffOp`. -/
def glueSum (k : Type*) [CommRing k] (κ : S → SiteKind) (C : TangleDiagram Unit) (A : C.L → S)
    (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ φ : C.L ↪ D.L,
    if h : (∀ l, φ l ∈ D.legs (A l)) ∧ C.GlueAdmissible D φ then
      TangleSpace.of k κ (C.glueInto D φ h.2)
    else 0

variable (k : Type*) [CommRing k] (κ : S → SiteKind) (A : C.L → S)

/-- The sum of the glued diagrams changes sign when the cyclic order at a vertex of the
argument is reversed. -/
theorem glueSum_swapSlots_right (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    C.glueSum k κ A (D.swapSlots v i j) = - C.glueSum k κ A D := by
  unfold glueSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_neg (and_congr Iff.rfl (glueAdmissible_swapSlots_right_iff C D φ v i j))
    fun h h' => of_glueInto_swapSlots_right C D φ k _ v hij h.2 h'.2

/-- The sum of the glued diagrams respects the IHX relation in its argument. -/
theorem glueSum_ihx_right (v w : D.V) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    C.glueSum k κ A D = C.glueSum k κ A (D.ihxSwap v w 1 hD (by decide))
      + C.glueSum k κ A (D.ihxSwap v w 2 hD (by decide)) := by
  unfold glueSum
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_add
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_right_iff C D φ v w 1 hD (by decide)))
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_right_iff C D φ v w 2 hD (by decide)))
    fun h h1 h2 => of_glueInto_ihx_right C D φ k _ v w hD hvw h.2 h1.2 h2.2

/-- The sum of the glued diagrams takes the same value on identified diagrams. -/
theorem glueSum_iso_right {D E : TangleDiagram S} (hDE : Iso κ D E) :
    C.glueSum k κ A E = C.glueSum k κ A D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := hDE
  have hperm : ∀ t, (E.legs t).Perm ((D.legs t).map g) :=
    fun t => SiteKind.SameLegs.perm (hlegs t)
  unfold glueSum
  symm
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl C.L) g) _ _ fun φ => ?_
  have hφ : ∀ l, (Equiv.embeddingCongr (Equiv.refl C.L) g φ) ((Equiv.refl C.L) l) = g (φ l) :=
    fun l => rfl
  have hleg : (∀ l, (Equiv.embeddingCongr (Equiv.refl C.L) g φ) l ∈ E.legs (A l)) ↔
      ∀ l, φ l ∈ D.legs (A l) := by
    refine forall_congr' fun l => ?_
    rw [List.Perm.mem_iff (hperm (A l))]
    exact List.mem_map_of_injective g.injective
  exact (dite_zero_congr
    (and_congr hleg (glueAdmissible_iso_iff (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) f g hgraph φ _ hφ)).symm
    fun h h' => (TangleSpace.of_iso (glueInto_iso (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) f g hgraph φ _ hφ κ hlegs h'.2 h.2)).symm)

/-- The sum of the glued diagrams is the same for identified open diagrams, the sites of the
legs being carried along. -/
theorem glueSum_iso_left {C C' : TangleDiagram Unit} (f : C.V ≃ C'.V) (g : C.L ≃ C'.L)
    (hgraph : C'.graph = C.graph.map (halfEdgeEquiv f g)) (A : C.L → S) (D : TangleDiagram S) :
    C'.glueSum k κ (A ∘ g.symm) D = C.glueSum k κ A D := by
  unfold glueSum
  symm
  refine Fintype.sum_equiv (Equiv.embeddingCongr g (Equiv.refl D.L)) _ _ fun φ => ?_
  have hφ : ∀ l, (Equiv.embeddingCongr g (Equiv.refl D.L) φ) (g l) = (Equiv.refl D.L) (φ l) := by
    intro l
    change φ (g.symm (g l)) = φ l
    rw [g.symm_apply_apply]
  have hleg : (∀ l', (Equiv.embeddingCongr g (Equiv.refl D.L) φ) l' ∈ D.legs ((A ∘ g.symm) l')) ↔
      ∀ l, φ l ∈ D.legs (A l) := by
    rw [← g.forall_congr_right]
    refine forall_congr' fun l => ?_
    rw [hφ, Function.comp_apply, g.symm_apply_apply]
    rfl
  have hsame : ∀ t, (κ t).SameLegs (D.legs t) ((D.legs t).map (Equiv.refl D.L)) :=
    fun t => SiteKind.SameLegs.of_eq _ (by simp)
  exact (dite_zero_congr
    (and_congr hleg (glueAdmissible_iso_iff f g hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ _ hφ)).symm
    fun h h' => (TangleSpace.of_iso (glueInto_iso f g hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ _ hφ κ hsame h'.2 h.2)).symm)

open Classical in
/-- The value of the sum of the glued diagrams on a diagram with two legs merged, with the two
conditions on a way of gluing separated: the legs of `C` go to legs at the prescribed sites,
and the gluing is admissible. -/
theorem glueSum_fuse_eq (p q : D.L) (hpq : p ≠ q) :
    C.glueSum k κ A (D.fuse p q hpq) = ∑ φ : C.L ↪ {l : D.L // l ≠ q},
      (if ∀ l, (φ l).1 ∈ D.legs (A l) then
        (if h : C.GlueAdmissible (D.fuse p q hpq) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse p q hpq) φ h) else 0)
      else 0) := by
  unfold glueSum
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hL : ∀ l, (φ l).1 ∈ D.legs (A l)
  · have hL' : ∀ l, φ l ∈ (D.fuse p q hpq).legs (A l) :=
      fun l => (mem_fuse_legs D hpq (A l) _).mpr (hL l)
    by_cases ha : C.GlueAdmissible (D.fuse p q hpq) φ
    · refine (dif_pos ⟨hL', ha⟩).trans ?_
      symm
      exact (if_pos hL).trans (dif_pos ha)
    · refine (dif_neg (fun h => ha h.2)).trans ?_
      symm
      exact (if_pos hL).trans (dif_neg ha)
  · refine (dif_neg (fun h => hL fun l => (mem_fuse_legs D hpq (A l) _).mp (h.1 l))).trans ?_
    symm
    exact if_neg hL

/-- The sum of the glued diagrams respects the STU relations on a component of the skeleton
that is not one of the sites of the glued legs. -/
theorem glueSum_stu (t : S) (hA : ∀ l, A l ≠ t) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    C.glueSum k κ A (D.fuse p q hpq)
      = C.glueSum k κ A D - C.glueSum k κ A (D.permLegs (Equiv.swap p q)) := by
  have hpt : p ∈ D.legs t := by rw [hl]; simp
  have hqt : q ∈ D.legs t := by rw [hl]; simp
  have hps : ∀ l, p ∉ D.legs (A l) := fun l h => D.legs_disjoint t (A l) (hA l).symm hpt h
  have hqs : ∀ l, q ∉ D.legs (A l) := fun l h => D.legs_disjoint t (A l) (hA l).symm hqt h
  have hperm : ∀ l, (D.permLegs (Equiv.swap p q)).legs (A l) = D.legs (A l) := by
    intro l
    change (D.legs (A l)).map (Equiv.swap p q) = D.legs (A l)
    exact map_eq_self fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hps l (h ▸ hx)) (fun h => hqs l (h ▸ hx))
  classical
  have hF : C.glueSum k κ A (D.fuse p q hpq) = ∑ φ : C.L ↪ {l : D.L // l ≠ q},
      if h : (∀ l, φ l ∈ (D.fuse p q hpq).legs (A l)) ∧ C.GlueAdmissible (D.fuse p q hpq) φ then
        TangleSpace.of k κ (C.glueInto (D.fuse p q hpq) φ h.2) else 0 := by
    unfold glueSum
    exact Finset.sum_congr rfl fun φ _ => by congr
  have hD : C.glueSum k κ A D = ∑ φ : C.L ↪ D.L,
      if h : (∀ l, φ l ∈ D.legs (A l)) ∧ C.GlueAdmissible D φ then
        TangleSpace.of k κ (C.glueInto D φ h.2) else 0 := by
    unfold glueSum
    exact Finset.sum_congr rfl fun φ _ => by congr
  have hP : C.glueSum k κ A (D.permLegs (Equiv.swap p q)) = ∑ φ : C.L ↪ D.L,
      if h : (∀ l, φ l ∈ (D.permLegs (Equiv.swap p q)).legs (A l)) ∧
          C.GlueAdmissible (D.permLegs (Equiv.swap p q)) φ then
        TangleSpace.of k κ (C.glueInto (D.permLegs (Equiv.swap p q)) φ h.2) else 0 := by
    unfold glueSum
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
    have h1 : ¬ ((∀ l, φ' l ∈ D.legs (A l)) ∧ C.GlueAdmissible D φ') :=
      fun h => hqs l (hl ▸ h.1 l)
    have h2 : ¬ ((∀ l, φ' l ∈ (D.permLegs (Equiv.swap p q)).legs (A l)) ∧
        C.GlueAdmissible (D.permLegs (Equiv.swap p q)) φ') :=
      fun h => hqs l (hl ▸ (hperm l ▸ h.1 l))
    exact (congrArg₂ (fun a b => a - b) (dif_neg h1) (dif_neg h2)).trans
      (sub_zero (0 : TangleSpace k κ))
  · intro φ
    by_cases hlegs : ∀ l, (φ l).1 ∈ D.legs (A l)
    · have hφ : ∀ l, φ l ≠ ⟨p, hpq⟩ := fun l h =>
        hps l (by have := hlegs l; rwa [h] at this)
      have hadm := glueAdmissible_fuse_iff C D hpq φ hφ
      by_cases ha : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
      · have c1 : (∀ l, φ l ∈ (D.fuse p q hpq).legs (A l)) ∧
            C.GlueAdmissible (D.fuse p q hpq) φ :=
          ⟨fun l => (mem_fuse_legs D hpq (A l) _).mpr (hlegs l), hadm.mpr ha⟩
        have c2 : (∀ l, (φ.trans (Function.Embedding.subtype _)) l ∈ D.legs (A l)) ∧
            C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)) := ⟨hlegs, ha⟩
        have c3 : (∀ l, (φ.trans (Function.Embedding.subtype _)) l
              ∈ (D.permLegs (Equiv.swap p q)).legs (A l)) ∧
            C.GlueAdmissible (D.permLegs (Equiv.swap p q))
              (φ.trans (Function.Embedding.subtype _)) :=
          ⟨fun l => hperm l ▸ hlegs l, ha⟩
        refine (dif_pos c1).trans
          ((of_glueInto_fuse_eq_sub C D k κ hpq ht hl φ hφ ha c1.2 c3.2).trans ?_)
        congr 1
        · symm
          exact dif_pos c2
        · symm
          exact dif_pos c3
      · have c1 : ¬ ((∀ l, φ l ∈ (D.fuse p q hpq).legs (A l)) ∧
            C.GlueAdmissible (D.fuse p q hpq) φ) := fun h => ha (hadm.mp h.2)
        have c2 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l ∈ D.legs (A l)) ∧
            C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))) := fun h => ha h.2
        have c3 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l
              ∈ (D.permLegs (Equiv.swap p q)).legs (A l)) ∧
            C.GlueAdmissible (D.permLegs (Equiv.swap p q))
              (φ.trans (Function.Embedding.subtype _))) := fun h => ha h.2
        refine (dif_neg c1).trans ?_
        symm
        exact (congrArg₂ (fun a b => a - b) (dif_neg c2) (dif_neg c3)).trans
          (sub_zero (0 : TangleSpace k κ))
    · have c1 : ¬ ((∀ l, φ l ∈ (D.fuse p q hpq).legs (A l)) ∧
          C.GlueAdmissible (D.fuse p q hpq) φ) :=
        fun h => hlegs fun l => (mem_fuse_legs D hpq (A l) _).mp (h.1 l)
      have c2 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l ∈ D.legs (A l)) ∧
          C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))) := fun h => hlegs h.1
      have c3 : ¬ ((∀ l, (φ.trans (Function.Embedding.subtype _)) l
            ∈ (D.permLegs (Equiv.swap p q)).legs (A l)) ∧
          C.GlueAdmissible (D.permLegs (Equiv.swap p q))
            (φ.trans (Function.Embedding.subtype _))) :=
        fun h => hlegs fun l => hperm l ▸ h.1 l
      refine (dif_neg c1).trans ?_
      symm
      exact (congrArg₂ (fun a b => a - b) (dif_neg c2) (dif_neg c3)).trans
        (sub_zero (0 : TangleSpace k κ))

open Classical in
/-- The terms of a link relation of `D` for one way of gluing: when no leg of `C` is glued to a
leg of the colour `t`, which carries link relations, the diagrams glued after merging a leg `ℓ`
of colour `t` into the other legs of its colour have classes with sum zero. -/
theorem sum_of_glueInto_fuse_link_of_notMem {t : S} (ℓ : D.L)
    (φ : C.L ↪ {l : D.L // l ≠ ℓ}) (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t)
    (hφ : ∀ l, (φ l).1 ∉ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then
        (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
          TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
      else 0) = 0 := by
  have hmain := sum_of_glueInto_fuse C κ D ℓ φ (k := k) (fun v => v ∈ D.legs t)
    (fun v hv l e => hφ l (e ▸ hv))
  rw [hmain]
  by_cases h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _))
  · rw [dif_pos h]
    have hℓ' : (⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩ :
        (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
        ∈ (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).legs t :=
      (mem_glueInto_legs _ h t _).mpr hℓ
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_)
      (TangleSpace.of_link (k := k) (κ := κ) _ ht hℓ')
    exact if_congr (mem_glueInto_legs _ h t w.1).symm rfl rfl
  · rw [dif_neg h]

/-- The sum of the glued diagrams respects the link relations of a colour that is not one of the
sites of the glued legs. -/
theorem glueSum_link (t : S) (hA : ∀ l, A l ≠ t) (ℓ : D.L)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then C.glueSum k κ A (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  classical
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then C.glueSum k κ A (D.fuse v.1 ℓ v.2) else 0)
      = ∑ φ : C.L ↪ {l : D.L // l ≠ ℓ},
        (if ∀ l, (φ l).1 ∈ D.legs (A l) then
          (if v.1 ∈ D.legs t then
            (if h : C.GlueAdmissible (D.fuse v.1 ℓ v.2) φ then
              TangleSpace.of k κ (C.glueInto (D.fuse v.1 ℓ v.2) φ h) else 0)
          else 0)
        else 0) := by
    intro v
    by_cases hv : v.1 ∈ D.legs t
    · rw [if_pos hv, glueSum_fuse_eq]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [if_pos hv]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun φ _ => ?_
      rw [if_neg hv, ite_self]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hL : ∀ l, (φ l).1 ∈ D.legs (A l)
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => if_pos hL) ?_
    exact sum_of_glueInto_fuse_link_of_notMem C D k κ ℓ φ ht hℓ
      fun l h => D.legs_disjoint t (A l) (hA l).symm h (hL l)
  · exact Finset.sum_eq_zero fun v _ => if_neg hL

/-- The sum of all ways of joining `n` legs of the colour `s` to `n` legs of the colour `t` by
`n` numbered edges: the sum of the glued diagrams for `n` open struts, the first ends going to
legs at `s` and the second ends to legs at `t`. -/
def strutSum (s t : S) (n : ℕ) (D : TangleDiagram S) : TangleSpace k κ :=
  (openStruts n).glueSum k κ (Sum.elim (fun _ => s) fun _ => t) D

variable (s t : S) (n : ℕ)

/-- The sum of the joined diagrams changes sign when the cyclic order at a vertex is
reversed. -/
theorem strutSum_swapSlots (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    strutSum k κ s t n (D.swapSlots v i j) = - strutSum k κ s t n D :=
  glueSum_swapSlots_right _ D k κ _ v hij

/-- The sum of the joined diagrams respects the IHX relation. -/
theorem strutSum_ihx (v w : D.V) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    strutSum k κ s t n D = strutSum k κ s t n (D.ihxSwap v w 1 hD (by decide))
      + strutSum k κ s t n (D.ihxSwap v w 2 hD (by decide)) :=
  glueSum_ihx_right _ D k κ _ v w hD hvw

/-- The sum of the joined diagrams takes the same value on identified diagrams. -/
theorem strutSum_iso {D E : TangleDiagram S} (hDE : Iso κ D E) :
    strutSum k κ s t n E = strutSum k κ s t n D :=
  glueSum_iso_right _ k κ _ hDE

/-- The sum of the joined diagrams respects the STU relations on a component of the skeleton
other than the two sites. -/
theorem strutSum_stu (u : S) (hus : u ≠ s) (hut : u ≠ t) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (hu : κ u = SiteKind.interval ∨ κ u = SiteKind.circle)
    (hl : D.legs u = l₁ ++ p :: q :: l₂) :
    strutSum k κ s t n (D.fuse p q hpq)
      = strutSum k κ s t n D - strutSum k κ s t n (D.permLegs (Equiv.swap p q)) :=
  glueSum_stu _ D k κ _ u (by rintro (i | i) <;> [exact hus.symm; exact hut.symm]) l₁ l₂ p q hpq
    hu hl

/-- The sum of the joined diagrams respects the link relations of a colour other than the two
sites. -/
theorem strutSum_link (u : S) (hus : u ≠ s) (hut : u ≠ t) (ℓ : D.L)
    (hu : κ u = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs u) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs u then strutSum k κ s t n (D.fuse v.1 ℓ v.2) else 0) = 0 :=
  glueSum_link _ D k κ _ u (by rintro (i | i) <;> [exact hus.symm; exact hut.symm]) ℓ hu hℓ

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] {S : Type} (κ : S → SiteKind)

/-- The contraction of the plain colours `s` and `t`: the class of a diagram with as many legs
of colour `s` as of colour `t` goes to the sum, over all ways of joining every leg of colour `s`
to a leg of colour `t` by an edge, of the classes of the diagrams so obtained, where only those
ways count that leave a leg on each connected component; the class of a diagram with different
numbers of legs of the two colours goes to zero. The `n` edges are glued in as `n` numbered
struts, and each way of joining arises from `n!` numberings, whence the factor. For `s = t` the
classes of the diagrams without legs of this colour are fixed and the others go to zero. -/
def contract (s t : S) (hs : κ s = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift
    (fun D => if D.numLegs s = D.numLegs t then
      ((D.numLegs s).factorial : k)⁻¹ • strutSum k κ s t (D.numLegs s) D else 0)
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := id h
      have hn : ∀ u, E.numLegs u = D.numLegs u := fun u => by
        have := (SiteKind.SameLegs.perm (hl u)).length_eq
        rwa [List.length_map] at this
      rw [hn s, hn t, strutSum_iso k κ s t _ h])
    (fun D v i j hij => by
      change (if D.numLegs s = D.numLegs t then
        ((D.numLegs s).factorial : k)⁻¹ • strutSum k κ s t (D.numLegs s) (D.swapSlots v i j)
          else 0) = _
      rw [strutSum_swapSlots D k κ s t _ v hij]
      split_ifs
      · rw [smul_neg]
      · rw [neg_zero])
    (fun D v w hD hvw => by
      change _ = (if D.numLegs s = D.numLegs t then
        ((D.numLegs s).factorial : k)⁻¹ • strutSum k κ s t (D.numLegs s)
          (D.ihxSwap v w 1 hD (by decide)) else 0) +
        (if D.numLegs s = D.numLegs t then
        ((D.numLegs s).factorial : k)⁻¹ • strutSum k κ s t (D.numLegs s)
          (D.ihxSwap v w 2 hD (by decide)) else 0)
      rw [strutSum_ihx D k κ s t _ v w hD hvw]
      split_ifs
      · rw [smul_add]
      · rw [add_zero])
    (fun D u l₁ l₂ p q hpq hu hl => by
      have hus : u ≠ s := by
        rintro rfl
        rcases hu with hu | hu <;> rw [hs] at hu <;> cases hu
      have hut : u ≠ t := by
        rintro rfl
        rcases hu with hu | hu <;> rw [ht] at hu <;> cases hu
      have hq : ∀ c, u ≠ c → q ∉ D.legs c := fun c hc h =>
        D.legs_disjoint u c hc (by rw [hl]; simp) h
      have h1 : ∀ c, u ≠ c → (D.fuse p q hpq).numLegs c = D.numLegs c :=
        fun c hc => TangleDiagram.numLegs_fuse_of_notMem D p q hpq c (hq c hc)
      have h2 : ∀ c, (D.permLegs (Equiv.swap p q)).numLegs c = D.numLegs c :=
        fun c => List.length_map _
      rw [h1 s hus, h1 t hut, h2 s, h2 t, strutSum_stu D k κ s t _ u hus hut l₁ l₂ p q hpq hu hl]
      split_ifs
      · rw [smul_sub]
      · rw [sub_zero])
    (fun D u ℓ hu hℓ => by
      have hus : u ≠ s := by
        rintro rfl
        rw [hs] at hu
        cases hu
      have hut : u ≠ t := by
        rintro rfl
        rw [ht] at hu
        cases hu
      have h1 : ∀ c, u ≠ c → ∀ v : {v : D.L // v ≠ ℓ},
          (D.fuse v.1 ℓ v.2).numLegs c = D.numLegs c := fun c hc v =>
        TangleDiagram.numLegs_fuse_of_notMem D v.1 ℓ v.2 c
          (fun h => D.legs_disjoint u c hc hℓ h)
      have h2 : ∀ v : {v : D.L // v ≠ ℓ},
          (if v.1 ∈ D.legs u then
            (if (D.fuse v.1 ℓ v.2).numLegs s = (D.fuse v.1 ℓ v.2).numLegs t then
              (((D.fuse v.1 ℓ v.2).numLegs s).factorial : k)⁻¹ •
                strutSum k κ s t ((D.fuse v.1 ℓ v.2).numLegs s) (D.fuse v.1 ℓ v.2) else 0)
            else 0)
          = if D.numLegs s = D.numLegs t then ((D.numLegs s).factorial : k)⁻¹ •
              (if v.1 ∈ D.legs u then strutSum k κ s t (D.numLegs s) (D.fuse v.1 ℓ v.2) else 0)
            else 0 := by
        intro v
        rw [h1 s hus v, h1 t hut v]
        split_ifs
        · rfl
        · rfl
        · rw [smul_zero]
        · rfl
      rw [Finset.sum_congr rfl fun v _ => h2 v]
      split_ifs
      · rw [← Finset.smul_sum, strutSum_link D k κ s t _ u hus hut ℓ hu hℓ, smul_zero]
      · exact Finset.sum_const_zero)

/-- The contraction of two colours on the class of a diagram. -/
theorem contract_of (s t : S) (hs : κ s = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)
    (D : TangleDiagram S) :
    contract κ s t hs ht (of k κ D) = if D.numLegs s = D.numLegs t then
      ((D.numLegs s).factorial : k)⁻¹ • strutSum k κ s t (D.numLegs s) D else 0 :=
  lift_of _ _ _ _ _ _ D

end TangleSpace

end Jacobi

end
