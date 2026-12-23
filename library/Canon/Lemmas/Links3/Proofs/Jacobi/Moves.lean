import Canon.Lemmas.Links3.Proofs.Jacobi.Listed
import Canon.Lemmas.Jacobi.Fuse
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.AttachGraft

/-!
# Moves of points on the skeleton

The translation of the Jacobi diagrams with numbered vertices into diagrams with lists of univalent
vertices (`Canon.Lemmas.Links3.Proofs.Jacobi.Listed`) carries the exchange of two neighbouring
points of the skeleton to the exchange of two univalent vertices, and the merging of two
neighbouring points to the merging of two univalent vertices.

## Main results

* `Published3.Links.Jacobi.IsListing.swapPoints`
* `Published3.Links.Jacobi.IsListing.mergePoints`
-/

noncomputable section

open Canon.FiniteType (Skeleton)
open Canon.FiniteType.JacobiDiagram (vertexEnd skipEquiv graftEnd)
open SharedLemmasB.JacobiReading (Same exists_eq_turnMap)
open Jacobi (ListedDiagram SiteKind)
open Jacobi.TangleDiagram (turnMap)

namespace Published3.Links.Jacobi

variable {X : Skeleton} {C : Type}

/-- Two numberings `f` and `F` of the half-edges of two graphs give bijections of the vertices if
they number the half-edges at each vertex in the same cyclic order. -/
theorem exists_turnMap_eq {V L W M T : Type} (f : T ≃ Jacobi.HalfEdge V L)
    (F : T ≃ Jacobi.HalfEdge W M)
    (hv : ∀ v, ∃ w r, ∀ i, ∃ t, f t = .inl (v, i) ∧ F t = .inl (w, i + r))
    (hl : ∀ a, ∃ t b, f t = .inr a ∧ F t = .inr b) :
    ∃ (φ : V ≃ W) (g : L ≃ M) (r : V → Fin 3), ∀ t, turnMap φ g r (f t) = F t := by
  obtain ⟨φ, g, r, h⟩ := exists_eq_turnMap (f.symm.trans F)
    (fun v => by
      obtain ⟨w, r, h⟩ := hv v
      refine ⟨w, r, fun i => ?_⟩
      obtain ⟨t, ht, hF⟩ := h i
      rw [← ht, Equiv.trans_apply, f.symm_apply_apply, hF])
    fun a => by
      obtain ⟨t, b, ht, hF⟩ := hl a
      exact ⟨b, by rw [← ht, Equiv.trans_apply, f.symm_apply_apply, hF]⟩
  exact ⟨φ, g, r, fun t => by rw [← h, Equiv.trans_apply, f.symm_apply_apply]⟩

/-- The univalent vertices at a place after two of them have been merged. -/
theorem mem_legs_fuse (E : ListedDiagram (Place X C)) {p q : E.L} (hpq : p ≠ q) {s : Place X C}
    {a : {l : E.L // l ≠ q}} : a ∈ (E.fuse p q hpq).legs s ↔ a.1 ∈ E.legs s := by
  refine List.mem_filterMap.trans ⟨?_, fun h => ⟨a.1, h, dif_pos a.2⟩⟩
  rintro ⟨b, hb, h⟩
  split_ifs at h
  exact Option.some_injective _ h ▸ hb

namespace IsListing

variable {D : Canon.FiniteType.JacobiDiagram X C} {E : ListedDiagram (Place X C)}
  {φ : Fin D.numVertices ≃ E.V} {g : Univalent D ≃ E.L} {r : Fin D.numVertices → Fin 3}

/-- The exchange of two neighbouring points of the skeleton. -/
theorem swapPoints (h : IsListing D E φ g r) {x : X.Component} {i : ℕ}
    (hi : i + 1 < D.numPoints x) {p q : E.L} (hp : g (.inl ⟨x, ⟨i, by omega⟩⟩) = p)
    (hq : g (.inl ⟨x, ⟨i + 1, hi⟩⟩) = q) :
    IsListing (D.swapPoints x i hi) (E.permLegs (Equiv.swap p q)) φ
      (g.trans (Equiv.swap p q)) r where
  pair y := by
    subst hp hq
    set P : D.Ends := .inr (.inl ⟨x, ⟨i, by omega⟩⟩) with hP
    set Q : D.Ends := .inr (.inl ⟨x, ⟨i + 1, hi⟩⟩) with hQ
    have key (z : D.Ends) : turnMap φ (g.trans (Equiv.swap (g (.inl ⟨x, ⟨i, by omega⟩⟩))
        (g (.inl ⟨x, ⟨i + 1, hi⟩⟩)))) r (Equiv.swap P Q z) = turnMap φ g r z := by
      rcases z with ⟨w, j⟩ | a
      · rw [hP, hQ, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        rfl
      · rw [hP, hQ, ← Sum.inr_injective.map_swap]
        refine congrArg Sum.inr ?_
        rw [Equiv.trans_apply, g.injective.map_swap, Equiv.swap_apply_self]
    obtain ⟨y, rfl⟩ := (Equiv.swap P Q).surjective y
    refine (congrArg E.graph.pair (key y)).trans ((h.pair y).trans ((key _).symm.trans ?_))
    exact congrArg _ (D.rewire_mate _ y).symm
  onSkeleton y := by
    refine (congrArg (List.map _) (h.onSkeleton y)).trans (List.map_map ..)
  coloured y := by
    refine ((h.coloured y).map _).trans (.of_eq (List.map_map ..))

/-- The univalent vertices at a place correspond. -/
theorem mem_legs (h : IsListing D E φ g r) {a : Univalent D} {s : Place X C} :
    g a ∈ E.legs s ↔ place D a = s :=
  (h.same.2 s).perm.mem_iff.trans ((List.mem_map_of_injective g.injective).trans mem_placed)

/-- The number of a point on its component of the skeleton, and zero for a leg. -/
def number (D : Canon.FiniteType.JacobiDiagram X C) : Univalent D → ℕ :=
  Sum.elim (fun a => a.2) fun _ => 0

/-- The merging of two univalent vertices `p` and `q` at a new trivalent vertex. The half-edges of
the new diagram with numbered vertices are those of the old one and two more (`f`), and `u` says
which univalent vertices they were. -/
theorem fuse (h : IsListing D E φ g r) {p q : E.L} (hpq : p ≠ q)
    {D' : Canon.FiniteType.JacobiDiagram X C} (f : D.Ends ⊕ Fin 2 ≃ D'.Ends)
    (hf : ∀ t, D'.mate (f t) = f (Sum.map D.mate Fin.rev t)) (u : Univalent D' → Univalent D)
    (hv : ∀ v, ∃ w s, ∀ i, ∃ t, f t = .inl (v, i) ∧
      Jacobi.Diagram.fuseEquiv p q hpq (Sum.map (turnMap φ g r) id t) = .inl (w, i + s))
    (hu : ∀ a, ∃ t b, f t = .inr a ∧
      Jacobi.Diagram.fuseEquiv p q hpq (Sum.map (turnMap φ g r) id t) = .inr b ∧ b.1 = g (u a))
    (hplace : ∀ a, place D (u a) = place D' a)
    (hnum : ∀ x (i j : Fin (D'.numPoints x)), i < j →
      number D (u (.inl ⟨x, i⟩)) < number D (u (.inl ⟨x, j⟩))) :
    ∃ φ' g' r', IsListing D' (E.fuse p q hpq) φ' g' r' := by
  obtain ⟨φ', g', r', hF⟩ := exists_turnMap_eq f
    ((Equiv.sumCongr (turnEquiv φ g r) (Equiv.refl (Fin 2))).trans
      (Jacobi.Diagram.fuseEquiv p q hpq)) hv fun a => by
    obtain ⟨t, b, ht, hb, -⟩ := hu a
    exact ⟨t, b, ht, hb⟩
  have hg' (a) : (g' a).1 = g (u a) := by
    obtain ⟨t, b, ht, hb, hval⟩ := hu a
    have := (hF t).trans hb
    rw [ht] at this
    rw [← hval, ← Sum.inr_injective this]
  have hmem (s : Place X C) (a : {l : E.L // l ≠ q}) : a ∈ (E.fuse p q hpq).legs s ↔
      a ∈ (placed D' s).map g' := by
    obtain ⟨b, rfl⟩ := g'.surjective a
    refine (mem_legs_fuse E hpq).trans (Iff.trans ?_
      ((mem_placed (D := D') (s := s) (a := b)).symm.trans
        (List.mem_map_of_injective g'.injective).symm))
    rw [hg', h.mem_legs, hplace]
  refine ⟨φ', g', r', fun y => ?_, fun y => ?_, fun y => ?_⟩
  · obtain ⟨t, rfl⟩ := f.surjective y
    refine (congrArg _ (hF t)).trans ((Jacobi.Diagram.ofPerm_pair_apply _ _ _ _ _).trans ?_)
    refine Eq.trans ?_ ((hF _).symm.trans (congrArg _ (hf t).symm))
    refine congrArg (Jacobi.Diagram.fuseEquiv p q hpq) ?_
    rcases t with t | t
    · exact congrArg Sum.inl (h.pair t)
    · exact congrArg Sum.inr (by fin_cases t <;> rfl)
  · refine List.Perm.eq_of_pairwise
      (le := fun a b => number D (g.symm a.1) < number D (g.symm b.1))
      (fun _ _ _ _ hab hba => absurd hba hab.asymm) ?_ ?_
      ((List.perm_ext_iff_of_nodup ((E.fuse p q hpq).legs_nodup _)
        ((nodup_placed _ _).map g'.injective)).2 (hmem _))
    · have h₁ : (E.legs (.inl y)).Pairwise
          fun a b => number D (g.symm a) < number D (g.symm b) := by
        rw [h.onSkeleton, placed, List.map_map, List.pairwise_map]
        refine (List.pairwise_lt_finRange _).imp fun hab => ?_
        simpa [number] using hab
      refine h₁.filterMap _ fun a b hab a' ha b' hb => ?_
      split_ifs at ha hb
      exact Option.some_injective _ ha ▸ Option.some_injective _ hb ▸ hab
    · rw [List.pairwise_map, placed, List.pairwise_map]
      have e (a) : number D (g.symm (g' (.inl ⟨y, a⟩)).1) = number D (u (.inl ⟨y, a⟩)) :=
        congrArg _ (g.symm_apply_eq.2 (hg' _))
      exact (List.pairwise_lt_finRange _).imp fun {a b} hab =>
        (e a).trans_lt ((hnum y a b hab).trans_eq (e b).symm)
  · exact (List.perm_ext_iff_of_nodup ((E.fuse p q hpq).legs_nodup _)
      ((nodup_placed _ _).map g'.injective)).2 (hmem _)

/-- The univalent vertex of `D` at a univalent vertex of the diagram with the points `i` and
`i + 1` of the component `x` merged. -/
def unmerge (D : Canon.FiniteType.JacobiDiagram X C) (x : X.Component) (i : ℕ)
    (hi : i + 1 < D.numPoints x) : Univalent (D.mergePoints x i hi) → Univalent D
  | .inl ⟨y, j⟩ => .inl ⟨y, ⟨if y = x ∧ i < j then j + 1 else j, by
      have h : (j : ℕ) < if y = x then D.numPoints y - 1 else D.numPoints y := j.2
      split_ifs at h ⊢ <;> simp_all <;> omega⟩⟩
  | .inr b => .inr b

/-- The merging of two neighbouring points of the skeleton. -/
theorem mergePoints (h : IsListing D E φ g r) {x : X.Component} {i : ℕ}
    (hi : i + 1 < D.numPoints x) {p q : E.L} (hp : g (.inl ⟨x, ⟨i, by omega⟩⟩) = p)
    (hq : g (.inl ⟨x, ⟨i + 1, hi⟩⟩) = q) (hpq : p ≠ q) :
    ∃ φ' g' r', IsListing (D.mergePoints x i hi) (E.fuse p q hpq) φ' g' r' := by
  have hP : D.mergeEnd x i hi (.inl (.inr (.inl ⟨x, ⟨i, by omega⟩⟩))) = .inl (Fin.last _, 2) :=
    dif_pos ⟨rfl, rfl⟩
  have hQ : D.mergeEnd x i hi (.inl (.inr (.inl ⟨x, ⟨i + 1, hi⟩⟩))) = .inl (Fin.last _, 1) :=
    (dif_neg fun h => Nat.succ_ne_self i h.2).trans (dif_pos ⟨rfl, rfl⟩)
  refine h.fuse hpq (D' := D.mergePoints x i hi) (.ofBijective _ (D.mergeEnd_bijective x i hi))
    (D.mate_mergePoints x i hi) (unmerge D x i hi) (fun v => ?_) ?_ ?_ fun y a b hab => ?_
  · refine Fin.lastCases ⟨none, 0, fun j => ?_⟩ (fun w => ⟨some (φ w), r w, fun j => ?_⟩) v
    · fin_cases j
      · exact ⟨.inr 0, rfl, rfl⟩
      · exact ⟨.inl (.inr (.inl ⟨x, ⟨i + 1, hi⟩⟩)), hQ,
          (congrArg (fun a => Jacobi.Diagram.fuseEquiv p q hpq (.inl (.inr a))) hq).trans
            (Jacobi.Diagram.fuseEquiv_inl_inr_right p q hpq)⟩
      · exact ⟨.inl (.inr (.inl ⟨x, ⟨i, by omega⟩⟩)), hP,
          (congrArg (fun a => Jacobi.Diagram.fuseEquiv p q hpq (.inl (.inr a))) hp).trans
            (Jacobi.Diagram.fuseEquiv_inl_inr_left p q hpq)⟩
    · exact ⟨.inl (.inl (w, j)), rfl, rfl⟩
  · have hne {a : Univalent D} (h₁ : a ≠ .inl ⟨x, ⟨i, by omega⟩⟩)
        (h₂ : a ≠ .inl ⟨x, ⟨i + 1, hi⟩⟩) :
        Jacobi.Diagram.fuseEquiv p q hpq (.inl (turnMap φ g r (.inr a))) =
          .inr ⟨g a, fun h => h₂ (g.injective (h.trans hq.symm))⟩ :=
      Jacobi.Diagram.fuseEquiv_inl_inr_of_ne p q hpq _ fun h => h₁ (g.injective (h.trans hp.symm))
    rintro (⟨y, j⟩ | b)
    · by_cases hj : y = x ∧ (j : ℕ) = i
      · obtain ⟨rfl, hj⟩ := hj
        refine ⟨.inr 1, ⟨p, hpq⟩, congrArg (fun k =>
          (Sum.inr (Sum.inl ⟨y, k⟩) : (D.mergePoints y i hi).Ends)) (Fin.ext hj.symm), rfl,
          hp.symm.trans (congrArg (fun k => g (.inl ⟨y, k⟩)) (Fin.ext ?_))⟩
        exact hj.symm.trans (if_neg fun h => h.2.ne' hj).symm
      · refine ⟨.inl (.inr (unmerge D x i hi (.inl ⟨y, j⟩))), _, ?_, hne ?_ ?_, rfl⟩
        · have h₁ : ¬(y = x ∧ (if y = x ∧ i < (j : ℕ) then (j : ℕ) + 1 else j) = i) := by
            grind
          have h₂ : ¬(y = x ∧ (if y = x ∧ i < (j : ℕ) then (j : ℕ) + 1 else j) = i + 1) := by
            grind
          refine (dif_neg h₁).trans ((dif_neg h₂).trans ?_)
          refine congrArg (fun k => (Sum.inr (Sum.inl ⟨y, k⟩) : (D.mergePoints x i hi).Ends))
            (Fin.ext ?_)
          dsimp only
          grind
        · intro h
          have := congrArg (Sum.map (fun q => (q.1, (q.2 : ℕ))) id) h
          simp [unmerge] at this
          grind
        · intro h
          have := congrArg (Sum.map (fun q => (q.1, (q.2 : ℕ))) id) h
          simp [unmerge] at this
          grind
    · exact ⟨.inl (.inr (.inr b)), _, rfl, hne (by simp) (by simp), rfl⟩
  · rintro (b | b) <;> rfl
  · have : (a : ℕ) < b := hab
    change (if y = x ∧ i < (a : ℕ) then (a : ℕ) + 1 else a) <
      if y = x ∧ i < (b : ℕ) then (b : ℕ) + 1 else b
    grind

/-- The grafting of the leg `a` at the leg `b`. The new vertex of the proofs has the opposite
cyclic order. -/
theorem graft (h : IsListing D E φ g r) {a b : Fin D.numLegs} (hab : b ≠ a) {p q : E.L}
    (hp : g (.inr b) = p) (hq : g (.inr a) = q) (hpq : p ≠ q) :
    ∃ φ' g' r', IsListing ((D.graft a b hab).rewire (Equiv.swap (vertexEnd (Fin.last _) 0)
      (vertexEnd (Fin.last _) 1))) (E.fuse p q hpq) φ' g' r' := by
  let s : Equiv.Perm (D.graft a b hab).Ends :=
    Equiv.swap (vertexEnd (Fin.last _) 0) (vertexEnd (Fin.last _) 1)
  have hs (c) : s (.inr c) = .inr c := Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  have hlast {i j : Fin 3} (hij : i ≠ j) :
      (vertexEnd (Fin.last _) i : (D.graft a b hab).Ends) ≠ vertexEnd (Fin.last _) j :=
    fun h => hij (congrArg Prod.snd (Sum.inl_injective h))
  have hw (w : Fin D.numVertices) (i j : Fin 3) :
      (vertexEnd w.castSucc i : (D.graft a b hab).Ends) ≠ vertexEnd (Fin.last _) j :=
    fun h => w.castSucc_lt_last.ne (congrArg Prod.fst (Sum.inl_injective h))
  have hA : D.graftEnd a b hab (.inl (.inr (.inr a))) = vertexEnd (Fin.last _) 0 := dif_pos rfl
  have hB : D.graftEnd a b hab (.inl (.inr (.inr b))) = vertexEnd (Fin.last _) 2 :=
    (dif_neg hab).trans (if_pos rfl)
  refine h.fuse hpq (D' := (D.graft a b hab).rewire s)
    ((Equiv.ofBijective _ (D.graftEnd_bijective a b hab)).trans s)
    (fun t => ((D.graft a b hab).rewire_mate s (D.graftEnd a b hab t)).trans
      (congrArg s (D.mate_graft a b hab t)))
    (Sum.map id fun c => (skipEquiv a c).1) (fun v => ?_) ?_ ?_ fun y a b hab => hab
  · refine Fin.lastCases ⟨none, 0, fun j => ?_⟩ (fun w => ⟨some (φ w), r w, fun j => ?_⟩) v
    · fin_cases j
      · exact ⟨.inr 0, Equiv.swap_apply_right _ _, rfl⟩
      · exact ⟨.inl (.inr (.inr a)), (congrArg s hA).trans (Equiv.swap_apply_left _ _),
          (congrArg (fun a => Jacobi.Diagram.fuseEquiv p q hpq (.inl (.inr a))) hq).trans
            (Jacobi.Diagram.fuseEquiv_inl_inr_right p q hpq)⟩
      · exact ⟨.inl (.inr (.inr b)), (congrArg s hB).trans
          (Equiv.swap_apply_of_ne_of_ne (hlast (by decide)) (hlast (by decide))),
          (congrArg (fun a => Jacobi.Diagram.fuseEquiv p q hpq (.inl (.inr a))) hp).trans
            (Jacobi.Diagram.fuseEquiv_inl_inr_left p q hpq)⟩
    · exact ⟨.inl (.inl (w, j)), Equiv.swap_apply_of_ne_of_ne (hw w j 0) (hw w j 1), rfl⟩
  · have hne {c : Univalent D} (h₁ : c ≠ .inr b) (h₂ : c ≠ .inr a) :
        Jacobi.Diagram.fuseEquiv p q hpq (.inl (turnMap φ g r (.inr c))) =
          .inr ⟨g c, fun h => h₂ (g.injective (h.trans hq.symm))⟩ :=
      Jacobi.Diagram.fuseEquiv_inl_inr_of_ne p q hpq _ fun h => h₁ (g.injective (h.trans hp.symm))
    rintro (y | c)
    · exact ⟨.inl (.inr (.inl y)), _, hs _, hne (by simp) (by simp), rfl⟩
    · obtain ⟨j, rfl⟩ := (skipEquiv a).symm.surjective c
      have hc := congrArg (fun j => g (.inr j.1)) ((skipEquiv a).apply_symm_apply j)
      obtain ⟨j, hja⟩ := j
      by_cases hj : j = b
      · subst hj
        exact ⟨.inr 1, ⟨p, hpq⟩, hs _, rfl, hp.symm.trans hc.symm⟩
      · exact ⟨.inl (.inr (.inr j)), _, (congrArg s ((dif_neg hja).trans (if_neg hj))).trans (hs _),
          hne (fun h => hj (Sum.inr_injective h)) (fun h => hja (Sum.inr_injective h)), hc.symm⟩
  · rintro (b | b) <;> rfl

end IsListing

end Published3.Links.Jacobi
