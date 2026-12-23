/-
Cobordisms in which every circle of one end reaches out, and surfaces of the greatest degree.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SaddleDisks
import Canon.Lemmas.FoamCategories.Kirby.PlanarJunction
import Canon.Lemmas.FoamCategories.Kirby.SurfaceDegree

/-!
# Reaching cobordisms and the greatest degree

A surface without closed component reaches the top if each circle of its bottom lies on a
component with a boundary point or a circle of the top.  Such surfaces compose and glue planarly to
surfaces without closed component.  A surface without closed component has at most the degree of
the bare disks, of the same parity, and these at most the number of circles of the two ends.  So
in the greatest degree it is the bare disks, a free generator.

## Main definitions

* `FoamCat.ReachesTop`, `FoamCat.ReachesBottom`: every circle of the one end reaches out.

## Main results

* `FoamCat.closed_comp_of_reachesTop`: composites.
* `FoamCat.ReachesTop.map`, `FoamCat.ReachesBottom.map`: planar compositions.
* `FoamCat.eq_bareDisks_of_loops_le`, `FoamCat.eq_bareDisks_of_pair_ne`: the greatest degree.
-/

open BarNatan Finset
open BarNatan.Cobordism (keepPort lowPort upPort Mid)

namespace FoamCat

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- No closed component, and every circle of the bottom shares its component with a boundary
point or a circle of the top. -/
structure ReachesTop (C : Cobordism O O') : Prop where
  closed_eq : C.closed = 0
  reaches : ∀ l : O.Loop, (∃ i, C.rel.r (.inr (.inl l)) (.inl i)) ∨
    ∃ l', C.rel.r (.inr (.inl l)) (.inr (.inr l'))

/-- No closed component, and every circle of the top shares its component with a boundary point
or a circle of the bottom. -/
structure ReachesBottom (C : Cobordism O O') : Prop where
  closed_eq : C.closed = 0
  reaches : ∀ l : O'.Loop, (∃ i, C.rel.r (.inr (.inr l)) (.inl i)) ∨
    ∃ l', C.rel.r (.inr (.inr l)) (.inr (.inl l'))

/-- Without circles at the bottom the top is reached. -/
theorem reachesTop_of_isEmpty [IsEmpty O.Loop] {C : Cobordism O O'} (hc : C.closed = 0) :
    ReachesTop C :=
  ⟨hc, fun l => isEmptyElim l⟩

/-- Without circles at the top the bottom is reached. -/
theorem reachesBottom_of_isEmpty [IsEmpty O'.Loop] {C : Cobordism O O'} (hc : C.closed = 0) :
    ReachesBottom C :=
  ⟨hc, fun l => isEmptyElim l⟩

/-- **No closed component appears below a surface that reaches the top.** -/
theorem closed_comp_of_reachesTop {C : Cobordism O O'} {C' : Cobordism O' O''}
    (hc : C.closed = 0) (h : ReachesTop C') : (C.comp C').closed = 0 := by
  rw [Cobordism.closed_comp_of_forall_glue _ _ fun z => ?_, hc, h.closed_eq, add_zero]
  rcases z with i | l | l | l
  · exact ⟨.inl i, (C.glue C').refl _⟩
  · exact ⟨.inr (.inl l), (C.glue C').refl _⟩
  · rcases h.reaches l with ⟨i, hi⟩ | ⟨l', hl⟩
    · exact ⟨.inl i, C.glue_upPort C' hi⟩
    · exact ⟨.inr (.inr l'), C.glue_upPort C' hl⟩
  · exact ⟨.inr (.inr l), (C.glue C').refl _⟩

/-- **No closed component appears above a surface that reaches the bottom.** -/
theorem closed_comp_of_reachesBottom {C : Cobordism O O'} {C' : Cobordism O' O''}
    (h : ReachesBottom C) (hc : C'.closed = 0) : (C.comp C').closed = 0 := by
  rw [Cobordism.closed_comp_of_forall_glue _ _ fun z => ?_, hc, h.closed_eq, add_zero]
  rcases z with i | l | l | l
  · exact ⟨.inl i, (C.glue C').refl _⟩
  · exact ⟨.inr (.inl l), (C.glue C').refl _⟩
  · rcases h.reaches l with ⟨i, hi⟩ | ⟨l', hl⟩
    · exact ⟨.inl i, C.glue_lowPort C' hi⟩
    · exact ⟨.inr (.inl l'), C.glue_lowPort C' hl⟩
  · exact ⟨.inr (.inr l), (C.glue C').refl _⟩

/-- The product cobordism reaches out on both sides. -/
theorem reachesTop_id (O : Smoothing k) : ReachesTop (Cobordism.id O) :=
  ⟨rfl, fun l => Or.inr ⟨l, rfl⟩⟩

/-- The product cobordism reaches out on both sides. -/
theorem reachesBottom_id (O : Smoothing k) : ReachesBottom (Cobordism.id O) :=
  ⟨rfl, fun l => Or.inr ⟨l, rfl⟩⟩

section Map

open BarNatan.ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {P P' : ∀ i, Smoothing (ks i)}
  (D : ArcDiagram ι ks k)

/-- A seam point runs to an outer point or lies on a closed curve of the top. -/
theorem exists_outer_or_topLoop (C : ∀ i, Cobordism (P i) (P' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (∃ q, (D.mapGlue C).r (D.seamVertex P P' z) (D.outPort P P' (.inl q))) ∨
      ∃ l, (D.mapGlue C).r (D.seamVertex P P' z) (D.topLoop P P' l) := by
  by_cases h : ∃ q : Fin k, (curveSetoid (substArc_involutive D fun i => (P' i).toArcDiagram)
      substSeam_involutive).r z (Sum.inl (Sum.inl q))
  · obtain ⟨q, hq⟩ := h
    exact Or.inl ⟨q, D.mapGlue_seamVertex_of_curveSetoid' C hq⟩
  · have hγ : ∀ x, Quotient.mk _ x = Quotient.mk (curveSetoid
        (substArc_involutive D fun i => (P' i).toArcDiagram) substSeam_involutive) z →
        substSeam x ≠ x := fun x hx hfix => by
      obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hfix
      exact h ⟨q, Setoid.symm' _ (Quotient.exact hx)⟩
    exact Or.inr ⟨.inr (.inr ⟨_, hγ⟩), (D.mapGlue C).symm (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, hγ⟩, z, rfl, rfl, rfl⟩))))))))⟩

/-- A seam point runs to an outer point or lies on a closed curve of the bottom. -/
theorem exists_outer_or_botLoop (C : ∀ i, Cobordism (P i) (P' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (∃ q, (D.mapGlue C).r (D.seamVertex P P' z) (D.outPort P P' (.inl q))) ∨
      ∃ l, (D.mapGlue C).r (D.seamVertex P P' z) (D.botLoop P P' l) := by
  by_cases h : ∃ q : Fin k, (curveSetoid (substArc_involutive D fun i => (P i).toArcDiagram)
      substSeam_involutive).r z (Sum.inl (Sum.inl q))
  · obtain ⟨q, hq⟩ := h
    exact Or.inl ⟨q, D.mapGlue_seamVertex_of_curveSetoid C hq⟩
  · have hγ : ∀ x, Quotient.mk _ x = Quotient.mk (curveSetoid
        (substArc_involutive D fun i => (P i).toArcDiagram) substSeam_involutive) z →
        substSeam x ≠ x := fun x hx hfix => by
      obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hfix
      exact h ⟨q, Setoid.symm' _ (Quotient.exact hx)⟩
    exact Or.inr ⟨.inr (.inr ⟨_, hγ⟩), (D.mapGlue C).symm (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, hγ⟩, z, rfl, rfl, rfl⟩)))))))⟩

/-- **Planar compositions of surfaces that reach the top** reach it. -/
theorem ReachesTop.map {C : ∀ i, Cobordism (P i) (P' i)} (h : ∀ i, ReachesTop (C i)) :
    ReachesTop (D.map C) := by
  refine ⟨Finset.sum_eq_zero fun i _ => (h i).closed_eq, ?_⟩
  have seam : ∀ u z, (D.mapGlue C).r u (D.seamVertex P P' z) →
      (∃ q, (D.mapGlue C).r u (D.outPort P P' (.inl q))) ∨
        ∃ l, (D.mapGlue C).r u (D.topLoop P P' l) := fun u z hu =>
    (exists_outer_or_topLoop D C z).imp (Exists.imp fun _ => (D.mapGlue C).trans hu)
      (Exists.imp fun _ => (D.mapGlue C).trans hu)
  rintro (l | ⟨i, l⟩ | γ)
  · exact Or.inr ⟨.inl l, Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩)))⟩
  · have h₀ : (D.mapGlue C).r (D.botLoop P P' (.inr (.inl ⟨i, l⟩)))
        (D.holePort P P' i (.inr (.inl l))) :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))
    rcases (h i).reaches l with ⟨p, hp⟩ | ⟨l', hl⟩
    · exact seam _ (Sum.inl (Sum.inr ⟨i, p⟩)) ((D.mapGlue C).trans h₀
        (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hp⟩)))
    · exact Or.inr ⟨.inr (.inl ⟨i, l'⟩), (D.mapGlue C).trans h₀ ((D.mapGlue C).trans
        (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hl⟩))
        ((D.mapGlue C).symm (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l', rfl, rfl⟩))))))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    exact seam _ z (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))

/-- **Planar compositions of surfaces that reach the bottom** reach it. -/
theorem ReachesBottom.map {C : ∀ i, Cobordism (P i) (P' i)} (h : ∀ i, ReachesBottom (C i)) :
    ReachesBottom (D.map C) := by
  refine ⟨Finset.sum_eq_zero fun i _ => (h i).closed_eq, ?_⟩
  have seam : ∀ u z, (D.mapGlue C).r u (D.seamVertex P P' z) →
      (∃ q, (D.mapGlue C).r u (D.outPort P P' (.inl q))) ∨
        ∃ l, (D.mapGlue C).r u (D.botLoop P P' l) := fun u z hu =>
    (exists_outer_or_botLoop D C z).imp (Exists.imp fun _ => (D.mapGlue C).trans hu)
      (Exists.imp fun _ => (D.mapGlue C).trans hu)
  rintro (l | ⟨i, l⟩ | γ)
  · exact Or.inr ⟨.inl l, (D.mapGlue C).symm
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))))⟩
  · have h₀ : (D.mapGlue C).r (D.topLoop P P' (.inr (.inl ⟨i, l⟩)))
        (D.holePort P P' i (.inr (.inr l))) :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))
    rcases (h i).reaches l with ⟨p, hp⟩ | ⟨l', hl⟩
    · exact seam _ (Sum.inl (Sum.inr ⟨i, p⟩)) ((D.mapGlue C).trans h₀
        (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hp⟩)))
    · exact Or.inr ⟨.inr (.inl ⟨i, l'⟩), (D.mapGlue C).trans h₀ ((D.mapGlue C).trans
        (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hl⟩))
        ((D.mapGlue C).symm (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l', rfl, rfl⟩)))))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    exact seam _ z (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))

end Map

/-! ### The greatest degree -/

/-- A surface without closed component has at most the degree of the bare disks, of the same
parity. -/
theorem degree_le_bareDisks (C : Cobordism O O') (hc : C.closed = 0) :
    C.degree ≤ (bareDisks O O').toCobordism.degree ∧
      Even ((bareDisks O O').toCobordism.degree - C.degree) := by
  obtain ⟨f, -, himg⟩ := image_cls_eq_image_diskCls C
  have hle : #(univ.image C.cls) ≤ #((univ : Finset (Port O O')).image diskCls) := by
    rw [himg]
    exact card_image_le
  have h := degree_add_excess C hc
  exact ⟨by omega, (∑ r ∈ univ.image C.cls, r.sup C.genus : ℕ) +
    (#((univ : Finset (Port O O')).image diskCls) : ℤ) - #(univ.image C.cls), by omega⟩

/-- The bare disks have at most one degree for each circle of the two ends. -/
theorem degree_bareDisks_le (O O' : Smoothing k) :
    (bareDisks O O').toCobordism.degree ≤ Fintype.card O.Loop + Fintype.card O'.Loop := by
  rw [degree_bareDisks]
  have h1 := two_mul_arcCircles_le O O'
  have h2 := two_mul_card_even O
  omega

/-- Between different pairings they have one less. -/
theorem degree_bareDisks_lt (h : O.pair ≠ O'.pair) :
    (bareDisks O O').toCobordism.degree < Fintype.card O.Loop + Fintype.card O'.Loop := by
  rw [degree_bareDisks]
  have h1 := two_mul_arcCircles_lt_of_ne h
  have h2 := two_mul_card_even O
  omega

/-- **In the greatest degree a surface without closed component is the bare disks.** -/
theorem eq_bareDisks_of_loops_le (C : Cobordism O O') (hc : C.closed = 0)
    (h : (Fintype.card O.Loop + Fintype.card O'.Loop : ℤ) ≤ C.degree + 1) :
    DottedCobordism.ofCobordism C = bareDisks O O' := by
  obtain ⟨h1, t, h2⟩ := degree_le_bareDisks C hc
  have h3 := degree_bareDisks_le O O'
  exact eq_bareDisks_of_degree_eq C hc (by omega)

/-- **Between different pairings** the greatest degree is one lower. -/
theorem eq_bareDisks_of_pair_ne (C : Cobordism O O') (hc : C.closed = 0) (hne : O.pair ≠ O'.pair)
    (h : (Fintype.card O.Loop + Fintype.card O'.Loop : ℤ) ≤ C.degree + 2) :
    DottedCobordism.ofCobordism C = bareDisks O O' := by
  obtain ⟨h1, t, h2⟩ := degree_le_bareDisks C hc
  have h3 := degree_bareDisks_lt hne
  exact eq_bareDisks_of_degree_eq C hc (by omega)

end FoamCat
