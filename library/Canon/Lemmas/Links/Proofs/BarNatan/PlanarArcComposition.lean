import Canon.Lemmas.BarNatan.RegionSubstClass
import Canon.Lemmas.Links.Proofs.BarNatan.ArcCodeComposition
import Canon.Lemmas.Links.Proofs.BarNatan.PlanarArcDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Composite

/-!
# Composition of planar arc diagrams

Planar arc diagrams are composed by placing diagrams into the holes of another. The bijections
`Published.Links.PlanarArcDiagram.planarEquiv` and `Published.Links.PlanarArcDiagram.orientedEquiv`
between the two types of planar arc diagrams of the library carry one composition to the other.

## Main results

* `Published.Links.PlanarArcDiagram.isComposite_iff`: the compositions of planar arc diagrams
  correspond.
* `Published.Links.PlanarArcDiagram.isComposite_oriented_iff`: the same for oriented diagrams.
-/

open Function Canon BarNatan.ArcDiagram

namespace Published.Links.PlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

section Regions

variable {D : ArcCode k l} {E : ∀ i, ArcCode (k' i) (k i)} {u : D.Regions}
  {v : ∀ i, (E i).Regions} {t : (D.comp E).Regions} {π : Fin u.numRegions → Fin t.numRegions}
  {π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions}

/-- The marked point before the first one of a circle is the last one. -/
theorem finRotate_symm_zero {n : ℕ} (h : 0 < n) : ((finRotate n).symm ⟨0, h⟩ : ℕ) + 1 = n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (finRotate (n + 1)).symm ⟨0, h⟩ = Fin.last n :=
    (Equiv.symm_apply_eq _).2 finRotate_last.symm
  rw [h1, Fin.val_last]

/-- Regions that are glued along the boundary of a hole are glued at its base point. -/
theorem apply_baseRegion {X : Type*} {η : Fin u.numRegions → X} {η' : ∀ i, Fin (v i).numRegions → X}
    (h : ∀ i j, η' i ((v i).region (.inr ((finRotate (k i)).symm j))) = η (u.region (.inl ⟨i, j⟩)))
    (h' : ∀ i (hi : k i = 0), η' i ((v i).emptyRegion ⟨none, hi⟩) = η (u.emptyRegion ⟨some i, hi⟩))
    (i : Fin d) : η (baseRegion D u (some i)) = η' i (baseRegion (E i) (v i) none) := by
  by_cases hi : k i = 0
  · rw [baseRegion, baseRegion, dif_pos hi, dif_pos hi, h']
  · have hi := Nat.pos_of_ne_zero hi
    rw [← (isBase_baseRegion D u).2 i ⟨0, hi⟩ rfl, ← h,
      (isBase_baseRegion (E i) (v i)).1 _ (finRotate_symm_zero hi)]

/-- The region at a marked point of a hole of a composite is that of the diagram in which the hole
lies. -/
theorem region_inl (h : ArcCode.IsGluing t u v π π') (c : Fin (∑ i, d' i))
    (p : Fin (ArcCode.compHoles k' c)) : t.region (.inl ⟨c, p⟩) =
      π' _ ((v _).region (.inl ⟨(finSigmaFinEquiv.symm c).2, p⟩)) :=
  (congrArg t.region ((ArcCode.compPointEquiv k' l).apply_symm_apply (.inl ⟨c, p⟩)).symm).trans
    (h.2.2.1 _ _ _)

/-- The other side of an arc at a marked point of a hole. -/
theorem region_pair (D : ArcCode k l) (u : D.Regions) (i : Fin d) (p : Fin (k i)) :
    (record D u).region ((record D u).toArcDiagram.pair (.inr ⟨i, p⟩)) =
      u.region (.inl ⟨i, finRotate (k i) p⟩) := by
  have h := u.isTree.1 (D.arc (.inl ⟨i, p⟩))
  rw [D.arc_arc] at h
  exact (congrArg u.region ((pointEquiv k l).symm_apply_apply _)).trans h.symm

/-- The regions of a composite, in the sense of `Canon.ArcCode.IsGluing`, are glued in the sense of
`BarNatan.PlanarArcCode.IsGluing`. -/
theorem isGluing_record (h : ArcCode.IsGluing t u v π π')
    (hz : ∀ x, t.circleSides (D.compClosedArcEquiv E x) = ArcCode.compSides u v π π' x) :
    BarNatan.PlanarArcCode.IsGluing (record D u) (fun i => record (E i) (v i)) finSigmaFinEquiv
      (record (D.comp E) t) (Sum.elim π fun x => π' x.1 x.2) := by
  have hu := fun {X : Type} {η : Fin u.numRegions → X} {η' : ∀ i, Fin (v i).numRegions → X} =>
    h.existsUnique_factor u v (D.compClosedArcEquiv E) hz (η := η) (η' := η')
  refine ⟨fun (r : Fin t.numRegions) => ?_, fun i p => (h.1 i p).symm,
    fun i => apply_baseRegion h.1 h.2.1 i, fun f hf hf' => ?_, h.2.2.2.1, region_inl h, ?_,
    fun c => ?_, fun e => ?_⟩
  · by_contra hr
    have h1 := (hu (η := fun _ => true) (η' := fun _ _ => true)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩).unique (y₁ := fun _ => true)
      (y₂ := fun r' => decide (r' ≠ r)) ⟨fun _ => rfl, fun _ _ => rfl⟩
      ⟨fun a => decide_eq_true fun ha => hr ⟨.inl a, ha⟩,
        fun i a => decide_eq_true fun ha => hr ⟨.inr ⟨i, a⟩, ha⟩⟩
    simpa using congrFun h1 r
  · have h1 : ∀ i (hi : k i = 0), f (.inr ⟨i, (v i).emptyRegion ⟨none, hi⟩⟩) =
        f (.inl (u.emptyRegion ⟨some i, hi⟩)) := fun i hi => by
      rw [← baseRegion_of_empty, ← baseRegion_of_empty]
      exact (hf' i).symm
    obtain ⟨g, hg, -⟩ := hu (η := fun a => f (.inl a)) (η' := fun i a => f (.inr ⟨i, a⟩))
      ⟨fun i j => (hf i j).symm, h1⟩
    have h2 : ∀ a, f a = g (Sum.elim π (fun x => π' x.1 x.2) a) := by
      rintro (a | ⟨i, a⟩)
      exacts [(hg.1 a).symm, (hg.2 i a).symm]
    exact fun a b hab => (h2 a).trans ((congrArg g hab).trans (h2 b).symm)
  · by_cases hl : l = 0
    · exact (baseRegion_of_empty _ t ⟨none, hl⟩).trans
        ((h.2.2.2.2.2 hl).trans (congrArg π (baseRegion_of_empty D u ⟨none, hl⟩).symm))
    · have hl' : l - 1 + 1 = l := by omega
      exact ((isBase_baseRegion _ t).1 ⟨l - 1, by omega⟩ hl').symm.trans ((h.2.2.2.1 _).trans
        (congrArg π ((isBase_baseRegion D u).1 ⟨l - 1, by omega⟩ hl')))
  · by_cases hc : ArcCode.compHoles k' c = 0
    · exact (baseRegion_of_empty _ t ⟨some c, hc⟩).trans ((h.2.2.2.2.1 c hc).trans (congrArg (π' _)
        (baseRegion_of_empty _ (v _) ⟨some (finSigmaFinEquiv.symm c).2, hc⟩).symm))
    · have hc := Nat.pos_of_ne_zero hc
      exact ((isBase_baseRegion _ t).2 c ⟨0, hc⟩ rfl).symm.trans ((region_inl h _ _).trans
        (congrArg (π' _) ((isBase_baseRegion _ (v _)).2 _ ⟨0, hc⟩ rfl)))
  · have hS (S) {i} {j : Fin (k i)} (hj : .inr (.inl ⟨i, j⟩) ∈ S.1) :=
      (hz (.inr (.inr S))).trans (ArcCode.compSides_loop u v ⟨h.1, h.2.1⟩ S hj)
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x | ⟨i, x⟩ | S, rfl⟩ := (D.compClosedArcEquiv E).surjective i
      · exact .inl ⟨x, (hz (.inl x)).symm⟩
      · exact .inr (.inl ⟨i, x, (hz (.inr (.inl ⟨i, x⟩))).symm⟩)
      · obtain ⟨i, j, hj⟩ := D.exists_mem_gluedLoop E S.2
        refine .inr (.inr ⟨i, j, (onSubstLoop_iff D E i j).2 ⟨S, S.2, hj⟩, ?_⟩)
        rw [region_pair]
        exact (hS S hj).symm
    · rintro (⟨x, rfl⟩ | ⟨i, x, rfl⟩ | ⟨i, p, hp, rfl⟩)
      · exact ⟨D.compClosedArcEquiv E (.inl x), hz (.inl x)⟩
      · exact ⟨D.compClosedArcEquiv E (.inr (.inl ⟨i, x⟩)), hz (.inr (.inl ⟨i, x⟩))⟩
      · obtain ⟨S, h1, h2⟩ := (onSubstLoop_iff D E i p).1 hp
        refine ⟨D.compClosedArcEquiv E (.inr (.inr ⟨S, h1⟩)), ?_⟩
        rw [region_pair]
        exact hS ⟨S, h1⟩ h2

end Regions

/-- **The two compositions of planar arc diagrams agree.** A diagram `C` is the composite of `D` and
the `E i` in the sense of `Canon.PlanarArcDiagram.IsComposite` exactly when the corresponding
diagrams satisfy `BarNatan.PlanarArcDiagram.IsSubst`, the holes of `C` being those of the `E i`
numbered in one row. -/
theorem isComposite_iff (C : Canon.PlanarArcDiagram (ArcCode.compHoles k') l)
    (D : Canon.PlanarArcDiagram k l) (E : ∀ i, Canon.PlanarArcDiagram (k' i) (k i)) :
    C.IsComposite D E ↔
      (planarEquiv D).IsSubst (fun i => planarEquiv (E i)) finSigmaFinEquiv (planarEquiv C) := by
  obtain ⟨C', h, h'⟩ : ∃ C' : Canon.PlanarArcDiagram (ArcCode.compHoles k') l, C'.IsComposite D E ∧
      (planarEquiv D).IsSubst (fun i => planarEquiv (E i)) finSigmaFinEquiv (planarEquiv C') := by
    obtain ⟨D, u⟩ := D
    induction u using Quotient.inductionOn with | _ u => ?_
    choose v hv using fun i => Quotient.exists_rep (E i).2
    obtain ⟨t, π, π', hg, hz⟩ := ArcCode.exists_composite_tree u v
    refine ⟨_, PlanarArcDiagram.isComposite_ofRegions (D := .ofRegions D u) rfl hv hg hz,
      record D u, fun i => record _ (v i), record _ t, rfl, fun i => ?_, rfl, wiring_comp _ _, _,
      isGluing_record hg hz⟩
    exact congrArg (fun q => planarEquiv ⟨(E i).1, q⟩) (hv i)
  exact ⟨fun h1 => h1.unique h ▸ h', fun h1 => planarEquiv.injective (h1.unique h') ▸ h⟩

section Oriented

variable {ss : Fin d → List Bool} {s : List Bool} {ts : ∀ i, Fin (d' i) → List Bool}

/-- A closed curve made of directed arcs contains an arc that starts at a marked point of a
hole. -/
theorem exists_isStart (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get)
    (E : ∀ i, ArcCode (fun j => (ts i j).length) (ss i).length)
    (S : {S // S ∈ D.toArcCode.loops fun i => (E i).arc}) :
    ∃ i j, .inr (.inl ⟨i, j⟩) ∈ S.1 ∧ (ss i).get j = false := by
  obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop E S.2
  cases hs : (ss i).get j
  · exact ⟨i, j, hj, hs⟩
  · have h1 : .inr (D.toArcCode.arc (.inl ⟨i, j⟩)) ∈ S.1 :=
      (D.toArcCode.mem_loop_iff (fun i => (E i).arc_arc) S.2 hj).2 (.rel _ _ (.inl rfl))
    have h2 := D.isDirected (.inl ⟨i, j⟩)
    rcases hx : D.toArcCode.arc (.inl ⟨i, j⟩) with ⟨i', j'⟩ | o
    · rw [hx] at h1 h2
      simp only [Sum.elim_inl, hs, Bool.not_true, Bool.not_false, Bool.not_eq_true'] at h2
      exact ⟨i', j', h1, h2⟩
    · rw [hx] at h1
      exact absurd h1 (((@Finset.mem_filter _ _ (_) _ _).1 S.2).2 (.inr o))

/-- **The two compositions of oriented planar arc diagrams agree.** An oriented diagram `C` is the
composite of `D` and the `E i` in the sense of `Canon.OrientedPlanarArcDiagram.IsComposite` exactly
when the corresponding diagrams satisfy `BarNatan.OrientedPlanarArcDiagram.IsSubst`. -/
theorem isComposite_oriented_iff
    (C : Canon.OrientedPlanarArcDiagram
      (fun p => (ts (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2).get) s.get)
    (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get)
    (E : ∀ i, Canon.OrientedPlanarArcDiagram (fun j => (ts i j).get) (ss i).get) :
    Canon.OrientedPlanarArcDiagram.IsComposite (s' := fun i j => (ts i j).get) C D E ↔
      (orientedEquiv D).IsSubst (fun i => orientedEquiv (E i)) finSigmaFinEquiv
        (orientedEquiv C) := by
  obtain ⟨C', h, h'⟩ : ∃ C' : Canon.OrientedPlanarArcDiagram
      (fun p => (ts (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2).get) s.get,
      Canon.OrientedPlanarArcDiagram.IsComposite (s' := fun i j => (ts i j).get) C' D E ∧
      (orientedEquiv D).IsSubst (fun i => orientedEquiv (E i)) finSigmaFinEquiv
        (orientedEquiv C') := by
    obtain ⟨⟨D, hD⟩, u⟩ := D
    induction u using Quotient.inductionOn with | _ u => ?_
    choose v hv using fun i => Quotient.exists_rep (E i).2
    obtain ⟨T, π, π', hT, hg, hz, h1, h2, h3⟩ :=
      Canon.OrientedPlanarArcDiagram.exists_composite_tree (s' := fun i j => (ts i j).get)
      (.ofRegions D hD u) E rfl hv
    refine ⟨_, hT, orientedRecord D hD u, fun i => orientedRecord _ (E i).isDirected (v i),
      orientedRecord _ _ T, rfl, fun i => ?_, rfl, wiring_comp D fun i => (E i).toArcCode, _,
      isGluing_record hg hz, fun e r => ?_⟩
    · exact congrArg (fun q => orientedEquiv ⟨(E i).1, q⟩) (hv i)
    · have hS (S) {i j} (hj : .inr (.inl ⟨i, j⟩) ∈ S.1) (hs : (ss i).get j = false) :
          T.circleSides (D.compClosedArcEquiv (fun i => (E i).toArcCode) (.inr (.inr S))) =
            s(π (u.region (.inl ⟨i, j⟩)), π (u.region (.inl ⟨i, finRotate _ j⟩))) ∧
          T.circleRegion (D.compClosedArcEquiv (fun i => (E i).toArcCode) (.inr (.inr S))) true =
            π (u.region (.inl ⟨i, finRotate _ j⟩)) := by
        refine ⟨(hz _).trans (ArcCode.compSides_loop u v ⟨hg.1, hg.2.1⟩ S hj), ?_⟩
        refine (h3 S _ true hj).trans (if_pos ?_)
        exact (congrArg not hs).symm
      constructor
      · rintro ⟨i, rfl, rfl⟩
        obtain ⟨x | ⟨i, x⟩ | S, rfl⟩ := (D.compClosedArcEquiv fun i => (E i).toArcCode).surjective i
        · exact .inl ⟨x, (hz (.inl x)).symm, (h1 x true).symm⟩
        · exact .inr (.inl ⟨i, x, (hz (.inr (.inl ⟨i, x⟩))).symm, (h2 i x true).symm⟩)
        · obtain ⟨i, j, hj, hs⟩ := exists_isStart (.ofRegions D hD u) (fun i => (E i).toArcCode) S
          have h4 := hS S hj hs
          rw [← region_pair D u i j] at h4
          exact .inr (.inr ⟨i, j, (onSubstLoop_iff D _ i j).2 ⟨S, S.2, hj⟩, congrArg not hs,
            h4.1.symm, h4.2.symm⟩)
      · rintro (⟨x, rfl, rfl⟩ | ⟨i, x, rfl, rfl⟩ | ⟨i, p, hp, hs, rfl, rfl⟩)
        · exact ⟨D.compClosedArcEquiv _ (.inl x), hz (.inl x), h1 x true⟩
        · exact ⟨D.compClosedArcEquiv _ (.inr (.inl ⟨i, x⟩)), hz (.inr (.inl ⟨i, x⟩)), h2 i x true⟩
        · obtain ⟨S, h1, h2⟩ := (onSubstLoop_iff D _ i p).1 hp
          have h4 := hS ⟨S, h1⟩ h2 (Bool.not_inj hs)
          rw [← region_pair D u i p] at h4
          exact ⟨D.compClosedArcEquiv _ (.inr (.inr ⟨S, h1⟩)), h4⟩
  exact ⟨fun h1 => h1.unique h ▸ h', fun h1 => orientedEquiv.injective (h1.unique h') ▸ h⟩

end Oriented

end Published.Links.PlanarArcDiagram
