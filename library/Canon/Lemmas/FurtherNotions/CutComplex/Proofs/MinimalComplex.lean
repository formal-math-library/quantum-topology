import Canon.Lemmas.FurtherNotions.CutComplex.Crossing
import Canon.Lemmas.FurtherNotions.CutComplex.Proofs.ClosedSurface

/-!
# The complex of minimal cut systems of an e-surface

The minimal cut systems of an e-surface, the moves between them and the relations induced from all
cut systems make the complex `Surface.CutSystem.moveGraph`, whether the surface has a boundary or
not.  So this complex depends on the topological surface alone.

## Main results

* `FurtherNotions.CutComplex.exists_equiv_moveGraph`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CutComplex

open Surface FurtherTheory Supplements.CutComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] {g n : ℕ}

section Moves

variable [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S} {s t : X.CutSystem}

/-- An exchange of a cut for a curve that crosses it once is a generalised S̄-move. -/
theorem isSBarMove_mk {D : Set (Set S)} {c d : Set S} (h : X.IsCutSystem (D ∪ {c}))
    (h' : X.IsCutSystem (D ∪ {d})) (hx : CrossOnce c d) :
    CutGraph.IsSBarMove X (ESurface.CutSystem.mk _ h) (ESurface.CutSystem.mk _ h') := by
  have hc : c ∉ D := notMem_of_crossOnce (union_singleton ▸ h') hx
  have e : insert d ((D ∪ {c}) \ {c}) = D ∪ {d} := by simp [hc]
  exact ⟨_, h, c, d, e ▸ h', by simp, hx, rfl, congrArg (Quotient.mk _) (Subtype.ext e)⟩

/-- Among minimal cut systems the edges of the complex of all cut systems are the generalised
S̄-moves. -/
theorem fullComplex_adj_iff (hs : s.IsMinimal) (ht : t.IsMinimal) :
    (fullComplex X).Adj s t ↔ CutGraph.IsSBarMove X s t := by
  constructor
  · have key : ∀ {s t : X.CutSystem}, s.IsMinimal → s ≠ t → (∃ C C' : {C // X.IsCutSystem C},
        IsMove I C.1 C'.1 ∧ ESurface.CutSystem.mk C.1 C.2 = s ∧
          ESurface.CutSystem.mk C'.1 C'.2 = t) → ∃ (D : Set (Set S)) (c d : Set S)
        (h : X.IsCutSystem (D ∪ {c})) (h' : X.IsCutSystem (D ∪ {d})), CrossOnce c d ∧
          ESurface.CutSystem.mk _ h = s ∧ ESurface.CutSystem.mk _ h' = t := by
      rintro _ _ hm hne ⟨⟨_, hC⟩, ⟨C', hC'⟩, ⟨D, c, rfl, rfl | ⟨U, c', -, -, hx, rfl⟩⟩, rfl, rfl⟩
      · have hc : c ∉ C' := fun hc =>
          hne (congrArg (Quotient.mk _) (Subtype.ext (by simpa using hc)))
        exact ((isMinimal_mk hC).1 hm c ⟨by simp, by simpa [hc] using hC'⟩).elim
      · exact ⟨D, c, c', hC, hC', hx, rfl, rfl⟩
    have h₁ : ∀ {s t : X.CutSystem}, (∃ (D : Set (Set S)) (c d : Set S)
        (h : X.IsCutSystem (D ∪ {c})) (h' : X.IsCutSystem (D ∪ {d})), CrossOnce c d ∧
          ESurface.CutSystem.mk _ h = s ∧ ESurface.CutSystem.mk _ h' = t) →
        CutGraph.IsSBarMove X s t ∧ CutGraph.IsSBarMove X t s := by
      rintro _ _ ⟨D, c, d, h, h', hx, rfl, rfl⟩
      exact ⟨isSBarMove_mk h h' hx, isSBarMove_mk h' h hx.symm⟩
    rintro (⟨hne, h | h⟩ | ⟨-, h | h⟩)
    exacts [(h₁ (key hs hne h)).1, (h₁ (key ht hne.symm h)).2, (h₁ h).1, (h₁ h).2]
  · rintro ⟨C, hC, c, d, hC', hc, hx, rfl, rfl⟩
    have e : C \ {c} ∪ {c} = C := by simp [hc]
    have e' : C \ {c} ∪ {d} = insert d (C \ {c}) := union_singleton
    refine Or.inr ⟨mk_ne_of_crossOnce hC hC' hc (mem_insert _ _) hx, Or.inl ⟨C \ {c}, c, d,
      e.symm ▸ hC, e' ▸ hC', hx, ?_, ?_⟩⟩
    exacts [congrArg (Quotient.mk _) (Subtype.ext e), congrArg (Quotient.mk _) (Subtype.ext e')]

/-- The classes of the cuts of a minimal cut system may be read off any of its families. -/
theorem isMinimalWith_mk {C : Set (Set S)} (hC : X.IsCutSystem C) {A : Set (CurveClass S)} :
    IsMinimalWith A (ESurface.CutSystem.mk C hC) ↔ (ESurface.CutSystem.mk C hC).IsMinimal ∧
      A = {a | ∃ c ∈ C, ∃ hc, a = CurveClass.mk c hc} := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨C, hC, rfl, h⟩⟩
  rintro ⟨D, hD, h, rfl⟩
  have key : ∀ {B D : Set (Set S)} {hB : X.IsCutSystem B} {hD : X.IsCutSystem D},
      ESurface.CutSystem.mk B hB = ESurface.CutSystem.mk D hD →
        {a | ∃ c ∈ B, ∃ hc, a = CurveClass.mk c hc} ⊆
          {a | ∃ c ∈ D, ∃ hc, a = CurveClass.mk c hc} := by
    rintro B D hB hD h _ ⟨c, hc, hs, rfl⟩
    obtain ⟨k, hk, rfl⟩ := exists_homeomorph_of_mk_eq h
    exact ⟨k '' c, mem_image_of_mem _ hc, hs.image k.isEmbedding, CurveClass.mk_eq_mk_iff.2 (hk c)⟩
  exact (key h).antisymm (key h.symm)

/-- The cuts of a minimal cut system determine the set of their classes. -/
theorem IsMinimalWith.classes_unique {A B : Set (CurveClass S)} (h : IsMinimalWith A t)
    (h' : IsMinimalWith B t) : A = B := by
  obtain ⟨-, C, hC, rfl, rfl⟩ := h
  exact ((isMinimalWith_mk hC).1 h').2.symm

/-- The classes of its cuts determine a minimal cut system. -/
theorem IsMinimalWith.unique (hS : IsOfType S g n 0) {A : Set (CurveClass S)}
    (h : IsMinimalWith A s) (h' : IsMinimalWith A t) : s = t := by
  obtain ⟨hs, C, hC, rfl, rfl⟩ := h
  obtain ⟨ht, D, hD, rfl, h⟩ := h'
  refine mk_eq_mk_of_isMinimal hS hC hD hs ht fun c hc => ?_
  obtain ⟨d, hd, hds, e⟩ := h.le ⟨c, hc, hC.isSimpleClosedCurve c hc, rfl⟩
  exact ⟨d, hd, CurveClass.mk_eq_mk_iff.1 e⟩

end Moves

/-- Two e-surfaces with one underlying surface have the same minimal cut systems. -/
theorem IsMinimalWith.map [ChartedSpace H S] [IsManifold I ∞ S] [ChartedSpace H' S]
    [IsManifold I' ∞ S] {X : ESurface I S} (Y : ESurface I' S) {A : Set (CurveClass S)}
    {t : X.CutSystem} (h : IsMinimalWith A t) :
    IsMinimalWith A (mapSystem (Homeomorph.refl S) X Y t) := by
  have hr : ∀ C : Set (Set S), mapFamily (Homeomorph.refl S) C = C := fun C => by simp [mapFamily]
  have hX : ∀ {C : Set (Set S)}, Y.IsCutSystem C → X.IsCutSystem C := fun {C} h =>
    hr C ▸ isCutSystem_map (f := Homeomorph.refl S) X h
  obtain ⟨hm, C, hC, rfl, rfl⟩ := h
  have hC' : Y.IsCutSystem C := hr C ▸ isCutSystem_map (f := Homeomorph.refl S) Y hC
  have e : mapSystem (Homeomorph.refl S) X Y (ESurface.CutSystem.mk C hC) =
      ESurface.CutSystem.mk C hC' := congrArg (Quotient.mk _) (Subtype.ext (hr C))
  rw [e]
  exact ⟨(isMinimal_mk hC').2 fun c hc => (isMinimal_mk hC).1 hm c ⟨hc.1, hX hc.2⟩,
    C, hC', rfl, rfl⟩

variable [ChartedSpace H S] [IsManifold I ∞ S] (X : ESurface I S) (hS : IsOfType S g n 0)

/-- On a closed surface the curves of a cut system are the cuts of its minimal cut system. -/
theorem isMinimalWith_minimalEquiv (hS : IsOfType S g 0 0) (s : CutSystem S g) :
    IsMinimalWith s.curves (minimalEquiv X hS s).1 := by
  obtain ⟨c, hc, hd, hconn, hs⟩ := CutSystem.exists_curves s
  have hC := isCutSystem_range X hS hc hd hconn
  rw [(minimalEquiv_eq_mk_iff X hS hc hC).2 hs]
  refine ⟨isMinimal_range hS hC, _, hC, rfl, hs.trans ?_⟩
  ext a
  simp [hc, eq_comm]

include hS

/-- The vertices of the complex are minimal cut systems of any e-surface on the surface. -/
theorem exists_isMinimalWith (s : MinimalSystem S g n) :
    ∃ t : X.CutSystem, IsMinimalWith s.classes t := by
  cases n with
  | zero => exact ⟨_, isMinimalWith_minimalEquiv X hS s⟩
  | succ n =>
    obtain ⟨A, -, cs, hm, Y, t, ht⟩ := s
    exact ⟨_, ht.map X⟩

/-- Every minimal cut system of an e-surface on the surface is a vertex of the complex. -/
theorem exists_classes_eq {t : X.CutSystem} (ht : t.IsMinimal) :
    ∃ s : MinimalSystem S g n, IsMinimalWith s.classes t := by
  cases n with
  | zero =>
    obtain ⟨s, hs⟩ := (minimalEquiv X hS).surjective ⟨t, ht⟩
    have h := isMinimalWith_minimalEquiv X hS s
    rw [hs] at h
    exact ⟨s, h⟩
  | succ n =>
    obtain ⟨C, hC, rfl, -⟩ := id ht
    obtain ⟨cs, hm, ⟨Y⟩⟩ := exists_eSurface_halfPlane hS
    have h := (isMinimalWith_mk hC).2 ⟨ht, rfl⟩
    exact ⟨⟨_, hS, cs, hm, Y, _, h.map Y⟩, h⟩

/-- **The minimal cut systems of an e-surface, with the edges and the relations of the complex of
all cut systems, are the complex of minimal cut systems** of the underlying surface. -/
theorem exists_equiv_moveGraph : ∃ e : MinimalSystem S g n ≃ {t : X.CutSystem // t.IsMinimal},
    (∀ s, IsMinimalWith s.classes (e s).1) ∧
    (∀ s t, (CutSystem.moveGraph S g n).Adj s t ↔ (fullComplex X).Adj (e s).1 (e t).1) ∧
    ∀ s (p : (CutSystem.moveGraph S g n).Walk s s), p ∈ (CutSystem.moveGraph S g n).cells s ↔
      ∃ q : (fullComplex X).Walk (e s).1 (e s).1,
        q.support = p.support.map (fun t => (e t).1) ∧
          SimpleGraph.WalkHomotopic (fullComplex X).cells q .nil := by
  choose f hf using exists_isMinimalWith X hS
  have huniq : ∀ {s : MinimalSystem S g n} {t : X.CutSystem}, IsMinimalWith s.classes t → f s = t :=
    fun h => (hf _).unique hS h
  have hinj : Injective (MinimalSystem.classes : MinimalSystem S g n → Set (CurveClass S)) := by
    cases n with
    | zero => exact fun _ _ h => CutSystem.ext h
    | succ n => exact Subtype.val_injective
  have hmin : ∀ s, (f s).IsMinimal := fun s => (hf s).1
  have hb : Bijective fun s => (⟨f s, hmin s⟩ : {t : X.CutSystem // t.IsMinimal}) := by
    refine ⟨fun s t h => hinj ?_, fun t => ?_⟩
    · have e : f s = f t := congrArg Subtype.val h
      exact (hf s).classes_unique (e ▸ hf t)
    · obtain ⟨s, hs⟩ := exists_classes_eq X hS t.2
      exact ⟨s, Subtype.ext (huniq hs)⟩
  obtain ⟨e, he⟩ : ∃ e : MinimalSystem S g n ≃ {t : X.CutSystem // t.IsMinimal},
    ∀ s, (e s).1 = f s := ⟨.ofBijective _ hb, fun _ => rfl⟩
  refine ⟨e, fun s => he s ▸ hf s, fun s t => ?_, fun s p => ?_⟩
  · rw [he, he]
    cases n with
    | zero =>
      rw [fullComplex_adj_iff (hf s).1 (hf t).1, huniq (isMinimalWith_minimalEquiv X hS s),
        huniq (isMinimalWith_minimalEquiv X hS t), isSBarMove_minimalEquiv_iff]
      rfl
    | succ n =>
      constructor
      · rintro ⟨-, ⟨cs, hm, Y, u, v, hu, hv, h⟩ | ⟨cs, hm, Y, v, u, hv, hu, h⟩⟩
        · exact huniq (hu.map X) ▸ huniq (hv.map X) ▸ (mapHom (.refl S) Y X).map_adj h
        · exact huniq (hu.map X) ▸ huniq (hv.map X) ▸ (mapHom (.refl S) Y X).map_adj h.symm
      · intro h
        obtain ⟨cs, hm, ⟨Y⟩⟩ := exists_eSurface_halfPlane hS
        exact ⟨fun e => h.ne (e ▸ rfl), Or.inl ⟨cs, hm, Y, _, _, (hf s).map Y, (hf t).map Y,
          (mapHom (.refl S) X Y).map_adj h⟩⟩
  · rw [he]
    simp only [he]
    constructor
    · rintro ⟨cs, hm, Y, t, q, hq, hn⟩
      have hs : (q.map (mapHom (.refl S) Y X)).support = p.support.map f := by
        rw [SimpleGraph.Walk.support_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
          List.forall₂_map_right_iff]
        exact (hq.imp fun _ _ h => (huniq (h.map X)).symm).flip
      have ht : mapHom (.refl S) Y X t = f s := by
        rw [← SimpleGraph.Walk.cons_tail_support, ← p.cons_tail_support] at hs
        exact (List.cons.inj hs).1
      have hn' := contractible_map (f := .refl S) Y X hn
      revert hs hn'
      generalize q.map (mapHom (.refl S) Y X) = q'
      revert q'
      rw [ht]
      exact fun q' hs hn => ⟨q', hs, hn⟩
    · rintro ⟨q, hq, hn⟩
      obtain ⟨cs, hm, ⟨Y⟩⟩ := exists_eSurface_halfPlane hS
      refine ⟨cs, hm, Y, _, q.map (mapHom (.refl S) X Y), ?_, contractible_map X Y hn⟩
      rw [SimpleGraph.Walk.support_map, hq, List.map_map, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun u _ => (hf u).map Y

end FurtherNotions.CutComplex
