import Canon.Lemmas.FareySet.LiftRigid
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.ChartChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.LiftedChart
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso

/-!
# The chart of a triangulation only depends on its lifted edges

Two ideal triangulations of a punctured surface whose faces lift to one cover with the same
labelled pairs of cusps, up to the names of the labels, differ by the names of the faces and the
edges and a turn of each face.  Their exchange matrices correspond and every framed local system
has the same coordinates in both, and their boundary intervals, which are the same arcs, bear
the same labels, so they are joined by the empty run of mutations.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_sideIso_of_cornerMaps`: the renaming.
* `GarsideBaxter.DonaldsonThomas.edgeSet_eq_of_cornerMaps`: the labels of the boundary intervals.
* `GarsideBaxter.DonaldsonThomas.exists_isRunBetween_of_cornerMaps`: the invariance.
-/

open Cluster Surface FockGoncharov Filter Topology FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] {ι ι' : Type*} {n n' m : ℕ}
  {label : Sym2 C → Option ι} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
  {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n') ι'}
  {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}

/-- Renaming the labels keeps the corners. -/
theorem isCorner_map_iff (ν : ι ≃ ι') (v a b : C) :
    IdealTriangulation.IsCorner (fun s => (label s).map ν) v a b ↔
      IdealTriangulation.IsCorner label v a b := by
  simp [IdealTriangulation.IsCorner]

/-- Two triangulations under one labelling are the same gluing up to names and turns. -/
theorem exists_sideIso_of_cornerMaps [IsFareyAction G C] (ν : ι ≃ ι')
    (hπ : IsCornerMap G label T.side π)
    (hπ' : IsCornerMap G (fun s => (label s).map ν) T'.side π') :
    ∃ e : SideIso T.side T'.side, ∀ v a b, IsCorner label v a b →
      π' (v, a, b) = (e.face (π (v, a, b)).1, (π (v, a, b)).2 + e.turn (π (v, a, b)).1) := by
  obtain ⟨φ, r, hφ, hside⟩ := exists_equiv_rotation_of_corner_maps (G := G)
    (side := T.side) (side' := fun f k => ν.symm (T'.side f k)) π π' hπ.label_eq hπ.rotate hπ.surj
    hπ.eq_iff (fun v a b h => by
      have h' := hπ'.label_eq v a b ((isCorner_map_iff ν v a b).2 h)
      rw [Option.map_eq_some_iff] at h'
      obtain ⟨i, hi, hi'⟩ := h'
      rw [hi, ← hi', Equiv.symm_apply_apply])
    (fun v a b h => hπ'.rotate v a b ((isCorner_map_iff ν v a b).2 h))
    (fun c => by
      obtain ⟨v, a, b, h, hc⟩ := hπ'.surj c
      exact ⟨v, a, b, (isCorner_map_iff ν v a b).1 h, hc⟩)
    (fun v a b v' a' b' h h' => hπ'.eq_iff _ _ _ _ _ _ ((isCorner_map_iff ν v a b).2 h)
      ((isCorner_map_iff ν v' a' b').2 h'))
  exact ⟨⟨φ, r, fun f k g l => by rw [← hside f k, ← hside g l, EmbeddingLike.apply_eq_iff_eq]⟩,
    hφ⟩

variable {K : Type*} (e : SideIso T.side T'.side) (x : InnerVertex T.side m → K)

/-- The values inside a renamed face. -/
theorem faceValues_comp_sideIso (f : Fin n) (w w₂ : TripleIndex m)
    (hw : ∀ k, w₂.1 k = w.1 (k + e.turn f)) :
    faceValues T' (x ∘ e.innerVertexEquiv.symm) (e.face f) w = faceValues T x f w₂ := by
  set v := innerFaceVertex T f w₂
  obtain ⟨q, hq, hqw⟩ : ∃ q, v.1 = Quot.mk _ (f, q) ∧ faceWeight q = w₂.1 :=
    ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
  rw [faceValues_eq (v := e.innerVertexEquiv v) (p := rotate (e.turn f) q)
    (show e.vertexEquiv v.1 = _ by rw [hq, SideIso.vertexEquiv_mk]; rfl)
    (funext fun j => by
      obtain ⟨k, rfl⟩ : ∃ k, k + e.turn f = j := ⟨j - e.turn f, sub_add_cancel _ _⟩
      rw [faceWeight_rotate, hqw, hw])]
  simp [faceValues, v]

/-- The values on a renamed glued side. -/
theorem sideValues_comp_sideIso [One K] {f : Fin n} {k : Fin 3}
    (hq : ∃ q', T.IsMate (f, k) q') {t : ℕ} (ht : 0 < t) (htm : t < m) :
    sideValues T' (x ∘ e.innerVertexEquiv.symm) (e.face f, k + e.turn f) t =
      sideValues T x (f, k) t := by
  set v := innerSideVertex T (f, k) hq ht htm
  obtain ⟨q, hqv, hqw⟩ : ∃ q, v.1 = Quot.mk _ (f, q) ∧ faceWeight q = sideWeight m k t :=
    ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
  have h := sideValues_eq (x := x ∘ e.innerVertexEquiv.symm) (v := e.innerVertexEquiv v)
    (p := rotate (e.turn f) q)
    (show e.vertexEquiv v.1 = _ by rw [hqv, SideIso.vertexEquiv_mk]; rfl)
    (k := k + e.turn f) (by rw [add_right_comm, faceWeight_rotate, hqw, sideWeight_add_two])
  have h' := sideValues_eq (x := x) hqv (k := k) (by rw [hqw, sideWeight_add_two])
  rw [faceWeight_rotate, hqw, sideWeight_self] at h
  rw [hqw, sideWeight_self] at h'
  exact h.trans ((congrArg x (e.innerVertexEquiv.symm_apply_apply v)).trans h'.symm)

variable [CompactSpace M] [T2Space M] {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  [MulAction G X] {p : X → ↥((P : Set M)ᶜ)} {cusp : C → Filter X} {ι₀ : Type*}

/-- **The labels of the boundary intervals only depend on the lifted edges.** -/
theorem edgeSet_eq_of_cornerMaps [LocallyConnectedSpace ↥((P : Set M)ᶜ)]
    (U : FareySet.IdealTriangulation G p cusp ι₀) (ν : ι ≃ ι')
    (hsmul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (hπ : IsCornerMap G label T.side π) (hlift : HasFaceLifts p cusp label T π)
    (hπ' : IsCornerMap G (fun s => (label s).map ν) T'.side π')
    (hlift' : HasFaceLifts p cusp (fun s => (label s).map ν) T' π') {i : ι}
    (hb : T.IsBoundaryEdge i) : T'.edgeSet (ν i) = T.edgeSet i := by
  have := P.finite_toSet.isClosed.isOpen_compl.locallyCompactSpace
  obtain ⟨i', hi'⟩ := exists_edgeSet_eq T' hb
  obtain ⟨f, k, rfl⟩ := T.side_surjective i
  obtain ⟨v, a, z, hc, hvaz⟩ := hπ.surj (f, k)
  have h := label_eq_of_isCorner_of_homotopy U.isQuotientCoveringMap U.disjoint_cusp
    U.map_smul_cusp U.tendsto_cusp (fun l h₁ h₂ h₃ => U.exists_le_cusp l h₁ h₃ h₂)
    (label' := fun s => (label s).map ν) (fun g s => congrArg (Option.map ν) (hsmul g s))
    hπ' hlift hlift' ⟨Prod.snd, continuous_snd⟩ (fun _ => IsHomeomorph.id) (fun _ => rfl) hc
    (e' := i') (fun x hx => by rw [hvaz] at hx; exact hi' ▸ hx)
  simp only [hπ.label_eq v a z hc, hvaz, Option.map_some, Option.some.injEq] at h
  rw [h, hi']

/-- **The chart only depends on the lifted edges**: triangulations whose faces lift to one cover
with the same labelled pairs of cusps, up to the names of the labels, are joined by the empty
run. -/
theorem exists_isRunBetween_of_cornerMaps [LocallyConnectedSpace ↥((P : Set M)ᶜ)]
    (U : FareySet.IdealTriangulation G p cusp ι₀) (m : ℕ) (ν : ι ≃ ι')
    (hsmul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (hπ : IsCornerMap G label T.side π) (hlift : HasFaceLifts p cusp label T π)
    (hadj : ∀ q q', T.IsMate q q' → ∃ v a b c, IsCorner label v a b ∧ IsCorner label a v c ∧
      π (v, a, b) = q ∧ π (a, v, c) = q')
    (hπ' : IsCornerMap G (fun s => (label s).map ν) T'.side π')
    (hlift' : HasFaceLifts p cusp (fun s => (label s).map ν) T' π') :
    ∃ σ : InnerVertex T'.side m ≃ InnerVertex T.side m, IsRunBetween T T' m [] σ := by
  have := U.isFareyAction
  obtain ⟨e, he⟩ := exists_sideIso_of_cornerMaps ν hπ hπ'
  refine ⟨e.innerVertexEquiv.symm, ?_, fun K _ L x hx _ => ?_⟩
  · refine (e.isSeedRun (C := IsBoundaryTracked T' T id)
      (SideIso.isBoundaryTracked e fun f k hb => ?_)).symm fun _ hτ h => h.symm hτ
    obtain ⟨v, a, b, hc, hvab⟩ := hπ.surj (f, k)
    have h := hπ'.label_eq v a b ((isCorner_map_iff ν v a b).2 hc)
    simp only [he v a b hc, hπ.label_eq v a b hc, hvab, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact edgeSet_eq_of_cornerMaps U ν hsmul hπ hlift hπ' hlift' hb
  · obtain ⟨b⟩ : Nonempty X := inferInstance
    have hp : Continuous p := U.isQuotientCoveringMap.isCoveringMap.continuous
    obtain ⟨Φ, hΦ⟩ := exists_cuspFlags U T L hp b
    have hadj' : ∀ q q', T'.IsMate q q' → ∃ v a b c, IsCorner (fun s => (label s).map ν) v a b ∧
        IsCorner (fun s => (label s).map ν) a v c ∧ π' (v, a, b) = q ∧ π' (a, v, c) = q' := by
      intro q q' hq
      obtain ⟨⟨f, k⟩, rfl⟩ : ∃ r : Fin n × Fin 3, (e.face r.1, r.2 + e.turn r.1) = q :=
        ⟨(e.face.symm q.1, q.2 - e.turn (e.face.symm q.1)), by simp⟩
      obtain ⟨⟨g, l⟩, rfl⟩ : ∃ r : Fin n × Fin 3, (e.face r.1, r.2 + e.turn r.1) = q' :=
        ⟨(e.face.symm q'.1, q'.2 - e.turn (e.face.symm q'.1)), by simp⟩
      obtain ⟨v, a, b, c, h, h', hv, ha⟩ := hadj (f, k) (g, l)
        ⟨fun hh => hq.1 (e.side_index_eq_iff.2 hh), (e.side_eq_iff f k g l).1 hq.2⟩
      exact ⟨v, a, b, c, (isCorner_map_iff ν _ _ _).2 h, (isCorner_map_iff ν _ _ _).2 h',
        by rw [he _ _ _ h, hv], by rw [he _ _ _ h', ha]⟩
    obtain ⟨hv, hs⟩ := (hasInnerCoordinates_iff_cuspFlags U hπ hlift hadj hΦ x).1 hx
    refine (hasInnerCoordinates_iff_cuspFlags U hπ' hlift' hadj' hΦ _).2
      ⟨fun v a b h => ?_, fun v a b c h h' t ht htm => ?_⟩
    · rw [isCorner_map_iff] at h
      refine ⟨(hv v a b h).1, fun w => ?_⟩
      rw [he v a b h]
      set f := (π (v, a, b)).1
      let w₂ : TripleIndex m := ⟨fun k => w.1 (k + e.turn f), by
        have hw := Finset.mem_filter.1 w.2
        refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, fun i => hw.2 _⟩
        exact (Equiv.sum_comp (Equiv.addRight (e.turn f)) w.1).trans
          (Finset.Nat.mem_antidiagonalTuple.1 hw.1)⟩
      refine ((faceValues_comp_sideIso e x f w w₂ fun _ => rfl).trans ((hv v a b h).2 w₂)).trans ?_
      simp [w₂, f, add_right_comm]
    · rw [isCorner_map_iff] at h h'
      obtain ⟨Gc, hGc⟩ := exists_centreFlags T L
      rw [he v a b h, ← hs v a b c h h' t ht htm]
      exact sideValues_comp_sideIso e x
        ⟨_, (sideQuad_eq_smul U hΦ hGc hπ hlift h h').1⟩ ht htm

end GarsideBaxter.DonaldsonThomas
