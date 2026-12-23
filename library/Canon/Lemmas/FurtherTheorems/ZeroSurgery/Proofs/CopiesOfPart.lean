/-
Copies of the positive part of the edge added to a sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.TautChildren
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen

/-!
# Copies of `R₊` with their Euler characteristic

A piece is cut along a sheet.  The positive parts of the edges of the children, pushed in and glued,
are a sheet with one more copy of `R₊` whose Euler characteristic is the sum.  It has no sphere
component if neither the sheet nor the edge has one and no circle of the rim off the sutures bounds
a disc in the piece.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_copies`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {Q : Piece M}
  {φ α : M → ℂ} {δ ε : ℝ} {o : M → ℝ}

omit [SigmaCompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
/-- A connected part of a set that meets an open and closed part of it lies in that part. -/
private theorem subset_of_eq_inter {Z U K S : Set M} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K = Z ∩ U) (hS : IsPreconnected S) (hSZ : S ⊆ Z) (hne : (S ∩ K).Nonempty) : S ⊆ K := by
  by_contra h
  obtain ⟨y, hy, hyK⟩ := not_subset.1 h
  obtain ⟨z, hz, hzU, hzK⟩ := hS U Kᶜ hU hK.isOpen_compl
    (fun z _ => (em (z ∈ K)).imp (fun h => (hKU.le h).2) id)
    (hne.mono fun z hz => ⟨hz.1, (hKU.le hz.2).2⟩) ⟨y, hy, hyK⟩
  exact hzK (hKU.ge ⟨hSZ hz, hzU⟩)

omit [SigmaCompactSpace M] in
/-- No sphere lies in a part of a regular level that has no sphere component. -/
private theorem false_of_sphere {S : Set M} (hS : SphereFree S) {u : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hSu : ∀ x ∈ S, u x = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hf : Continuous f) (hi : Injective f)
    (hfS : ∀ p, f p ∈ S) : False := by
  have hr : range f ⊆ S := range_subset_iff.2 hfS
  let e := (hf.isClosedEmbedding hi).toIsEmbedding.toHomeomorph
  obtain ⟨U, hU, hfU⟩ := exists_isOpen_inter_eq_of_sphere hu (fun x hx => (hSu x (hr hx)).1)
    (fun x hx => (hSu x (hr hx)).2) e.symm
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  obtain ⟨p⟩ := this.toNonempty
  have hC : connectedComponentIn S (f p) = range f := subset_antisymm
    (subset_of_eq_inter hU (isCompact_range hf).isClosed hfU isPreconnected_connectedComponentIn
      (fun x hx => (hSu x (connectedComponentIn_subset _ _ hx)).1)
      ⟨f p, mem_connectedComponentIn (hfS p), mem_range_self p⟩)
    ((isPreconnected_range hf).subset_connectedComponentIn (mem_range_self p) hr)
  exact (hS _ (hfS p)).false ((Homeomorph.setCongr hC).trans e.symm)

/-- A sphere in the positive part of the edge of a cut gives a circle of the rim off the sutures
that bounds a disc in the piece, if neither the sheet nor the edge has a sphere component. -/
private theorem exists_disc_of_sphere (hφ : Q.IsSheet φ) (hsf : SphereFree (Q.sheet φ))
    (hE : SphereFree Q.edge) (h : Q.IsAdmissibleWidth φ ε) {K : Set M}
    (hK : K ⊆ {x | Q.cutHeight φ ε x = 0 ∧ 0 ≤ Q.cutSign φ x})
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ f : ℂ → M, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) Q.side ∧
      InjOn f (sphere 0 1) ∧ MapsTo f (sphere 0 1) (Q.rim φ \ Q.sutures) := by
  obtain ⟨hh, htr⟩ := h.2 ε ⟨h.1, le_rfl⟩
  obtain ⟨U, hU, hKU⟩ := exists_isOpen_inter_eq_of_sphere hh.contMDiff (fun x hx => (hK hx).1)
    (fun x hx => hh.regular x (hK hx).1) e
  -- no point of it is a suture of the cut
  have hpos : ∀ x ∈ K, 0 < Q.cutSign φ x := fun x hx => (hK hx).2.lt_of_ne fun h0 => by
    have hmap := Manifold.map_nhds_eq_of_surjective_mfderiv
      ((hh.contMDiff.prodMk_space (Q.contMDiff_cutSign hφ.contMDiff)).contMDiffAt.of_le (by simp))
      (htr x (hK hx).1 h0.symm) BoundarylessManifold.isInteriorPoint
    have hx0 : (Q.cutHeight φ ε x, Q.cutSign φ x) = (fun t : ℝ => ((0 : ℝ), t)) 0 :=
      Prod.ext (hK hx).1 h0.symm
    rw [hx0] at hmap
    have hn := (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
      (hmap ▸ image_mem_map (hU.mem_nhds (hKU.le hx).2))
    obtain ⟨t, ⟨y, hy, hyt⟩, ht⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
    have hyK := (hK (hKU.ge ⟨congrArg Prod.fst hyt, hy⟩)).2
    rw [show Q.cutSign φ y = t from congrArg Prod.snd hyt] at hyK
    exact not_lt.2 hyK ht
  -- the same sphere in a thin cut
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hsmall⟩ := B.exists_isThin
  obtain ⟨ε₀, hε₀, hthin⟩ := hsmall c ⟨hc, le_rfl⟩
  have hδ : 0 < min ε ε₀ := lt_min h.1 hε₀
  obtain ⟨T, -, hT, hsign, -⟩ := h.exists_homeomorph hφ ⟨hδ, min_le_left ε ε₀⟩
  have hB := hthin _ ⟨hδ, min_le_right _ _⟩
  let s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := T ∘ Subtype.val ∘ e.symm
  have hs : Continuous s := T.continuous.comp (continuous_subtype_val.comp e.symm.continuous)
  have hsi : Injective s :=
    T.injective.comp (Subtype.val_injective.comp e.symm.injective)
  have hsK : ∀ p, Q.cutHeight φ (min ε ε₀) (s p) = 0 ∧ 0 < Q.cutSign φ (s p) := fun p =>
    ⟨hT.le (mem_image_of_mem T (hK (e.symm p).2).1),
      (hsign _ (hK (e.symm p).2).1).1.2 (hpos _ (e.symm p).2)⟩
  have hsU : range s = {x | Q.cutHeight φ (min ε ε₀) x = 0} ∩ T '' U := by
    rw [← hT, ← image_inter T.injective, ← hKU, range_comp, e.symm.surjective.range_comp,
      Subtype.range_val]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have hside : ∀ p, 0 ≤ Q.height (s p) := fun p =>
    (Q.cutHeight_nonneg_subset hδ (hsK p).1.ge).1.le
  by_cases hp : c / 2 ∈ range (Q.height ∘ s)
  · -- it crosses half the small height over a circle of the rim
    obtain ⟨p, hp⟩ := hp
    let E := (hs.isClosedEmbedding hsi).toIsEmbedding.toHomeomorph
    obtain ⟨f, hf, hfs, hfi, hfr⟩ := hB.exists_disc_of_positive hφ (K := range s)
      (hsU.le.trans inter_subset_left) (forall_mem_range.2 fun p => (hsK p).2)
      (fun hS hSZ hne => subset_of_eq_inter (T.isOpenMap U hU) (isCompact_range hs).isClosed hsU hS
        (fun x hx => (hSZ hx).1) hne) (mem_range_self p) hp fun γ hγ => by
        let γ' : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          ⟨fun w => E.symm ⟨γ w, (hγ w).1⟩, by fun_prop⟩
        let i : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Q.side) :=
          ⟨fun p => ⟨s p, hside p⟩, by fun_prop⟩
        rw [show γ = i.comp γ' from ContinuousMap.ext fun w => Subtype.ext
          (congrArg Subtype.val (E.apply_symm_apply ⟨γ w, (hγ w).1⟩)).symm]
        exact (nullhomotopic_of_simplyConnectedSpace γ').comp_right i
    exact ⟨f, hf, hfs, hfi, fun z hz => ⟨(hfr (mem_image_of_mem f hz)).1,
      fun h => (hfr (mem_image_of_mem f hz)).2.ne' h.2⟩⟩
  exfalso
  by_cases hh : ∃ p, Q.height (s p) ≤ c / 2
  · -- below it is a copy of a component of the edge
    have hlow : ∀ p, Q.height (s p) ≤ c := fun p => by
      by_contra! h
      exact hp (mem_range_of_exists_le_of_exists_ge (Q.continuous_height.comp hs) hh
        ⟨p, by show _ ≤ Q.height (s p); linarith⟩)
    obtain ⟨E, -⟩ := hB.exists_project hφ
    exact false_of_sphere hE Q.isCompactSide.contMDiff
      (fun x hx => ⟨hx, Q.isCompactSide.regular x hx⟩)
      (f := fun p => (E ⟨s p, hside p, hlow p, (hsK p).1⟩).1.1) (by fun_prop)
      (fun p q h => hsi (congrArg Subtype.val (E.injective (Subtype.ext (Subtype.ext h)))))
      fun p => (E _).1.2
  · -- above it is a copy of a component of the sheet
    push Not at hh
    obtain ⟨E, -⟩ := hB.exists_sheetProject hφ
    exact false_of_sphere hsf hφ.contMDiff_im
      (fun x hx => ⟨by rw [hx.2, Complex.one_im], hφ.regular x hx.1 hx.2⟩)
      (f := fun p => (E ⟨s p, (hsK p).1, (hh p).le, (hsK p).2.le⟩).1) (by fun_prop)
      (fun p q h => hsi (congrArg Subtype.val (E.injective (Subtype.ext h)))) fun p => (E _).2.1

/-- **Copies of `R₊`.**  To a sheet without sphere components copies of `R₊` can be added, each with
its Euler characteristic, if the edge has no sphere component and the circles of the rims bound no
discs in the piece off the sutures. -/
theorem exists_copies (O : ManifoldOrientation (𝓡 3) M) (hα : Q.IsSheet α) (hδ : 0 < δ)
    (ho : Q.IsSideChoice δ o) (hsf : SphereFree (Q.sheet α)) (hE : SphereFree Q.edge)
    (hno : ∀ k T, Q.IsRepresentative α δ o k T → ∀ f : ℂ → M, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) Q.side → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) (Q.rim T \ Q.sutures)) (k : ℕ) :
    ∃ T, Q.IsRepresentative α δ o k T ∧ eulerCharacteristic ↥(Q.sheet T) =
      eulerCharacteristic ↥(Q.sheet α) + k * eulerCharacteristic Q.rPlus := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  induction k with
  | zero => exact ⟨α, ⟨hα, Piece.isShifted_self α δ o, hsf⟩, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT, hTχ⟩ := ih
    obtain ⟨ε, -, hε⟩ := hT.isSheet.exists_isAdmissibleWidth one_pos
    obtain ⟨m, C, hC, hd, hcover⟩ := hT.isSheet.exists_children hε
    choose g hg hgχ using fun i => (C i).exists_isCompetitor_rPlus fun x hx => ⟨fun e => by
      obtain ⟨f, hf, hfs, hfi, hfr⟩ := exists_disc_of_sphere hT.isSheet hT.sphereFree hE hε
        (fun y hy => by
          have := (hC i).rPlus_eq.le (connectedComponentIn_subset _ _ hy)
          exact ⟨((hC i).edge_eq.le this.1).2, this.2⟩) e
      exact hno k T hT f hf hfs hfi hfr⟩
    obtain ⟨T', hT', ⟨e⟩⟩ := Piece.exists_isRepresentative_succ hT hδ ho hε hC hd hcover hg
    refine ⟨T', hT', ?_⟩
    rw [← eulerCharacteristic_eq_of_homotopyEquiv e, Piece.IsCompetitor.eulerCharacteristic_iUnion
      (isOrientableManifold_of_manifoldOrientation O) hd hg, Finset.sum_congr rfl fun i _ => hgχ i,
      (Piece.sum_eulerCharacteristic_children hT.isSheet hε O hC hd hcover).1, hTχ]
    push_cast
    ring

end FurtherTheorems.ZeroSurgery
