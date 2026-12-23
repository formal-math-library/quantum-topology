/-
Copies of the positive part of the edge of a product, added to a sheet.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CopiesOfPart
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedCopies
import Canon.Sutured.Floer.Proofs.Product.GermParts

/-!
# Copies of `R₊` on a vertical sheet

In a taut piece with onto germs both parts of the edge are connected.  If a sheet has one curve in
each of them, and its class has no lift there, then copies of `R₊` can be added to it such that no
circle of the rim bounds a disc in the edge; each of them adds the Euler characteristic of `R₊`.
The copies can be put at given places beside the sutures.

## Main results

* `FurtherTheorems.ZeroSurgery.not_mapsTo_rim_sdiff_sutures`
* `FurtherTheorems.ZeroSurgery.exists_copies_of_hasOneCurve`
* `FurtherTheorems.ZeroSurgery.exists_verticalCopies`
-/

noncomputable section

open Set Metric Function Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {P Q : Piece M}
  {φ ψ α : M → ℂ} {δ : ℝ} {o : M → ℝ}

/-- In a taut piece with both parts of the edge not empty no circle of a rim without trivial circle
bounds a disc in the piece off the sutures. -/
theorem not_mapsTo_rim_sdiff_sutures (hN : IsOrientableManifold 3 M) (hQ : Q.IsTaut)
    (hp : Q.rPlus.Nonempty) (hm : Q.rMinus.Nonempty) (ht : ¬ Q.HasTrivialCircle (Q.rim φ))
    {f : ℂ → M} (hf : ContinuousOn f (closedBall 0 1)) (hfs : MapsTo f (closedBall 0 1) Q.side)
    (hfi : InjOn f (sphere 0 1)) : ¬ MapsTo f (sphere 0 1) (Q.rim φ \ Q.sutures) := by
  rcases Q.sutures.eq_empty_or_nonempty with hemp | hne
  swap
  · exact hQ.not_mapsTo_rim_sdiff_sutures hN hne ht hf hfs hfi
  intro hfr
  have key {R : Piece M} (hR : R.IsTaut) (hh : R.height = Q.height)
      (h0 : ∀ y, R.sign y = 0 ↔ Q.sign y = 0) (hRm : R.rMinus.Nonempty)
      (hRp : R.rPlus = Q.rPlus ∨ R.rPlus = Q.rMinus) (hfp : MapsTo f (sphere 0 1) R.rPlus) :
      False := by
    have hRs : R.sutures = ∅ := hemp ▸ Set.ext fun y => and_congr (by rw [hh]) (h0 y)
    rcases hR.exists_disc_rPlus hN hf hfi (by simpa only [Piece.side, hh] using hfs)
      (by rwa [hRs, sdiff_empty]) with ⟨D, hD, hDm, hDr⟩ | ⟨hE, -, -⟩
    · rw [hRs, sdiff_empty] at hDm
      exact ht ⟨D, hD.continuousOn, hD.injOn, hRp.imp (fun h' => by rwa [h'] at hDm)
        fun h' => by rwa [h'] at hDm, hDr ▸ image_subset_iff.2 fun z hz => (hfr hz).1⟩
    · obtain ⟨y, hy⟩ := hRm
      exact hRs.subset (⟨hy.1, le_antisymm hy.2 (hE.ge hy.1).2⟩ : y ∈ R.sutures)
  have hcs : IsPreconnected (f '' sphere (0 : ℂ) 1) :=
    (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1).image f
      (hf.mono sphere_subset_closedBall)
  rcases hcs.subset_or_subset (isOpen_lt continuous_const Q.continuous_sign)
    (isOpen_lt Q.continuous_sign continuous_const)
    (disjoint_left.2 fun y (h : 0 < Q.sign y) (h' : Q.sign y < 0) => lt_asymm h h')
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact (lt_trichotomy (Q.sign (f z)) 0).elim .inr fun h =>
        h.elim (fun h => absurd ⟨(hfr hz).1.1, h⟩ (hfr hz).2) .inl) with h | h
  · exact key hQ rfl (fun _ => Iff.rfl) hm (.inl rfl) fun z hz =>
      ⟨(hfr hz).1.1, le_of_lt (h (mem_image_of_mem f hz))⟩
  · obtain ⟨R, hR, hRh, hRs⟩ := hQ.exists_reverse
    have h1 : R.rPlus = Q.rMinus := Set.ext fun y => by
      simp [Piece.rPlus, Piece.rMinus, hRh, hRs]
    have h2 : R.rMinus = Q.rPlus := Set.ext fun y => by
      simp [Piece.rPlus, Piece.rMinus, hRh, hRs]
    exact key hR hRh (fun y => by simp [hRs]) (h2 ▸ hp) (.inr h1) fun z hz =>
      h1 ▸ ⟨(hfr hz).1.1, le_of_lt (h (mem_image_of_mem f hz))⟩

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- If both parts of the edge are connected and a map to the circle has no lift on them, then no
component of the edge is a sphere. -/
theorem sphereFree_edge_of_not_hasLiftOn {β : M → Circle} (hβ : ContinuousOn β Q.edge)
    (h : ∀ b, ¬ HasLiftOn β (outerPart Q 0 b)) (hc : ∀ b, IsPreconnected (outerPart Q 0 b)) :
    SphereFree Q.edge := by
  classical
  refine fun x hx => ⟨fun g => ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  set K := connectedComponentIn Q.edge x
  have : SimplyConnectedSpace K := g.toHomotopyEquiv.simplyConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have : LocallyPathConnectedSpace K := g.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨b, hb⟩ : ∃ b, x ∈ outerPart Q 0 b := by
    rcases le_total 0 (Q.sign x) with h | h
    · exact ⟨true, hx, by simpa [Piece.sideSign] using h⟩
    · exact ⟨false, hx, by simpa [Piece.sideSign] using h⟩
  have hK : outerPart Q 0 b ⊆ K := (hc b).subset_connectedComponentIn hb fun y hy => hy.1
  let a : C(K, Circle) := ⟨K.domRestrict β, continuousOn_iff_continuous_domRestrict.1
    (hβ.mono (connectedComponentIn_subset _ _))⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (a ⟨x, hK hb⟩)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts a ⟨x, hK hb⟩ t ht
  refine h b ⟨fun y => if hy : y ∈ K then F ⟨y, hy⟩ else 0, ?_, fun y hy => ?_⟩
  · refine ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2 ?_) hK
    exact F.continuous.congr fun y => by simp
  · simp only [dif_pos (hK hy)]
    exact congrFun hF ⟨y, hK hy⟩

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- If both parts of the edge are connected and a sheet has one curve in each of them, then no
component of the edge is a sphere. -/
theorem sphereFree_edge (hα : Q.IsSheet α) (h : HasOneCurve Q 0 α)
    (hc : ∀ b, IsPreconnected (outerPart Q 0 b)) : SphereFree Q.edge :=
  sphereFree_edge_of_not_hasLiftOn (hα.continuousOn_sheetClass.mono Piece.edge_subset_side)
    (fun b ⟨θ, hθ, he⟩ => h.not_lift b ⟨θ, hθ, fun x hx => by
      rw [he x hx, coe_sheetClass (hα.norm_eq_one x (Piece.edge_subset_side hx.1))]⟩) hc

/-- Copies of `R₊` can be added to a sheet with one curve in each part of the edge of a taut piece
with onto germs, without trivial circles in the rim. -/
theorem exists_copies_of_hasOneCurve (O : ManifoldOrientation (𝓡 3) M) (hQ : Q.IsTaut)
    (hG : IsGermOnto Q.height Q.sign) (hα : Q.IsSheet α) (hs : Q.IsStraight α δ)
    (hsf : SphereFree (Q.sheet α)) (h1 : HasOneCurve Q 0 α)
    (ht : ∀ x ∈ Q.sutures, ((∀ y ∈ connectedComponentIn Q.sutures x, α y ≠ 1) →
        ∀ y ∈ connectedComponentIn Q.sutures x, α y = -1) ∧
      ∃ (c : connectedComponentIn Q.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = α (c.symm (Circle.exp t)))
    (ho : Q.IsSideChoice δ o) (hoa : Q.SidesAway o) (hns : ¬ Q.HasFilledSphere) (k : ℕ) :
    ∃ T, Q.IsRepresentative α (δ / 4) o k T ∧ ¬ Q.HasTrivialCircle (Q.rim T) ∧
      eulerCharacteristic ↥(Q.sheet T) =
        eulerCharacteristic ↥(Q.sheet α) + k * eulerCharacteristic Q.rPlus := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation O
  obtain ⟨hm, hp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  replace hm := (hm.isPathConnected (isPathConnected_side Q)).isConnected
  replace hp := (hp.isPathConnected (isPathConnected_side Q)).isConnected
  have hδ := hs.1
  obtain ⟨e, he, -, hfib⟩ := exists_smoothChart hs
  have hw : Q.IsSideChoice (δ / 4) o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx (h.trans (by linarith))⟩
  have htriv (k : ℕ) (T : M → ℂ) (hT : Q.IsRepresentative α (δ / 4) o k T) :
      ¬ Q.HasTrivialCircle (Q.rim T) :=
    (isBanded_of_isShifted hs.2.1 he ho ht hfib
      (hasOneCurve_of_fibres he hfib (by linarith) (by linarith) h1) hT.isSheet
      ⟨by linarith, le_rfl⟩ hT.isShifted).1.not_hasTrivialCircle hN hT.isSheet ho hoa hns
  obtain ⟨T, hT, hTχ⟩ := exists_copies O hα (by linarith) hw hsf
    (sphereFree_edge hα h1 (by
      rintro (_ | _)
      · convert hm.isPreconnected using 1
        ext y
        simp [outerPart, Piece.rMinus, Piece.edge, Piece.sideSign]
      · convert hp.isPreconnected using 1
        ext y
        simp [outerPart, Piece.rPlus, Piece.edge, Piece.sideSign]))
    (fun k T hT f hf hfs hfi =>
      not_mapsTo_rim_sdiff_sutures hN hQ hp.nonempty hm.nonempty (htriv k T hT) hf hfs hfi) k
  exact ⟨T, hT, htriv k T hT, hTχ⟩

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A sheet without sphere components and trivial circles in its rim is moved to such a sheet with
the same Euler characteristic. -/
private theorem sphereFree_of_isMovedSheet (h : P.IsMovedSheet φ Q ψ)
    (hsf : SphereFree (P.sheet φ)) (ht : ¬ P.HasTrivialCircle (P.rim φ)) :
    SphereFree (Q.sheet ψ) ∧ ¬ Q.HasTrivialCircle (Q.rim ψ) ∧
      eulerCharacteristic ↥(Q.sheet ψ) = eulerCharacteristic ↥(P.sheet φ) := by
  obtain ⟨e, he, hes⟩ := h.exists_motion
  have g : Q.sheet ψ ≃ₜ P.sheet φ := e.toHomeomorph.subtype fun x => by rw [← hes]; rfl
  refine ⟨hsf.of_homeomorph g.symm, ?_, eulerCharacteristic_eq_of_homotopyEquiv g.toHomotopyEquiv⟩
  rintro ⟨f, hf, hi, hm, hr⟩
  refine ht ⟨e ∘ f, e.continuous.comp_continuousOn hf, e.injective.comp_injOn hi,
    hm.imp (fun hm z hz => ?_) fun hm z hz => ?_, ?_⟩
  · have := hm hz
    rw [h.hasSameSets.rPlus_eq, ← he.rPlus_eq] at this
    exact this
  · have := hm hz
    rw [h.hasSameSets.rMinus_eq, ← he.rMinus_eq] at this
    exact this
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := hr (mem_image_of_mem f hz)
    have h2 : f z ∈ Q.edge := h1.1
    rw [h.hasSameSets.edge_eq, ← he.edge_eq] at h2
    exact ⟨h2, (hes.ge ⟨h1.1.ge, h1.2⟩).2⟩

/-- **Copies of `R₊` on a vertical sheet.**  To a sheet with one curve in each part of the edge of a
taut piece with onto germs copies of `R₊` can be added at given places beside the sutures, without
trivial circles in the rim. -/
theorem exists_verticalCopies (O : ManifoldOrientation (𝓡 3) M) (hQ : Q.IsTaut)
    (hG : IsGermOnto Q.height Q.sign) {ρ : ℝ} (hα : Q.IsSheet α) (hs : Q.IsStraight α δ)
    (hsf : SphereFree (Q.sheet α)) (h1 : HasOneCurve Q 0 α)
    (ht : ∀ x ∈ Q.sutures, ((∀ y ∈ connectedComponentIn Q.sutures x, α y ≠ 1) →
        ∀ y ∈ connectedComponentIn Q.sutures x, α y = -1) ∧
      ∃ (c : connectedComponentIn Q.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = α (c.symm (Circle.exp t)))
    (ho : Q.IsSideChoice δ o) (hoa : Q.SidesAway o) (hns : ¬ Q.HasFilledSphere) (hρ : 0 < ρ)
    (hρδ : ρ / 8 < δ) (k : ℕ) :
    ∃ (T : M → ℂ) (t : M → ℝ), Q.IsSheet T ∧ SphereFree (Q.sheet T) ∧
      ¬ Q.HasTrivialCircle (Q.rim T) ∧ ContinuousOn t Q.side ∧
      (∀ x ∈ Q.side, T x = α x * (Circle.exp (2 * π * t x) : ℂ)) ∧
      (∀ x ∈ Q.edge, t x = k * bandClimb ρ (o x) (Q.sign x)) ∧
      eulerCharacteristic ↥(Q.sheet T) =
        eulerCharacteristic ↥(Q.sheet α) + k * eulerCharacteristic Q.rPlus := by
  obtain ⟨T₁, hT₁, htriv, hχ⟩ := exists_copies_of_hasOneCurve O hQ hG hα hs hsf h1 ht ho hoa hns k
  have hδ := hs.1
  obtain ⟨T, t, hm, -, htc, hT, hte⟩ := exists_movedCopies hα hs ho hT₁.isSheet hT₁.isShifted
    ⟨by linarith, by linarith⟩ hρ hρδ
  obtain ⟨h2, h3, h4⟩ := sphereFree_of_isMovedSheet hm hT₁.sphereFree htriv
  exact ⟨T, t, hm.isSheet, h2, h3, htc, hT, hte, h4.trans hχ⟩

end FurtherTheorems.ZeroSurgery
