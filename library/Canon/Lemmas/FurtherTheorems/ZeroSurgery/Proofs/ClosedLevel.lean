/-
Closed components of the levels of two sheets give pairs with fewer crossings.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FewerCrossings
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SideFibres
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SwapEuler
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SwappedSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SwapSphere
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Crossing

/-!
# Closed components of levels

Two sheets are exchanged along a closed part of their double sum that meets their crossings.  One of
the two exchanges does not lower the sum of the Euler characteristics, and both remove a crossing.
So if a pair has as few crossings as possible and all components of the two sheets meet the edge,
then so do all components of its levels.

## Main results

* `FurtherTheorems.ZeroSurgery.hasFewerCrossings_of_swap`
* `FurtherTheorems.ZeroSurgery.exists_forall_levelSlice_meets_edge`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)
open Canon Canon.Sutured Manifold3.DoubleSum Manifold3.JunkSwap

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Piece N} {φ ψ : N → ℂ} {s : M → N} {r : N → M} {f g : C(M, Circle)} {ρ w δ : ℝ}
  {D : CrossingFlows f g ρ} {T : Set M}

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A side model carries a component to one of the image. -/
private theorem nonempty_homeomorph_component (hm : IsSideModel P.height s r) (A : Set M) (y : M) :
    Nonempty (connectedComponentIn A y ≃ₜ connectedComponentIn (s '' A) (s y)) := by
  obtain ⟨e⟩ := hm.nonempty_homeomorph_image (connectedComponentIn A y)
  exact ⟨e.trans (Homeomorph.setCongr (hm.image_connectedComponentIn A y))⟩

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The fibre of a sheet without spheres has none. -/
private theorem sphereFree_fibre (hm : IsSideModel P.height s r) (hφ : ∀ y, φ (s y) = f y)
    (h : SphereFree (P.sheet φ)) : SphereFree (f ⁻¹' {1} : Set M) := fun y hy => ⟨fun E => by
  obtain ⟨e⟩ := nonempty_homeomorph_component hm (f ⁻¹' {1}) y
  have hs : P.sheet φ = s '' (f ⁻¹' {1}) := hm.sheet_eq_image hφ
  rw [← hs] at e
  exact (h (s y) (hs ▸ mem_image_of_mem s hy)).false (e.symm.trans E)⟩

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The crossings of two sheets are as many as those of their fibres. -/
private theorem crossings_eq (hm : IsSideModel P.height s r) {A B : Set M}
    (hA : P.sheet φ = s '' A) (hB : P.sheet ψ = s '' B) :
    P.crossings φ ψ = Nat.card (ConnectedComponents ↥(A ∩ B)) := by
  show (componentSet (P.sheet φ ∩ P.sheet ψ)).ncard = _
  rw [← card_connectedComponents_eq_ncard, hA, hB, ← image_inter hm.injective]
  exact FinitePieces.card_connectedComponents_congr (hm.nonempty_homeomorph_image _).some.symm

/-- **Exchanging two sheets along a closed part of their double sum** lowers the number of
crossings, if it does not lower the Euler characteristic. -/
theorem hasFewerCrossings_of_swap (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hp : P.IsTransversePair φ ψ)
    (hφ : SphereFree (P.sheet φ)) (hψ : SphereFree (P.sheet ψ)) (hm : IsSideModel P.height s r)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hf : ∀ y, φ (s y) = f y) (hg : ∀ y, ψ (s y) = g y)
    (hfg : Circle.IsTransversePair f g) (h : IsPart D T w δ)
    (hT : ∀ y ∈ T, ¬ (𝓡∂ 3).IsBoundaryPoint y)
    (hlab : ∃ c ∈ crossingSet f g, crossLabel D T δ c = true)
    (hχ : ∃ a b, HasEulerChar ↥(g ⁻¹' {1}) a ∧ HasEulerChar ↥{x | swapMap D T w δ x = 1} b ∧
      a ≤ b) : HasFewerCrossings P φ ψ := by
  have hcont := h.continuous_swapMap hfg.contMDiff_left hfg.contMDiff_right
  have htr := h.isTransversePair_swapMap hfg.contMDiff_left hfg.contMDiff_right
  obtain ⟨ψ', hp', hedge, hsheet⟩ := exists_sheet_of_fibre hm hp hf hg h.pos htr
    fun y hy => eventually_swapMap_eq h hT hy
  set S : Set M := {x | swapMap D T w δ x = 1}
  replace hsheet : P.sheet ψ' = s '' S := hsheet
  have hsφ : P.sheet φ = s '' (f ⁻¹' {1}) := hm.sheet_eq_image hf
  have hsψ : P.sheet ψ = s '' (g ⁻¹' {1}) := hm.sheet_eq_image hg
  by_cases hfree : SphereFree (P.sheet ψ')
  · refine ⟨φ, ψ', hp', hφ, hfree, fun x _ => rfl, fun x hx => (hedge x hx).eq_of_nhds, ?_, ?_⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hχ
      rw [(ha.of_homeomorph ((hm.nonempty_homeomorph_image _).some.trans
          (Homeomorph.setCongr hsψ.symm))).eulerCharacteristic_eq,
        (hb.of_homeomorph ((hm.nonempty_homeomorph_image _).some.trans
          (Homeomorph.setCongr hsheet.symm))).eulerCharacteristic_eq]
      linarith
    · rw [crossings_eq hm hsφ hsheet, crossings_eq hm hsφ hsψ]
      exact h.card_crossing_lt hcont hlab
  · -- a sphere in the new sheet gives a disc on one of the old ones
    simp only [SphereFree, not_forall, not_isEmpty_iff, exists_prop] at hfree
    obtain ⟨_, hx, ⟨E⟩⟩ := hfree
    obtain ⟨y, hy, rfl⟩ := hsheet.le hx
    obtain ⟨e⟩ := nonempty_homeomorph_component hm S y
    rw [← hsheet] at e
    have := (hp'.isSheet_right.isTopologicalManifoldWithBoundary_sheet.1.of_homeomorph
      ((Homeomorph.setCongr hsheet).trans
        (hm.nonempty_homeomorph_image S).some.symm)).locallyPathConnectedSpace
    have hsS : ∀ z ∈ connectedComponentIn S y, ¬ (𝓡∂ 3).IsBoundaryPoint z := fun z hz hb => by
      refine hp'.isSheet_right.height_ne_zero_of_sphere (x := s y) (y := s z) ?_ E
        ((hm.edge_iff z).2 hb)
      rw [hsheet, ← hm.image_connectedComponentIn]
      exact mem_image_of_mem s hz
    have hcl : IsClopen (Subtype.val ⁻¹' connectedComponentIn S y : Set S) := by
      rw [connectedComponentIn_eq_image hy, preimage_image_eq _ Subtype.val_injective]
      exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    let j : crossingSet f g ≃ₜ ↥(P.sheet φ ∩ P.sheet ψ) :=
      ((hm.contMDiff.continuous.isClosedEmbedding hm.injective).isEmbedding.homeomorphImage
        (crossingSet f g)).trans (Homeomorph.setCongr (by
          rw [hsφ, hsψ, ← image_inter hm.injective]
          rfl))
    have hj : ∀ c, (j c : N) = s c := fun c => rfl
    have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
    have hcirc : ∀ c : crossingSet f g, (∀ z ∈ connectedComponent c,
        ¬ (𝓡∂ 3).IsBoundaryPoint (z : M)) → Nonempty (connectedComponent c ≃ₜ Circle) := by
      intro c hc
      have himg : j '' connectedComponent c = connectedComponent (j c) := by
        rw [← connectedComponentIn_univ, j.image_connectedComponentIn (mem_univ _), image_univ,
          j.surjective.range_eq, connectedComponentIn_univ]
      rcases hp.oneManifoldBoundary.arc_or_circle (j c) with ⟨ea, hea⟩ | ⟨⟨ec⟩, -⟩
      · exfalso
        have h0 := (hea ⟨0, by simp⟩).2 (Or.inl rfl)
        obtain ⟨z, hz, hz'⟩ := himg.ge (ea ⟨0, by simp⟩).2
        rw [← hz', hj] at h0
        exact hc z hz ((hm.edge_iff _).1 h0)
      · exact ⟨((j.image _).trans (Homeomorph.setCongr himg)).trans ec⟩
    obtain ⟨d, hd⟩ := exists_isCrossingDisc_of_sphere h hfg o hcirc (sphereFree_fibre hm hf hφ)
      (sphereFree_fibre hm hg hψ) (connectedComponentIn_subset S y) hcl (e.trans E) hsS
    refine hasFewerCrossings_of_disc hN hB hp hφ hψ (g := s ∘ d)
      ⟨hm.contMDiff.continuous.comp_continuousOn hd.isDiscMap.continuousOn,
        hm.injective.injOn.comp hd.isDiscMap.injOn (mapsTo_univ _ _)⟩
      (fun z hz => (hm.mem_side _).lt_of_ne fun h0 =>
        hd.interior z hz ((hm.edge_iff _).1 h0.symm))
      (fun z hz => ⟨hsφ ▸ mem_image_of_mem s (hd.rim hz).1, hsψ ▸ mem_image_of_mem s (hd.rim hz).2⟩)
      (hd.fibre.imp (fun h z hz => hsφ ▸ mem_image_of_mem s (h hz))
        fun h z hz => hsψ ▸ mem_image_of_mem s (h hz))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- A sheet whose components meet the edge has no open and closed part off it. -/
private theorem false_of_isClopen (hm : IsSideModel P.height s r) (hφ : ∀ y, φ (s y) = f y)
    (hmeet : P.MeetsEdge φ) (hsub : T ⊆ f ⁻¹' {1})
    (hcl : IsClopen (Subtype.val ⁻¹' T : Set (f ⁻¹' {1}))) (hne : T.Nonempty)
    (hT : ∀ y ∈ T, ¬ (𝓡∂ 3).IsBoundaryPoint y) : False := by
  obtain ⟨y, hy⟩ := hne
  have hs : P.sheet φ = s '' (f ⁻¹' {1}) := hm.sheet_eq_image hφ
  obtain ⟨_, hz, hz'⟩ := hmeet (s y) (hs ▸ mem_image_of_mem s (hsub hy))
  rw [hs, ← hm.image_connectedComponentIn] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  exact hT z ((mem_iff_mem_of_isPreconnected hcl isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (hsub hy)) hz).1 hy)
    ((hm.edge_iff z).1 hz')

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The double sum of two sheets is that of the fibres of the first and the conjugate of the
second. -/
private theorem mem_doubleSum_fibres {v : N → ℝ} {V : Set N} (hd : P.IsLiftedPair φ ψ v V)
    (hf : ∀ y, φ (s y) = f y) (hg : ∀ y, starRingEnd ℂ (ψ (s y)) = g y) (hw : 0 < w)
    (hw4 : w ≤ 1 / 4) {y : M} (hy : 0 ≤ P.height (s y)) :
    s y ∈ P.doubleSum w v φ ψ ↔ y ∈ doubleSum w f g := by
  have hw' : w < 1 / 2 := by linarith
  have e1 : Canon.turn (φ (s y)) = phase f y := by rw [hf]; rfl
  have e2 : Canon.turn (ψ (s y)) = if phase g y = 1 / 2 then 1 / 2 else -phase g y := by
    have hπ : Complex.arg (g y) = Real.pi ↔ phase g y = 1 / 2 := by
      rw [phase, Canon.turn, div_eq_iff Real.two_pi_pos.ne']
      ring_nf
    rw [← Complex.conj_conj (ψ (s y)), hg, Canon.turn, Complex.arg_conj]
    simp only [hπ]
    split_ifs
    · field_simp
    · rw [neg_div]
      rfl
  have e3 : Canon.turn (ψ (s y)) = 0 ↔ g y = 1 := by
    rw [e2, ← Circle.phase_eq_zero_iff]
    split_ifs with h <;> simp [h]
  have e4 : |Canon.turn (ψ (s y))| = |phase g y| := by
    rw [e2]
    split_ifs with h <;> simp [h]
  rw [hd.mem_doubleSum_iff hw hw4 hy]
  rcases lt_or_ge w |phase f y| with h1 | h1
  · rw [Piece.abs_riseWindow_sub_eq_half_iff hw (fun h => (e1 ▸ h.1).not_gt h1), e1, e3,
      mem_doubleSum_iff_of_fst_off hw hw' h1.le, or_iff_right]
    exact fun h0 => (hw.trans h1).ne' (abs_eq_zero.2 h0)
  rcases lt_or_ge w |phase g y| with h2 | h2
  · rw [Piece.abs_riseWindow_sub_eq_half_iff hw (fun h => (e4 ▸ h.2).not_gt h2), e1, e3,
      mem_doubleSum_iff_of_snd_off hw hw' h2.le, Circle.phase_eq_zero_iff, or_iff_left]
    exact fun h0 => (hw.trans h2).ne' (abs_eq_zero.2 (Circle.phase_eq_zero_iff.2 h0))
  have h3 : phase g y ≠ 1 / 2 := fun h => by rw [h, abs_of_pos (by norm_num)] at h2; linarith
  rw [mem_doubleSum_iff hw (h1.trans_lt hw') (h2.trans_lt hw'), e1, e2, if_neg h3, riseWindow_neg,
    abs_eq (by norm_num), Bool.exists_bool]
  simp only [sumCurve, mem_ofPred_eq, Bool.false_eq_true, if_false, if_true]
  exact ⟨fun h => h.symm.imp (fun h => by linarith) fun h => by linarith,
    fun h => h.symm.imp (fun h => by linarith) fun h => by linarith⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- A closed part of the double sum that misses the crossings is a part of one of the sheets. -/
private theorem false_of_disjoint (hm : IsSideModel P.height s r) (hφ : ∀ y, φ (s y) = f y)
    (hψ : ∀ y, ψ (s y) = g y) (hφm : P.MeetsEdge φ) (hψm : P.MeetsEdge ψ) (h : IsPart D T w δ)
    (hT : ∀ y ∈ T, ¬ (𝓡∂ 3).IsBoundaryPoint y) (hconn : IsConnected T)
    (hdisj : T ∩ crossingBox f g ρ = ∅) : False := by
  -- the part is far from the other sheet
  have hfar : ∀ y ∈ T, ¬ (|phase f y| < ρ ∧ |phase g y| < ρ) := fun y hy h' => by
    have : y ∈ T ∩ crossingBox f g ρ := ⟨hy, h'⟩
    rwa [hdisj] at this
  have hr := D.pos
  by_cases hne : ∃ y ∈ T, f y ≠ 1
  · have hsub := (h.swap_eq_of_disjoint hdisj hconn hne).1
    refine false_of_isClopen hm hψ hψm hsub (isClopen_fibre_of_far D h.isSheeted_part.fst
      fun y hy => ⟨hsub hy, ?_⟩) hconn.nonempty hT
    by_contra h1
    exact hfar y hy ⟨by linarith, by rwa [Circle.phase_eq_zero_iff.2 (hsub hy), abs_zero]⟩
  · have hsub : T ⊆ f ⁻¹' {1} := fun y hy => by_contra fun h' => hne ⟨y, hy, h'⟩
    refine false_of_isClopen hm hφ hφm hsub (isClopen_fibre_of_far D.symm
      (isPart_symm h h.abs_shift).isSheeted_part.fst fun y hy => ⟨hsub hy, ?_⟩) hconn.nonempty hT
    by_contra h1
    exact hfar y hy ⟨by rwa [Circle.phase_eq_zero_iff.2 (hsub hy), abs_zero], by linarith⟩

/-- **Levels without closed components.**  If a pair of sheets whose components meet the edge has
as few crossings as possible, then every component of a level of the pair meets the edge. -/
theorem exists_forall_levelSlice_meets_edge (oN : ManifoldOrientation (𝓡 3) N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) {v : N → ℝ} {V : Set N}
    (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) (hφ : SphereFree (P.sheet φ))
    (hψ : SphereFree (P.sheet ψ)) (hφm : P.MeetsEdge φ) (hψm : P.MeetsEdge ψ)
    (hmin : ¬ HasFewerCrossings P φ ψ) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ i, ∀ x ∈ P.levelSlice (levelFun w v φ ψ) i,
      (connectedComponentIn (P.levelSlice (levelFun w v φ ψ) i) x ∩ P.edge).Nonempty := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation oN
  obtain ⟨M, _, _, _, _, _, s, r, hm, ⟨o⟩⟩ :=
    exists_sideModel P (Manifold.Orientation.ofOther oN)
  have hp' := isTransversePair_conj hp
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_fibres hm hp'
  obtain ⟨ρ, ⟨D⟩⟩ := hfg.exists_crossingFlows
  obtain ⟨w₁, hw₁, hw₁4, hwidth⟩ := hd.exists_width hp
  refine ⟨min w₁ (ρ / 8), lt_min hw₁ (by linarith [D.pos]), fun w ⟨hw, hlt⟩ i x hx => ?_⟩
  obtain ⟨hw1, hwρ⟩ := lt_min_iff.1 hlt
  have hw4 : w ≤ 1 / 4 := hw1.le.trans hw₁4
  have hU := hd.contMDiff_levelFun hw hw4
  have ht := hwidth w ⟨hw, hw1⟩
  set U := levelFun w v φ ψ
  set L := P.levelSlice U i
  by_contra hK
  have hLc := Piece.isCompact_levelSlice (P := P) hU.continuous i
  have := (isTopologicalManifoldWithBoundary_levelPart P.isCompactSide (hU.sub contMDiff_const)
    isOpen_univ (Piece.levelSlice_eq U i) hLc (fun _ hy => (ht.slice_regular hU i hy).1)
    fun _ hy => (ht.slice_regular hU i hy).2).1.locallyPathConnectedSpace
  obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : L)))
  set K := connectedComponentIn L x with hKdef
  have hKL : K ⊆ L := connectedComponentIn_subset L x
  have hKO : ∀ z ∈ L, z ∈ O ↔ z ∈ K := fun z hz => by
    rw [hKdef, connectedComponentIn_eq_image hx, ← hOK]
    exact ⟨fun h => ⟨⟨z, hz⟩, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  -- the component is a part of the double sum of the fibres
  set T : Set M := s ⁻¹' K
  have hsum (y : M) := mem_doubleSum_fibres hd hf hg hw hw4 (hm.mem_side y)
  have hKc : IsClosed K := by
    rw [hKdef, connectedComponentIn_eq_image hx]
    exact hLc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hpart (δ : ℝ) (hδ : |δ| = w / 2) : IsPart D T w δ := by
    refine ⟨hw, hwρ, hδ, fun y hy => (hsum y).1 ⟨(hKL hy).1, i, (hKL hy).2⟩,
      (hKc.preimage hm.contMDiff.continuous).preimage continuous_subtype_val, ?_⟩
    have hO' : IsOpen (O ∩ {z | |U z - (i + 1 / 2)| < 1 / 2}) :=
      hO.inter (isOpen_lt (hU.continuous.sub continuous_const).abs continuous_const)
    convert (hO'.preimage hm.contMDiff.continuous).preimage
      (continuous_subtype_val (p := (· ∈ doubleSum w f g))) using 1
    ext ⟨y, hy⟩
    obtain ⟨h0, j, hj⟩ := (hsum y).2 hy
    refine ⟨fun h => ⟨(hKO _ (hKL h)).2 h, ?_⟩, fun ⟨h1, h2⟩ => (hKO _ ⟨h0, ?_⟩).1 h1⟩
    · rw [mem_ofPred_eq, (hKL h).2, sub_self, abs_zero]
      exact one_half_pos
    · rw [mem_ofPred_eq, show U (s y) = _ from hj, add_sub_add_right_eq_sub, ← Int.cast_sub,
        ← Int.cast_abs] at h2
      have h3 : |j - i| < 1 := Int.cast_lt.1 (h2.trans (by norm_num))
      rw [show U (s y) = _ from hj, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)]
  have hT : ∀ y ∈ T, ¬ (𝓡∂ 3).IsBoundaryPoint y := fun y hy hb =>
    hK ⟨s y, hy, (hm.edge_iff y).2 hb⟩
  have hconn : IsConnected T := by
    convert (isConnected_connectedComponentIn_iff.2 hx).image r
      (hm.contMDiffOn_retract.continuousOn.mono fun z hz => (hKL hz).1)
    refine Set.ext fun y => ⟨fun h => ⟨s y, h, hm.retract_apply y⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rwa [mem_preimage, hm.apply_retract z (hKL hz).1]
  have h2 : |w / 2| = w / 2 := abs_of_pos (half_pos hw)
  have hψ' : SphereFree (P.sheet (starRingEnd ℂ ∘ ψ)) := by rwa [Piece.sheet_conj_comp]
  rcases (T ∩ crossingBox f g ρ).eq_empty_or_nonempty with hdisj | ⟨y, hy, hyb⟩
  · refine false_of_disjoint hm hf hg hφm ?_ (hpart _ h2) hT hconn hdisj
    rwa [Piece.MeetsEdge, Piece.sheet_conj_comp]
  -- each of the two swaps has a shift for which it removes a crossing
  have hlab {f g : C(M, Circle)} {D : CrossingFlows f g ρ} (h : IsPart D T w (w / 2))
      (hy : y ∈ crossingBox f g ρ) :
      ∃ δ, |δ| = w / 2 ∧ ∃ c ∈ crossingSet f g, crossLabel D T δ c = true := by
    obtain ⟨k, c, hc, hk⟩ := h.exists_arcLabel ⟨y, ‹_›, hy⟩
    cases k
    · exact ⟨w / 2, h2, c, hc, by rwa [crossLabel, decide_eq_false (half_pos hw).not_gt]⟩
    · exact ⟨-(w / 2), by rw [abs_neg, h2], c, hc, by
        rwa [crossLabel, decide_eq_true (neg_neg_of_pos (half_pos hw))]⟩
  obtain ⟨δ, hδ, hl⟩ := hlab (hpart _ h2) hyb
  obtain ⟨δ', hδ', hl'⟩ := hlab (isPart_symm (hpart _ h2) h2) ⟨hyb.2, hyb.1⟩
  rcases exists_hasEulerChar_le_swap (hpart δ hδ) hδ' hfg o with h | h
  · exact hmin (hasFewerCrossings_of_swap hN hB hp' hφ hψ' hm o hf hg hfg (hpart δ hδ) hT hl
      h).of_conj
  · exact hmin (hasFewerCrossings_of_swap hN hB hp'.symm hψ' hφ hm o hg hf hfg.symm
      (isPart_symm (hpart δ hδ) hδ') hT hl' h).symm.of_conj

end FurtherTheorems.ZeroSurgery

end
