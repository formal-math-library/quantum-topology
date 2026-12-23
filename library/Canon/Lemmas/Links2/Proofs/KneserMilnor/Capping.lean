import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Capping
import Canon.Lemmas.Links2.Proofs.KneserMilnor.SumBy
import Canon.Lemmas.Links2.Proofs.Manifold.OpenSmoothing
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.TopologicalOrientation
import Canon.Models.InvarianceOfDomain.Final
import Canon.Published2.SphereSystem.OrientedCapping

/-!
# Capped pieces of oriented three-manifolds

In the proof of the theorem of Kneser and Milnor a compact oriented topological three-manifold caps
a piece of another one if the piece is that manifold with finitely many points removed.  The
official `Published2.SphereSystem.IsCapping` is the smooth notion.  For smooth manifolds the two
agree, since homeomorphic three-manifolds are diffeomorphic.

## Main results

* `Published2.Links.KneserMilnor.capsTo_iff`: the cappings of the proofs are the official cappings.
-/

open Set Function Metric TopManifold Topology TopologicalSpace UniversalPairing
open scoped Manifold ContDiff

namespace Published2.Links.KneserMilnor

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {p : Manifold.Orientation (𝓡 3) N}
  {o' : Orientation 3 M} {p' : Orientation 3 N} {U : Set M} {j e : M → N}

/-- A smooth embedding of an open subset preserves the smooth orientations exactly when it preserves
the topological ones. -/
theorem preservesOn_iff_forall_preservesAt (hM : IsTopologicalManifold 3 M)
    (hN : IsTopologicalManifold 3 N) (ho : IsTopologicalOrientation o o')
    (hp : IsTopologicalOrientation p p') (hU : IsOpen U)
    (hj : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j U) (hi : InjOn j U) :
    o'.PreservesOn p' j U ↔ ∀ x ∈ U, o.PreservesAt p j x := by
  have he := isOpenEmbedding_domRestrict hU hj hi
  refine ⟨fun h x hx => ?_, fun h => ho.preservesOn_of_dense hp hM hN hU he
    (fun x hx => subset_closure ⟨hj ⟨x, hx⟩, h x hx⟩)⟩
  have hxI : x ∈ manifoldInterior 3 M := fun {_} =>
    notMem_boundary_of_mem_source (chartAt (EuclideanSpace ℝ (Fin 3)) x) (mem_chart_source _ x)
  have hc := (_root_.KneserMilnor.preservesOn_iff hM hN hU he).1 h x hx hxI
  refine (o.preservesAt_or_neg p
    ((hj ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun hneg => ?_
  have := hM.2.1
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates hM o hxI
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ φ.source, φ w = x := ⟨φ.symm x, φ.map_target hφ, φ.right_inv hφ⟩
  have h1 := (ho.carries_iff_hasLocalSign hp hM hN hU he hw hx (hs w hw)).1 hc
  have h2 := (hs w hw).comp_preservesAt φ.open_source φ.continuousOn φ.injOn hw (hj ⟨_, hx⟩) hneg
  have h3 := h1.neg.unique (φ.continuousOn.isOpen_inter_preimage φ.open_source hU)
    ((IsLocalDiffeomorphOn.isLocalHomeomorphOn hj).continuousOn.comp
      (φ.continuousOn.mono inter_subset_left) fun _ hv => hv.2)
    (fun a ha b hb e => φ.injOn ha.1 hb.1 (hi ha.2 hb.2 e)) ⟨hw, hx⟩ h2
  norm_num at h3

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A piece that some map embeds onto a manifold with finitely many points removed is open. -/
theorem isOpen_of_isPuncturing (h : _root_.KneserMilnor.IsPuncturing U e) : IsOpen U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact isOpen_empty
  have : Nonempty M := ⟨hne.some⟩
  have hg (x : M) (hx : x ∈ U) : invFunOn e U (e x) = x := h.injOn.leftInvOn_invFunOn hx
  have hc : ContinuousOn (invFunOn e U) (e '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ContinuousAt.continuousWithinAt ((h.1.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_)
    rw [show invFunOn e U ∘ U.domRestrict e = Subtype.val from funext fun y => hg y y.2]
    exact continuousAt_subtype_val
  have hV : IsOpen (e '' U) := range_domRestrict e U ▸ h.1.isOpen_range
  have := InvarianceOfDomain.isOpen_image_of_charted (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3)) rfl hV hc (invFunOn_injOn_image e U)
  rwa [image_image, image_congr hg, image_id'] at this

/-- An embedding of a piece onto a manifold with finitely many points removed that preserves
orientation can be replaced by a smooth one. -/
theorem exists_smooth_isPuncturing (hM : IsTopologicalManifold 3 M)
    (hN : IsTopologicalManifold 3 N) (h : _root_.KneserMilnor.IsPuncturing U e)
    (ho : o'.PreservesOn p' e U) : ∃ j : M → N, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j U ∧
      _root_.KneserMilnor.IsPuncturing U j ∧ o'.PreservesOn p' j U := by
  classical
  have hU := isOpen_of_isPuncturing h
  have := hM.2.1
  have := hM.secondCountableTopology
  let W : Opens M := ⟨U, hU⟩
  let V : Opens N := ⟨e '' U, h.isOpen_image Subset.rfl hU⟩
  let F : W ≃ₜ V := h.1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict e U))
  have hF (x : W) : (F x : N) = e x := rfl
  have hC (G : W ≃ₜ V) (T : W ≃ₜ W) (ι : EuclideanSpace ℝ (Fin 3) → W)
      (hG : ∃ j : M → N, (∀ x : W, j x = G x) ∧ o'.PreservesOn p' j U) (hι : IsOpenEmbedding ι)
      (hT : ∀ x ∉ ι '' closedBall 0 1, T x = x) :
      ∃ j : M → N, (∀ x : W, j x = T.trans G x) ∧ o'.PreservesOn p' j U := by
    obtain ⟨j, hj, hjo⟩ := hG
    have hv : IsOpenEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'
    obtain ⟨r, hr, hr'⟩ := Canon.exists_homeomorph_extend hv T
      ((isCompact_closedBall _ _).image hι.continuous) hT
    refine ⟨j ∘ r, fun x => ?_, ?_⟩
    · rw [comp_apply, hr, hj]
      rfl
    · refine _root_.KneserMilnor.preservesOn_comp hM hU (_root_.KneserMilnor.preservesOn_mono hM
        (_root_.KneserMilnor.preservesOn_of_supported hM o' (hv.comp hι) (isCompact_closedBall 0 1)
          fun y hy => hr' y (by rwa [← image_comp])) isOpen_univ hU (subset_univ _)) hjo
        fun x hx _ => ?_
      rw [show r x = _ from hr ⟨x, hx⟩]
      exact (T ⟨x, hx⟩).2
  obtain ⟨Φ, -, hΦ⟩ := OpenSmoothing.exists_diffeomorph_eqOn_of_motions hC (F := F)
    ⟨e, fun x => (hF x).symm, ho⟩ isClosed_empty (empty_subset _)
  let j : M → N := fun x => if hx : x ∈ U then Φ ⟨x, hx⟩ else e x
  have hj (x : W) : j x = Φ x := dif_pos x.2
  have hjW : j ∘ (Subtype.val : W → M) = Subtype.val ∘ Φ := funext hj
  have hV (G : W ≃ₜ V) {i : M → N} (hi : ∀ x : W, i x = G x) :
      IsOpenEmbedding (U.domRestrict i) := by
    rw [show U.domRestrict i = Subtype.val ∘ G from funext hi]
    exact V.isOpenEmbedding'.comp G.isOpenEmbedding
  have hjU := hV Φ.toHomeomorph hj
  have hjr : j '' U = e '' U := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hj ⟨x, hx⟩ ▸ (Φ ⟨x, hx⟩).2, fun hy =>
      let ⟨x, hx⟩ := Φ.surjective ⟨y, hy⟩
      ⟨x, x.2, (hj x).trans (congrArg Subtype.val hx)⟩⟩
  have hloc (x : W) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j x :=
    Manifold.isLocalDiffeomorphAt_of_comp_right (W.isLocalDiffeomorph_val x)
      (hjW ▸ (Φ.isLocalDiffeomorph x).comp _ _ (V.isLocalDiffeomorph_val _))
  refine ⟨j, hloc, ⟨hjU, hjr ▸ h.2⟩,
    (_root_.KneserMilnor.preservesOn_iff hM hN hU hjU).2 fun x hx hxI => ?_⟩
  · obtain ⟨G, ⟨i, hi, hio⟩, hG⟩ := hΦ ⟨x, hx⟩
    refine ((_root_.KneserMilnor.preservesOn_iff hM hN hU (hV G hi)).1 hio x hx hxI).congr ?_
    have := W.isOpenEmbedding'.map_nhds_eq ⟨x, hx⟩
    rw [Filter.EventuallyEq, ← this, Filter.eventually_map]
    filter_upwards [hG] with y hy
    exact (hi y).trans ((congrArg Subtype.val hy.symm).trans (hj y).symm)

/-- For smooth oriented three-manifolds, with the topological orientations given by the smooth ones,
`Y` is the official capping of the piece `U` exactly when `Y` is compact, `U` is open and `U` is `Y`
with finitely many points removed, in the sense of the proofs, through a map that is smooth on
`U`. -/
theorem isCapping_iff {A Y : OrientedManifold.{0} 3}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.carrier] [IsManifold (𝓡 3) ∞ A.carrier]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier] [IsManifold (𝓡 3) ∞ Y.carrier]
    {oA : Manifold.Orientation (𝓡 3) A.carrier} {oY : Manifold.Orientation (𝓡 3) Y.carrier}
    (hA : IsTopologicalOrientation oA A.orientation)
    (hY : IsTopologicalOrientation oY Y.orientation) {U : Set A.carrier} :
    SphereSystem.IsCapping oA U oY ↔ CompactSpace Y.carrier ∧ IsOpen U ∧
      ∃ j : A.carrier → Y.carrier, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j U ∧
        _root_.KneserMilnor.IsPuncturing U j ∧ A.orientation.PreservesOn Y.orientation j U := by
  have := Y.isTopologicalManifold.2.1
  refine and_congr ⟨fun h => h.compactSpace, fun _ => .of_chartedSpace⟩ ?_
  refine and_congr_right fun hU => exists_congr fun j => and_congr_right fun hj => ?_
  constructor
  · rintro ⟨hi, ho, hF⟩
    exact ⟨⟨isOpenEmbedding_domRestrict hU hj hi, hF⟩, (preservesOn_iff_forall_preservesAt
      A.isTopologicalManifold Y.isTopologicalManifold hA hY hU hj hi).2 ho⟩
  · rintro ⟨hP, ho⟩
    exact ⟨hP.injOn, (preservesOn_iff_forall_preservesAt A.isTopologicalManifold
      Y.isTopologicalManifold hA hY hU hj hP.injOn).1 ho, hP.2⟩

/-- **Capping off.** For smooth oriented three-manifolds, with the topological orientations given by
the smooth ones, a piece `U` is capped by `Y` in the sense of the proofs exactly when `Y` is the
official capping of `U`. -/
theorem capsTo_iff {A Y : OrientedManifold.{0} 3}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.carrier] [IsManifold (𝓡 3) ∞ A.carrier]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier] [IsManifold (𝓡 3) ∞ Y.carrier]
    {oA : Manifold.Orientation (𝓡 3) A.carrier} {oY : Manifold.Orientation (𝓡 3) Y.carrier}
    (hA : IsTopologicalOrientation oA A.orientation)
    (hY : IsTopologicalOrientation oY Y.orientation) {U : Set A.carrier} :
    _root_.KneserMilnor.CapsTo U Y ↔ SphereSystem.IsCapping oA U oY := by
  rw [isCapping_iff hA hY]
  exact and_congr_right fun _ => ⟨fun ⟨e, he, ho⟩ => ⟨isOpen_of_isPuncturing he,
    exists_smooth_isPuncturing A.isTopologicalManifold Y.isTopologicalManifold he ho⟩,
      fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩

end Published2.Links.KneserMilnor
