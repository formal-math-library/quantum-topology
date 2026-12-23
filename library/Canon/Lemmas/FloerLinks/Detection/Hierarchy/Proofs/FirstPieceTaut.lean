/-
Lemmas only: the exterior of a link with irreducible complement is a taut piece.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CompressionDisc
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.Surface.Circle
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ComplementEuler
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The exterior of a link as a taut piece

When smooth spheres in the complement of a link bound balls there, the exterior is a taut piece:
the edge is tori, of Euler characteristic zero, and a competitor is closed without spheres, of
Euler characteristic at most zero.  A sheet that is the angle on the edge crosses every torus of
it in one parallel, which bounds no disc in the edge.

## Main results

* `FloerLinks.Detection.IsLinkExterior.isTaut`
* `FloerLinks.Detection.IsLinkExterior.not_hasTrivialCircle`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- A torus has Euler characteristic zero. -/
theorem hasEulerChar_circle_prod_sphere :
    HasEulerChar ↥((univ : Set Circle) ×ˢ sphere (0 : ℂ) 1) 0 := by
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  let e : ↥((univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ)) ≃ₜ
      ↥((univ : Set Circle) ×ˢ sphere (0 : ℂ) 1) × Ioi (0 : ℝ) :=
    (Homeomorph.Set.prod univ ({0}ᶜ : Set ℂ)).trans
      (((Homeomorph.refl _).prodCongr (homeomorphUnitSphereProd ℂ)).trans
        ((Homeomorph.prodAssoc _ _ _).symm.trans
          ((Homeomorph.Set.prod univ (sphere (0 : ℂ) 1)).symm.prodCongr (Homeomorph.refl _))))
  refine hasEulerChar_circle_prod_punctured.of_homotopyEquiv ?_
  exact ((e.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl _).prodCongr
    (ContractibleSpace.hequiv (X := Ioi (0 : ℝ)) (Y := Unit)).some)).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

namespace IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A point lies in one tube, at one place. -/
theorem tube_eq_iff (hX : IsLinkExterior L τ E φ) {i j : Fin n} {p q : Circle × ℂ} :
    τ i p = τ j q ↔ i = j ∧ p = q := by
  refine ⟨fun h => ?_, fun ⟨hi, hp⟩ => hi ▸ hp ▸ rfl⟩
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hX.disjoint hij) (mem_range_self p) ⟨q, h.symm⟩
  exact ⟨rfl, (hX.isOpenEmbedding i).injective h⟩

/-- In the exterior smooth spheres bound balls, when they do in the complement of the link. -/
theorem spheresBoundBalls (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) :
    Chartwise.SpheresBoundBalls {x | 0 < E.height x} := by
  refine hW.of_not_subset_ball
    (fun x hx => hX.side_subset_complement (le_of_lt (show 0 < E.height x from hx)))
    fun y hy hy' => ?_
  rw [mem_ofPred_eq, not_lt] at hy'
  obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, y ∈ τ i '' (univ ×ˢ ball 0 2) := by
    by_contra! h
    linarith [hX.one_le_height y h]
  have hw2 := mem_ball_zero_iff.1 hw
  rw [hX.height_tube i z w hw2] at hy'
  have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  have hray : Continuous fun t : ℝ => τ i (z, (t : ℂ) * w) :=
    (hX.isOpenEmbedding i).continuous.comp (by fun_prop)
  refine ⟨(fun t : ℝ => τ i (z, (t : ℂ) * w)) '' Ioc 0 1,
    isPreconnected_Ioc.image _ hray.continuousOn, ⟨1, by norm_num, by simp⟩,
    disjoint_left.2 ?_, fun Φ hΦ hsub hin => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ (h : 0 < E.height (τ i (z, (t : ℂ) * w)))
    have hn : ‖(t : ℂ) * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_le_one₀ ht.2 (norm_nonneg w) hw1
    rw [hX.height_tube i z _ (by linarith)] at h
    nlinarith [norm_nonneg ((t : ℂ) * w)]
  have hcl : IsClosed (Φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (Φ.continuousOn_symm.mono (hΦ ▸ subset_univ _))).isClosed
  have h0 : τ i (z, 0) ∈ Φ.symm '' closedBall 0 1 := by
    refine hcl.closure_subset_iff.2 (hin.trans (image_mono ball_subset_closedBall)) ?_
    have h := image_closure_subset_closure_image (s := Ioc (0 : ℝ) 1) hray
    rw [closure_Ioc zero_ne_one] at h
    exact h ⟨0, by norm_num, by simp⟩
  obtain ⟨t, ht⟩ := (hX.range_core i).subset (mem_range_self z)
  exact ((L.mem_complement _).1 (hsub h0)) i t ht

/-- The torus of a component in the edge. -/
theorem torus_subset_edge (hX : IsLinkExterior L τ E φ) (i : Fin n) :
    τ i '' (univ ×ˢ sphere 0 1) ⊆ E.edge := by
  rw [hX.edge_eq]
  exact subset_iUnion (fun i => τ i '' (univ ×ˢ sphere (0 : ℂ) 1)) i

/-- The tori are compact. -/
theorem isCompact_torus (hX : IsLinkExterior L τ E φ) (i : Fin n) :
    IsCompact (τ i '' (univ ×ˢ sphere 0 1)) :=
  (isCompact_univ.prod (isCompact_sphere _ _)).image (hX.isOpenEmbedding i).continuous

/-- The tori are connected. -/
theorem isConnected_torus (hX : IsLinkExterior L τ E φ) (i : Fin n) :
    IsConnected (τ i '' (univ ×ˢ sphere 0 1)) :=
  (isConnected_univ.prod (isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
    zero_le_one)).image _ (hX.isOpenEmbedding i).continuous.continuousOn

/-- The components of the edge are the tori. -/
theorem connectedComponentIn_edge (hX : IsLinkExterior L τ E φ) {i : Fin n} {x : SphereThree}
    (hx : x ∈ τ i '' (univ ×ˢ sphere 0 1)) :
    connectedComponentIn E.edge x = τ i '' (univ ×ˢ sphere 0 1) := by
  refine subset_antisymm ?_ ((hX.isConnected_torus i).isPreconnected.subset_connectedComponentIn hx
    (hX.torus_subset_edge i))
  have hc : connectedComponentIn E.edge x ⊆ range (τ i) ∪ ⋃ j ∈ {j | j ≠ i}, range (τ j) := by
    intro y hy
    have hy' := connectedComponentIn_subset _ _ hy
    rw [hX.edge_eq] at hy'
    obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 hy'
    by_cases h : j = i
    · exact Or.inl ⟨p, h ▸ rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, p, rfl⟩)
  intro y hy
  have hy' := connectedComponentIn_subset _ _ hy
  rw [hX.edge_eq] at hy'
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
  have hd : Disjoint (range (τ i)) (⋃ j ∈ {j | j ≠ i}, range (τ j)) :=
    disjoint_iUnion₂_right.2 fun j hj => hX.disjoint (Ne.symm hj)
  obtain ⟨p, hpm, hp⟩ := hj
  obtain ⟨q, hq⟩ : y ∈ range (τ i) :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hX.isOpenEmbedding i).isOpen_range
      (isOpen_biUnion fun j _ => (hX.isOpenEmbedding j).isOpen_range) hd hc
      ⟨x, mem_connectedComponentIn (hX.torus_subset_edge i hx), image_subset_range _ _ hx⟩ hy
  obtain ⟨rfl, rfl⟩ := hX.tube_eq_iff.1 (hp.trans hq.symm)
  exact ⟨p, hpm, hp⟩

/-- The edge has Euler characteristic zero. -/
theorem hasEulerChar_edge (hX : IsLinkExterior L τ E φ) : HasEulerChar E.edge 0 := by
  classical
  rw [hX.edge_eq]
  suffices ∀ s : Finset (Fin n),
      IsCompact (⋃ i ∈ s, τ i '' (univ ×ˢ sphere (0 : ℂ) 1)) ∧
        HasEulerChar ↥(⋃ i ∈ s, τ i '' (univ ×ˢ sphere (0 : ℂ) 1)) 0 by
    have h := (this Finset.univ).2
    rwa [show (⋃ i ∈ (Finset.univ : Finset (Fin n)), τ i '' (univ ×ˢ sphere (0 : ℂ) 1)) =
      ⋃ i, τ i '' (univ ×ˢ sphere (0 : ℂ) 1) by simp] at h
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset (Fin n)), τ i '' (univ ×ˢ sphere (0 : ℂ) 1)) =
      (∅ : Set SphereThree) by simp]
    exact ⟨isCompact_empty, hasEulerChar_of_isEmpty⟩
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    refine ⟨(hX.isCompact_torus i).union ih.1, ?_⟩
    have hd : Disjoint (τ i '' (univ ×ˢ sphere (0 : ℂ) 1))
        (⋃ j ∈ s, τ j '' (univ ×ˢ sphere (0 : ℂ) 1)) :=
      disjoint_iUnion₂_right.2 fun j hj => (hX.disjoint (show i ≠ j from fun h => hi (h ▸ hj))).mono
        (image_subset_range _ _) (image_subset_range _ _)
    simpa using Piece.hasEulerChar_union_of_isCompact (hX.isCompact_torus i) ih.1 hd
      (hasEulerChar_circle_prod_sphere.of_homeomorph
        ((hX.isOpenEmbedding i).isEmbedding.homeomorphImage _)) ih.2

/-- The whole edge is `R₊`. -/
theorem rPlus_eq (hX : IsLinkExterior L τ E φ) : E.rPlus = E.edge :=
  Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, by rw [hX.sign_eq]; norm_num⟩⟩

/-- The part `R₋` is empty. -/
theorem rMinus_eq (hX : IsLinkExterior L τ E φ) : E.rMinus = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    have h : E.sign x ≤ 0 := hx.2
    rw [hX.sign_eq] at h
    linarith

/-- **The exterior of a link in whose complement spheres bound balls is taut.** -/
theorem isTaut (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) : E.IsTaut := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hχ : eulerCharacteristic E.rPlus = 0 := by
    rw [hX.rPlus_eq]
    exact hX.hasEulerChar_edge.eulerCharacteristic_eq
  refine ⟨hX.spheresBoundBalls hW, ?_, fun g hg => hχ.ge.trans' ?_⟩
  · rw [hχ, hX.rMinus_eq]
    exact hasEulerChar_of_isEmpty.eulerCharacteristic_eq.symm
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hoff : ∀ x ∈ E.side ∩ g ⁻¹' {0}, E.height x ≠ 0 := fun x hx h0 => by
    have h := (hg.zero_iff x h0).1 hx.2
    rw [hX.sign_eq] at h
    exact two_ne_zero h
  have hL : E.side ∩ g ⁻¹' {0} = {x | x ∈ univ ∧ 0 ≤ E.height x ∧ g x = 0} :=
    Set.ext fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have hreg : ∀ x ∈ E.side ∩ g ⁻¹' {0}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx =>
    hg.regular x hx.1 hx.2
  have htr : ∀ x ∈ E.side ∩ g ⁻¹' {0}, E.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, E.height y)) x) := fun x hx h0 =>
    absurd h0 (hoff x hx)
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN E.isCompactSide hg.contMDiff isOpen_univ hL
    hg.isCompact hreg htr
  obtain ⟨χ, hc, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun x => by
    obtain ⟨a, ha, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN E.isCompactSide
      hg.contMDiff isOpen_univ hL hg.isCompact hreg htr x
    refine ⟨a, ha, h0 (fun y _ => hoff y y.2) ⟨fun e => (hg.not_sphere x x.2).false ?_⟩⟩
    exact ((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
      (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm).trans e
  rw [hc.eulerCharacteristic_eq]
  simpa using hle

/-- A map which is the sheet's on the edge has for rim the parallel at `1` in each torus. -/
theorem rim_eq (hX : IsLinkExterior L τ E φ) {ψ : SphereThree → ℂ} (h : EqOn ψ φ E.edge) :
    E.rim ψ = ⋃ i, range fun z : Circle => τ i (z, 1) := by
  refine Set.ext fun x => ⟨fun ⟨(hx : E.height x = 0), h1⟩ => ?_, fun hx => ?_⟩
  · have hx' : x ∈ E.edge := hx
    rw [hX.edge_eq] at hx'
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx'
    rw [mem_sphere_zero_iff_norm] at hw
    rw [h (show τ i (z, w) ∈ E.edge from hx), hX.angle_tube i z w (by linarith) (by linarith), hw,
      Complex.ofReal_one, div_one] at h1
    exact mem_iUnion.2 ⟨i, z, by rw [h1]⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    have he : τ i (z, 1) ∈ E.edge :=
      hX.torus_subset_edge i ⟨(z, 1), ⟨trivial, by simp⟩, rfl⟩
    refine ⟨he, ?_⟩
    rw [h he, hX.angle_tube i z 1 (by norm_num) (by norm_num)]
    simp

/-- The parallels bound no discs in the edge. -/
theorem not_hasTrivialCircle (hX : IsLinkExterior L τ E φ) {ψ : SphereThree → ℂ}
    (h : EqOn ψ φ E.edge) : ¬ E.HasTrivialCircle (E.rim ψ) := by
  rintro ⟨f, hf, hfi, hfm, hfr⟩
  have hfe : MapsTo f (closedBall 0 1) E.edge := fun u hu =>
    hfm.elim (fun hm => (hm hu).1) fun hm => (hm hu).1
  have hs : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 := hfe hs
  rw [hX.edge_eq] at h1
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have himg : f '' closedBall 0 1 ⊆ τ i '' (univ ×ˢ sphere 0 1) := by
    rw [← hX.connectedComponentIn_edge hi]
    exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hf).subset_connectedComponentIn
      (mem_image_of_mem f hs) hfe.image_subset
  choose! p hp using fun u (hu : u ∈ closedBall (0 : ℂ) 1) => himg (mem_image_of_mem f hu)
  have hpc : ContinuousOn p (closedBall 0 1) := by
    refine (hX.isOpenEmbedding i).isInducing.continuousOn_iff.2 (hf.congr fun u hu => ?_)
    exact (hp u hu).2
  -- the first coordinate lifts through the covering of the circle
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := Circle.exp_surjective (p 1).1
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun u : closedBall (0 : ℂ) 1 => (p u).1,
      continuous_fst.comp (hpc.comp_continuous continuous_subtype_val fun u => u.2)⟩
    ⟨1, hs⟩ a ha
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  let g : Circle → ℝ := fun z => θ ⟨z, hcirc z⟩
  have hg : Continuous g := θ.continuous.comp (continuous_subtype_val.subtype_mk _)
  refine Circle.not_injective_of_continuous_real hg ?_
  intro u v huv
  have hexp : ∀ z : Circle, Circle.exp (g z) = (p z).1 := fun z => congrFun hθ ⟨z, hcirc z⟩
  have hp2 : ∀ z : Circle, (p z).2 = 1 := fun z => by
    have hz : f z ∈ E.rim ψ :=
      hfr (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)))
    rw [hX.rim_eq h] at hz
    obtain ⟨j, c, hc⟩ := mem_iUnion.1 hz
    obtain ⟨-, he⟩ := hX.tube_eq_iff.1 ((hp z (hcirc z)).2.trans hc.symm)
    rw [he]
  have he : p u = p v := Prod.ext (by rw [← hexp u, ← hexp v, huv]) (by rw [hp2 u, hp2 v])
  exact Subtype.ext (hfi (hcirc u) (hcirc v) (by
    rw [← (hp u (hcirc u)).2, ← (hp v (hcirc v)).2, he]))

end IsLinkExterior

end FloerLinks.Detection

end
