/-
The links and the surface of the data of a cube of resolutions are those of a cube of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.GlobalEquation
import Canon.Lemmas.FurtherProofs.SingularCube.DataSurface
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationEdges
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# The links of the data and those of the cube

The data of a cube of resolutions have metrics with cone angle `π` along their links, and a metric
of all changes along a surface.  After diffeomorphisms of the 3-sphere and of its product with the
line, which move nothing off the balls of the cube, these links and this surface are those of the
cube of links, also as submanifolds with equations.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.IsDataMap`: these diffeomorphisms.

## Main results

* `FurtherProofs.SingularCube.isConformalAt_of_eq`,
  `FurtherProofs.SingularCube.mem_complement_iff_of_eq`,
  `FurtherProofs.SingularCube.metric_eq_of_eq`: two resolutions have the same link and the same
  metric where they show the same pictures.
* `FurtherProofs.SingularCube.SaddleCube.IsCubeOfData.exists_isDataMap`: the diffeomorphisms
  exist.
* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.exists_isClosed`: the links change only in
  closed sets in the balls.
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {Q : SaddleEquations} {v w : P.Crossing → Fin 2}

/-- The times at which a ball shows the picture of a vertex. -/
private theorem exists_time (X : ResolutionCubeData P o) (τ : Fin P.numCrossings → ℝ)
    (v : P.Crossing → Fin 2) (x : ℍ[ℝ]) : ∃ t, ∀ i, x ∈ pieceBall X i →
      (v i = 1 → t ≤ τ i) ∧ (v i = 0 → τ i + 1 ≤ t) := by
  by_cases h : ∃ i, x ∈ pieceBall X i
  · obtain ⟨i, hi⟩ := h
    refine ⟨if v i = 1 then τ i else τ i + 1, fun j hj => ?_⟩
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (pairwiseDisjoint_pieceBall X Finset.univ (Finset.mem_coe.2
        (Finset.mem_univ j)) (Finset.mem_coe.2 (Finset.mem_univ i)) hij) hj hi
    exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  · push Not at h
    exact ⟨0, fun i hi => absurd hi (h i)⟩

/-- The links of two vertices have the same equations where they show the same pictures. -/
theorem isConformalAt_of_eq {ζ ξ : SimpleFunction} {g : ConeMetric ζ} {k : ConeMetric ξ}
    (hζ : IsDefiningFunction (X.ball v).arcLink ζ.toFun) (hg : g.gram = (X.aux v).metric)
    (hξ : IsDefiningFunction (X.ball w).arcLink ξ.toFun) (hk : k.gram = (X.aux w).metric)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : ∀ i, toQuaternion y ∈ pieceBall X i → v i = w i) :
    IsConformalAt (𝓡 3)
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ζ.toFun (toQuaternion z))
        (fun z => ξ.toFun (toQuaternion z)) y := by
  obtain ⟨D, hD⟩ := (isOrbifoldMetricAlong_dataMetric X 0).exists_isStructureOf
  obtain ⟨t, ht⟩ := exists_time X 0 v (toQuaternion y)
  obtain ⟨l, hl⟩ := D.exists_mem_source (t, y)
  have h := (isConformalAt_of_isStructureOf hD hζ hg ht hl).symm.trans
    (isConformalAt_of_isStructureOf hD hξ hk (fun i hi => hy i hi ▸ ht i hi) hl)
  exact h.comp (φ := fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (t, z))
    (contMDiff_const.prodMk contMDiff_id)

/-- The complements of the links of two vertices agree where they show the same pictures. -/
theorem mem_complement_iff_of_eq {x : ℍ[ℝ]} (h : ∀ i, x ∈ pieceBall X i → v i = w i) :
    x ∈ (X.ball v).arcLink.complement ↔ x ∈ (X.ball w).arcLink.complement := by
  obtain ⟨t, ht⟩ := exists_time X 0 v x
  have h1 : ⇑(X.ball v) = ⇑(X.ball w) := X.ball_eq v w
  have h2 (s : ℝ) : (X.ball v).arcLink.arcCoe s = (X.ball w).arcLink.arcCoe s :=
    congrArg (fun f => (f (ballDisk s) : EuclideanSpace ℝ (Fin 4))) h1
  refine and_congr_right fun _ => not_congr (or_congr ((mem_dataSurface_iff ht).symm.trans
    (mem_dataSurface_iff fun i hi => h i hi ▸ ht i hi)) ?_)
  simp only [h2]

/-- The metrics of two vertices agree where they show the same pictures. -/
theorem metric_eq_of_eq {x : ℍ[ℝ]} (hx : x ∈ (X.ball v).arcLink.complement)
    (h : ∀ i, x ∈ pieceBall X i → v i = w i) : (X.aux v).metric x = (X.aux w).metric x := by
  obtain ⟨t, ht⟩ := exists_time X 0 v x
  have h1 := (dataMetric_eq ht hx).symm.trans
    (dataMetric_eq (fun i hi => h i hi ▸ ht i hi) ((mem_complement_iff_of_eq h).1 hx))
  ext a b
  exact congrFun (congrFun h1 a.succ) b.succ

/-- The points of a ball of a crossing lie in the ball of the cube. -/
theorem SaddleCube.IsCubeOfData.mem_ball (hZ : Z.IsCubeOfData X) {i : P.Crossing}
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : toQuaternion y ∈ pieceBall X i) :
    y ∈ Z.ball i '' Metric.ball 0 1 := by
  obtain ⟨j, hj, q, hq, h⟩ := mem_iUnion₂.1 hy
  obtain rfl : j = i := hj
  obtain rfl : Knot.stereoInv (X.chart j q) = y :=
    Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)
  exact hZ.image_subset j ⟨_, ⟨q, hq, rfl⟩, rfl⟩

/-- The diffeomorphisms `χ` carry the links of the resolutions, with the equations `E`, to those of
the metrics of the data `X`.  In the last changes `Ψ` carries the surface of all changes of the cube
to that of the metric of all changes of the data. -/
structure SaddleCube.IsDataMap (Z : SaddleCube P.numCrossings) (X : ResolutionCubeData P o)
    (E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball)
    (Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
      𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  /-- Off the balls nothing is moved. -/
  apply_eq {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p.2 ∉ ⋃ i, Z.ball i '' closedBall 0 1 → Ψ p = p
  mem_ball_iff (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : P.Crossing) :
    (Ψ p).2 ∈ Z.ball i '' closedBall 0 1 ↔ p.2 ∈ Z.ball i '' closedBall 0 1
  exists_apply_eq : ∃ r < 1, ∀ v y, (∀ i, y ∉ Z.ball i '' closedBall 0 r) → χ v y = y
  apply_of_mem_stillRegion (v : P.Crossing → Fin 2)
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ stillRegion Z.ball (embed (raise _ v)) → Ψ p = (p.1, χ v p.2)
  /-- The links are those of the metrics. -/
  isConformalAt_link (v : P.Crossing → Fin 2) {ζ : SimpleFunction} {g : ConeMetric ζ} :
    IsDefiningFunction (X.ball v).arcLink ζ.toFun → g.gram = (X.aux v).metric →
      ∀ y, IsConformalAt (𝓡 3) (fun y => ζ.toFun (toQuaternion (χ v y)))
        (E.equation (raise _ v)) y
  /-- The surface is that of the metric. -/
  isConformalAt_surface
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsStructureOf D (dataSurface X fun i => eventTime i (0 : Fin 5))
      (dataMetric X fun i => eventTime i (0 : Fin 5)) →
    ∀ p ∈ lateRegion 5 Z.ball, ∀ k l, p ∈ (E.surface Z.isSaddleCube 5).source k →
      Ψ p ∈ D.source l → IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation l ∘ Ψ)
        ((E.surface Z.isSaddleCube 5).equation k) p

/-- **The links and the surface of the data** are those of the cube, after diffeomorphisms which
move nothing off the balls. -/
theorem SaddleCube.IsCubeOfData.exists_isDataMap (hZ : Z.IsCubeOfData X)
    (E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball) {v₀ : P.Crossing → Fin 2}
    {ζ₀ : SimpleFunction} (hζ₀ : IsDefiningFunction (X.ball v₀).arcLink ζ₀.toFun)
    {g₀ : ConeMetric ζ₀} (hg₀ : g₀.gram = (X.aux v₀).metric)
    (hE : ∀ w, ∀ y ∉ ⋃ i, Z.ball i '' Metric.ball 0 1,
      IsConformalAt (𝓡 3) (E.equation w) (fun y => ζ₀.toFun (toQuaternion y)) y) :
    ∃ Ψ χ, Z.IsDataMap X E Ψ χ := by
  let τ (i : P.Crossing) : ℝ := eventTime i (0 : Fin 5)
  choose ζ hζ g hg using fun v => (X.aux v).isAdmissible.2.2.1.exists_coneMetric
  obtain ⟨D, hD⟩ := (isOrbifoldMetricAlong_dataMetric X τ).exists_isStructureOf
  -- the vertex of the pictures zero and one
  let u (w : P.Crossing → Fin 6) (i : P.Crossing) : Fin 2 := if w i = 0 then 0 else 1
  have hu {w : P.Crossing → Fin 6} (hw : ∀ i, (w i : ℕ) ≤ 1) : pictures w = raise _ (u w) := by
    refine funext fun i => ?_
    show ((w i : ℕ) : ZMod 3) = Fin.castSucc (if w i = 0 then 0 else 1 : Fin 2)
    have h1 := hw i
    obtain h2 | h2 : w i = 0 ∨ w i = 1 := by omega
    · rw [h2, if_pos rfl]
      rfl
    · rw [h2, if_neg (by simp)]
      rfl
  have hu' (v : P.Crossing → Fin 2) : u (embed (raise _ v)) = v := by
    refine funext fun i => ?_
    show (if Fin.castLE _ (Fin.castSucc (v i)) = 0 then 0 else 1) = v i
    obtain h2 | h2 : v i = 0 ∨ v i = 1 := by omega
    all_goals rw [h2]; rfl
  let C (w : P.Crossing → Fin 6) := (isEquation_definingFunction (hζ (u w))).coneStructure
  have hC (w : P.Crossing → Fin 6) (hw : ∀ i, (w i : ℕ) ≤ 1) :
      (C w).zeros = (Z.link (pictures w)).link.carrier ∧
        (⋃ i, Z.ball i '' Metric.ball 0 1)ᶜ ⊆ (E.cone (pictures w)).agreeSet (C w) ∧
          ∀ p, (∀ i, p.2 ∈ Z.ball i '' Metric.ball 0 1 → p.1 ∈ closure (restTimes i (w i))) →
            p ∈ (C w).stillSet D := by
    refine ⟨?_, fun y hy => ⟨(), (), trivial, trivial, ?_⟩, fun p hp => ?_⟩
    · rw [hu hw, (hZ.eq_arcLink _).1]
      rfl
    · exact (isConformalAt_of_eq (hζ _) (hg _) hζ₀ hg₀ fun i hi =>
        (hy (mem_iUnion.2 ⟨i, hZ.mem_ball hi⟩)).elim).trans (hE _ y hy).symm
    · obtain ⟨l, hl⟩ := D.exists_mem_source p
      refine ⟨(), l, trivial, hl, isConformalAt_of_isStructureOf hD (hζ (u w)) (hg (u w))
        (fun i hi => ?_) hl⟩
      have h1 := le_of_mem_closure_restTimes (hp i (hZ.mem_ball hi)) 0
      by_cases h2 : w i = 0
      · exact ⟨fun h3 => absurd ((if_pos h2).symm.trans h3) (by simp), fun _ => h1.1 h2.le⟩
      · exact ⟨fun _ => h1.2 (Fin.one_le_of_ne_zero h2), fun h3 =>
          absurd ((if_neg h2).symm.trans h3) (by simp)⟩
  have hv (v : P.Crossing → Fin 2) (i : P.Crossing) : ((embed (raise _ v) i : Fin 6) : ℕ) ≤ 1 :=
    Nat.lt_succ_iff.1 (v i).2
  obtain ⟨Ψ, χ, h1, h2, ⟨r, hr, h3⟩, h4, h5⟩ :=
    Z.isSaddleCube.exists_diffeomorph_surface E (by norm_num) hC
      fun p hp => (hD.mem_zeros_iff p).trans (hZ.mem_dataSurface_iff hp)
  refine ⟨Ψ, fun v => χ (embed (raise _ v)), ⟨fun {p} => h1 p, h2, ⟨r, hr, fun v => h3 _⟩,
    fun v p => ?_, fun v ξ k hξ hk y => ?_, fun hD' p hp k l hk hl => ?_⟩⟩
  · exact (h4 _ (hv v)).1 p
  · have h6 := (h4 _ (hv v)).2 y () trivial
    rw [pictures_embed] at h6
    exact ((isConformalAt_of_eq hξ hk (hζ _) (hg _) fun i _ => congrFun (hu' v).symm i).comp
      (χ _).contMDiff).trans h6
  · obtain ⟨l', hl'⟩ := D.exists_mem_source (Ψ p)
    obtain ⟨U, ξ, B, hU, hξ, hB, h6⟩ := hD.exists_isCoverMetric hl'
    obtain ⟨U', ξ', B', hU', hξ', hB', h7⟩ := hD'.exists_isCoverMetric hl
    exact (((hB.isConformalAt hB' hξ hξ' hU hU').congr h7 h6).comp Ψ.contMDiff).trans
      (h5 p hp k l' hk hl')

variable {E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- At some times the balls show the pictures of a vertex at a given point. -/
private theorem exists_mem_stillRegion (Z : SaddleCube P.numCrossings) (v : P.Crossing → Fin 6)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ∃ t, (t, y) ∈ stillRegion Z.ball v := by
  by_cases h : ∃ i, y ∈ Z.ball i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := h
    refine ⟨innerLevel v i, fun j hj => ?_⟩
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (Z.disjoint hij)
      (image_mono (closedBall_subset_closedBall one_le_two) hi)
      (image_mono (closedBall_subset_closedBall one_le_two) hj)
    exact mem_restTimes (by simp)
  · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- The diffeomorphisms keep the balls. -/
theorem SaddleCube.IsDataMap.apply_mem_iff (h : Z.IsDataMap X E Ψ χ) (v : P.Crossing → Fin 2)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : P.Crossing) :
    χ v y ∈ Z.ball i '' closedBall 0 1 ↔ y ∈ Z.ball i '' closedBall 0 1 := by
  obtain ⟨t, ht⟩ := exists_mem_stillRegion Z (embed (raise _ v)) y
  have h1 := h.mem_ball_iff (t, y) i
  rwa [h.apply_of_mem_stillRegion v ht] at h1

/-- There are closed sets in the balls off which the links are kept. -/
theorem SaddleCube.IsDataMap.exists_isClosed (hZ : Z.IsCubeOfData X) (h : Z.IsDataMap X E Ψ χ) :
    ∃ K : P.Crossing → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (∀ i, IsClosed (K i)) ∧
      (∀ i, K i ⊆ Z.ball i '' Metric.ball 0 1) ∧
      ∀ v w y, (∀ i, y ∈ K i → v i = w i) → χ v y = χ w y ∧
        ∀ i, toQuaternion (χ v y) ∈ pieceBall X i → v i = w i := by
  obtain ⟨r, hr, h1⟩ := h.exists_apply_eq
  have hd {i j : P.Crossing} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hi : y ∈ Z.ball i '' closedBall 0 1) (hj : y ∈ Z.ball j '' closedBall 0 1) : i = j :=
    by_contra fun hij => disjoint_left.1 (Z.disjoint hij)
      (image_mono (closedBall_subset_closedBall one_le_two) hi)
      (image_mono (closedBall_subset_closedBall one_le_two) hj)
  let K (i : P.Crossing) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Z.ball i '' closedBall 0 r ∪ {y | toQuaternion y ∈ pieceBall X i}
  have hK (i) : K i ⊆ Z.ball i '' Metric.ball 0 1 :=
    union_subset (image_mono (closedBall_subset_ball hr)) fun y hy => hZ.mem_ball hy
  have hK' (i) : K i ⊆ Z.ball i '' closedBall 0 1 :=
    (hK i).trans (image_mono ball_subset_closedBall)
  have h2 {v : P.Crossing → Fin 2} {y} (hy : ∀ i, y ∉ K i) : χ v y = y :=
    h1 v y fun i hi => hy i (.inl hi)
  refine ⟨K, fun i => ?_, hK, fun v w y hy => ⟨?_, fun i hi => ?_⟩⟩
  · exact ((isCompact_closedBall 0 r).image
      (Z.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed.union
        ((isClosed_crossingBall X i).preimage
          (continuous_toQuaternion.comp continuous_subtype_val))
  · by_cases h3 : ∃ i, y ∈ K i
    · obtain ⟨i, hi⟩ := h3
      obtain ⟨t, ht⟩ := exists_mem_stillRegion Z (embed (raise _ v)) y
      have h4 : (t, y) ∈ stillRegion Z.ball (embed (raise _ w)) := fun j hj => by
        obtain rfl := hd (hK' i hi) hj
        have h5 : embed (raise _ w) i = embed (raise _ v) i := by
          show Fin.castLE _ (w i).castSucc = Fin.castLE _ (v i).castSucc
          rw [hy i hi]
        exact h5 ▸ ht i hj
      exact congrArg Prod.snd
        ((h.apply_of_mem_stillRegion v ht).symm.trans (h.apply_of_mem_stillRegion w h4))
    · push Not at h3
      rw [h2 h3, h2 h3]
  · have h3 : χ v y ∈ K i := .inr hi
    have h4 := (h.apply_mem_iff v y i).1 (hK' i h3)
    by_cases h5 : y ∈ K i
    · exact hy i h5
    · have h6 (j) (hj : y ∈ K j) : False := h5 (hd h4 (hK' j hj) ▸ hj)
      rw [h2 h6] at h3
      exact (h5 h3).elim

private theorem preconnectedSpace_sphere :
    PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)

/-- The arc stays away from the balls. -/
private theorem eventually_notMem (Z : SaddleCube P.numCrossings) :
    ∀ᶠ y in 𝓝 ((Z.link 0).arc 0), y ∉ ⋃ i, Z.ball i '' closedBall 0 1 := by
  refine (isClosed_iUnion_of_finite fun i => ((isCompact_closedBall 0 1).image
    (Z.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed).isOpen_compl.mem_nhds
      fun h => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (Z.disjoint_arc 0 i) ⟨0, by simp, rfl⟩
    (image_mono (closedBall_subset_closedBall one_le_two) hi)

/-- The diffeomorphisms of the links keep the orientation. -/
theorem SaddleCube.IsDataMap.preserves (h : Z.IsDataMap X E Ψ χ) (v : P.Crossing → Fin 2) :
    (sphereOrientation 3).Preserves (sphereOrientation 3) (χ v) := fun x => by
  have := preconnectedSpace_sphere
  obtain ⟨r, hr, h1⟩ := h.exists_apply_eq
  have h2 : id =ᶠ[𝓝 ((Z.link 0).arc 0)] χ v := (eventually_notMem Z).mono fun y hy =>
    (h1 v y fun i hi => hy (mem_iUnion.2
      ⟨i, image_mono (closedBall_subset_closedBall hr.le) hi⟩)).symm
  exact ((Orientation.preservesAt_id _ _).congr_of_eventuallyEq
    h2).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun y _ => (χ v).isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

/-- A diffeomorphism of a connected manifold which is the identity near a point keeps the
orientation. -/
private theorem det_derivMatrix_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M] {n : ℕ}
    (T : InstantonKnot.MetricFrame I M n) (Φ : M ≃ₘ^∞⟮I, I⟯ M) {x₀ : M} (h : Φ =ᶠ[𝓝 x₀] id)
    (x : M) : 0 < (T.derivMatrix T Φ x).det := by
  have h1 : Continuous fun x => (T.derivMatrix T Φ x).det := continuous_iff_continuousAt.2 fun x =>
    InstantonKnot.MetricFrame.continuousAt_det_derivMatrix
      (j := Φ.toHomeomorph.toOpenPartialHomeomorph) Φ.contMDiff.contMDiffOn
        Φ.symm.contMDiff.contMDiffOn (mem_univ x)
  have h2 (x : M) : (T.derivMatrix T Φ x).det ≠ 0 :=
    InstantonKnot.MetricFrame.det_derivMatrix_ne_zero (g := Φ.symm)
      (Φ.contMDiff.mdifferentiable (by simp) x) (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (.of_forall Φ.symm_apply_apply)
  by_contra h3
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨x, not_lt.1 h3⟩ ⟨x₀, by
    rw [InstantonKnot.MetricFrame.derivMatrix_eq_one h, Matrix.det_one]
    exact zero_le_one⟩
  exact h2 y hy

/-- The diffeomorphism of the surfaces keeps the orientation. -/
theorem SaddleCube.IsDataMap.det_derivMatrix_pos (h : Z.IsDataMap X E Ψ χ)
    (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < (sphereFrame.cylinder.derivMatrix sphereFrame.cylinder Ψ p).det := by
  have := preconnectedSpace_sphere
  exact SingularCube.det_derivMatrix_pos _ Ψ (x₀ := (0, (Z.link 0).arc 0))
    ((continuousAt_snd.eventually (eventually_notMem Z)).mono fun q hq => h.apply_eq hq) p

end FurtherProofs.SingularCube
