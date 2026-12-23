/-
The bundles of passages and the official bundles of pairs of vertices are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Metric
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedLine
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.MarkedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage
import Canon.Lemmas.FurtherProofs.SingularCobordism.Embedding
import Canon.Lemmas.FurtherProofs.SingularCube.MarkedPair
import Canon.Lemmas.FurtherProofs.SingularCube.MarkedWalls
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationEdges
import Canon.Lemmas.FurtherProofs.SingularCube.SliceIsomorphism
import Canon.Lemmas.FurtherProofs.SingularForms.LinkGauge

/-!
# The bundles of passages

A passage of the orbifold of all changes leads from one vertex of the cube of resolutions to another
one.  If the orbifold has the metrics of the data, then the bundle over the passage is isomorphic to
that of the model connection of this pair of vertices.  The isomorphism is a frame of the bundle of
each vertex where and when the balls show its pictures.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.setOf_mem_complement`
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isConjugation`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold SingularInstanton TranslationFamily
open Metric (sphere closedBall closedBall_subset_closedBall)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SaddleCube.Realization

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A short cut for the search of instances. -/
private local instance : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  inferInstance

private theorem toQuaternion_eq_iff {y z : S3} : toQuaternion y = toQuaternion z ↔ z = y :=
  ⟨fun h => Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h.symm),
    fun h => by rw [h]⟩

/-- The points off a link and its arc. -/
private theorem toQuaternion_mem_complement_iff {n : ℕ} {Γ : ArcLink S3 n} {y : S3} :
    toQuaternion y ∈ Γ.complement ↔ y ∉ Γ.link.carrier ∧ y ∉ Γ.arc '' Icc 0 1 := by
  rw [← not_or, Knot.Link.mem_carrier]
  exact (and_iff_right (norm_toQuaternion_coe y)).trans (not_congr (or_congr
    (exists₂_congr fun _ _ => toQuaternion_eq_iff)
    (exists_congr fun _ => and_congr_right fun _ => toQuaternion_eq_iff)))

/-- The points of the slices are smooth functions of those over them. -/
private theorem contMDiffAt_homeo {N m : ℕ} {Z : SaddleCube N} (R : Z.Realization m)
    (v : Fin N → Fin 3) (y : (R.slice v).Space) : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun z : Cover (𝓡 3) (R.slice v).Space => R.homeo v (proj z)) (lift y) := by
  obtain ⟨j, e, he, hj⟩ := R.isLocalDiffeomorphAt v y
  refine (ConeManifold.contMDiff_proj.contMDiffAt.comp (lift y)
    (he.contMDiffAt he.lift_mem_source)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
    continuous_proj.continuousAt.eventually (by rwa [proj_lift])] with z hz hz'
  exact hz'.trans (he.proj_apply hz).symm

section Passage

variable {N : ℕ} {Z : SaddleCube N} {R : Z.Realization 5}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {G : R.frame.Stretch} {r : ℝ} {A A' : FloerSlice}
  {K : Wall ((R.bundle.stretch G).remodel c₀) A.datum r}
  {K' : Wall ((R.bundle.stretch G).remodel c₀) A'.datum r} (p : Passage K K') (Q : p.frame.Stretch)

omit [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))] in
/-- The orbifold of all changes with another metric and another model. -/
private theorem agreesAlong_remodel : R.bundle.AgreesAlong
    ((R.bundle.stretch G).remodel c₀).toMetricBundle (.refl _) := by
  have h1 := (R.bundle.stretch G).isIdentification_remodel c₀
  exact ((R.bundle.agreesAlong_stretch G).symm.trans
    ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩).of_eqOn (fun _ _ => ⟨trivial, trivial⟩)
      fun _ _ => rfl

/-- **The bundle of a passage is marked** by the line times the arc. -/
private theorem exists_isMarked_passage (hr : 0 ≤ r) {w : Set S3} {f : R.ground.Space → ℍ[ℝ]}
    (hf : R.ground.IsMarkedBy w f) :
    ∃ (O : Unit ⊕ Unit → Set (ℝ × S3)) (q : Unit ⊕ Unit → ℝ × S3 → ℍ[ℝ]),
      (p.bundle.stretch Q).IsMarked (Subtype.val ⁻¹' (univ ×ˢ w)) (fun k => Subtype.val ⁻¹' O k)
        (fun k x => q k x.1) ∧
      ∀ (v : Fin N → Fin 6) (t : ℝ) (y : (R.slice (pictures v)).Space),
        (t, R.homeo _ y) ∈ stillRegion Z.ball v → ∀ k,
          ((t, R.homeo _ y) ∈ O k ↔ y ∈ R.ground.liftSet w (R.homeo _) k) ∧
          (y ∈ R.ground.liftSet w (R.homeo _) k → q k (t, R.homeo _ y) =
            R.ground.liftFrame f (R.slice (pictures v)).frame (R.homeo _) k y) := by
  have h1 := R.bundle.isIdentification_remodel c₀
  have h2 : R.bundle.AgreesAlong (R.bundle.remodel c₀).toMetricBundle (.refl _) :=
    ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩
  have h3 : (R.bundle.remodel c₀).AgreesAlong
      ((R.bundle.stretch G).remodel c₀).toMetricBundle (.refl _) :=
    (h2.symm.trans agreesAlong_remodel).of_eqOn (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => rfl
  obtain ⟨O, q, hO, hq⟩ := exists_isMarked (U := fun _ => .refl ℝ ℍ[ℝ]) hf (fun _ _ _ => rfl)
    h3.isCovered
  have h4 := (p.isPiece.isMarked hr hO).comp_of_agreesAlong (F' := p.bundle.stretch Q)
    (j := .refl _) rfl (p.bundle.agreesAlong_stretch Q)
  exact ⟨O, q, h4, fun v t y h k => ⟨(hq v t y h k).1, fun hy => (hq v t y h k).2 hy rfl⟩⟩

/-- Where and when the balls show the pictures of a link, the bundle of a passage is that of the
link. -/
private theorem exists_agreesAlong_slice [Nonempty p.part] (hr : 0 ≤ r) (v : Fin N → Fin 6) :
    ∃ i : OpenPartialHomeomorph p.part (ℝ × (R.slice (pictures v)).Space),
      (p.bundle.stretch Q).AgreesAlong (R.slice (pictures v)).bundle.cylinder.toMetricBundle i ∧
      ∀ x : p.part, x.1 ∈ stillRegion Z.ball v →
        x ∈ i.source ∧ ∀ t y, (x.1 : ℝ × S3) = (t, R.homeo _ y) → i x = (t, y) := by
  obtain ⟨j, hj, hv, hA⟩ := MetricBundle.exists_agreesAlong_of_agreesAt isOpen_univ
    Subtype.val_injective.injOn fun x _ => p.isPiece.agreesAt_coe hr x
  have h1 := R.isStill v
  have h2 : (R.slice (pictures v)).bundle.cylinder.AgreesAlong R.bundle.toMetricBundle _ :=
    ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩
  refine ⟨_, ((p.bundle.agreesAlong_stretch Q).trans hA).trans
    (agreesAlong_remodel.symm.trans h2.symm), fun x hx => ⟨?_, fun t y hxy => ?_⟩⟩
  · refine ⟨⟨trivial, hj.ge trivial⟩, ⟨trivial, ?_, trivial⟩⟩
    exact (hv x).symm ▸ hx
  · have h3 : (j x : ℝ × S3) = (t, R.homeo _ y) := (hv x).trans hxy
    exact (congrArg ((Homeomorph.refl ℝ).prodCongr (R.homeo (pictures v))).symm h3).trans
      (Prod.ext rfl ((R.homeo _).symm_apply_apply y))

variable {Y : Set (ℝ × S3)}

/-- The points of the incoming end lie near the first wall. -/
private theorem exists_endAt_inl (hr : 0 ≤ r) {c : A.Space → S3} (hK : ∀ x ∈ K.map.source, ∃ t,
    K.map x = (t, c x.2) ∧ (t, c x.2) ∈ Y) {t : ℝ} (ht : t < 0) (y : A.Space) :
    ∃ t', ((p.ends.endAt (.inl ())).map (t, y)).1 = (t', c y) ∧ (t', c y) ∈ Y := by
  have h1 : 0 < -1 * t := by linarith
  obtain ⟨t', h2, h3⟩ := hK _ (K.sign_mul_mem_source hr (by norm_num : (-1 : ℝ) * -1 = 1) h1 y)
  exact ⟨t', (p.isPiece.coe_map (.inl ()) (t, y) h1).trans h2, h3⟩

/-- The points of the outgoing end lie near the last wall. -/
private theorem exists_endAt_inr (hr : 0 ≤ r) {c : A'.Space → S3} (hK : ∀ x ∈ K'.map.source, ∃ t,
    K'.map x = (t, c x.2) ∧ (t, c x.2) ∈ Y) {t : ℝ} (ht : 0 < t) (y : A'.Space) :
    ∃ t', ((p.ends.endAt (.inr ())).map (t, y)).1 = (t', c y) ∧ (t', c y) ∈ Y := by
  have h1 : 0 < 1 * t := by linarith
  obtain ⟨t', h2, h3⟩ := hK _ (K'.sign_mul_mem_source hr (one_mul (1 : ℝ)) h1 y)
  exact ⟨t', (p.isPiece.coe_map (.inr ()) (t, y) h1).trans h2, h3⟩

/-- The bundle over an end of a passage. -/
private theorem agreesAlong_end {N : FloerSlice} {ε : ℝ} (e : p.bundle.EndAt N.datum ε)
    {i : OpenPartialHomeomorph (ℝ × N.Space) p.part} (hs : i.source ⊆ e.map.source)
    (hi : EqOn i e.map i.source) :
    N.bundle.cylinder.AgreesAlong (p.bundle.stretch Q).toMetricBundle i := by
  have h1 : N.bundle.cylinder.AgreesAlong p.bundle.toMetricBundle e.map :=
    ⟨e.isIdentification.toIsIdentification.isPositive, e.isIdentification.isCovered⟩
  exact (h1.trans (p.bundle.agreesAlong_stretch Q).symm).of_eqOn (fun _ hx => ⟨hs hx, trivial⟩) hi

end Passage

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : Set S3}

/-- The arc lies off the balls. -/
private theorem notMem_balls (R : Z.Realization 5) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    {y : S3} (hy : y ∈ w) : y ∉ ⋃ i, Z.ball i '' closedBall 0 1 := by
  rw [mem_iUnion]
  rintro ⟨i, hi⟩
  exact disjoint_left.1 (R.disjoint_region i) (subset_closure (R.ground.core_subset
    (interior_subset (R.image_arc_subset 0 (hw 0 ▸ hy)))))
      (image_mono (closedBall_subset_closedBall one_le_two) hi)

namespace SaddleCube.Realization.HasMetrics

variable (h : R.HasMetrics X Ψ χ) (s : P.Crossing → Fin 2)
include h

/-- The points of a link are the singular points of its slice. -/
private theorem mem_carrier_iff {v : P.Crossing → Fin 3} (hv : v = raise _ s)
    (y : (R.slice v).Space) : χ s (R.homeo v y) ∈ (X.ball s).arcLink.link.carrier ↔
      y ∈ singularSet (𝓡 3) (R.slice v).Space := by
  subst hv
  obtain ⟨-, -, hG, -⟩ := (X.aux s).isAdmissible
  obtain ⟨ζ, hζ, g, e⟩ := hG.exists_coneMetric
  obtain ⟨j, i, hi, hj⟩ := R.isLocalDiffeomorphAt _ y
  have h1 := (h.isConformalAt_link s hζ e (R.homeo _ y)).eq_zero_iff
  have h2 := hi.mem_singularSet_iff
  rw [← hj.eq_of_nhds, ConeManifold.singularSet_eq] at h2
  rw [← h2, Knot.Link.mem_carrier]
  refine (Iff.trans ?_ ((hζ.2.1 _ (norm_toQuaternion_coe _)).symm.trans h1)).trans
    ((R.equations.isEquation _).eq_zero_iff _)
  exact exists₂_congr fun _ _ => toQuaternion_eq_iff.symm

variable (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
include hw

private theorem snd_mem_iff {p : ℝ × S3} : (Ψ p).2 ∈ w ↔ p.2 ∈ w := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have h1 : p.2 ∉ ⋃ i, Z.ball i '' closedBall 0 1 := fun h2 => notMem_balls R hw hp (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      exact mem_iUnion.2 ⟨i, (h.mem_ball_iff p i).2 hi⟩)
    rwa [h.apply_eq h1] at hp
  · rwa [h.apply_eq (notMem_balls R hw hp)]

/-- The points of a slice off its link and the arc. -/
theorem setOf_mem_complement : {y : (R.vertex (raise _ s)).Space |
    toQuaternion (χ s (R.homeo _ y)) ∈ (X.ball s).arcLink.complement} =
      (singularSet (𝓡 3) (R.vertex (raise _ s)).Space ∪ R.homeo _ ⁻¹' w)ᶜ := by
  ext y
  refine toQuaternion_mem_complement_iff.trans (Iff.trans ?_ not_or.symm)
  refine and_congr (not_congr (h.mem_carrier_iff s (pictures_embed _) y)) (not_congr ?_)
  rw [← (h.isCubeOfData.eq_arcLink s).2, hw]
  exact h.apply_mem_iff hw s _

end SaddleCube.Realization.HasMetrics

variable {f : R.ground.Space → ℍ[ℝ]}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}

set_option maxHeartbeats 1000000 in
/-- **The passages carry the official bundles.**  On the ends the isomorphism is a given one of the
slices, up to a gauge transformation.  Where and when the balls show the pictures of another vertex,
it fits to the lifts of the bundle of this link. -/
theorem SaddleCube.Realization.HasMetrics.exists_isConjugation (h : R.HasMetrics X Ψ χ)
    (hf : R.ground.IsMarkedBy w f) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
    [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
    {G : R.frame.Stretch} {r : ℝ} (hr : 0 < r) {v u : P.Crossing → Fin 2} (huv : u < v)
    {K : Wall ((R.bundle.stretch G).remodel c₀) (R.vertex (raise _ v)).datum r}
    {K' : Wall ((R.bundle.stretch G).remodel c₀) (R.vertex (raise _ u)).datum r}
    (hK : ∀ x ∈ K.map.source, ∃ t, K.map x = (t, R.homeo _ x.2) ∧
      (t, R.homeo _ x.2) ∈ stillRegion Z.ball (embed (raise _ v)))
    (hK' : ∀ x ∈ K'.map.source, ∃ t, K'.map x = (t, R.homeo _ x.2) ∧
      (t, R.homeo _ x.2) ∈ stillRegion Z.ball (embed (raise _ u)))
    (p : Passage K K') (Q : p.frame.Stretch)
    -- the official bundle
    {ψ : P.Crossing → ℍ[ℝ] → ℝ} (hψ : IsPartition (pieceBall X) (differing v u) ψ)
    {τ : P.Crossing → ℝ} {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × S3)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T} {B : Gram4}
    (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
      (pairMetrics X huv τ))
    (hF : IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) (movedModel X huv ψ τ) B F
      fun q : ℝ × S3 => (q.1, toQuaternion q.2))
    -- its ends
    {E₁ : QuaternionBundle (R.vertex (raise _ v)).frame} {S₁ : SliceTerm E₁}
    {E₀ : QuaternionBundle (R.vertex (raise _ u)).frame} {S₀ : SliceTerm E₀} {C : Gram}
    (hE₀ : IsSphere (X.ball u).arcLink.complement (X.aux u).metric (X.model u) C E₀
      fun y => toQuaternion (χ u (R.homeo _ y)))
    {e₁ : F.EndAt ((R.vertex (raise _ v)).datum.withBundle E₁ S₁) (-1)}
    {e₀ : F.EndAt ((R.vertex (raise _ u)).datum.withBundle E₀ S₀) 1} {a b : ℝ} (hab : a < b)
    (he₁ : ∀ x : ℝ × (R.vertex (raise _ v)).Space, x.1 < 0 →
      e₁.map x = (a + x.1, χ v (R.homeo _ x.2)))
    (he₀ : ∀ x : ℝ × (R.vertex (raise _ u)).Space, 0 < x.1 →
      e₀.map x = (b + x.1, χ u (R.homeo _ x.2)))
    -- the isometry
    {j : p.part ≃ₜ ConeManifold D} (hj : (p.frame.stretch Q).IsIsometry T j.toOpenPartialHomeomorph)
    (hjΨ : ∀ x : p.part, (j x : ℝ × S3).2 = (Ψ x.1).2)
    (hj₁ : ∀ x : ℝ × (R.vertex (raise _ v)).Space, x.1 < 0 →
      j ((p.ends.endAt (.inl ())).map x) = (a + x.1, χ v (R.homeo _ x.2)))
    (hj₀ : ∀ x : ℝ × (R.vertex (raise _ u)).Space, 0 < x.1 →
      j ((p.ends.endAt (.inr ())).map x) = (b + x.1, χ u (R.homeo _ x.2)))
    -- the isomorphisms of the slices
    {g₁ : (R.vertex (raise _ v)).Space → ℍ[ℝ]} {g₀ : (R.vertex (raise _ u)).Space → ℍ[ℝ]}
    (hg₁ : E₁.IsConjugation (R.vertex (raise _ v)).bundle (.refl _)
      {y | toQuaternion (χ v (R.homeo _ y)) ∈ (X.ball v).arcLink.complement} g₁)
    (hg₀ : E₀.IsConjugation (R.vertex (raise _ u)).bundle (.refl _)
      {y | toQuaternion (χ u (R.homeo _ y)) ∈ (X.ball u).arcLink.complement} g₀)
    (hgc₁ : ∀ k, ContinuousOn (fun y => (R.ground.liftFrame f (R.vertex (raise _ v)).frame
      (R.homeo _) k y)⁻¹ * g₁ y) (R.ground.liftSet w (R.homeo _) k))
    (hgc₀ : ∀ k, ContinuousOn (fun y => (R.ground.liftFrame f (R.vertex (raise _ u)).frame
      (R.homeo _) k y)⁻¹ * g₀ y) (R.ground.liftSet w (R.homeo _) k)) :
    ∃ φ : ℝ × S3 → ℍ[ℝ],
      F.IsConjugation (p.bundle.stretch Q) j.symm.toOpenPartialHomeomorph
        {x : ℝ × S3 | toQuaternion x.2 ∈ pairSlices X huv τ x.1} φ ∧
      -- the ends
      (∃ c, ∀ t (y : (R.vertex (raise _ v)).Space), t < c → φ (t, χ v (R.homeo _ y)) = g₁ y) ∧
      (∃ g ∈ E₀.gaugeGroup, ∃ c, ∀ t (y : (R.vertex (raise _ u)).Space), c < t →
        toQuaternion (χ u (R.homeo _ y)) ∈ (X.ball u).arcLink.complement →
          φ (t, χ u (R.homeo _ y)) = g₀ y * g y) ∧
      -- the slices of the other vertices
      ∀ (s : P.Crossing → Fin 2) (J : Set ℝ), (∀ x : p.part, (j x : ℝ × S3).1 ∈ J →
          x.1 ∈ stillRegion Z.ball (embed (raise _ s))) →
        (∀ t ∈ J, (R.vertex (raise _ s)).bundle.IsUnitFrame
          {y | toQuaternion (χ s (R.homeo _ y)) ∈ (X.ball s).arcLink.complement}
          fun y => φ (t, χ s (R.homeo _ y))) ∧
        ∀ k, ContinuousOn (fun x : ℝ × (R.vertex (raise _ s)).Space =>
          (R.ground.liftFrame f (R.vertex (raise _ s)).frame (R.homeo _) k x.2)⁻¹ *
            φ (x.1, χ s (R.homeo _ x.2))) (J ×ˢ R.ground.liftSet w (R.homeo _) k) := by
  have hwk (k) : (X.ball k).arcLink.arc '' Icc 0 1 = w := by
    rw [← (h.isCubeOfData.eq_arcLink k).2, hw]
  obtain ⟨O, q, hO, hq⟩ := exists_isMarked_passage p Q hr.le hf
  -- the ends
  have hend₁ (x : ℝ × (R.vertex (raise _ v)).Space) (hx : x.1 < 0) :
      j.symm (e₁.map x) = (p.ends.endAt (.inl ())).map x :=
    j.symm_apply_eq.2 ((he₁ x hx).trans (hj₁ x hx).symm)
  have hend₀ (x : ℝ × (R.vertex (raise _ u)).Space) (hx : 0 < x.1) :
      j.symm (e₀.map x) = (p.ends.endAt (.inr ())).map x :=
    j.symm_apply_eq.2 ((he₀ x hx).trans (hj₀ x hx).symm)
  have hB₁ : (R.vertex (raise _ v)).bundle.cylinder.AgreesAlong (p.bundle.stretch Q).toMetricBundle
      (e₁.map.trans j.symm.toOpenPartialHomeomorph) := by
    have hx {x} (hx : x ∈ (e₁.map.trans j.symm.toOpenPartialHomeomorph).source) : x.1 < 0 := by
      have h1 := (e₁.mem_source_map x).1 hx.1
      linarith
    exact agreesAlong_end p Q (p.ends.endAt (.inl ()))
      (fun x h1 => ((p.ends.endAt (.inl ())).mem_source_map x).2 ((e₁.mem_source_map x).1 h1.1))
      fun x h1 => hend₁ x (hx h1)
  have hB₀ : (R.vertex (raise _ u)).bundle.cylinder.AgreesAlong (p.bundle.stretch Q).toMetricBundle
      (e₀.map.trans j.symm.toOpenPartialHomeomorph) := by
    have hx {x} (hx : x ∈ (e₀.map.trans j.symm.toOpenPartialHomeomorph).source) : 0 < x.1 := by
      have h1 := (e₀.mem_source_map x).1 hx.1
      linarith
    exact agreesAlong_end p Q (p.ends.endAt (.inr ()))
      (fun x h1 => ((p.ends.endAt (.inr ())).mem_source_map x).2 ((e₀.mem_source_map x).1 h1.1))
      fun x h1 => hend₀ x (hx h1)
  have hY₁ (t : ℝ) (y : (R.vertex (raise _ v)).Space) (ht : t < a) :
      (j.symm (t, χ v (R.homeo _ y))).1 ∈ stillRegion Z.ball (embed (raise _ v)) := by
    have h1 := hend₁ (t - a, y) (sub_neg.2 ht)
    rw [he₁ _ (sub_neg.2 ht), add_sub_cancel] at h1
    obtain ⟨t', h2, h3⟩ := exists_endAt_inl p hr.le hK (sub_neg.2 ht) y
    rw [h1]
    exact (iff_of_eq (congrArg (· ∈ stillRegion Z.ball (embed (raise _ v))) h2)).2 h3
  have hY₀ (t : ℝ) (y : (R.vertex (raise _ u)).Space) (ht : b < t) :
      (j.symm (t, χ u (R.homeo _ y))).1 ∈ stillRegion Z.ball (embed (raise _ u)) := by
    have h1 := hend₀ (t - b, y) (sub_pos.2 ht)
    rw [he₀ _ (sub_pos.2 ht), add_sub_cancel] at h1
    obtain ⟨t', h2, h3⟩ := exists_endAt_inr p hr.le hK' (sub_pos.2 ht) y
    rw [h1]
    exact (iff_of_eq (congrArg (· ∈ stillRegion Z.ball (embed (raise _ u))) h2)).2 h3
  have hjs (x : ConeManifold D) : (Ψ (j.symm x).1).2 = (x : ℝ × S3).2 :=
    (hjΨ (j.symm x)).symm.trans
      (congrArg (fun x : ConeManifold D => (x : ℝ × S3).2) (j.apply_symm_apply x))
  have hπ (s : P.Crossing → Fin 2) (t : ℝ) (y : (R.vertex (raise _ s)).Space)
      (h1 : (j.symm (t, χ s (R.homeo _ y))).1 ∈ stillRegion Z.ball (embed (raise _ s))) :
      ((j.symm (t, χ s (R.homeo _ y))).1 : ℝ × S3).2 = R.homeo _ y := by
    have h2 := hjs (t, χ s (R.homeo _ y))
    rw [h.apply_of_mem_stillRegion s h1] at h2
    exact (χ s).injective h2
  have hjw (x : ConeManifold D) : ((j.symm x).1 : ℝ × S3).2 ∈ w ↔
      (x : ℝ × S3).2 ∈ (X.ball u).arcLink.arc '' Icc 0 1 := by
    rw [hwk, ← hjs x]
    exact (h.snd_mem_iff hw).symm
  have hjl (x : ConeManifold D) : ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
      (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) j.symm.toOpenPartialHomeomorph x e := by
    obtain ⟨e, he, -⟩ := hj (j.symm x) trivial
    have h2 := he.symm
    rw [show j.toOpenPartialHomeomorph (j.symm x) = x from j.apply_symm_apply x] at h2
    exact ⟨_, h2⟩
  have hne : Nonempty p.part :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.map fun y : S3 => j.symm ((0 : ℝ), y)
  have hd (s : P.Crossing → Fin 2) (y : (R.vertex (raise _ s)).Space) : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun z : Cover (𝓡 3) (R.vertex (raise _ s)).Space => χ s (R.homeo _ (proj z))) (lift y) :=
    ((χ s).contMDiff _).comp (lift y) (contMDiffAt_homeo R _ y)
  have hEd (s : P.Crossing → Fin 2) (y : (R.vertex (raise _ s)).Space) :
      χ s (R.homeo _ y) ∈ (X.ball u).arcLink.arc '' Icc 0 1 ↔ y ∈ R.homeo _ ⁻¹' w := by
    rw [hwk]
    exact h.apply_mem_iff hw s _
  have he₁' (t : ℝ) (y : (R.vertex (raise _ v)).Space) (ht : t < 0) :
      e₁.map (t, y) = (a + t, χ v (R.homeo _ y)) := he₁ (t, y) ht
  have he₀' (t : ℝ) (y : (R.vertex (raise _ u)).Space) (ht : 0 < t) :
      e₀.map (t, y) = (b + t, χ u (R.homeo _ y)) := he₀ (t, y) ht
  rw [h.setOf_mem_complement v hw] at hg₁
  rw [h.setOf_mem_complement u hw] at hg₀
  obtain ⟨φ, hφ, ⟨l, hl⟩, ⟨g, hg, hgc, l', hl'⟩, hφs⟩ := exists_isConjugation_slices
    (A := fun s : P.Crossing → Fin 2 => R.vertex (raise _ s))
    (π := fun x : p.part => (x.1 : ℝ × S3)) (c := fun s => R.homeo _)
    (d := fun s => (R.homeo _).trans (χ s).toHomeomorph) hd
    (Y := fun s => stillRegion Z.ball (embed (raise _ s))) (w := w) (O := O) (q := q)
    (Q := fun s => R.ground.liftSet w (R.homeo _))
    (r := fun s => R.ground.liftFrame f (R.vertex (raise _ s)).frame (R.homeo _)) hO
    (fun s => hq (embed (raise _ s))) (fun s => exists_agreesAlong_slice p Q hr.le _)
    (isMarking_pair X huv τ hD) (isMarked_pair X huv hψ τ hD hF) (fun s _ => hEd s)
    (exists_isPreconnected_late_pair X huv hψ τ hD) (j := j.symm) hjl hjw hπ (v := v) (u := u)
    (S₁ := S₁) (S₀ := S₀) (e₁ := e₁) (e₀ := e₀) hab he₁' he₀' hB₁ hB₀ hY₁ hY₀ hg₁ hg₀ hgc₁ hgc₀
  rw [compl_singularSet_union_pair X huv τ hD] at hφ
  rw [← h.setOf_mem_complement u hw] at hg hgc
  obtain ⟨g', hg', hgg⟩ := hE₀.exists_mem_gaugeGroup_of_isConjugation (fun y hy => by
      have h1 : proj y ∈ _ := (h.setOf_mem_complement u hw).le hy
      exact mem_regular_of_notMem_singularSet fun h2 => h1 (.inl h2))
    (R.vertex (raise _ u)).isLocallyDouble hg hgc
  refine ⟨φ, hφ, ⟨l, hl⟩, ⟨g', hg', l', fun t y ht hy => ?_⟩, fun s J hJ => ?_⟩
  · rw [hgg y hy]
    exact hl' t y ht
  · rw [h.setOf_mem_complement s hw]
    refine hφs s J fun t ht y => hJ _ ?_
    exact (iff_of_eq (congrArg (fun x : ConeManifold D => (x : ℝ × S3).1 ∈ J)
      (j.apply_symm_apply _))).2 ht

end FurtherProofs.SingularCube
