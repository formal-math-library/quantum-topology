/-
A surface with one end and the Euler characteristic of the plane.
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube
import Canon.Lemmas.Links2.Manifold.PuncturedTube
import Canon.Lemmas.Manifold.CapEnd
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.SmoothClassification

/-!
# A surface with one end

Let a connected oriented surface be compact but for one end, on which coordinates are given as on
the end of the plane.  Then it is a closed surface without a point.  If its Euler characteristic is
one, the coordinates extend to a parametrisation of the surface by the plane, up to a change near
the compact part.

## Main definitions

* `HandleCalculus.Gompf.turnOut`: the punctured plane as the end of the plane.

## Main results

* `HandleCalculus.Gompf.exists_closed_of_end`: the closed surface.
* `HandleCalculus.Gompf.exists_isOfType_of_end`: the type of the surface.
* `HandleCalculus.Gompf.exists_plane_parametrisation`: the parametrisation.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open HandleCalculus.Wall (squash squash_eq_zero_iff squash_zero norm_squash injective_squash
  isLocalDiffeomorph_squash)
open Published2.Links.PuncturedTube (isLocalDiffeomorphAt_inversion inversion_ne_zero)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- The map of the punctured plane onto the part of the plane outside the disc of radius `R` which
exchanges the ends. -/
def turnOut (R : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.inversion 0 1 (squash R⁻¹ w)

variable {R : ℝ}

/-- The norm of a point of the end. -/
theorem lt_norm_turnOut_iff (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ≠ 0) : r < ‖turnOut R w‖ ↔ (r ^ 2 - R ^ 2) * ‖w‖ ^ 2 < R ^ 2 := by
  have h1 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h2 : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h3 : ‖turnOut R w‖ = R * √(1 + ‖w‖ ^ 2) / ‖w‖ := by
    have h := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 2))
      (squash R⁻¹ w) 1
    rw [dist_zero_right, dist_zero_right, norm_squash (inv_pos.2 hR)] at h
    rw [turnOut, h]
    field_simp
  rw [h3, lt_div_iff₀ h1, ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  constructor <;> intro h <;> linarith

/-- The images are outside the disc. -/
theorem lt_norm_turnOut (hR : 0 < R) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    R < ‖turnOut R w‖ := by
  rw [lt_norm_turnOut_iff hR hR.le hw, sub_self, zero_mul]
  positivity

/-- The map is one to one. -/
theorem injective_turnOut (hR : 0 < R) : Injective (turnOut R) :=
  (EuclideanGeometry.inversion_injective _ one_ne_zero).comp (injective_squash (inv_pos.2 hR))

/-- All points outside the disc are images. -/
theorem exists_turnOut_eq (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)} (hx : R < ‖x‖) :
    ∃ w, w ≠ 0 ∧ turnOut R w = x := by
  have h1 : ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
    simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 2)) x 1
  obtain ⟨w, hw⟩ := exists_squash_eq (inv_pos.2 hR) (y := EuclideanGeometry.inversion 0 1 x)
    (by rwa [h1, inv_lt_inv₀ (hR.trans hx) hR])
  refine ⟨w, ?_, (congrArg _ hw).trans (EuclideanGeometry.inversion_inversion 0 one_ne_zero x)⟩
  rintro rfl
  exact inversion_ne_zero (norm_pos_iff.1 (hR.trans hx)) (hw.symm.trans (squash_zero _))

/-- The map is a local diffeomorphism off the origin. -/
theorem isLocalDiffeomorphAt_turnOut (hR : 0 < R) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (turnOut R) w :=
  (isLocalDiffeomorph_squash (inv_pos.2 hR) w).comp _ _
    (isLocalDiffeomorphAt_inversion fun h => hw ((squash_eq_zero_iff (inv_pos.2 hR)).1 h))

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]

/-- **A surface with one end is a closed surface without a point.** -/
theorem exists_closed_of_end (o : Manifold.Orientation (𝓡 2) F) {s : EuclideanSpace ℝ (Fin 2) → F}
    (hR : 0 < R) (hs : ∀ x, R < ‖x‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ s x)
    (hsi : InjOn s {x | R < ‖x‖}) (hcl : ∀ r, R < r → IsClosed (s '' {x | r ≤ ‖x‖}))
    (hc : ∀ r, R < r → IsCompact (s '' {x | r < ‖x‖})ᶜ) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) A)
      (_ : IsManifold (𝓡 2) ∞ A) (oA : Manifold.Orientation (𝓡 2) A)
      (i : EuclideanSpace ℝ (Fin 2) → A) (j : A → F) (g : ℕ),
      T2Space A ∧ Surface.IsOfType A g 0 0 ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i ∧ Injective i ∧
      (Manifold.Orientation.euclidean 2).Preserves oA i ∧
      (∀ z, z ≠ i 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j z) ∧ InjOn j {i 0}ᶜ ∧
      j '' {i 0}ᶜ = univ ∧ ∀ w, w ≠ 0 → j (i w) = s (turnOut R w) := by
  let κ : EuclideanSpace ℝ (Fin 2) → F := fun w => s (turnOut R w)
  have hκd : ∀ w, w ≠ 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ κ w := fun w hw =>
    (isLocalDiffeomorphAt_turnOut hR hw).comp _ _ (hs _ (lt_norm_turnOut hR hw))
  have hκi : InjOn κ {0}ᶜ := fun v hv w hw h =>
    injective_turnOut hR (hsi (lt_norm_turnOut hR hv) (lt_norm_turnOut hR hw) h)
  have h43 : R < 4 / 3 * R := by linarith
  obtain ⟨oE, hoE⟩ : ∃ oE : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ∀ x, x ≠ 0 → oE.PreservesAt o κ x := by
    have h0 : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank])
        0).isPreconnected
    rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
      h0 hκd with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, fun x hx => Manifold.Orientation.preservesAt_neg_left_iff.2 (h x hx)⟩
  obtain ⟨A, h1, h2, h3, i, j, h4, h5, h6, hid, hii, hjd, hji, hj, hκ, hor⟩ :=
    Manifold.exists_capped_orientation (W := ⊤) (κ := κ) (fun w => hκd w w.2) hκi
      (fun _ _ => trivial) (fun p hp => by
        have h : closure (κ '' (ball 0 1 \ {0})) ⊆ s '' {x | 4 / 3 * R ≤ ‖x‖} :=
          closure_minimal (by
            rintro _ ⟨w, hw, rfl⟩
            refine ⟨_, le_of_lt ((lt_norm_turnOut_iff hR (by positivity) hw.2).2 ?_), rfl⟩
            have h1 := pow_le_one₀ (n := 2) (norm_nonneg w) (mem_ball_zero_iff.1 hw.1).le
            nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.2 h1), sq_pos_of_pos hR]) (hcl _ h43)
        obtain ⟨x, hx, rfl⟩ := h hp.1
        obtain ⟨w, hw, rfl⟩ := exists_turnOut_eq hR (h43.trans_le hx)
        exact ⟨w, hw, rfl⟩) ((hc (2 * R) (by linarith)).of_isClosed_subset
          (isClosed_univ.sdiff (isOpen_iff_mem_nhds.2 (by
            rintro _ ⟨w, hw, rfl⟩
            rw [← (hκd w hw.2).map_nhds_eq']
            exact image_mem_map ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw))))
          fun p hp => by
            rintro ⟨x, hx, rfl⟩
            obtain ⟨w, hw, rfl⟩ := exists_turnOut_eq hR (by linarith [show 2 * R < ‖x‖ from hx])
            refine hp.2 ⟨w, ⟨mem_ball_zero_iff.2 (not_le.1 fun h => ?_), hw⟩, rfl⟩
            have h1 := (lt_norm_turnOut_iff hR (by positivity) hw).1 hx
            nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.2 (one_le_pow₀ (n := 2) h)),
              sq_pos_of_pos hR])
  have h6 : ConnectedSpace A := h6 isPreconnected_univ
  obtain ⟨oA, -, -⟩ := hor oE o hoE
  obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent oA (i 0)
  replace hg : Surface.IsOfType A g 0 0 := hg.of_homeomorph ((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ _)).trans (Homeomorph.Set.univ A))
  obtain ⟨oA', hoA'⟩ : ∃ oA' : Manifold.Orientation (𝓡 2) A,
      (Manifold.Orientation.euclidean 2).Preserves oA' i := by
    rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg oA (n := ∞) (by simp)
      isPreconnected_univ fun x _ => hid x with h | h
    · exact ⟨_, fun x => h x trivial⟩
    · exact ⟨_, fun x => h x trivial⟩
  exact ⟨A, h1, h2, h3, oA', i, j, g, h4, hg, hid, hii, hoA', fun z hz => hjd ⟨z, hz⟩, hji, hj, hκ⟩

/-- **The type of a surface with one end**, of its compact parts and of their interiors. -/
theorem exists_isOfType_of_end (o : Manifold.Orientation (𝓡 2) F)
    {s : EuclideanSpace ℝ (Fin 2) → F} (hR : 0 < R)
    (hs : ∀ x, R < ‖x‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ s x) (hsi : InjOn s {x | R < ‖x‖})
    (hcl : ∀ r, R < r → IsClosed (s '' {x | r ≤ ‖x‖}))
    (hc : ∀ r, R < r → IsCompact (s '' {x | r < ‖x‖})ᶜ) : ∃ g, ∀ r, R < r →
      Surface.IsOfType ↥(s '' {x | r < ‖x‖})ᶜ g 1 0 ∧
      Surface.IsOfType ↥(s '' {x | r ≤ ‖x‖})ᶜ g 0 1 := by
  obtain ⟨A, _, _, _, oA, i, j, g, _, hA, hid, hii, -, hjd, hji, hj, hκ⟩ :=
    exists_closed_of_end o hR hs hsi hcl hc
  have := hA.compactSpace
  refine ⟨g, fun r hr => ?_⟩
  have hr0 : 0 < r := hR.trans hr
  have hd : 0 < r ^ 2 - R ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hr hR.le two_ne_zero)
  let c : ℝ := R / √(r ^ 2 - R ^ 2)
  have hc0 : 0 < c := div_pos hR (Real.sqrt_pos.2 hd)
  have hc2 : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → (r < ‖turnOut R w‖ ↔ ‖w‖ < c) := fun w hw => by
    rw [lt_norm_turnOut_iff hR hr0.le hw, ← sq_lt_sq₀ (norm_nonneg _) hc0.le, div_pow,
      Real.sq_sqrt hd.le, lt_div_iff₀' hd]
  -- the closed surface without a disc
  let d : EuclideanSpace ℝ (Fin 2) → A := fun v => i (c • v)
  have hio : IsOpenEmbedding i := hid.isLocalHomeomorph.isOpenEmbedding_of_injective hii
  have hdo : IsOpenEmbedding d := hio.comp (Homeomorph.smulOfNeZero c hc0.ne').isOpenEmbedding
  have hd1 := hA.compl_image_ball hdo fun v => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) (d v), by simp⟩
  have hdb : ∀ w, i w ∈ d '' ball 0 1 ↔ ‖w‖ < c := fun w => by
    constructor
    · rintro ⟨v, hv, h⟩
      rw [← hii h, norm_smul, Real.norm_of_nonneg hc0.le]
      exact mul_lt_of_lt_one_right hc0 (mem_ball_zero_iff.1 hv)
    · intro hw
      refine ⟨c⁻¹ • w, mem_ball_zero_iff.2 ?_, congrArg i (smul_inv_smul₀ hc0.ne' w)⟩
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_lt_one₀ hc0]
  have h0 : ∀ z ∈ (d '' ball 0 1)ᶜ, z ≠ i 0 := by
    rintro z hz rfl
    exact hz ((hdb 0).2 (by rwa [norm_zero]))
  have himg : j '' (d '' ball 0 1)ᶜ = (s '' {x | r < ‖x‖})ᶜ := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
      obtain ⟨w, hw, rfl⟩ := exists_turnOut_eq hR (hr.trans hx)
      rw [← hκ w hw] at hxz
      rw [← hji (fun h => hw (hii h)) (h0 z hz) hxz] at hz
      exact hz ((hdb w).2 ((hc2 w hw).1 hx))
    · intro hp
      obtain ⟨z, hz, rfl⟩ := hj.superset (mem_univ p)
      refine ⟨z, ?_, rfl⟩
      rintro ⟨v, hv, rfl⟩
      have hv0 : c • v ≠ 0 := fun h => hz (congrArg i h)
      exact hp ⟨_, (hc2 _ hv0).2 ((hdb _).1 ⟨v, hv, rfl⟩), (hκ _ hv0).symm⟩
  have hK : CompactSpace ↥(d '' ball 0 1)ᶜ :=
    isCompact_iff_compactSpace.1 (hdo.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hjc : Continuous fun z : ↥(d '' ball 0 1)ᶜ => j z := continuous_iff_continuousAt.2 fun z =>
    (hjd z (h0 z z.2)).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
  have h1 : Surface.IsOfType ↥(s '' {x | r < ‖x‖})ᶜ g 1 0 := hd1.of_homeomorph
    ((hjc.isClosedEmbedding fun z z' h => Subtype.ext
      (hji (h0 z z.2) (h0 z' z'.2) h)).isEmbedding.toHomeomorph.trans
        (.setCongr ((image_eq_range _ _).symm.trans himg)))
  refine ⟨h1, h1.setOf_isPlanarAt.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage
    {z : ↥(s '' {x | r < ‖x‖})ᶜ | Surface.IsPlanarAt z}).trans (.setCongr ?_))⟩
  -- the interior of the compact part
  rw [Surface.image_isPlanarAt_eq_interior fun p _ =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p, by simp⟩, interior_compl]
  refine congrArg compl
    (Subset.antisymm (closure_minimal (image_mono fun x hx => ?_) (hcl r hr)) ?_)
  · exact le_of_lt (show r < ‖x‖ from hx)
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hr0.trans_le hx)
  have hcx : ContinuousAt (fun t : ℝ => s (t • x)) 1 := ContinuousAt.comp (g := s)
    (by rw [one_smul]; exact (hs x (hr.trans_le hx)).contMDiffAt.continuousAt)
    (continuous_id.smul continuous_const).continuousAt
  have h2 : Tendsto (fun t : ℝ => s (t • x)) (𝓝[>] 1) (𝓝 (s x)) := by
    simpa using hcx.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h2 (eventually_nhdsWithin_of_forall fun t ht => ⟨_, ?_, rfl⟩)
  rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt ht))]
  exact lt_of_le_of_lt hx (lt_mul_of_one_lt_left (norm_pos_iff.2 hx0) ht)

/-- **A plane is recognised by its end and its Euler characteristic.** -/
theorem exists_plane_parametrisation (o : Manifold.Orientation (𝓡 2) F)
    {s : EuclideanSpace ℝ (Fin 2) → F} (hR : 0 < R)
    (hs : ∀ x, R < ‖x‖ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ s x) (hsi : InjOn s {x | R < ‖x‖})
    (hcl : ∀ r, R < r → IsClosed (s '' {x | r ≤ ‖x‖}))
    (hc : ∀ r, R < r → IsCompact (s '' {x | r < ‖x‖})ᶜ) (hχ : eulerCharacteristic F = 1) :
    ∃ σ : EuclideanSpace ℝ (Fin 2) → F, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Bijective σ ∧
      ∀ x, 2 * R < ‖x‖ → σ x = s x := by
  obtain ⟨A, _, _, _, oA, i, j, g, _, hA, hid, hii, hio, hjd, hji, hj, hκ⟩ :=
    exists_closed_of_end o hR hs hsi hcl hc
  -- the closed surface is a sphere
  obtain rfl : g = 0 := by
    let f : {z : A // z ∉ ({i 0} : Finset A)} → F := fun z => j z
    have hf : ∀ z : {z : A // z ∉ ({i 0} : Finset A)}, (z : A) ≠ i 0 := fun z => by
      simpa using z.2
    have hfd : ∀ z, map f (𝓝 z) = 𝓝 (f z) := fun z => by
      have ho : IsOpen {z : A | z ∉ ({i 0} : Finset A)} :=
        ({i 0} : Finset A).finite_toSet.isClosed.isOpen_compl
      rw [← (hjd z (hf z)).map_nhds_eq', ← ho.isOpenEmbedding_subtypeVal.map_nhds_eq z, map_map]
      rfl
    let φ : {z : A // z ∉ ({i 0} : Finset A)} ≃ₜ F := (Equiv.ofBijective f
      ⟨fun x y h => Subtype.ext (hji (hf x) (hf y) h), fun p => by
        obtain ⟨z, hz, rfl⟩ := hj.symm.subset (mem_univ p)
        exact ⟨⟨z, by simpa using hz⟩, rfl⟩⟩).toHomeomorphOfContinuousOpen
      (continuous_iff_continuousAt.2 fun z => (hfd z).le)
      (isOpenMap_iff_nhds_le.2 fun z => (hfd z).ge)
    have h := Surface.IsOfType.eulerCharacteristic_eq_of_punctured (hA.compl_finset {i 0})
    rw [eulerCharacteristic_congr φ, hχ, Finset.card_singleton] at h
    lia
  let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let P : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w =>
    Manifold.sphereBall' v (squash R⁻¹ w)
  have hP : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ P := fun w =>
    (isLocalDiffeomorph_squash (inv_pos.2 hR) w).comp _ _
      (Manifold.isLocalDiffeomorph_sphereBall' v _)
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (Manifold.Orientation.euclidean 2).Preserves oS P := by
    rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg
      (Manifold.sphereOrientation 2) (n := ∞) (by simp) isPreconnected_univ fun x _ => hP x with
      h | h
    · exact ⟨_, fun x => h x trivial⟩
    · exact ⟨_, fun x => h x trivial⟩
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType oS oA
    (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)) hA
  obtain ⟨g, -, -, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected oS
    (i := P) (i' := fun w => e.symm (i w)) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) hP
    ((Manifold.injective_sphereBall' v).comp (injective_squash (inv_pos.2 hR))) hoS
    (fun _ => trivial) (fun w => (hid w).comp _ _ (e.symm.isLocalDiffeomorph _))
    (e.symm.injective.comp hii) (fun w => (he.diffeomorph_symm (i w)).comp (hio w)
      ((e.symm.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hid w).mdifferentiableAt (by simp))) fun _ => trivial
  have hgv : e (g v) = i 0 := by
    have h := hg 0 (mem_closedBall_self zero_le_one)
    simp only [P, squash_zero, Manifold.sphereBall'_zero] at h
    rw [h, e.apply_symm_apply]
  have hne : ∀ x : EuclideanSpace ℝ (Fin 2), e (g (Manifold.sphereBall v x)) ≠ i 0 := fun x h => by
    have h1 : Manifold.sphereBall v x ∈ ({v}ᶜ : Set _) :=
      (Manifold.range_sphereBall v).subset (mem_range_self x)
    exact h1 (g.injective (e.injective (h.trans hgv.symm)))
  refine ⟨fun x => j (e (g (Manifold.sphereBall v x))), fun x => ?_, ⟨fun x y h => ?_, fun p => ?_⟩,
    fun x hx => ?_⟩
  · exact (((Manifold.isLocalDiffeomorph_sphereBall v x).comp _ _ (g.isLocalDiffeomorph _)).comp _ _
      (e.isLocalDiffeomorph _)).comp _ _ (hjd _ (hne x))
  · exact Manifold.injective_sphereBall v (g.injective (e.injective (hji (hne x) (hne y) h)))
  · obtain ⟨z, hz, rfl⟩ := hj.symm.subset (mem_univ p)
    obtain ⟨x, hx⟩ := (Manifold.range_sphereBall (n := 2) v).symm.subset
      (show g.symm (e.symm z) ∈ ({v}ᶜ : Set _) from fun h => hz (by
        rw [mem_singleton_iff] at h
        rw [mem_singleton_iff, ← hgv, ← h, g.apply_symm_apply, e.apply_symm_apply]))
    refine ⟨x, ?_⟩
    dsimp only
    rw [hx, g.apply_symm_apply, e.apply_symm_apply]
  · obtain ⟨w, hw, rfl⟩ := exists_turnOut_eq hR (by linarith)
    have hw1 : ‖w‖ < 1 := not_le.1 fun h => by
      have h1 := (lt_norm_turnOut_iff hR (by positivity) hw).1 hx
      nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.2 (one_le_pow₀ (n := 2) h)),
        sq_pos_of_pos hR]
    have h1 := hg w (mem_closedBall_zero_iff.2 hw1.le)
    have h2 : Manifold.sphereBall v (turnOut R w) = P w := by
      rw [Manifold.sphereBall_eq_sphereBall'_inversion v (norm_pos_iff.1
        (hR.trans (lt_norm_turnOut hR hw)))]
      exact congrArg _ (EuclideanGeometry.inversion_inversion 0 one_ne_zero _)
    dsimp only at h1 ⊢
    rw [h2, h1, e.apply_symm_apply]
    exact hκ w hw

end HandleCalculus.Gompf
