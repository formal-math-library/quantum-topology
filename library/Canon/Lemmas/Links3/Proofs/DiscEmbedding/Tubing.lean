import Canon.Lemmas.DiscEmbedding.Dual.TubingCount
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Published3.DiscEmbedding.Tubing

/-!
# Tubing in the proofs

The proofs of the disc embedding theorem describe a disc that was tubed into a sphere along an arc
of another disc by `DiscEmbedding.IsTubing` and `DiscEmbedding.IsTubedDisc`. They keep the points of
the new disc that lie on the old disc, on the sphere and on the neck, but not the solid tube around
the arc. An official tubing has these properties, and a disc with them is officially a tubed disc if
its neck bounds a solid tube.

## Main results

* `Published3.Links.Tubing.isTubing`: an official tubing of smooth discs is a tubing of the proofs.
* `Published3.Links.Tubing.isTubedDisc`: its three parts.
* `Published3.Links.Tubing.isTubedDisc_of_solidTube`: a tubed disc of the proofs with a solid tube
  is an official one.
-/

noncomputable section

open DiscEmbedding Filter Function Manifold Metric Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.Tubing

/-! ### The parts of an official tubing -/

section Parts

variable {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
  {a f : C(A, M)} {c : C(B, M)} {k : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M)}
  (T : Tubing a c k f)
include T

/-- The disc that is cut out of the surface is embedded. -/
theorem injOn_disc : InjOn T.disc (closedBall 0 1) := fun z hz w hw h => by
  have h1 := T.apply_disc z hz
  rw [h, T.apply_disc w hw] at h1
  exact (congrArg Prod.fst (T.injOn_tube ⟨hw, by simp⟩ ⟨hz, by simp⟩ h1)).symm

/-- The surface meets the tube in its bottom. -/
theorem eq_disc {x : A} {p : ℂ × ℝ} (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
    (h : a x = T.tube p) : x = T.disc p.1 ∧ p.2 = 0 := by
  obtain ⟨z, hz, rfl⟩ := T.mem_disc x ⟨p, hp, h.symm⟩
  obtain rfl := T.injOn_tube ⟨hz, by simp⟩ hp ((T.apply_disc z hz).symm.trans h)
  exact ⟨rfl, rfl⟩

/-- The sphere meets the tube in its top. -/
theorem eq_cap {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) (h : k y = T.tube p) :
    y = T.cap p.1 ∧ p.2 = 1 := by
  obtain ⟨z, hz, rfl⟩ := T.mem_cap y ⟨p, hp, h.symm⟩
  obtain rfl := T.injOn_tube ⟨hz, by simp⟩ hp ((T.apply_cap z hz).symm.trans h)
  exact ⟨rfl, rfl⟩

/-- The surface that contains the arc meets the tube in its core. -/
theorem eq_arc {x : B} {p : ℂ × ℝ} (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
    (h : c x = T.tube p) : x = T.arc p.2 ∧ p.1 = 0 := by
  obtain ⟨t, ht, rfl⟩ := T.mem_arc x ⟨p, hp, h.symm⟩
  obtain rfl := T.injOn_tube ⟨by simp, ht⟩ hp ((T.apply_arc t ht).symm.trans h)
  exact ⟨rfl, rfl⟩

/-- On the outer half of the disc the new surface runs over the side of the tube. -/
theorem exists_side {z : ℂ} (h1 : ‖z‖ ≤ 1) (h2 : 1 / 2 ≤ ‖z‖) : ∃ u : ℂ, ‖u‖ = 1 ∧
    ∃ t ∈ Icc (0 : ℝ) 1, z = (1 - t / 2 : ℝ) * u ∧ f (T.disc z) = T.tube (u, t) := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (show ‖z‖ ≠ 0 by linarith)
  have hu : ‖z / ‖z‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
  have ht : 2 * (1 - ‖z‖) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h3 : z = (1 - 2 * (1 - ‖z‖) / 2 : ℝ) * (z / ‖z‖) := by
    rw [show 1 - 2 * (1 - ‖z‖) / 2 = ‖z‖ by ring, mul_div_cancel₀ _ h0]
  exact ⟨_, hu, _, ht, h3, (congrArg (fun w => f (T.disc w)) h3).trans (T.apply_side _ hu _ ht)⟩

/-- The rest of the sphere and the disc that is cut out have the same rim. -/
theorem rest_eq_cap {u : ℂ} (hu : ‖u‖ = 1) : T.rest u = T.cap u := by
  have hu' : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have h1 := T.apply_side u hu 1 (by simp)
  have h2 := T.apply_half u hu'
  rw [show ((1 - 1 / 2 : ℝ) : ℂ) * u = u / 2 by push_cast; ring, h2] at h1
  exact (eq_cap T ⟨hu', by simp⟩ h1).1

/-- The open disc of the sphere outside the disc that is cut out. -/
theorem image_rest_ball : T.rest '' ball 0 1 = (T.cap '' closedBall 0 1)ᶜ := by
  have h := T.image_rest
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩ ⟨w, hw, h1⟩
    have hz' := ball_subset_closedBall hz
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h2 | h2
    · exact h.subset (mem_image_of_mem _ hz') ⟨w, mem_ball_zero_iff.2 h2, h1⟩
    · rw [← rest_eq_cap T h2] at h1
      rw [← T.injOn_rest hw hz' h1, mem_ball_zero_iff] at hz
      exact hz.ne h2
  · intro hy
    obtain ⟨z, hz, rfl⟩ := h.superset fun hy' => hy (image_mono ball_subset_closedBall hy')
    exact ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 =>
      hy ⟨z, hz, (rest_eq_cap T h1).symm⟩), rfl⟩

end Parts

/-! ### An official tubing is one of the proofs -/

section Smooth

variable {ι : Type*} {B M : Type*} [TopologicalSpace B] [TopologicalSpace M] {f : ι → Plane → M}
  {g : ι → TwoSphere → M} {a c : ι} {f' : Plane → M} {A A' : C(closedBall (0 : Plane) 1, M)}
  {C : C(B, M)} {k : C(TwoSphere, M)}

/-- The solid tube of a tubing. -/
def solidTube (T : Tubing A C k A') : Set M := T.tube '' (closedBall 0 1 ×ˢ Icc 0 1)

/-- The disc that is cut out, in the plane. -/
def planeDisc (T : Tubing A C k A') (z : ℂ) : Plane := T.disc z

/-- The map from the inner half of the disc to the sphere. -/
def toSphere (T : Tubing A C k A') (w : Plane) : TwoSphere :=
  T.rest ((2 : ℝ) • invFunOn (planeDisc T) (closedBall 0 1) w)

/-- The disc that is cut out is embedded in the plane. -/
theorem injOn_planeDisc (T : Tubing A C k A') : InjOn (planeDisc T) (closedBall 0 1) :=
  fun _ hz _ hw h => injOn_disc T hz hw (Subtype.ext h)

/-- The map to the sphere in the coordinate of the disc. -/
theorem toSphere_planeDisc (T : Tubing A C k A') {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    toSphere T (planeDisc T z) = T.rest ((2 : ℝ) • z) :=
  congrArg (fun z => T.rest ((2 : ℝ) • z)) ((injOn_planeDisc T).leftInvOn_invFunOn hz)

/-- The neck is the side of the tube. -/
theorem exists_neck (T : Tubing A C k A') (hA' : ∀ x, A' x = f' x) {w : Plane}
    (hw : w ∈ planeDisc T '' closedBall 0 1 \ planeDisc T '' ball 0 (1 / 2)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1, w = planeDisc T ((1 - t / 2 : ℝ) * u) ∧
      f' w = T.tube (u, t) := by
  obtain ⟨⟨z, hz, rfl⟩, hw⟩ := hw
  obtain ⟨u, hu, t, ht, h1, h2⟩ := exists_side T (mem_closedBall_zero_iff.1 hz)
    (not_lt.1 fun h => hw ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
  exact ⟨u, hu, t, ht, congrArg _ h1, (hA' _).symm.trans h2⟩

/-- A disc of the family meets the tube in its bottom or in its core. -/
theorem eq_of_disc (T : Tubing A C k A') (hA : ∀ x, A x = f a x)
    (hdiscs : ∀ d, d ≠ a → ∀ w ∈ closedBall (0 : Plane) 1,
      ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1, f d w = T.tube p → p.1 = 0) {d : ι}
    {w : Plane} (hw : w ∈ closedBall (0 : Plane) 1) {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) (h : f d w = T.tube p) :
    (d, w) = (a, planeDisc T p.1) ∧ p.2 = 0 ∨ p.1 = 0 := by
  by_cases hda : d = a
  · subst hda
    obtain ⟨h1, h2⟩ := eq_disc T (x := ⟨w, hw⟩) hp ((hA _).trans h)
    exact .inl ⟨Prod.ext rfl (congrArg Subtype.val h1), h2⟩
  · exact .inr (hdiscs d hda w hw p hp h)

/-- **The parts of a tubing.** The new disc of an official tubing is a tubed disc of the proofs, if
the discs that are cut out and put in are smooth and the tube meets no sphere and the other discs
only in its core. -/
theorem isTubedDisc (T : Tubing A C k A') (hA : ∀ x, A x = f a x)
    (hA' : ∀ x, A' x = f' x) (hout : ∀ z ∉ closedBall (0 : Plane) 1, f' z = f a z)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeDisc T) z)
    (hr : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T.rest z)
    (hball : ∀ z ∈ closedBall (0 : ℂ) 1, planeDisc T z ∈ ball 0 1)
    (hdiscs : ∀ d, d ≠ a → ∀ w ∈ closedBall (0 : Plane) 1,
      ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1, f d w = T.tube p → p.1 = 0)
    (hspheres : ∀ b y, g b y ∉ solidTube T) :
    DiscEmbedding.IsTubedDisc f g k a f' (planeDisc T '' closedBall 0 1)
      (planeDisc T '' ball 0 (1 / 2)) (T.cap '' closedBall 0 1) (toSphere T) := by
  have hc : ContinuousOn (planeDisc T) (closedBall 0 1) :=
    continuous_subtype_val.comp_continuousOn T.continuousOn_disc
  have hcl : IsClosed (planeDisc T '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hc).isClosed
  have hhalf : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have htwo {z : ℂ} : z ∈ ball (0 : ℂ) (1 / 2) ↔ (2 : ℝ) • z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_two, lt_div_iff₀' two_pos]
  have hinner : IsOpen (planeDisc T '' ball 0 (1 / 2)) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    have h : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeDisc T) (ball 0 1) := fun z => hd z z.2
    exact h.isLocalHomeomorphOn.map_nhds_eq (hhalf hz) ▸ image_mem_map (isOpen_ball.mem_nhds hz)
  have htube {u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      (u, t) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨mem_closedBall_zero_iff.2 hu.le, ht⟩
  refine
    { isClosed := hcl
      subset_ball := image_subset_iff.2 hball
      eq_old := fun z hz => ?_
      isOpen := ?_
      isPreconnected := (convex_ball 0 (1 / 2)).isPreconnected.image _
        (hc.mono (hhalf.trans ball_subset_closedBall))
      inner_subset := image_mono (hhalf.trans ball_subset_closedBall)
      eq_sphere := ?_
      bijOn := ?_
      injOn := fun w hw w' hw' h => ?_
      neck_disc := fun w hw d v hv hd h => ?_
      neck_sphere := fun w hw y hy h => ?_
      neck_spheres := fun w hw b y h => ?_ }
  · refine eventually_of_mem (hcl.isOpen_compl.mem_nhds hz) fun w hw => ?_
    by_cases hwb : w ∈ closedBall (0 : Plane) 1
    · refine ((hA' ⟨w, hwb⟩).symm.trans (T.eq_of_notMem _ ?_)).trans (hA ⟨w, hwb⟩)
      rintro ⟨v, hv, h⟩
      exact hw ⟨v, ball_subset_closedBall hv, congrArg Subtype.val h⟩
    · exact hout w hwb
  · exact hinner
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨eventually_of_mem (hinner.mem_nhds ⟨z, hz, rfl⟩) ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      have h := T.apply_half ((2 : ℝ) • v) (ball_subset_closedBall (htwo.1 hv))
      rw [show (2 : ℝ) • v / 2 = v by rw [Complex.real_smul]; push_cast; ring] at h
      rw [comp_apply, toSphere_planeDisc T (ball_subset_closedBall (hhalf hv)), ← h]
      exact (hA' _).symm
    · have hz' := hd z (hhalf hz)
      have h0 : hz'.localInverse (planeDisc T z) = z :=
        hz'.localInverse_left_inv hz'.localInverse_mem_target
      have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => (2 : ℝ) • z :=
        (LinearEquiv.smulOfNeZero ℝ ℂ (2 : ℝ) two_ne_zero).toContinuousLinearEquiv.toDiffeomorph
          |>.isLocalDiffeomorph
      refine (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        hz'.localInverse_isLocalDiffeomorphAt (h2 _)) (hr _ ?_)).congr_of_eventuallyEq ?_
      · rw [comp_apply, h0]
        exact htwo.1 hz
      · filter_upwards [hz'.localInverse_eventuallyEq_right,
          hz'.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
            (isOpen_ball.mem_nhds (by rwa [h0] : _ ∈ ball (0 : ℂ) (1 / 2)))] with w hw hw'
        exact (congrArg (toSphere T) hw).symm.trans
          (toSphere_planeDisc T (ball_subset_closedBall (hhalf hw')))
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [toSphere_planeDisc T (ball_subset_closedBall (hhalf hz)), ← image_rest_ball]
      exact mem_image_of_mem _ (htwo.1 hz)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨v, hv, rfl⟩ h
      rw [toSphere_planeDisc T (ball_subset_closedBall (hhalf hz)),
        toSphere_planeDisc T (ball_subset_closedBall (hhalf hv))] at h
      exact congrArg _ (smul_right_injective ℂ two_ne_zero
        (T.injOn_rest (ball_subset_closedBall (htwo.1 hz)) (ball_subset_closedBall (htwo.1 hv)) h))
    · rw [← image_rest_ball]
      rintro _ ⟨z, hz, rfl⟩
      have hz' : (2⁻¹ : ℝ) • z ∈ ball (0 : ℂ) (1 / 2) :=
        htwo.2 (by rwa [smul_inv_smul₀ two_ne_zero])
      refine ⟨_, ⟨_, hz', rfl⟩, ?_⟩
      rw [toSphere_planeDisc T (ball_subset_closedBall (hhalf hz')), smul_inv_smul₀ two_ne_zero]
  · obtain ⟨u, hu, t, ht, h1, h2⟩ := exists_neck T hA' hw
    obtain ⟨u', hu', t', ht', h1', h2'⟩ := exists_neck T hA' hw'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      (T.injOn_tube (htube hu ht) (htube hu' ht') (h2.symm.trans (h.trans h2')))
    exact h1.trans h1'.symm
  · obtain ⟨u, hu, t, ht, -, h2⟩ := exists_neck T hA' hw
    rcases eq_of_disc T hA hdiscs hv (htube hu ht) (h.symm.trans h2) with ⟨h3, -⟩ | h3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact hd.resolve_left (not_not.2 rfl) ⟨u, (htube hu ht).1, rfl⟩
    · exact one_ne_zero (hu.symm.trans (norm_eq_zero.2 h3))
  · obtain ⟨u, hu, t, ht, -, h2⟩ := exists_neck T hA' hw
    exact hy ⟨u, (htube hu ht).1, (eq_cap T (htube hu ht) (h.symm.trans h2)).1.symm⟩
  · obtain ⟨u, hu, t, ht, -, h2⟩ := exists_neck T hA' hw
    exact hspheres b y ⟨(u, t), htube hu ht, h2.symm.trans h⟩

variable [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 4) M} {F : ι → Plane × Plane → M} {G : ι → TwoSphere × Plane → M}

/-- **An official tubing is one of the proofs.** The discs and spheres of the proofs are generic.
The tube of the official tubing starts at a double point of the discs `a` and `c` and ends at a
positive point of the disc `c` and the sphere, and it meets no further disc or sphere. -/
theorem isTubing {C : C(closedBall (0 : Plane) 1, M)} (T : Tubing A C k A')
    (family : IsTubeFamily f F g G) (discs : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (spheres : IsGenericFamilyOn (𝓡 2) g univ) (crossings : HasSimpleCrossings f g)
    (fresh : IsFreshSphere o f g k c)
    (hA : ∀ x, A x = f a x) (hC : ∀ x, C x = f c x) (hA' : ∀ x, A' x = f' x)
    (hout : ∀ z ∉ closedBall (0 : Plane) 1, f' z = f a z)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeDisc T) z)
    (hr : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T.rest z)
    (hf' : ∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) f' z)
    (hball : ∀ z ∈ closedBall (0 : ℂ) 1, planeDisc T z ∈ ball 0 1)
    (hdiscs : ∀ d, d ≠ a → d ≠ c → ∀ w ∈ closedBall (0 : Plane) 1, f d w ∉ solidTube T)
    (hspheres : ∀ b y, g b y ∉ solidTube T)
    (hpos : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f c) k
      (T.arc 1) (T.cap 0) = 1) :
    IsTubing o f F g G k a c (T.disc 0) (T.arc 0) (T.arc 1) (T.cap 0) f'
      (planeDisc T '' closedBall 0 1) (planeDisc T '' ball 0 (1 / 2)) (T.cap '' closedBall 0 1)
      (toSphere T) := by
  have h0 : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hbot {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
      (z, (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hz, by simp⟩
  have htop {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
      (z, (1 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hz, by simp⟩
  have hac : a ≠ c := by
    rintro rfl
    exact one_ne_zero (eq_disc T (htop h0) ((hA _).trans ((hC (T.arc 1)).symm.trans
      (T.apply_arc 1 (by simp))))).2
  have hcore : ∀ d, d ≠ a → ∀ w ∈ closedBall (0 : Plane) 1,
      ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1, f d w = T.tube p → p.1 = 0 :=
    fun d hda w hw p hp h => by_contra fun h1 => hdiscs d hda (fun hdc => h1 (by
      subst hdc
      exact (eq_arc T (x := ⟨w, hw⟩) hp ((hC _).trans h)).2)) w hw ⟨p, hp, h.symm⟩
  refine
    { family, discs, spheres, crossings, fresh
      parts := isTubedDisc T hA hA' hout hd hr hball hcore hspheres
      mdifferentiableAt := hf'
      mem_left := ⟨0, h0, rfl⟩
      mem_other := (T.arc 0).2
      ne := fun h => hac (congrArg Prod.fst h)
      double := ?_
      mem_sphere := ⟨0, h0, rfl⟩
      mem_end := (T.arc 1).2
      meeting := ?_
      positive := hpos
      only_left := ?_
      only_right := ?_ }
  · exact ((hA _).symm.trans (T.apply_disc 0 h0)).trans
      ((T.apply_arc 0 (by simp)).symm.trans (hC _))
  · exact (hC _).symm.trans ((T.apply_arc 1 (by simp)).trans (T.apply_cap 0 h0).symm)
  · rintro _ ⟨z, hz, rfl⟩ hz0
    have h1 : f a (planeDisc T z) = T.tube (z, 0) := (hA _).symm.trans (T.apply_disc z hz)
    rw [h1]
    refine ⟨fun d w hw h => ?_, fun b y h => ?_, fun y h => ?_⟩
    · exact (eq_of_disc T hA hcore hw (hbot hz) h).elim And.left
        fun h2 => absurd (congrArg (planeDisc T) h2) hz0
    · exact hspheres b y ⟨_, hbot hz, h.symm⟩
    · exact zero_ne_one (eq_cap T (hbot hz) h).2
  · rintro _ ⟨z, hz, rfl⟩ hz0
    rw [T.apply_cap z hz]
    refine ⟨fun d w hw h => ?_, fun b y h => ?_, fun y h => ?_⟩
    · exact (eq_of_disc T hA hcore hw (htop hz) h).elim (fun h2 => one_ne_zero h2.2)
        fun h2 => hz0 (congrArg T.cap h2)
    · exact hspheres b y ⟨_, htop hz, h.symm⟩
    · exact (eq_cap T (htop hz) h).1

end Smooth

/-! ### A tubed disc of the proofs is an official one -/

section Converse

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [T2Space M] {f : ι → Plane → M}
  {g : ι → TwoSphere → M} {a : ι} {f' : Plane → M} {A A' : C(closedBall (0 : Plane) 1, M)}
  {k : C(TwoSphere, M)} {β : ℂ → Plane} {cap : ℂ → TwoSphere} {j : Plane → TwoSphere}
  {tube : ℂ × ℝ → M}

/-- **A tubed disc of the proofs is an official one** if its neck is the side of an embedded solid
tube from the old disc to the sphere.  The changed part is the unit disc in a coordinate plane `β`,
and its part on the sphere is the open disc of half the radius. -/
theorem isTubedDisc_of_solidTube (hβ : IsOpenEmbedding β)
    (h : DiscEmbedding.IsTubedDisc f g k a f' (β '' closedBall 0 1) (β '' ball 0 (1 / 2))
      (cap '' closedBall 0 1) j)
    (hA : ∀ x, A x = f a x) (hA' : ∀ x, A' x = f' x)
    (hc : ContinuousOn tube (closedBall 0 1 ×ˢ Icc 0 1))
    (hi : InjOn tube (closedBall 0 1 ×ˢ Icc 0 1)) (hcap : ContinuousOn cap (closedBall 0 1))
    (hbot : ∀ z ∈ closedBall (0 : ℂ) 1, f a (β z) = tube (z, 0))
    (htop : ∀ z ∈ closedBall (0 : ℂ) 1, k (cap z) = tube (z, 1))
    (hside : ∀ u : ℂ, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) 1, f' (β ((1 - t / 2 : ℝ) * u)) = tube (u, t))
    (hold : ∀ x ∈ closedBall (0 : Plane) 1, f a x ∈ tube '' (closedBall 0 1 ×ˢ Icc 0 1) →
      x ∈ β '' closedBall 0 1)
    (hsphere : ∀ y, k y ∈ tube '' (closedBall 0 1 ×ˢ Icc 0 1) → y ∈ cap '' closedBall 0 1) :
    Published3.IsTubedDisc A k A' := by
  classical
  have : Nonempty TwoSphere := ⟨j 0⟩
  let disc (z : ℂ) : closedBall (0 : Plane) 1 :=
    if h : β z ∈ closedBall (0 : Plane) 1 then ⟨β z, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  have hball {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : β z ∈ ball (0 : Plane) 1 :=
    h.subset_ball ⟨z, hz, rfl⟩
  have hdisc {z : ℂ} (hz : β z ∈ closedBall (0 : Plane) 1) : (disc z : Plane) = β z := by
    simp only [disc, dif_pos hz]
  have hdisc' {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : A' (disc z) = f' (β z) := by
    rw [hA', hdisc (ball_subset_closedBall (hball hz))]
  have hcont {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ContinuousAt disc z :=
    IsInducing.subtypeVal.continuousAt_iff.2 <| hβ.continuous.continuousAt.congr <|
      eventually_of_mem (hβ.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (hball hz))) fun w hw => (hdisc (ball_subset_closedBall hw)).symm
  have hhalf {z : ℂ} : z / 2 ∈ ball (0 : ℂ) (1 / 2) ↔ z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_div, Complex.norm_ofNat,
      div_lt_div_iff_of_pos_right two_pos]
  have hhalf' {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : z / 2 ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hrim {u : ℂ} (hu : ‖u‖ = 1) : f' (β (u / 2)) = k (cap u) := by
    have h1 := hside u hu 1 (by simp)
    rw [show ((1 - 1 / 2 : ℝ) : ℂ) * u = u / 2 by push_cast; ring] at h1
    exact h1.trans (htop u (mem_closedBall_zero_iff.2 hu.le)).symm
  have hcapi : InjOn cap (closedBall 0 1) := fun z hz w hw h => by
    have h1 := (htop z hz).symm.trans ((congrArg k h).trans (htop w hw))
    exact congrArg Prod.fst (hi ⟨hz, by simp⟩ ⟨hw, by simp⟩ h1)
  have hk {y : TwoSphere} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hy : k y = k (cap z)) :
      y = cap z := by
    obtain ⟨w, hw, rfl⟩ := hsphere y ⟨(z, 1), ⟨hz, by simp⟩, ((hy.trans (htop z hz))).symm⟩
    have h1 := (htop w hw).symm.trans (hy.trans (htop z hz))
    exact congrArg cap (congrArg Prod.fst (hi ⟨hw, by simp⟩ ⟨hz, by simp⟩ h1))
  let rest (z : ℂ) : TwoSphere := if z ∈ ball (0 : ℂ) 1 then j (β (z / 2)) else cap z
  have hrest {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : rest z = j (β (z / 2)) := if_pos hz
  have hrest' {u : ℂ} (hu : ‖u‖ = 1) : rest u = cap u :=
    if_neg fun h => (mem_ball_zero_iff.1 h).ne hu
  have hcase {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : z ∈ ball (0 : ℂ) 1 ∨ ‖z‖ = 1 :=
    (mem_closedBall_zero_iff.1 hz).lt_or_eq.imp_left mem_ball_zero_iff.2
  have hnot {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : rest z ∉ cap '' closedBall 0 1 :=
    hrest hz ▸ (h.apply_inner ⟨_, hhalf.2 hz, rfl⟩).2
  have happly {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : A' (disc (z / 2)) = k (rest z) := by
    rw [hdisc' (hhalf' hz)]
    rcases hcase hz with hz' | hz'
    · rw [hrest hz']
      exact (h.apply_inner ⟨_, hhalf.2 hz', rfl⟩).1
    · rw [hrest' hz', hrim hz']
  refine ⟨⟨fun t => tube (0, t), hc.comp_continuous (by fun_prop) fun t => ⟨by simp, t.2⟩⟩, ⟨
    { tube, cap, disc, rest
      continuousOn_tube := hc
      injOn_tube := hi
      continuousOn_disc := fun z hz => (hcont hz).continuousWithinAt
      apply_disc := fun z hz => by
        rw [hA, hdisc (ball_subset_closedBall (hball hz)), hbot z hz]
      mem_disc := fun x hx => ?_
      continuousOn_cap := hcap
      apply_cap := htop
      mem_cap := hsphere
      arc := projIcc 0 1 zero_le_one
      continuousOn_arc := continuous_projIcc.continuousOn
      apply_arc := fun t ht => by rw [projIcc_of_mem _ ht]; rfl
      mem_arc := fun x _ => ⟨x, x.2, projIcc_val _ x⟩
      continuousOn_rest := fun z hz => ?_
      injOn_rest := fun z hz w hw hzw => ?_
      image_rest := ?_
      eq_of_notMem := fun x hx => ?_
      apply_side := fun u hu t ht => ?_
      apply_half := fun z => happly }⟩⟩
  · obtain ⟨z, hz, hzx⟩ := hold x x.2 (by rwa [← hA])
    exact ⟨z, hz, Subtype.ext ((hdisc (ball_subset_closedBall (hball hz))).trans hzx)⟩
  · rcases hcase hz with hz' | hz'
    · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ (eventually_of_mem
        (isOpen_ball.mem_nhds hz') fun w hw => (hrest hw).symm))
      exact ContinuousAt.comp (f := fun z : ℂ => β (z / 2))
        (h.eq_sphere _ ⟨_, hhalf.2 hz', rfl⟩).2.contMDiffAt.continuousAt
        (hβ.continuous.comp (continuous_id.div_const 2)).continuousAt
    · refine tendsto_nhds_of_unique_mapClusterPt fun y hy => ?_
      have h1 : Tendsto k (map rest (𝓝[closedBall 0 1] z)) (𝓝 (A' (disc (z / 2)))) := by
        rw [tendsto_map'_iff]
        refine Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun w => happly) ?_
        exact (ContinuousAt.comp (f := fun z : ℂ => z / 2) (A'.continuous.continuousAt.comp
          (hcont (hhalf' hz))) (continuous_id.div_const 2).continuousAt).continuousWithinAt
      have h2 := eq_of_nhds_neBot (ClusterPt.map hy k.continuous.continuousAt h1)
      rw [happly hz, hrest' hz'] at h2
      rw [hrest' hz']
      exact hk hz h2
  · rcases hcase hz with hz' | hz' <;> rcases hcase hw with hw' | hw'
    · rw [hrest hz', hrest hw'] at hzw
      exact (div_left_inj' two_ne_zero).1 (hβ.injective
        (h.bijOn.injOn ⟨_, hhalf.2 hz', rfl⟩ ⟨_, hhalf.2 hw', rfl⟩ hzw))
    · exact absurd ⟨w, hw, (hrest' hw').symm.trans hzw.symm⟩ (hnot hz')
    · exact absurd ⟨z, hz, (hrest' hz').symm.trans hzw⟩ (hnot hw')
    · exact hcapi hz hw ((hrest' hz').symm.trans (hzw.trans (hrest' hw')))
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      have hw' := ball_subset_closedBall hw
      rcases hcase hz with hz' | hz'
      · exact hnot hz' ⟨w, hw', hwz⟩
      · rw [← hcapi hw' hz (hwz.trans (hrest' hz'))] at hz'
        exact (mem_ball_zero_iff.1 hw).ne hz'
    · intro hy
      by_cases hy' : y ∈ cap '' closedBall 0 1
      · obtain ⟨z, hz, rfl⟩ := hy'
        have hz' := (hcase hz).resolve_left fun h => hy ⟨z, h, rfl⟩
        exact ⟨z, hz, hrest' hz'⟩
      · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h.bijOn.surjOn hy'
        have h2 : 2 * z ∈ ball (0 : ℂ) 1 := hhalf.1 (by rwa [mul_div_cancel_left₀ _ two_ne_zero])
        refine ⟨2 * z, ball_subset_closedBall h2, (hrest h2).trans ?_⟩
        rw [mul_div_cancel_left₀ _ two_ne_zero]
  · by_cases hxC : (x : Plane) ∈ β '' closedBall 0 1
    · obtain ⟨z, hz, hzx⟩ := hxC
      obtain rfl : disc z = x :=
        Subtype.ext ((hdisc (ball_subset_closedBall (hball hz))).trans hzx)
      have hz' : z ∈ closure (β ⁻¹' ball 0 1 ∩ (closedBall 0 1)ᶜ) :=
        (isOpen_ball.preimage hβ.continuous).inter_closure ⟨hball hz, by
          rw [closure_compl, interior_closedBall _ one_ne_zero]
          exact fun h => hx ⟨z, h, rfl⟩⟩
      refine closure_minimal ?_ (isClosed_eq A'.continuous A.continuous)
        (mem_closure_image (hcont hz) hz')
      rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      rw [mem_ofPred_eq, hA, hA', hdisc (ball_subset_closedBall hw)]
      exact (h.eq_old _ fun ⟨v, hv, hvw⟩ => hw' (hβ.injective hvw ▸ hv)).eq_of_nhds
    · rw [hA, hA']
      exact (h.eq_old _ hxC).eq_of_nhds
  · rw [hdisc' ?_, hside u hu t ht]
    rw [mem_closedBall_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]

end Converse

end Published3.Links.Tubing
