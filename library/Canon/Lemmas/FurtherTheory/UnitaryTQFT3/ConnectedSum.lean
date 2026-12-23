/-
The number of a connected sum in a unitary theory with a line at the two-sphere.
-/
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Bordism.UnitaryTQFT3.RegionNorm
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Manifold.Orientation.Sphere

/-!
# The number of a connected sum

Let the space of the two-sphere be a line.  Cutting a manifold along the boundary sphere of a
ball gives its number as the product of the norms of the two sides, the norm of a ball is the same
in every manifold, and the three-sphere is two balls.  So the numbers of a connected sum satisfy
`|Z(M # N)| |Z(S³)| = |Z(M)| |Z(N)|`.

## Main results

* `FurtherTheory.exists_hasRegionNorm_punctured`: a cut along the unit sphere of a punctured chart.
* `FurtherTheory.norm_closedValue_connectedSum`: the formula.
-/

open BordismB BordismB.ClosedOrientedManifold BordismB.ClosedGluingTheory Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- `ℝ³` has dimension `2 + 1`. -/
private theorem fact_finrank_three :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- `ℝ⁴` has dimension `3 + 1`. -/
private theorem fact_finrank_four :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_three fact_finrank_four

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {Z : ClosedGluingTheory} {M N : ClosedOrientedManifold 3}

/-- A map of the punctured space which carries the punctured ball and its outside into two closed
sets meeting only on the image of the sphere cuts the manifold into two sides, whose norms
multiply to the number. -/
theorem exists_hasRegionNorm_punctured
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := sphere (0 : E3) 1, orientation := Manifold.sphereOrientation 2 }) = 1)
    (c : E3 → M.carrier) (hc : ∀ x, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c x)
    (hinj : InjOn c {0}ᶜ) {P Q : Set M.carrier} (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : P ∪ Q = univ) (hcP : ∀ x, x ≠ 0 → (c x ∈ P ↔ ‖x‖ ≤ 1))
    (hcQ : ∀ x, x ≠ 0 → (c x ∈ Q ↔ 1 ≤ ‖x‖)) (hmeet : P ∩ Q ⊆ c '' sphere 0 1) :
    ∃ a b : ℝ, Z.HasRegionNorm M P a ∧ Z.HasRegionNorm M Q b ∧ ‖Z.closedValue M‖ = a * b := by
  let L : ClosedOrientedManifold 2 :=
    { carrier := sphere (0 : E3) 1, orientation := Manifold.sphereOrientation 2 }
  let β : ℝ × L.carrier → M.carrier := fun p => c (Manifold.radial p)
  have hne : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
      -1 < p.1 ∧ Manifold.radial p ≠ 0 ∧ ‖Manifold.radial p‖ = 1 + p.1 := fun p hp => by
    have h1 : -1 < p.1 := by linarith [(abs_lt.1 hp).1]
    have h2 := Manifold.norm_radial h1
    exact ⟨h1, fun e => by rw [e, norm_zero] at h2; linarith, h2⟩
  have hβ : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β p := fun p hp =>
    (Manifold.isLocalDiffeomorphAt_radial (hne p hp).1).comp (𝓡 3) M.carrier
      (hc _ (hne p hp).2.1)
  have hinjβ : InjOn β {p | |p.1| < 1 / 2} := by
    intro p hp q hq he
    have e : Manifold.radial p = Manifold.radial q := hinj (hne p hp).2.1 (hne q hq).2.1 he
    have e1 : p.1 = q.1 := by
      have h := congrArg norm e
      rw [(hne p hp).2.2, (hne q hq).2.2] at h
      linarith
    refine Prod.ext e1 (Subtype.ext ?_)
    rw [Manifold.radial, Manifold.radial, e1] at e
    exact smul_right_injective _ (ne_of_gt (by linarith [(hne q hq).1])) e
  have hsP : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → (β p ∈ P ↔ p.1 ≤ 0) := fun p hp => by
    rw [hcP _ (hne p hp).2.1, (hne p hp).2.2]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hsQ : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → (β p ∈ Q ↔ 0 ≤ p.1) := fun p hp => by
    rw [hcQ _ (hne p hp).2.1, (hne p hp).2.2]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hm : P ∩ Q ⊆ β '' {p | p.1 = 0} := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hmeet hy
    refine ⟨(0, ⟨x, hx⟩), rfl, congrArg c ?_⟩
    simp [Manifold.radial]
  have hU : IsPreconnected {p : ℝ × L.carrier | |p.1| < 1 / 2} := by
    have h : {p : ℝ × L.carrier | |p.1| < 1 / 2} = Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ univ := by
      ext p
      simp [abs_lt]
    have : PreconnectedSpace L.carrier :=
      isPreconnected_iff_preconnectedSpace.1
        (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one).isPreconnected
    rw [h]
    exact isPreconnected_Ioo.prod isPreconnected_univ
  rcases (Manifold.lineOrientation.prod L.orientation).forall_preservesAt_or_forall_neg
      M.orientation (f := β) (n := ∞) (by simp) hU hβ with ho | ho
  · obtain ⟨a, b, ha, hb, -, h⟩ :=
      exists_hasRegionNorm_of_cut (Z := Z) L β one_half_pos hβ hinjβ ho hP hQ hPQ hsP hsQ hm
    exact ⟨a, b, ha, hb, h hS2.le⟩
  · obtain ⟨a, b, ha, hb, -, h⟩ :=
      exists_hasRegionNorm_of_cut (Z := Z) (M := M.reverse) L β one_half_pos hβ hinjβ ho hP hQ
        hPQ hsP hsQ hm
    have hback : ∀ {R : Set M.carrier} {r : ℝ}, Z.HasRegionNorm M.reverse R r →
        Z.HasRegionNorm M R r := fun {R r} hR => by
      have h1 := hR.map (N := M) (φ := id)
        (fun x _ => (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph x)
        (Or.inr fun x _ => Manifold.Orientation.preservesAt_id _ x) (injOn_id _)
      exact (image_id R : id '' R = R) ▸ h1
    refine ⟨a, b, hback ha, hback hb, ?_⟩
    rw [← h hS2.le]
    exact HasRegionNorm.unique (hasRegionNorm_univ M)
      (hback (hasRegionNorm_univ M.reverse))

/-- An embedded space is open, and outside its unit ball lies a closed set. -/
theorem isClosed_compl_image_ball {i : E3 → M.carrier}
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) : IsClosed (i '' ball 0 1)ᶜ :=
  (hi.isOpenMap _ isOpen_ball).isClosed_compl

/-- A ball cuts a manifold into two regions whose norms multiply to the number. -/
theorem exists_hasRegionNorm_ball
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := sphere (0 : E3) 1, orientation := Manifold.sphereOrientation 2 }) = 1)
    (i : E3 → M.carrier) (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hinj : Injective i) :
    ∃ a b : ℝ, Z.HasRegionNorm M (i '' closedBall 0 1) a ∧
      Z.HasRegionNorm M (i '' ball 0 1)ᶜ b ∧ ‖Z.closedValue M‖ = a * b := by
  refine exists_hasRegionNorm_punctured hS2 i (fun x _ => hi x) hinj.injOn
    ((isCompact_closedBall _ _).image hi.contMDiff.continuous).isClosed
    (isClosed_compl_image_ball hi) ?_ (fun x _ => ?_) (fun x _ => ?_) ?_
  · refine eq_univ_of_forall fun y => ?_
    exact (em (y ∈ i '' ball 0 1)).imp (fun h => image_mono ball_subset_closedBall h) id
  · rw [hinj.mem_set_image, mem_closedBall_zero_iff]
  · rw [mem_compl_iff, hinj.mem_set_image, mem_ball_zero_iff, not_lt]
  · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    rw [mem_compl_iff, hinj.mem_set_image, mem_ball_zero_iff, not_lt] at hx'
    exact ⟨x, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx) hx'), rfl⟩

/-- The norm of a ball is the same in every manifold. -/
theorem hasRegionNorm_ball_unique {i : E3 → M.carrier} {k : E3 → N.carrier}
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hiinj : Injective i)
    (hk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ k) (hkinj : Injective k) {a : ℝ}
    (h : Z.HasRegionNorm M (i '' closedBall 0 1) a) :
    Z.HasRegionNorm N (k '' closedBall 0 1) a := by
  let φ : M.carrier → N.carrier := k ∘ invFun i
  have hinv : ∀ y, invFun i (i y) = y := leftInverse_invFun hiinj
  have hloc : ∀ x ∈ i '' closedBall 0 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x := by
    rintro _ ⟨y, -, rfl⟩
    have hnhds : range i ∈ nhds (i y) :=
      hi.isOpenMap.isOpen_range.mem_nhds (mem_range_self y)
    have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun i) (i y) := by
      refine Manifold.isLocalDiffeomorphAt_of_comp_left hiinj (hi _) ?_
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph (i y)) ?_
      filter_upwards [hnhds] with z hz
      exact (invFun_eq hz).symm
    exact hg.comp (𝓡 3) N.carrier (hk _)
  have hpre : IsPreconnected (i '' closedBall 0 1) :=
    (convex_closedBall _ _).isPreconnected.image _ hi.contMDiff.continuous.continuousOn
  have hinjφ : InjOn φ (i '' closedBall 0 1) := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ e
    simp only [φ, Function.comp_apply, hinv] at e
    rw [hkinj e]
  have := h.map (N := N) (φ := φ) hloc
    (M.orientation.forall_preservesAt_or_forall_neg N.orientation (n := ∞) (by simp) hpre hloc)
    hinjφ
  rwa [show φ '' (i '' closedBall 0 1) = k '' closedBall 0 1 by
    rw [image_image]
    exact image_congr fun y _ => congrArg k (hinv y)] at this

/-- The inversion in the unit sphere inverts norms. -/
theorem norm_inversion (x : E3) : ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [EuclideanGeometry.inversion_self]
  · rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow,
      one_div]

/-- The three-sphere is two balls, so its number is the square of the norm of a ball. -/
theorem norm_closedValue_sphere
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := sphere (0 : E3) 1, orientation := Manifold.sphereOrientation 2 }) = 1)
    (i : E3 → M.carrier) (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hinj : Injective i)
    {a : ℝ} (ha : Z.HasRegionNorm M (i '' closedBall 0 1) a) :
    ‖Z.closedValue
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }‖ = a * a := by
  let S : ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨v⟩ : Nonempty S.carrier := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let k : E3 → S.carrier := Manifold.sphereBall (n := 3) v
  let k' : E3 → S.carrier := Manifold.sphereBall' (n := 3) v
  have hk := Manifold.isLocalDiffeomorph_sphereBall (n := 3) v
  have hk' := Manifold.isLocalDiffeomorph_sphereBall' (n := 3) v
  have hkinj := Manifold.injective_sphereBall (n := 3) v
  have hk'inj := Manifold.injective_sphereBall' (n := 3) v
  obtain ⟨b, b', hb, hb', h⟩ := exists_hasRegionNorm_ball hS2 (M := S) k hk hkinj
  have hout : (k '' ball 0 1)ᶜ = k' '' closedBall 0 1 := by
    ext y
    constructor
    · intro hy
      rcases em (y ∈ range k) with ⟨x, rfl⟩ | hr
      · have h1 : 1 ≤ ‖x‖ := not_lt.1 fun h => hy ⟨x, mem_ball_zero_iff.2 h, rfl⟩
        have hx : x ≠ 0 := fun e => by simp [e] at h1; linarith
        refine ⟨EuclideanGeometry.inversion 0 1 x, mem_closedBall_zero_iff.2 ?_,
          (Manifold.sphereBall_eq_sphereBall'_inversion v hx).symm⟩
        rw [norm_inversion]
        exact inv_le_one_of_one_le₀ h1
      · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
        rw [show range k = {v}ᶜ from Manifold.range_sphereBall v, mem_compl_iff, not_not] at hr
        exact (Manifold.sphereBall'_zero v).trans hr.symm
    · rintro ⟨z, hz, rfl⟩ ⟨x, hx, e⟩
      rcases eq_or_ne x 0 with rfl | hx0
      · have h1 : k' z ∈ range k' := mem_range_self z
        rw [show range k' = {-v}ᶜ from Manifold.range_sphereBall' v] at h1
        exact h1 (e.symm.trans (Manifold.sphereBall_zero v))
      · have h1 : k x = k' (EuclideanGeometry.inversion 0 1 x) :=
          Manifold.sphereBall_eq_sphereBall'_inversion v hx0
        have h2 := congrArg norm (hk'inj (h1.symm.trans e))
        rw [norm_inversion] at h2
        have h3 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
        have h4 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
        have h5 : 1 < ‖x‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 hx0)).2 h4
        linarith
  rw [hout] at hb'
  change ‖Z.closedValue S‖ = a * a
  rw [h, HasRegionNorm.unique hb (hasRegionNorm_ball_unique hi hinj hk hkinj ha),
    HasRegionNorm.unique hb' (hasRegionNorm_ball_unique hi hinj hk' hk'inj ha)]

/-- **Connected sums.**  With a line at the two-sphere the moduli of the numbers of a connected
sum and of the three-sphere multiply to those of the two summands. -/
theorem norm_closedValue_connectedSum
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := sphere (0 : E3) 1, orientation := Manifold.sphereOrientation 2 }) = 1)
    {P : ClosedOrientedManifold 3}
    (hP : Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) :
    ‖Z.closedValue P‖ * ‖Z.closedValue
        { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
          orientation := Manifold.sphereOrientation 3 }‖ =
      ‖Z.closedValue M‖ * ‖Z.closedValue N‖ := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    Manifold3.isConnectedSum_iff_mapsInto.1 hP
  obtain ⟨a₁, b₁, ha₁, hb₁, hM⟩ := exists_hasRegionNorm_ball hS2 i₁ h1 h2
  obtain ⟨a₂, b₂, ha₂, hb₂, hN⟩ := exists_hasRegionNorm_ball hS2 i₂ h3 h4
  set A₁ := (i₁ '' ball 0 1)ᶜ
  set A₂ := (i₂ '' ball 0 1)ᶜ
  have hsub₁ : A₁ ⊆ {i₁ 0}ᶜ := fun m hm e => hm ⟨0, mem_ball_self one_pos, e.symm⟩
  have hsub₂ : A₂ ⊆ {i₂ 0}ᶜ := fun m hm e => hm ⟨0, mem_ball_self one_pos, e.symm⟩
  have hin₁ : ∀ x, x ≠ 0 → i₁ x ∈ ({i₁ 0}ᶜ : Set M.carrier) := fun x hx e => hx (h2 e)
  have hin₂ : ∀ x, x ≠ 0 → i₂ x ∈ ({i₂ 0}ᶜ : Set N.carrier) := fun x hx e => hx (h4 e)
  have hinv : ∀ x : E3, x ≠ 0 → EuclideanGeometry.inversion 0 1 x ≠ 0 := fun x hx e => by
    have h := congrArg norm e
    rw [norm_inversion, norm_zero, inv_eq_zero, norm_eq_zero] at h
    exact hx h
  have hback : ∀ z, z ≠ 0 → j₂ (i₂ z) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 z)) :=
      fun z hz => by
    rw [h14 _ (hinv z hz), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  -- which points of the chart lie on either side
  have hs₁ : ∀ x, x ≠ 0 → (j₁ (i₁ x) ∈ j₁ '' A₁ ↔ 1 ≤ ‖x‖) := fun x hx => by
    rw [h7.mem_image_iff hsub₁ (hin₁ x hx), mem_compl_iff, h2.mem_set_image, mem_ball_zero_iff,
      not_lt]
  have hs₂ : ∀ x, x ≠ 0 → (j₁ (i₁ x) ∈ j₂ '' A₂ ↔ ‖x‖ ≤ 1) := fun x hx => by
    rw [h14 x hx, h9.mem_image_iff hsub₂ (hin₂ _ (hinv x hx)), mem_compl_iff, h4.mem_set_image,
      mem_ball_zero_iff, not_lt, norm_inversion, one_le_inv₀ (norm_pos_iff.2 hx)]
  have hclosed₁ : IsClosed (j₁ '' A₁) :=
    ((isClosed_compl_image_ball h1).isCompact.image_of_continuousOn
      (h6.contMDiffOn.continuousOn.mono hsub₁)).isClosed
  have hclosed₂ : IsClosed (j₂ '' A₂) :=
    ((isClosed_compl_image_ball h3).isCompact.image_of_continuousOn
      (h8.contMDiffOn.continuousOn.mono hsub₂)).isClosed
  have hcover : j₂ '' A₂ ∪ j₁ '' A₁ = univ := by
    refine eq_univ_of_forall fun p => ?_
    have hp : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ := h12 ▸ mem_univ p
    rcases hp with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · by_cases hA : m ∈ A₁
      · exact Or.inr ⟨m, hA, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := not_not.1 hA
        have hx0 : x ≠ 0 := fun e => hm (by rw [e]; rfl)
        exact Or.inl ((hs₂ x hx0).2 (mem_ball_zero_iff.1 hx).le)
    · by_cases hA : m ∈ A₂
      · exact Or.inl ⟨m, hA, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := not_not.1 hA
        have hz0 : z ≠ 0 := fun e => hm (by rw [e]; rfl)
        rw [hback z hz0]
        refine Or.inr ((hs₁ _ (hinv z hz0)).2 ?_)
        rw [norm_inversion, one_le_inv₀ (norm_pos_iff.2 hz0)]
        exact (mem_ball_zero_iff.1 hz).le
  have hmeet : j₂ '' A₂ ∩ j₁ '' A₁ ⊆ (j₁ ∘ i₁) '' sphere 0 1 := by
    rintro p ⟨hp₂, hp₁⟩
    have hp : p ∈ j₁ '' (i₁ '' {0}ᶜ) :=
      h13 ▸ ⟨image_mono hsub₁ hp₁, image_mono hsub₂ hp₂⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp
    exact ⟨x, mem_sphere_zero_iff_norm.2 (le_antisymm ((hs₂ x hx).1 hp₂) ((hs₁ x hx).1 hp₁)), rfl⟩
  obtain ⟨b₂', b₁', hb₂', hb₁', hPv⟩ := exists_hasRegionNorm_punctured hS2 (j₁ ∘ i₁)
    (fun x hx => (h1 x).comp (𝓡 3) P.carrier (h6 ⟨i₁ x, hin₁ x hx⟩))
    (fun x hx y hy e => h2 (h7 (hin₁ x hx) (hin₁ y hy) e)) hclosed₂ hclosed₁ hcover hs₂ hs₁ hmeet
  have hm₁ : Z.HasRegionNorm P (j₁ '' A₁) b₁ :=
    hb₁.map (fun x hx => h6 ⟨x, hsub₁ hx⟩) (Or.inl fun x hx => h10 x (hsub₁ hx)) (h7.mono hsub₁)
  have hm₂ : Z.HasRegionNorm P (j₂ '' A₂) b₂ :=
    hb₂.map (fun x hx => h8 ⟨x, hsub₂ hx⟩) (Or.inl fun x hx => h11 x (hsub₂ hx)) (h9.mono hsub₂)
  rw [hPv, HasRegionNorm.unique hb₁' hm₁, HasRegionNorm.unique hb₂' hm₂, hM, hN,
    norm_closedValue_sphere hS2 i₁ h1 h2 ha₁]
  obtain rfl : a₂ = a₁ :=
    HasRegionNorm.unique ha₂ (hasRegionNorm_ball_unique h1 h2 h3 h4 ha₁)
  ring

end FurtherTheory
