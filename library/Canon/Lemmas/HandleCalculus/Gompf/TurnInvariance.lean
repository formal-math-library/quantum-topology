/-
Whether turns bound in a closed four-manifold depends on its oriented homeomorphism type only.
-/
import Canon.Lemmas.HandleCalculus.Gompf.NullFrames
import Canon.Lemmas.HandleCalculus.Gompf.OddSphere

/-!
# Turns bound exactly where spheres have odd square

A small circle in a connected closed four-manifold is swept round a sphere by an isotopy which
brings its tube back as itself or as its twist.  In the first case the sphere has even square, by
the action of the isotopy on the sum with `S² × S²`.  In the second one a turn bounds.  So a turn
bounds exactly if some sphere has odd square, and this is seen by homeomorphisms.

## Main results

* `HandleCalculus.Wall.turnBounds_of_isotopy_twist`: isotopies which twist a tube.
* `HandleCalculus.Wall.turnBounds_iff_hasOddSphere`: turns bound exactly for odd spheres.
* `HandleCalculus.Wall.turnBounds_of_homeomorph`: invariance under homeomorphisms.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector sphereChart toSphere coe_toSphere
  flipSphere coe_flipSphere negCoord_apply poleMap poleMap_zero retraction_coe)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z : ClosedFour} {T : CircleModel → Z.carrier}

/-- **Isotopies which twist a tube**: if an ambient isotopy carries the tube of a circle in a ball
to its twist near the core, a turn bounds. -/
theorem turnBounds_of_isotopy_twist [ConnectedSpace Z.carrier] (hT : IsCircleTube Z T)
    {i : EuclideanSpace ℝ (Fin 4) → Z.carrier} (hi : Z.IsBall i) (hTi : ∀ θ, T (0, θ) ∈ range i)
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z univ Φ) {r : ℝ}
    (hr : 0 < r) (h : ∀ p : CircleModel, ‖p.1‖ < r → Φ 1 (T p) = linearTube T axialTwist p)
    (x : Z.carrier) : TurnBounds univ x := by
  by_contra hx
  have := simplyConnectedSpace_range hi.1 hi.2.1
  obtain ⟨w, hw, hw0⟩ := exists_isTurnOdd_nullhomotopic (S := range i)
    (fun γ => ContinuousMap.Nullhomotopic.comp_right
      ⟨γ 1, homotopic_of_simplyConnected γ (.const _ (γ 1))⟩ _) hx
  have hTi' : ∀ θ, linearTube T axialTwist (0, θ) ∈ range i := fun θ => by
    simpa [linearTube] using hTi θ
  have hgerm : ∀ θ : Circle, (Φ 1 ∘ T) =ᶠ[𝓝 ((0 : EuclideanSpace ℝ (Fin 3)), θ)]
      linearTube T axialTwist := fun θ => by
    filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < r by simpa))] with p hp
    exact h p hp
  let γ := hT.frameLoop (B := univ) fun _ => mem_univ _
  have hend : ∀ θ, hΦ.moveFrames isOpen_univ Subset.rfl (1, γ θ) =
      hT.twist.frameLoop (B := univ) (fun _ => mem_univ _) θ := fun θ => by
    rw [← hT.twist.frameLoop_congr (hT.comp_isotopy hΦ 1) (fun _ => mem_univ _)
      (fun _ => mem_univ _) hgerm]
    exact hT.pushOn_frameLoop (hT.comp_isotopy hΦ 1) isOpen_univ (Φ 1).contMDiff
      (fun x _ => hΦ.preserves 1 x) (hΦ.mapsTo Subset.rfl 1) _ _ rfl θ
  have hhom : ((frameIncl Z.orientation (range i)).comp (hT.frameLoop hTi)).Homotopic
      ((frameIncl Z.orientation (range i)).comp (hT.twist.frameLoop hTi')) :=
    ⟨⟨⟨fun p => (hΦ.moveFrames isOpen_univ Subset.rfl ((p.1 : ℝ), γ p.2)).1,
        continuous_subtype_val.comp ((hΦ.moveFrames isOpen_univ Subset.rfl).continuous.comp
          (f := fun p : I × Circle => ((p.1 : ℝ), γ p.2)) (by fun_prop))⟩,
      fun θ => congrArg Subtype.val (hΦ.moveFrames_zero isOpen_univ Subset.rfl (γ θ)),
      fun θ => congrArg Subtype.val (hend θ)⟩⟩
  have hiff := (hw0 (hT.frameLoop hTi)).trans
    ((⟨fun ⟨y, hy⟩ => ⟨y, hhom.symm.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, hhom.trans hy⟩⟩ :
      _ ↔ _).trans (hw0 (hT.twist.frameLoop hTi')).symm)
  rw [hw.apply_frameLoop_twist hi.1.isOpenMap.isOpen_range hT hTi hTi'] at hiff
  generalize w _ = a at hiff
  revert a
  decide

/-- **Every sphere is swept by an isotopy**: from a disc of the core and a sphere an ambient isotopy
which at the time one fixes the core, sweeps the class of the sphere and carries the tube, near the
core, to itself or to its twist. -/
theorem IsCircleTube.exists_isotopy_return [PathConnectedSpace Z.carrier] (hT : IsCircleTube Z T)
    {D : C(R2, Z.carrier)} (hD : ∀ θ, D (circleVector θ) = T (0, θ)) (g : C(S2, Z.carrier)) :
    ∃ (Ψ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (r : ℝ), IsAmbientIsotopy Z univ Ψ ∧ 0 < r ∧
      (∃ h : ∀ v, ‖v‖ = 1 → D v = (⟨Ψ 1, (Ψ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D v,
        ∀ γ, push₂ (glueCaps D ((⟨Ψ 1, (Ψ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D) h) γ =
          push₂ g γ) ∧
      ((∀ p : CircleModel, ‖p.1‖ < r → Ψ 1 (T p) = T p) ∨
        ∀ p : CircleModel, ‖p.1‖ < r → Ψ 1 (T p) = linearTube T axialTwist p) := by
  obtain ⟨hc, hce⟩ := hT.isEmbeddedLoop_core
  obtain ⟨Φ, hΦ, hfix, hbd, hcl⟩ := exists_sweep_of_sphere hc hce hD g
  obtain ⟨Ψ, r, hΨ, hr, hrel, hend⟩ := hT.exists_selfMap hΦ hfix
  have hfix' : ∀ θ, Ψ 1 (T (0, θ)) = T (0, θ) := fun θ => by
    obtain ⟨H⟩ := hrel
    have hmem : T ((0 : EuclideanSpace ℝ (Fin 3)), θ) ∈ circleCore T := ⟨_, rfl, rfl⟩
    exact ((H.eq_fst 1 hmem).symm.trans (H.apply_one _)).symm.trans (hfix θ)
  have hK : ∀ v, ‖v‖ = 1 → D v ∈ circleCore T := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, (hD θ).symm⟩
  have hbd' : ∀ v, ‖v‖ = 1 →
      D v = (⟨Ψ 1, (Ψ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D v := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    show _ = Ψ 1 (D (circleVector θ))
    rw [hD, hfix']
  refine ⟨Ψ, r, hΨ, hr, ⟨hbd', fun γ => ?_⟩, ?_⟩
  · rw [← hcl γ, push₂_glueCaps_homotopicRel hrel hK hbd hbd']
  · refine hend.imp (fun h p hp => ?_) fun h p hp => ?_
    all_goals
      obtain ⟨x, hx⟩ := exists_squash_eq hr hp
      have e := h (x, p.2)
      simp only [thinCircle, hx] at e
      exact e

variable {W S : ClosedFour} {F : SphereModel → W.carrier} {h : Z.carrier → W.carrier}

/-- **A fixed tube sweeps even classes**: if a positive diffeomorphism of the surgery fixes the
sphere tube, a disc of a parallel of the circle and its image make a sphere of even square. -/
theorem IsExchange.even_sweep (e : IsExchange Z W T F h)
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)} (hQ : IsHomologyIntersectionForm W.orientation Q)
    (φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier) (hφ : W.orientation.Preserves W.orientation φ)
    (hφF : ∀ q, φ (F q) = F q) (s : S2) {D : C(R2, W.carrier)} {D₀ : R2 → Z.carrier}
    (hD : ∀ v, D v = h (D₀ v))
    (hDs : ∀ θ, D₀ (circleVector θ) = T ((s : EuclideanSpace ℝ (Fin 3)), θ)) (γ : H₂ S2) :
    ∃ hbd : ∀ v, ‖v‖ = 1 → D v = ((⟨φ, φ.continuous⟩ : C(W.carrier, W.carrier)).comp D) v,
      Even (Q (push₂ (glueCaps D ((⟨φ, φ.continuous⟩ : C(W.carrier, W.carrier)).comp D) hbd) γ)
        (push₂ (glueCaps D ((⟨φ, φ.continuous⟩ : C(W.carrier, W.carrier)).comp D) hbd) γ)) := by
  let Φ : C(W.carrier, W.carrier) := ⟨φ, φ.continuous⟩
  let A := e.sphereTube.fibre s
  have hA : ∀ v, ‖v‖ = 1 → A v = D v := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    rw [hD, hDs, e.map_tube _ (ne_zero_of_mem_unit_sphere s) θ,
      Manifold.CircleSurgery.retraction_coe, norm_eq_of_mem_sphere, one_smul]
    rfl
  have hbd : ∀ v, ‖v‖ = 1 → D v = Φ.comp D v := fun v hv => by
    rw [ContinuousMap.comp_apply, ← hA v hv]
    exact (hφF _).symm
  set x₁ := push₂ (glueCaps A D hA) γ
  set d := push₂ (glueCaps D (Φ.comp D) hbd) γ
  have hdisp : push₂ Φ x₁ = x₁ + d := by
    rw [push₂_glueCaps_add hA hbd γ, push₂_comp]
    refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p => ?_)) γ
    show φ (if _ then _ else _) = if _ then _ else _
    split_ifs
    exacts [hφF _, rfl]
  have key := hQ.apply_map_diffeomorph hQ φ hφ x₁ x₁
  refine ⟨hbd, -Q x₁ d, ?_⟩
  have key' : Q (x₁ + d) (x₁ + d) = Q x₁ x₁ := hdisp ▸ key
  simp only [map_add, LinearMap.add_apply, form_symm hQ d x₁] at key'
  linarith

/-- **The collapse undoes the gluing.**  A map which is injective off a set in a ball and the gluing
map outside the ball is, followed by the collapse, homotopic to the inclusion. -/
theorem homotopic_collapse {b : EuclideanSpace ℝ (Fin 4) → Z.carrier} (hb : IsOpenEmbedding b)
    {c : C(W.carrier, Z.carrier)} {j : Z.carrier → W.carrier}
    (ho : ∀ x, x ∉ b '' closedBall 0 2 → c (j x) = x)
    (hp : ∀ z, c z ∉ b '' closedBall 0 2 → z = j (c z)) {K : Set Z.carrier}
    (hK : K ⊆ b '' closedBall 0 2) {k : C(↥Kᶜ, W.carrier)} (hk : Injective k)
    (hkj : ∀ x : ↥Kᶜ, x.1 ∉ b '' closedBall 0 2 → k x = j x) :
    (c.comp k).Homotopic (inclOf Kᶜ) := by
  classical
  have hr : ∀ x : ↥Kᶜ, x.1 ∈ b '' closedBall 0 3 → c (k x) ∈ range b := fun x hx => by
    by_cases hx2 : x.1 ∈ b '' closedBall 0 2
    · by_contra hcx
      have hcx' : c (k x) ∉ b '' closedBall 0 2 := fun h => hcx (image_subset_range _ _ h)
      have he := hk ((hp _ hcx').trans (hkj ⟨c (k x), fun h => hcx' (hK h)⟩ hcx').symm)
      exact hcx' (by rwa [he] at hx2)
    · rw [hkj x hx2, ho _ hx2]
      exact image_subset_range _ _ hx
  let q := (hb.toOpenPartialHomeomorph b).symm
  have hq : ContinuousOn q (range b) := by
    simpa using (hb.toOpenPartialHomeomorph b).continuousOn_symm
  have hbq : ∀ z ∈ range b, b (q z) = z := fun z hz =>
    (hb.toOpenPartialHomeomorph b).right_inv (by simpa using hz)
  let C : Set (I × ↥Kᶜ) := {x | x.2.1 ∈ b '' closedBall 0 3}
  have hC : IsClosed C := ((isCompact_closedBall 0 3).image hb.continuous).isClosed.preimage
    (continuous_subtype_val.comp continuous_snd)
  refine ⟨⟨⟨fun x => if x ∈ C then b ((1 - (x.1 : ℝ)) • q (c (k x.2)) + (x.1 : ℝ) • q x.2) else x.2,
    continuous_if (fun x hx => ?_) ?_ (by fun_prop)⟩, fun x => ?_, fun x => ?_⟩⟩
  · have hxC : x ∈ C := hC.frontier_subset hx
    have hx2 : x.2.1 ∉ b '' closedBall 0 2 := fun h => hx.2 <| mem_interior.2
      ⟨{y | y.2.1 ∈ b '' ball 0 3}, fun y hy => image_mono ball_subset_closedBall hy,
        (hb.isOpenMap _ isOpen_ball).preimage (continuous_subtype_val.comp continuous_snd),
        image_mono (closedBall_subset_ball (by norm_num)) h⟩
    rw [hkj _ hx2, ho _ hx2, ← add_smul, sub_add_cancel, one_smul]
    exact hbq _ (image_subset_range _ _ hxC)
  · rw [show closure {x | x ∈ C} = C from hC.closure_eq]
    have h1 : ContinuousOn (fun x : I × ↥Kᶜ => q (c (k x.2))) C :=
      hq.comp (by fun_prop) fun x hx => hr x.2 hx
    have h2 : ContinuousOn (fun x : I × ↥Kᶜ => q x.2) C :=
      hq.comp (by fun_prop) fun x hx => image_subset_range _ _ hx
    have ht : Continuous fun x : I × ↥Kᶜ => (x.1 : ℝ) := by fun_prop
    exact hb.continuous.comp_continuousOn
      (((continuous_const.sub ht).continuousOn.smul h1).add (ht.continuousOn.smul h2))
  · show (if _ then _ else _) = c (k x)
    split_ifs with hx
    · simpa using hbq _ (hr x hx)
    · have hx2 : x.1 ∉ b '' closedBall 0 2 := fun h =>
        hx (image_mono (closedBall_subset_closedBall (by norm_num)) h)
      rw [hkj _ hx2, ho _ hx2]
  · show (if _ then _ else _) = x.1
    split_ifs with hx
    · simpa using hbq _ (image_subset_range _ _ hx)
    · rfl

/-- **A disc of the parallel circle** off the core, if the sphere of the exchange is a standard one
of the summand `S² × S²`: a disc of the other factor. -/
theorem IsExchange.exists_parallelDisc (ex : IsExchange Z W T F h)
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {i₁ : EuclideanSpace ℝ (Fin 4) → Z.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier}
    {j₁ : Z.carrier → W.carrier} {j₂ : S.carrier → W.carrier}
    (hd : BordismB.IsSumData o S Z W i₁ i₂ j₁ j₂)
    (e : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2) (hpole : e (i₂ 0) = poleMap 0)
    (hF : ∀ q, F q = j₂ (e.symm (sphereChart q))) :
    ∃ D : C(R2, Z.carrier), (∀ v, D v ∉ circleCore T) ∧
      ∀ θ, D (circleVector θ) = T (twistPole, θ) := by
  have hn := isNeck_of_sumData hd
  have hc2 : ((e (i₂ 0)).2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    rw [hpole]
    have h0 := CircleSurgery.toSphere_toPlane (v := (poleMap 0).2)
      (CircleSurgery.modelMap_mem (z := 0) (CircleSurgery.axisCoord_ne_zero (by simp))).1
    rw [poleMap_zero.2] at h0
    rw [← h0, coe_toSphere]
    simp
  -- the core avoids the centre of the sum
  let l : S2 := flipSphere 2 (toSphere 0)
  have hl : (l : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by
    simp [l, coe_flipSphere, negCoord_apply, coe_toSphere]
  have hg : ∀ s, e.symm (s, l) ∈ ({i₂ 0}ᶜ : Set S.carrier) := fun s hs' => by
    have h1 := congrArg (fun y => ((e y).2 : EuclideanSpace ℝ (Fin 3)) 2) (mem_singleton_iff.1 hs')
    simp [hc2, hl] at h1
    norm_num at h1
  obtain ⟨ρ, hρ⟩ := ex.exists_complementHomeomorph
  let s₀ : S2 := ⟨twistPole, by simp [twistPole]⟩
  let k : R2 → R2 := fun v => (max 1 ‖v‖)⁻¹ • v
  have hk : Continuous k :=
    ((continuous_const.max continuous_norm).inv₀ fun v =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id
  have hk1 : ∀ v, ‖k v‖ ≤ 1 := fun v => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
      inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hup : ∀ v, 0 ≤ (toSphere (k v) : EuclideanSpace ℝ (Fin 3)) 2 := fun v => by
    simp only [coe_toSphere]
    have := hk1 v
    simp
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    nlinarith [norm_nonneg (k v)]
  have htoS : Continuous fun v => (toSphere (k v) : S2) := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun v => (toSphere (k v) : EuclideanSpace ℝ (Fin 3))
    simp only [coe_toSphere]
    refine ((continuous_const.add (hk.norm.pow 2)).inv₀ fun v =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖k v‖)).ne').smul ?_
    fun_prop
  let d : C(R2, S.carrier) := ⟨fun v => e.symm (s₀, toSphere (k v)),
    e.symm.continuous.comp (continuous_const.prodMk htoS)⟩
  have hd0 : ∀ v, d v ∈ ({i₂ 0}ᶜ : Set S.carrier) := fun v hv => by
    have h1 := congrArg (fun y => ((e y).1 : EuclideanSpace ℝ (Fin 3)) 0) (mem_singleton_iff.1 hv)
    simp [d, hpole, poleMap_zero.1, s₀, twistPole] at h1
  have hdc : ∀ v, j₂ (d v) ∈ (sphereCore F)ᶜ := by
    rintro v ⟨⟨s, q⟩, rfl : q = 0, hq⟩
    rw [hF] at hq
    have h1 := congrArg (fun y => ((e y).2 : EuclideanSpace ℝ (Fin 3)) 2)
      (hd.injOn₂ (hg s) (hd0 v) hq)
    simp only [d, ContinuousMap.coe_mk, e.apply_symm_apply] at h1
    have h2 := hup v
    rw [← h1] at h2
    exact absurd (h2.trans_eq hl) (by norm_num)
  let d' : C(R2, ↥(sphereCore F)ᶜ) :=
    ⟨fun v => ⟨j₂ (d v), hdc v⟩, (hn.symm.glueLeft.continuous.comp
      (d.continuous.subtype_mk hd0)).subtype_mk _⟩
  refine ⟨(inclOf (circleCore T)ᶜ).comp
    ((ρ.symm : C(↥(sphereCore F)ᶜ, ↥(circleCore T)ᶜ)).comp d'), fun v => (ρ.symm (d' v)).2,
    fun θ => ?_⟩
  have hnc : T (twistPole, θ) ∉ circleCore T := fun hc =>
    ne_zero_of_mem_unit_sphere s₀ (ex.circleTube.mem_core_iff.1 hc)
  refine congrArg Subtype.val (show ρ.symm (d' (circleVector θ)) = ⟨_, hnc⟩ from
    ρ.symm_apply_eq.2 (Subtype.ext ?_))
  rw [hρ]
  show j₂ (d (circleVector θ)) = h (T (twistPole, θ))
  rw [show (twistPole, θ) = (((s₀ : S2) : EuclideanSpace ℝ (Fin 3)), θ) from rfl,
    ex.map_tube _ (ne_zero_of_mem_unit_sphere s₀) θ, retraction_coe, norm_eq_of_mem_sphere,
    one_smul, hF]
  refine congrArg j₂ (congrArg (fun y => e.symm (s₀, y)) (Subtype.ext ?_))
  have hk' : k (circleVector θ) = circleVector θ := by simp [k, norm_circleVector]
  ext i
  rw [hk', coe_flipSphere, negCoord_apply, coe_toSphere]
  fin_cases i <;> simp [norm_circleVector]

/-- **Spheres of odd square give turns**: in a connected manifold with a sphere of odd square a turn
bounds. -/
theorem turnBounds_of_hasOddSphere [ConnectedSpace Z.carrier] (hodd : HasOddSphere Z)
    (x : Z.carrier) : TurnBounds univ x := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  obtain ⟨Q, γ, g, hQ, hg⟩ := hodd
  obtain ⟨W, S, ψ, hψ, hs⟩ := BordismB.exists_isSphereProductSum Z (isInteriorPoint x)
  obtain ⟨b₁, b₂, c₁, c₂, hb⟩ := hs.exists_euclidean
  obtain ⟨T, F, h, hT, hF, hloc, hinj, him, htube, -, -, o, i₁, i₂, j₁, j₂, e, hd, hpole, hFP, -, -,
    hout, hTb⟩ := hb.exists_surgeryMap_supported ψ
  have ex : IsExchange Z W T F h :=
    ⟨⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hloc z hz).1,
      fun z hz => (hloc z hz).2, hinj, him, htube⟩
  obtain ⟨D, hD, hDb⟩ := ex.exists_parallelDisc hd e hpole hFP
  obtain ⟨A, hA, hA'⟩ := ex.circleTube.exists_collarDiscs hD hDb
  let A₀ : C(R2, Z.carrier) := A.comp ⟨fun v => (0, v), by fun_prop⟩
  have hA₀ : ∀ θ, A₀ (circleVector θ) = T (0, θ) := fun θ => by
    show A (0, circleVector θ) = _
    simp [hA]
  obtain ⟨Ψ, r, hΨ, hr, ⟨hΨD, hΨc⟩, hfix | htw⟩ := ex.circleTube.exists_isotopy_return hA₀ g
  swap
  · exact turnBounds_of_isotopy_twist ex.circleTube hb.isBall
      (fun θ => image_subset_range _ _ (hTb θ)) hΨ hr htw x
  exfalso
  -- the isotopy ends with a diffeomorphism of the surgery
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  have hpole' : ‖twistPole‖ = 1 := by simp [twistPole]
  let t₀ : I := ⟨ρ / √2, div_nonneg hρ.le (Real.sqrt_nonneg _),
    (div_le_one (by positivity)).2 ((min_le_right _ _).trans Real.one_lt_sqrt_two.le)⟩
  have ht₀ : (t₀ : ℝ) ≠ 0 := (div_pos hρ (by positivity)).ne'
  have ht₀r : (t₀ : ℝ) < r :=
    (div_lt_self hρ Real.one_lt_sqrt_two).trans_le (min_le_left _ _)
  have hsq : squash ρ twistPole = (t₀ : ℝ) • twistPole := by
    simp [squash, hpole', t₀]
    norm_num
  have hGcore : ∀ z ∉ circleCore T, Ψ 1 z ∉ circleCore T := by
    rintro z hz ⟨⟨a, θ⟩, rfl : a = 0, hpz⟩
    exact hz ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl,
      (Ψ 1).injective ((hfix _ (by simpa using hr)).trans hpz)⟩
  have hGfix : ∀ p, Ψ 1 (thinCircle ρ T p) = thinCircle ρ T p := fun p =>
    hfix (squash ρ p.1, p.2) ((norm_squash_lt hρ _).trans_le (min_le_left _ _))
  have e₁ := ex.thin hρ
  have e₂ : IsExchange Z W (thinCircle ρ T) (thinSphere ρ F) (h ∘ Ψ 1) := by
    have e' := e₁.map_source (Ψ 1).symm (hΨ.preserves 1).diffeomorph_symm
    rwa [show (Ψ 1).symm ∘ thinCircle ρ T = thinCircle ρ T from
      funext fun p => by rw [comp_apply, ← hGfix p, (Ψ 1).symm_apply_apply, hGfix]] at e'
  obtain ⟨φ, hφ, hφF, hφh⟩ := e₁.exists_diffeomorph_target e₂
  rw [circleCore_thinCircle T hρ] at hφh
  -- the sphere of the disc and its image, off the core
  have hB : ∀ v, ‖v‖ = 1 → A (t₀, v) = Ψ 1 (A (t₀, v)) := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    rw [hA, hfix]
    rwa [norm_smul, hpole', mul_one, Real.norm_of_nonneg t₀.2.1]
  obtain ⟨τ, hτ⟩ := ex.exists_complementHomeomorph
  let k : C(↥(circleCore T)ᶜ, W.carrier) :=
    (inclOf (sphereCore F)ᶜ).comp (τ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ))
  let E : C(R2, ↥(circleCore T)ᶜ) := ⟨fun v => ⟨A (t₀, v), hA' t₀ ht₀ v⟩, by fun_prop⟩
  let E' : C(R2, ↥(circleCore T)ᶜ) := ⟨fun v => ⟨Ψ 1 (A (t₀, v)), hGcore _ (hA' t₀ ht₀ v)⟩,
    ((Ψ 1).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hE : ∀ v, ‖v‖ = 1 → E v = E' v := fun v hv => Subtype.ext (hB v hv)
  obtain ⟨R, hR, -⟩ := existsUnique_form W.orientation
  obtain ⟨hbd, hev⟩ := e₁.even_sweep hR φ hφ hφF ⟨twistPole, by simp [hpole']⟩ (D := k.comp E)
    (D₀ := fun v => A (t₀, v)) (fun v => hτ _)
    (fun θ => by rw [hA]; exact congrArg (fun a => T (a, θ)) hsq.symm) γ
  have hglue : glueCaps (k.comp E) ((⟨φ, φ.continuous⟩ : C(W.carrier, W.carrier)).comp (k.comp E))
      hbd = k.comp (glueCaps E E' hE) := by
    ext p
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [ContinuousMap.comp_apply, glueCaps_of_nonneg _ hp, glueCaps_of_nonneg _ hp]
      rfl
    · rw [ContinuousMap.comp_apply, glueCaps_of_nonpos _ hp, glueCaps_of_nonpos _ hp]
      show φ (τ (E (capProj p))) = τ (E' (capProj p))
      rw [hτ, hτ]
      exact hφh _ (hA' t₀ ht₀ _)
  -- its image under the collapse is the given sphere
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨hPi, hPev⟩ := even_form_sphereProduct hP ψ hψ
  obtain ⟨k₁, k₂, -, -, -, ho, hp, hform⟩ := exists_sumCollapses_form hb hQ hP hR hPi
  have hcol : (k₁.comp k).Homotopic (inclOf (circleCore T)ᶜ) := by
    refine homotopic_collapse (isNeck_of_sumData hb).left ho hp ?_
      (Subtype.val_injective.comp τ.injective) fun z hz => (hτ z).trans (hout _ fun h' =>
        hz (image_mono (closedBall_subset_closedBall one_le_two) h'))
    rintro _ ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact image_mono (closedBall_subset_closedBall one_le_two) (hTb θ)
  have hclass : push₂ k₁ (push₂ (k.comp (glueCaps E E' hE)) γ) = push₂ g γ := by
    rw [← push₂_comp, push₂_comp k₁ k, push₂_congr hcol, push₂_comp, ← hΨc γ]
    let G₁ : C(Z.carrier, Z.carrier) := ⟨Ψ 1, (Ψ 1).continuous⟩
    let s : C(I × R2, I × R2) :=
      ⟨fun x => (⟨(1 - (x.1 : ℝ)) * t₀, unitInterval.mul_mem
        ⟨by linarith [x.1.2.2], by linarith [x.1.2.1]⟩ t₀.2⟩, x.2), by fun_prop⟩
    have e0 : (inclOf (circleCore T)ᶜ).comp (glueCaps E E' hE) =
        glueCaps (A.comp ⟨fun v => (t₀, v), by fun_prop⟩)
          (G₁.comp (A.comp ⟨fun v => (t₀, v), by fun_prop⟩)) hB := by
      ext p
      rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
      · rw [ContinuousMap.comp_apply, glueCaps_of_nonneg _ hp, glueCaps_of_nonneg _ hp]
        rfl
      · rw [ContinuousMap.comp_apply, glueCaps_of_nonpos _ hp, glueCaps_of_nonpos _ hp]
        rfl
    rw [e0]
    refine LinearMap.congr_fun (push₂_glueCaps_homotopic (A.comp s) (G₁.comp (A.comp s))
      (fun u v hv => ?_) (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_) hB hΨD) γ
    · obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
      show A (_, circleVector θ) = Ψ 1 (A (_, circleVector θ))
      rw [hA, hfix]
      rw [norm_smul, hpole', mul_one, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) t₀.2.1)]
      exact (mul_le_of_le_one_left t₀.2.1 (by linarith [u.2.1])).trans_lt ht₀r
    all_goals simp [s, G₁, A₀]
  rw [hglue, hform, hclass] at hev
  exact Int.not_even_iff_odd.2 hg ((Int.even_add.1 hev).2 (hPev _))

/-- **A turn bounds exactly if some sphere has odd square.** -/
theorem turnBounds_iff_hasOddSphere [ConnectedSpace Z.carrier] (x : Z.carrier) :
    TurnBounds univ x ↔ HasOddSphere Z :=
  ⟨hasOddSphere_of_turnBounds, fun h => turnBounds_of_hasOddSphere h x⟩

/-- **Turns under homeomorphisms**: whether a turn bounds in a connected closed four-manifold is
invariant under oriented homeomorphisms. -/
theorem turnBounds_of_homeomorph [ConnectedSpace Z.carrier] [ConnectedSpace W.carrier]
    {x : Z.carrier} (hx : TurnBounds univ x) (φ : Z.carrier ≃ₜ W.carrier)
    (hφ : Z.orientation.HomeomorphPreserves W.orientation φ) (y : W.carrier) : TurnBounds univ y :=
  turnBounds_of_hasOddSphere ((hasOddSphere_of_turnBounds hx).of_homeomorph φ hφ) y

end HandleCalculus.Wall

end
