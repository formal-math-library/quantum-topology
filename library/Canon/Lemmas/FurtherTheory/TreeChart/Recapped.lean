/-
Input balls of a lasagna diagram replaced by balls with the same caps.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.CapCongr

/-!
# Balls of a diagram with the same caps

An input ball of a lasagna diagram may be replaced by any ball with the same parametrisation of
the sphere near a cap that holds the link, and the value of the diagram stays.

## Main results

* `FurtherTheory.TreeChart.exists_replaced`: the diagram with another ball.
* `FurtherTheory.TreeChart.exists_recapped`: if the caps agree, it has the same value.
-/

open Set Function Filter Metric Lasagna Knot
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

universe v w

/-- **The diagram with another ball.** -/
theorem exists_replaced {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (i : ι) (c : Ball (Manifold.Orientation.euclidean 4))
    (hc : ∀ p ∈ (L i).carrier, c.sphereMap =ᶠ[𝓝 p] (D.ball i).sphereMap)
    (hc1 : c.image ⊆ ball 0 1) (hd : ∀ j ≠ i, Disjoint (D.ball j).image c.image)
    (hS : D.surface.carrier ∩ c.image = c.sphereMap '' (L i).carrier) :
    ∃ D' : Lasagna.Diagram L T, D'.surface = D.surface ∧ D'.ball i = c ∧
      ∀ j ≠ i, D'.ball j = D.ball j := by
  classical
  have himg : c.sphereMap '' (L i).carrier = (D.ball i).sphereMap '' (L i).carrier :=
    image_congr fun p hp => (hc p hp).eq_of_nhds
  have hX : D.surface.Crosses c (L i) := by
    refine crosses_of_eventually (D.crosses' i) hc (Subset.antisymm ?_ ?_)
    · rintro x ⟨hx, p, rfl⟩
      exact hS.subset ⟨hx, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hS.symm.subset (mem_image_of_mem _ hp)).1, mem_range_self p⟩
  have hcases : ∀ P : ι → Ball (Manifold.Orientation.euclidean 4) → Prop, P i c →
      (∀ j ≠ i, P j (D.ball j)) → ∀ j, P j (update D.ball i c j) := fun P h1 h2 j => by
    rcases eq_or_ne j i with rfl | h
    · rwa [update_self]
    · rw [update_of_ne h]
      exact h2 j h
  refine ⟨{
    ball := update D.ball i c
    surface := D.surface
    disjoint' := fun j k hjk => ?_
    inter_image' := hcases (fun j b => D.surface.carrier ∩ b.image = b.sphereMap '' (L j).carrier)
      hS fun j _ => D.inter_image' j
    crosses' := hcases (fun j b => D.surface.Crosses b (L j)) hX fun j _ => D.crosses' j
    image_subset' := hcases (fun _ b => b.image ⊆ Metric.ball 0 1) hc1 fun j _ => D.image_subset' j
    carrier_subset' := D.carrier_subset'
    crosses_standard' := D.crosses_standard'
    boundary_eq' := D.boundary_eq'.trans (congrArg _ (iUnion_congr fun j => ?_)) }, rfl,
    update_self (β := fun _ => Ball (Manifold.Orientation.euclidean 4)) i c D.ball,
    fun j hj => update_of_ne hj c D.ball⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_of_ne hjk.symm]
      exact (hd k hjk.symm).symm
    · rw [update_of_ne hj]
      exact hcases (fun k b => j ≠ k → Disjoint (D.ball j).image b.image) (fun _ => hd j hj)
        (fun k _ h => D.disjoint' h) k hjk
  · exact hcases (fun j b => (D.ball j).sphereMap '' (L j).carrier = b.sphereMap '' (L j).carrier)
      himg.symm (fun _ _ => rfl) j

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- The value depends on a ball through its image and the parametrisation of its sphere. -/
theorem of_evaluate_eq_of_sphereMap (D D' : Lasagna.Diagram L T) (hs : D'.surface = D.surface)
    (himg : ∀ i, (D'.ball i).image = (D.ball i).image)
    (hsph : ∀ i, (D'.ball i).sphereMap = (D.ball i).sphereMap) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  refine (A.of_evaluate_eq_of_isCarriedTo D D' (f := Diffeomorph.refl _ _ ∞) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨?_, ?_, ?_, fun i => ?_, fun i p => congrFun (hsph i).symm p,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => (L i).isMappedTo_refl⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul]; rfl)
  · simp [Diffeomorph.coe_refl, hs]
  · simp [tangentMap_id, Prod.map, Diffeomorph.coe_refl, hs]
  · simp [tangentMap_id, Diffeomorph.coe_refl, hs]
  · simp only [Diffeomorph.coe_refl, image_id]
    exact (himg i).symm

/-- **A ball is replaced by one with the same cap.** -/
theorem exists_recapped (D : Lasagna.Diagram L T) (i : ι) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty)
    (hL : ∀ p ∈ (L i).carrier, ∃ x ∈ K, stereoInv x = p)
    (c : Ball (Manifold.Orientation.euclidean 4))
    (hc : ∀ᶠ x in 𝓝ˢ K, c.sphereMap (stereoInv x) = (D.ball i).sphereMap (stereoInv x))
    (hc1 : c.image ⊆ ball 0 1) (hd : ∀ j ≠ i, Disjoint (D.ball j).image c.image)
    (hS : D.surface.carrier ∩ c.image = c.sphereMap '' (L i).carrier) :
    ∃ D' : Lasagna.Diagram L T, D'.surface = D.surface ∧ D'.ball i = c ∧
      (∀ j ≠ i, D'.ball j = D.ball j) ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have hcL : ∀ p ∈ (L i).carrier, c.sphereMap =ᶠ[𝓝 p] (D.ball i).sphereMap := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hL p hp
    rw [← isOpenEmbedding_stereoInv.map_nhds_eq x]
    exact eventually_nhdsSet_iff_forall.1 hc x hx
  obtain ⟨Θ, hΘ, hΘf, O, hO, hKO, hOc⟩ := exists_capChange (D.ball i) c hK hc
  -- the ball `c`, reparametrised off its sphere
  obtain ⟨φ, hφ⟩ := Ball.standard.exists_image (o' := Manifold.Orientation.euclidean 4)
    isOpen_univ (subset_univ _) (hΘ.contDiff 1).contMDiff.contMDiffOn (hΘ.bijective 1).1.injOn
    (fun x _ _ => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv (f := Θ 1) (x := x)) (hΘ.det_fderiv_pos 1 x))
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have hφ' : φ.toFun = Θ 1 := hφ
  have hφi : φ.image = closedBall 0 1 := by
    rw [Ball.image, hφ']
    exact ((isBallIsotopy hΘ hΘf).bijOn 1).image_eq
  obtain ⟨U, hU, hcU, hs, hi, hp, -⟩ := c.exists_open'
  obtain ⟨c', hc'⟩ := φ.exists_image (o' := Manifold.Orientation.euclidean 4) hU
    (hφi.trans_subset hcU) hs hi (fun x hx _ => hp x hx)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have himg : c'.image = c.image := by
    rw [Ball.image, hc', image_comp]
    exact congrArg (c.toFun '' ·) hφi
  have hsph : c'.sphereMap = c.sphereMap := funext fun p => by
    show c'.toFun p = c.toFun p
    rw [hc', comp_apply, hφ', hΘf 1 p (norm_eq_of_mem_sphere p)]
  obtain ⟨D', hs', hi', ho'⟩ := exists_replaced D i c hcL hc1 hd hS
  obtain ⟨D₂, hs₂, hi₂, ho₂⟩ := exists_replaced D i c' (hsph ▸ hcL) (himg ▸ hc1) (himg ▸ hd)
    (himg ▸ hsph ▸ hS)
  refine ⟨D', hs', hi', ho', fun d v => ?_⟩
  have hball : ∀ P : Ball (Manifold.Orientation.euclidean 4) →
      Ball (Manifold.Orientation.euclidean 4) → Prop, P c c' → (∀ b, P b b) →
        ∀ j, P (D'.ball j) (D₂.ball j) := fun P h1 h2 j => by
    rcases eq_or_ne j i with rfl | h
    · rwa [hi', hi₂]
    · rw [ho' j h, ho₂ j h]
      exact h2 _
  rw [of_evaluate_eq_of_sphereMap A D₂ D' (hs'.trans hs₂.symm)
    (hball (fun b b' => b.image = b'.image) himg.symm fun _ => rfl)
    (hball (fun b b' => b.sphereMap = b'.sphereMap) hsph.symm fun _ => rfl)]
  -- both are squeezed to the same diagram
  obtain ⟨W, hW, hKW, hJ⟩ := exists_supportedFamily_squeeze hK hv hne hO hKO
  have hLW : ∀ p ∈ (L i).carrier, (p : R4) ∈ W := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hL p hp
    exact hKW x hx
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_reshaped A D i hW hLW
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_reshaped A D₂ i hW hLW
  obtain ⟨J, hJs, hJW, hJO⟩ := hJ (min ε₁ ε₂) (lt_min hε₁ hε₂)
  obtain ⟨E₁, hE₁s, hE₁o, hE₁i, hE₁v⟩ := h₁ J (hJs.mono (ball_subset_ball
    (add_le_add_right (min_le_left _ _) _))) hJW
  obtain ⟨E₂, hE₂s, hE₂o, hE₂i, hE₂v⟩ := h₂ J (hJs.mono (ball_subset_ball
    (add_le_add_right (min_le_right _ _) _))) hJW
  rw [← hE₁v, ← hE₂v]
  have hE : E₂.surface = E₁.surface := (hE₂s.trans hs₂).trans hE₁s.symm
  refine A.of_evaluate_eq_of_eqOn E₁ E₂ (fun j p hp => ?_) (by rw [hE]) (by rw [hE]) (by rw [hE])
    d v
  rcases eq_or_ne j i with rfl | h
  · rw [hE₁i hp, hE₂i hp, hi₂, hc', comp_apply, comp_apply, comp_apply, hφ', hOc _ (hJO p hp).1]
  · rw [hE₁o j h hp, hE₂o j h hp, ho₂ j h]

end FurtherTheory.TreeChart

end
