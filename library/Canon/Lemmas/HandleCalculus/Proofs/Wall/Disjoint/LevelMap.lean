/-
The map to the circle on the manifold with both circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Doubled
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelAngle
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.CircleMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Models
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# The two circles and their angle

Two spheres of a pair with disjoint cores have thinner tubes with disjoint ranges.  The manifold
`W` made by surgery on both holds two circles, and off these it is `M` less the two cores.  The map
to the circle off the cores becomes on `W`, after a change in the tubes, a smooth map which is the
angle near the first circle and the angle or its inverse near the second.

## Main definitions

* `HandleCalculus.Wall.IsDoubling`: the surgery on two disjoint sphere tubes with its two circles.

## Main results

* `HandleCalculus.Wall.IsSpherePair.exists_levelMap`: the smooth map on the doubled manifold.
-/

open Set Function Filter Topology Metric
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z Z' M W : ClosedFour} {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
  {F F' : SphereModel → M.carrier} {k : Z.carrier → M.carrier} {k' : Z'.carrier → M.carrier}
  {V V' : CircleModel → W.carrier} {g : W.carrier → Z.carrier} {g' : W.carrier → Z'.carrier}

/-- The manifold `W` with circle tubes `V`, `V'` is the surgery on both of the disjoint sphere
tubes `F`, `F'`: it is exchanged by `g` and `g'` with the two surgeries on one of them. -/
structure IsDoubling (T : CircleModel → Z.carrier) (T' : CircleModel → Z'.carrier)
    (F F' : SphereModel → M.carrier) (k : Z.carrier → M.carrier) (k' : Z'.carrier → M.carrier)
    (V V' : CircleModel → W.carrier) (g : W.carrier → Z.carrier)
    (g' : W.carrier → Z'.carrier) : Prop where
  exchange : IsExchange Z M T F k
  exchange' : IsExchange Z' M T' F' k'
  disjoint_spheres : Disjoint (range F) (range F')
  exchange_first : ∃ G, IsExchange W Z V' G g
  exchange_second : ∃ G, IsExchange W Z' V G g'
  disjoint_circles : Disjoint (range V) (range V')
  map_first : ∀ p, g (V p) = T p
  map_second : ∀ p, g' (V' p) = T' p
  agree : ∀ w, w ∉ circleCore V → w ∉ circleCore V' → k (g w) = k' (g' w)

namespace IsDoubling

/-- The two spheres may change places. -/
theorem symm (D : IsDoubling T T' F F' k k' V V' g g') :
    IsDoubling T' T F' F k' k V' V g' g where
  exchange := D.exchange'
  exchange' := D.exchange
  disjoint_spheres := D.disjoint_spheres.symm
  exchange_first := D.exchange_second
  exchange_second := D.exchange_first
  disjoint_circles := D.disjoint_circles.symm
  map_first := D.map_second
  map_second := D.map_first
  agree w hw hw' := (D.agree w hw' hw).symm

/-- The first circle tube. -/
theorem circleTube (D : IsDoubling T T' F F' k k' V V' g g') : IsCircleTube W V :=
  let ⟨_, e⟩ := D.exchange_second
  e.circleTube

/-- A point of the first tube is off the second core. -/
theorem notMem_core (D : IsDoubling T T' F F' k k' V V' g g') (p : CircleModel) :
    V p ∉ circleCore V' := fun h =>
  disjoint_left.1 D.disjoint_circles (mem_range_self p) (image_subset_range _ _ h)

/-- Off both circles the first exchange misses the core in the surgery. -/
theorem map_notMem_core (D : IsDoubling T T' F F' k k' V V' g g') {w : W.carrier}
    (hw : w ∉ circleCore V) (hw' : w ∉ circleCore V') : g w ∉ circleCore T := by
  rintro ⟨p, hp, hpe⟩
  obtain ⟨G, e⟩ := D.exchange_first
  exact hw ⟨p, hp, e.injOn (D.notMem_core p) hw' ((D.map_first p).trans hpe)⟩

/-- Off both circles the composite goes off both cores. -/
theorem comp_notMem (D : IsDoubling T T' F F' k k' V V' g g') {w : W.carrier}
    (hw : w ∉ circleCore V) (hw' : w ∉ circleCore V') :
    k (g w) ∉ sphereCore F ∪ sphereCore F' := by
  rintro (h | h)
  · exact D.exchange.apply_notMem (D.map_notMem_core hw hw') h
  · rw [D.agree w hw hw'] at h
    exact D.exchange'.apply_notMem (D.symm.map_notMem_core hw' hw) h

/-- Off both circles the composite is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (D : IsDoubling T T' F F' k k' V V' g g') {w : W.carrier}
    (hw : w ∉ circleCore V) (hw' : w ∉ circleCore V') :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (k ∘ g) w := by
  obtain ⟨G, e⟩ := D.exchange_first
  exact IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorphAt w hw')
    (D.exchange.isLocalDiffeomorphAt _ (D.map_notMem_core hw hw'))

/-- Off both circles the composite preserves the orientation. -/
theorem preservesAt (D : IsDoubling T T' F F' k k' V V' g g') {w : W.carrier}
    (hw : w ∉ circleCore V) (hw' : w ∉ circleCore V') :
    W.orientation.PreservesAt M.orientation (k ∘ g) w := by
  obtain ⟨G, e⟩ := D.exchange_first
  exact Manifold.Orientation.PreservesAt.comp
    (D.exchange.preservesAt _ (D.map_notMem_core hw hw')) (e.preservesAt w hw')
    ((D.exchange.isLocalDiffeomorphAt _ (D.map_notMem_core hw hw')).contMDiffAt.mdifferentiableAt
      (by simp))
    ((e.isLocalDiffeomorphAt w hw').contMDiffAt.mdifferentiableAt (by simp))

/-- The composite is injective off both circles. -/
theorem injOn (D : IsDoubling T T' F F' k k' V V' g g') :
    InjOn (k ∘ g) (circleCore V ∪ circleCore V')ᶜ := fun v hv w hw h => by
  simp only [mem_compl_iff, mem_union, not_or] at hv hw
  obtain ⟨G, e⟩ := D.exchange_first
  exact e.injOn hv.2 hw.2
    (D.exchange.injOn (D.map_notMem_core hv.1 hv.2) (D.map_notMem_core hw.1 hw.2) h)

/-- The composite on the first tube is the meridian of the first sphere. -/
theorem comp_tube (D : IsDoubling T T' F F' k k' V V' g g') {a : R3} (ha : a ≠ 0) (θ : Circle) :
    k (g (V (a, θ))) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ) := by
  rw [D.map_first, D.exchange.map_tube a ha θ]

/-- The composite on the second tube is the meridian of the second sphere. -/
theorem comp_tube' (D : IsDoubling T T' F F' k k' V V' g g') {a : R3} (ha : a ≠ 0) (θ : Circle) :
    k (g (V' (a, θ))) = F' (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ) := by
  have hV' : V' (a, θ) ∉ circleCore V' := fun h => ha (D.symm.circleTube.mem_core_iff.1 h)
  rw [D.agree _ (D.symm.notMem_core _) hV', D.symm.comp_tube ha θ]

/-- Off the first circle the sphere tube in the first surgery is sent to the second sphere. -/
theorem comp_sphere (D : IsDoubling T T' F F' k k' V V' g g') {G : SphereModel → Z.carrier}
    (e : IsExchange W Z V' G g) {q : SphereModel} (hq : G q ∉ circleCore T) : k (G q) = F' q := by
  have hpos : ∀ q : SphereModel, q.2 ≠ 0 → k (G q) = F' q := fun q hq => by
    obtain ⟨a, ha, θ, rfl⟩ := exists_meridian_coords hq
    rw [← e.map_tube a ha θ, D.comp_tube' ha θ]
  by_cases h : q.2 = 0
  swap
  · exact hpos q h
  let u : R2 := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := fun h0 => by simpa [u] using congrArg norm h0
  have hline : ContinuousAt (fun t : ℝ => ((q.1, t • u) : SphereModel)) 0 :=
    Continuous.continuousAt (by fun_prop)
  have hq0 : ((q.1, (0 : ℝ) • u) : SphereModel) = q := Prod.ext rfl (by rw [zero_smul, h])
  have hG : ContinuousAt (fun t : ℝ => k (G (q.1, t • u))) 0 := by
    refine ContinuousAt.comp (g := k) ?_ (ContinuousAt.comp (g := G)
      e.sphereTube.isOpenEmbedding.continuous.continuousAt hline)
    show ContinuousAt k (G (q.1, (0 : ℝ) • u))
    rw [hq0]
    exact (D.exchange.isLocalDiffeomorphAt _ hq).contMDiffAt.continuousAt
  have hF : ContinuousAt (fun t : ℝ => F' (q.1, t • u)) 0 :=
    D.exchange'.sphereTube.isOpenEmbedding.continuous.continuousAt.comp hline
  have := tendsto_nhds_unique (hG.tendsto.mono_left nhdsWithin_le_nhds)
    ((hF.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : t ∈ Ioi (0 : ℝ)) =>
        (hpos (q.1, t • u) (smul_ne_zero (ne_of_gt ht) hu)).symm))
  simpa only [hq0] using this

/-- Every point off both cores is a value off both circles. -/
theorem exists_comp_eq (D : IsDoubling T T' F F' k k' V V' g g') {y : M.carrier}
    (hy : y ∉ sphereCore F ∪ sphereCore F') :
    ∃ w, w ∉ circleCore V ∧ w ∉ circleCore V' ∧ k (g w) = y := by
  simp only [mem_union, not_or] at hy
  obtain ⟨z, hz, rfl⟩ := D.exchange.exists_apply_eq hy.1
  obtain ⟨G, e⟩ := D.exchange_first
  have hG : z ∉ sphereCore G := by
    rintro ⟨q, hq, rfl⟩
    exact hy.2 ⟨q, hq, (D.comp_sphere e hz).symm⟩
  obtain ⟨w, hw', hwz⟩ := e.exists_apply_eq hG
  have hw : w ∉ circleCore V := fun h => by
    obtain ⟨p, hp, rfl⟩ := h
    exact hz ⟨p, hp, (D.map_first p).symm.trans hwz⟩
  exact ⟨w, hw, hw', by rw [hwz]⟩

end IsDoubling

/-- Sphere tubes with disjoint cores have thinner ones with disjoint ranges. -/
theorem exists_thin_disjoint_ranges (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (hd : Disjoint (sphereCore F) (sphereCore F')) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (range (thinSphere r F)) (range (thinSphere r F')) := by
  have hc : Continuous F := hF.isOpenEmbedding.continuous
  have hc' : Continuous F' := hF'.isOpenEmbedding.continuous
  obtain ⟨r₁, hr₁, h₁⟩ := exists_thin_disjoint hc hF'.isClosed_core.isCompact hd.symm
  let C : Set M.carrier := F '' (univ ×ˢ closedBall (0 : R2) (r₁ / 2))
  have hC : IsCompact C := (isCompact_univ.prod (isCompact_closedBall _ _)).image hc
  obtain ⟨r₂, hr₂, h₂⟩ := exists_thin_disjoint hc' hC (disjoint_left.2 fun y hy hy' => by
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hy
    exact h₁ q ((mem_closedBall_zero_iff.1 hq).trans_lt (by linarith)) hy')
  refine ⟨min (r₁ / 2) r₂, lt_min (by linarith) hr₂, disjoint_left.2 ?_⟩
  rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
  have hr : 0 < min (r₁ / 2) r₂ := lt_min (by linarith) hr₂
  refine h₂ (q'.1, squash _ q'.2) ((norm_squash_lt hr _).trans_le (min_le_right _ _)) ?_
  exact ⟨(q.1, squash _ q.2), ⟨trivial, mem_closedBall_zero_iff.2
    ((norm_squash_lt hr _).le.trans (min_le_left _ _))⟩, hq'.symm⟩

/-- The thinner tubes of a pair form a pair. -/
theorem IsSpherePair.thin (h : IsSpherePair Z Z' M F F') {r : ℝ} (hr : 0 < r) :
    IsSpherePair Z Z' M (thinSphere r F) (thinSphere r F') where
  simplyConnected := h.simplyConnected
  left := h.left
  right := h.right
  exchange := let ⟨_, _, e⟩ := h.exchange; ⟨_, _, e.thin hr⟩
  exchange' := let ⟨_, _, e⟩ := h.exchange'; ⟨_, _, e.thin hr⟩
  classesOff_eq := by rw [sphereCore_thinSphere F hr, sphereCore_thinSphere F' hr, h.classesOff_eq]

/-- The parallel of length one read by a map to the circle as the winding about a meridian. -/
private theorem degree_eq_winding {f : M.carrier → Circle} {G : SphereModel → M.carrier}
    (s : S2) (γ : C(Circle, Circle)) (hγ : ∀ θ, γ θ = f (G (s, circleVector θ)))
    (hf : ContinuousOn (fun z : ℂ => f (G (s, planeVector z))) (sphere 0 1)) :
    Circle.degree γ = Circle.winding (fun z => f (G (s, planeVector z))) 0 1 := by
  rw [Circle.winding_eq_degree zero_le_one (g := fun z => f (G (s, planeVector z))) hf]
  congr 1
  refine ContinuousMap.ext fun u => (hγ u).trans (congrArg (fun v => f (G (s, v))) ?_)
  show circleVector u = planeVector (0 + ((1 : ℝ) : ℂ) * u)
  rw [zero_add, Complex.ofReal_one, one_mul]
  rfl

/-- **The map to the circle on the doubled manifold**: it is smooth, the angle near the first
circle and the angle or its inverse near the second. -/
theorem IsSpherePair.exists_levelMap (h : IsSpherePair Z Z' M F F')
    (hd : Disjoint (sphereCore F) (sphereCore F')) :
    ∃ (r : ℝ) (T : CircleModel → Z.carrier) (T' : CircleModel → Z'.carrier)
      (k : Z.carrier → M.carrier) (k' : Z'.carrier → M.carrier) (W : ClosedFour)
      (V V' : CircleModel → W.carrier) (g : W.carrier → Z.carrier) (g' : W.carrier → Z'.carrier)
      (f : W.carrier → Circle) (ε : ℤˣ),
      0 < r ∧ IsDoubling T T' (thinSphere r F) (thinSphere r F') k k' V V' g g' ∧
      ContMDiff (𝓡∂ 4) (𝓡 1) ∞ f ∧ (∀ p, ‖p.1‖ ≤ 1 / 2 → f (V p) = p.2) ∧
      ∀ p, ‖p.1‖ ≤ 1 / 2 → f (V' p) = p.2 ^ (ε : ℤ) := by
  obtain ⟨r, hr, hdr⟩ := exists_thin_disjoint_ranges h.sphereTube h.sphereTube' hd
  set F₁ := thinSphere r F with hF₁
  set F₂ := thinSphere r F' with hF₂
  have h₁ : IsSpherePair Z Z' M F₁ F₂ := h.thin hr
  have hFF : ∀ q, F₁ q ∉ sphereCore F₂ := fun q hq =>
    disjoint_left.1 hdr (mem_range_self q) (image_subset_range _ _ hq)
  have hFF' : ∀ q, F₂ q ∉ sphereCore F₁ := fun q hq =>
    disjoint_left.1 hdr (image_subset_range _ _ hq) (mem_range_self q)
  obtain ⟨f₀, ε, hf₀, hw₁, hw₂⟩ := h₁.exists_circleMap (by
    rw [sphereCore_thinSphere F hr, sphereCore_thinSphere F' hr, hd.inter_eq]
    exact finite_empty)
  obtain ⟨T₀, k, e₀⟩ := h.exchange
  obtain ⟨T₀', k', e₀'⟩ := h.exchange'
  have e : IsExchange Z M (thinCircle r T₀) F₁ k := e₀.thin hr
  have e' : IsExchange Z' M (thinCircle r T₀') F₂ k' := e₀'.thin hr
  obtain ⟨W, V, V', G, G', g, g', hg, hg', hVV, hgV, hg'V, hag⟩ := e.exists_doubled e' hdr
  have D : IsDoubling (thinCircle r T₀) (thinCircle r T₀') F₁ F₂ k k' V V' g g' :=
    ⟨e, e', hdr, ⟨G, hg⟩, ⟨G', hg'⟩, hVV, hgV, hg'V, hag⟩
  have hf₁ : ContinuousOn (fun w => f₀ (k (g w))) (circleCore V ∪ circleCore V')ᶜ := fun w hw => by
    simp only [mem_compl_iff, mem_union, not_or] at hw
    have hX : IsOpen (sphereCore F₁ ∪ sphereCore F₂)ᶜ :=
      (e.sphereTube.isClosed_core.union e'.sphereTube.isClosed_core).isOpen_compl
    exact ((hf₀.continuousAt (hX.mem_nhds (D.comp_notMem hw.1 hw.2))).comp
      (f := k ∘ g) (D.isLocalDiffeomorphAt hw.1 hw.2).contMDiffAt.continuousAt).continuousWithinAt
  let a₀ : R3 := EuclideanSpace.single 0 1
  have ha₁ : ‖a₀‖ = 1 := by simp [a₀]
  have ha₀ : a₀ ≠ 0 := fun h0 => by simp [h0] at ha₁
  let s : S2 := Schoenflies.sphereRetraction 2 a₀
  have hcont : ∀ (G : SphereModel → M.carrier), Continuous G →
      (∀ v : R2, v ≠ 0 → G (s, v) ∈ (sphereCore F₁ ∪ sphereCore F₂)ᶜ) →
      ContinuousOn (fun z : ℂ => f₀ (G (s, planeVector z))) (sphere 0 1) := fun G hG hGm =>
    hf₀.comp (hG.comp (continuous_const.prodMk planeVector.continuous)).continuousOn fun z hz =>
      hGm _ fun h0 => by
        rw [mem_sphere_zero_iff_norm, planeVector.map_eq_zero_iff.1 h0, norm_zero] at hz
        exact zero_ne_one hz
  have hdeg : ∀ γ : C(Circle, Circle), (∀ θ, γ θ = f₀ (k (g (V (a₀, θ))))) →
      Circle.degree γ = 1 := fun γ hγ => by
    rw [degree_eq_winding (G := F₁) s γ (fun θ => (hγ θ).trans ?_) (hcont F₁
      e.sphereTube.isOpenEmbedding.continuous fun v hv => ?_)]
    · exact hw₁ s 1 one_pos fun v _ => hFF _
    · rw [D.comp_tube ha₀, ha₁, one_smul]
    · rintro (h | h)
      exacts [hv (e.sphereTube.mem_core_iff.1 h), hFF _ h]
  have hdeg' : ∀ γ : C(Circle, Circle), (∀ θ, γ θ = f₀ (k (g (V' (a₀, θ))))) →
      Circle.degree γ = ε := fun γ hγ => by
    rw [degree_eq_winding (G := F₂) s γ (fun θ => (hγ θ).trans ?_) (hcont F₂
      e'.sphereTube.isOpenEmbedding.continuous fun v hv => ?_)]
    · exact hw₂ s 1 one_pos fun v _ => hFF' _
    · rw [D.comp_tube' ha₀, ha₁, one_smul]
    · rintro (h | h)
      exacts [hFF' _ h, hv (e'.sphereTube.mem_core_iff.1 h)]
  obtain ⟨f, hf, hfV, hfV'⟩ := exists_smooth_angle D.circleTube D.symm.circleTube hVV hf₁ (ε : ℤ)
    ha₀ (hdeg _ fun θ => rfl) (hdeg' _ fun θ => rfl)
  exact ⟨r, _, _, k, k', W, V, V', g, g', f, ε, hr, D, hf, hfV, hfV'⟩

end HandleCalculus.Wall

end
