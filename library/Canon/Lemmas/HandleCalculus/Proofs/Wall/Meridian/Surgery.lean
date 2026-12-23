/-
Pairs of spheres after surgery on a circle off both.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.Classes

/-!
# Pairs of spheres after surgery

A pair of crossed spheres in `M` and a circle tube off both on which the map to the circle has
degree zero: after surgery along the tube, and along its preimages in the two surgeries of the
spheres, the thinned spheres are again a crossed pair, provided the new manifolds are simply
connected with even forms.  For the map extends over the new manifold, so it still sees that the
classes off the two spheres agree.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_preimageTube`: a tube off the sphere comes from the
  surgery of the sphere.
* `HandleCalculus.Wall.exists_circleMap_surgery`: the map extends.
* `HandleCalculus.Wall.IsSpherePair.exists_surgery`: the new pair.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z Z' Z₁ Z₁' M M₁ : ClosedFour}

/-- An exchange carries the neighbourhoods of a point off the circle onto those of its image. -/
private theorem map_nhds_eq {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
    {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h) {z : Z.carrier}
    (hz : z ∉ circleCore T) : Filter.map h (𝓝 z) = 𝓝 (h z) := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := e.isLocalDiffeomorphAt z hz
  rw [Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hzΦ) hΦ), hΦ hzΦ]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hzΦ

/-- A circle tube off the sphere of an exchange is the image of one off the circle. -/
theorem IsExchange.exists_preimageTube {T : CircleModel → Z.carrier}
    {F : SphereModel → M.carrier} {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h)
    {U : CircleModel → M.carrier} (hU : IsCircleTube M U) (hUF : ∀ x, U x ∉ sphereCore F) :
    ∃ V : CircleModel → Z.carrier, IsCircleTube Z V ∧ h ∘ V = U ∧
      ∀ x, V x ∉ circleCore T := by
  choose V hVT hV using fun x => e.exists_apply_eq (hUF x)
  have hcV : Continuous V := continuous_iff_continuousAt.2 fun x => by
    intro W hW
    have hmap := map_nhds_eq e (hVT x)
    have himg : h '' (W ∩ (circleCore T)ᶜ) ∈ 𝓝 (U x) := by
      rw [← hV x, ← hmap]
      exact image_mem_map (inter_mem hW (e.circleTube.isClosed_core.isOpen_compl.mem_nhds (hVT x)))
    refine mem_map.2 (mem_of_superset (hU.isLocalDiffeomorph.contMDiff.continuous.continuousAt
      himg) fun y ⟨w, ⟨hw, hwT⟩, hwy⟩ => ?_)
    show V y ∈ W
    rwa [← e.injOn hwT (hVT y) (hwy.trans (hV y).symm)]
  have hcomp : h ∘ V = U := funext hV
  have hd : ∀ x, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ V x := fun x => by
    have he := e.isLocalDiffeomorphAt _ (hVT x)
    have hinv : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ he.localInverse (U x) :=
      hV x ▸ he.localInverse_isLocalDiffeomorphAt
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (hU.isLocalDiffeomorph x) hinv) ?_
    filter_upwards [hcV.continuousAt.eventually he.localInverse_eventuallyEq_left] with y hy
    rw [comp_apply, ← hV y]
    exact hy
  refine ⟨V, ⟨hd, fun x y hxy => hU.injective (by rw [← hV x, ← hV y, hxy]), fun x => ?_⟩,
    hcomp, hVT⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (e.preservesAt _ (hVT x))
    (hcomp ▸ hU.preserves x) ((e.isLocalDiffeomorphAt _ (hVT x)).contMDiffAt.mdifferentiableAt
      (by simp)) ((hd x).contMDiffAt.mdifferentiableAt (by simp))

/-- A map on the manifold which is one near the core of a tube extends over surgery along it. -/
private theorem exists_extension_surgery {U : CircleModel → M.carrier}
    {G : SphereModel → M₁.carrier} {k : M.carrier → M₁.carrier} (e : IsExchange M M₁ U G k)
    {A : Set M.carrier} {g : M.carrier → Circle} (hgc : ∀ z, z ∉ A → ContinuousAt g z)
    (hg1 : ∀ x : CircleModel, ‖x.1‖ < 1 / 2 → g (U x) = 1) :
    ∃ f₁ : M₁.carrier → Circle, ContinuousOn f₁ (k '' A)ᶜ ∧
      ∀ z ∉ circleCore U, f₁ (k z) = g z := by
  classical
  let f₁ : M₁.carrier → Circle := fun y =>
    if hy : y ∈ sphereCore G then 1 else g (e.exists_apply_eq hy).choose
  have hf₁ : ∀ z, z ∉ circleCore U → f₁ (k z) = g z := fun z hz => by
    have hy := e.apply_notMem hz
    have hs := (e.exists_apply_eq hy).choose_spec
    simp only [f₁, dif_neg hy]
    rw [e.injOn hs.1 hz hs.2]
  refine ⟨f₁, fun y hy => ContinuousAt.continuousWithinAt ?_, hf₁⟩
  by_cases hc : y ∈ sphereCore G
  · obtain ⟨⟨s, v⟩, hv, rfl⟩ := hc
    obtain rfl : v = 0 := hv
    refine (continuousAt_const (y := (1 : Circle))).congr ?_
    have hin : ((s, 0) : SphereModel) ∈ (univ : Set S2) ×ˢ ball (0 : R2) (1 / 2) :=
      ⟨mem_univ _, mem_ball_self (by norm_num)⟩
    have hmem : G '' ((univ : Set S2) ×ˢ ball (0 : R2) (1 / 2)) ∈ 𝓝 (G (s, 0)) :=
      (e.sphereTube.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
        (mem_image_of_mem G hin)
    filter_upwards [hmem] with w hw
    obtain ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := hw
    rcases eq_or_ne v 0 with rfl | hv0
    · have hm : G (t, 0) ∈ sphereCore G := ⟨(t, 0), rfl, rfl⟩
      simp only [f₁, dif_pos hm]
    · obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)])
      have ha : ‖v‖ • (t : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
        smul_ne_zero (norm_ne_zero_iff.2 hv0) (ne_zero_of_mem_unit_sphere t)
      have hna : ‖‖v‖ • (t : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
        rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
      have hk : k (U (‖v‖ • (t : EuclideanSpace ℝ (Fin 3)), θ)) = G (t, v) := by
        rw [e.map_tube _ ha θ]
        exact congrArg G (Prod.ext ((retraction_smul (norm_pos_iff.2 hv0)
          (ne_zero_of_mem_unit_sphere t)).trans (retraction_coe t)) (by
            show ‖‖v‖ • (t : EuclideanSpace ℝ (Fin 3))‖ • circleVector θ = v
            rw [hna, hθ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]))
      exact ((congrArg f₁ hk.symm).trans
        ((hf₁ _ fun h => ha (e.circleTube.mem_core_iff.1 h)).trans
          (hg1 _ (hna.trans_lt (mem_ball_zero_iff.1 hv))))).symm
  · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hc
    have hev : f₁ ∘ k =ᶠ[𝓝 z] g :=
      eventually_of_mem (e.circleTube.isClosed_core.isOpen_compl.mem_nhds hz) fun w hw => hf₁ w hw
    have hmap := map_nhds_eq e hz
    rw [ContinuousAt, ← hmap, tendsto_map'_iff, hf₁ z hz]
    exact (hgc z fun h => hy ⟨z, h, rfl⟩).congr' hev.symm

/-- A map to the circle off a closed set extends over surgery along a tube on which it has
degree zero; away from a neighbourhood of the tube it is unchanged. -/
theorem exists_circleMap_surgery {U : CircleModel → M.carrier} {G : SphereModel → M₁.carrier}
    {k : M.carrier → M₁.carrier} (e : IsExchange M M₁ U G k) {A : Set M.carrier} (hA : IsClosed A)
    (hUA : ∀ x, U x ∉ A) {f : M.carrier → Circle} (hf : ContinuousOn f Aᶜ)
    (hdeg : Circle.degree (⟨fun θ => f (U (0, θ)), hf.comp_continuous
      (e.circleTube.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0))
      fun _ => hUA _⟩ : C(Circle, Circle)) = 0) :
    ∃ f₁ : M₁.carrier → Circle, ContinuousOn f₁ (k '' A)ᶜ ∧
      ∀ z, (∀ x : CircleModel, ‖x.1‖ ≤ 1 → U x ≠ z) → f₁ (k z) = f z := by
  classical
  have hUc := e.circleTube.isLocalDiffeomorph.contMDiff.continuous
  have hfU : Continuous fun x => f (U x) := hf.comp_continuous hUc hUA
  -- a lift along the tube
  obtain ⟨φ₀, hφ₀⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hdeg
  let K : C(unitInterval × CircleModel, Circle) :=
    ⟨fun p => f (U ((p.1 : ℝ) • p.2.1, p.2.2)), hfU.comp (by fun_prop)⟩
  let Φ : C(CircleModel, ℝ) := ⟨fun x => φ₀ x.2, by fun_prop⟩
  have K0 : ∀ x, K (0, x) = Circle.exp (Φ x) := fun x => by
    simpa [K, Φ] using hφ₀ x.2
  let L : CircleModel → ℝ := fun x => Circle.isCoveringMap_exp.liftHomotopy K Φ K0 (1, x)
  have hLc : Continuous L := by fun_prop
  have hL : ∀ x, Circle.exp (L x) = f (U x) := fun x => by
    refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K Φ K0) (1, x)).trans ?_
    simp [K]
  -- cut off
  let μ : CircleModel → ℝ := fun x => max 0 (min 1 (2 - 2 * ‖x.1‖))
  have hμc : Continuous μ := by fun_prop
  have hμ1 : ∀ x : CircleModel, ‖x.1‖ ≤ 1 / 2 → μ x = 1 := fun x hx => by
    show max 0 (min 1 (2 - 2 * ‖x.1‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hμ0 : ∀ x : CircleModel, 1 ≤ ‖x.1‖ → μ x = 0 := fun x hx => by
    show max 0 (min 1 (2 - 2 * ‖x.1‖)) = 0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let g : M.carrier → Circle := fun z =>
    if hz : z ∈ range U then f z * Circle.exp (-(μ hz.choose * L hz.choose)) else f z
  have hgU : ∀ x, g (U x) = f (U x) * Circle.exp (-(μ x * L x)) := fun x => by
    have hz : U x ∈ range U := mem_range_self x
    simp only [g, dif_pos hz, e.circleTube.injective hz.choose_spec]
  have hgf : ∀ z, (∀ x : CircleModel, ‖x.1‖ ≤ 1 → U x ≠ z) → g z = f z := fun z hz => by
    by_cases h : z ∈ range U
    · obtain ⟨x, rfl⟩ := h
      have : 1 ≤ ‖x.1‖ := le_of_lt (not_le.1 fun h1 => hz x h1 rfl)
      rw [hgU, hμ0 x this, zero_mul, neg_zero, Circle.exp_zero, mul_one]
    · exact dif_neg h
  have hgc : ∀ z, z ∉ A → ContinuousAt g z := by
    intro z hz
    by_cases h : z ∈ range U
    · obtain ⟨x, rfl⟩ := h
      have h2 : ContinuousAt (g ∘ U) x := by
        rw [show g ∘ U = fun y => f (U y) * Circle.exp (-(μ y * L y)) from funext hgU]
        exact (hfU.mul (Circle.exp.continuous.comp (hμc.mul hLc).neg)).continuousAt
      rw [ContinuousAt, ← (e.circleTube.isOpenEmbedding.map_nhds_eq x), tendsto_map'_iff]
      exact h2
    · have hC : IsClosed (U '' (closedBall 0 1 ×ˢ univ)) :=
        (((isCompact_closedBall _ _).prod isCompact_univ).image hUc).isClosed
      have hzC : z ∉ U '' (closedBall 0 1 ×ˢ univ) := fun h' => h (image_subset_range _ _ h')
      refine (hf.continuousAt (hA.isOpen_compl.mem_nhds hz)).congr ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hzC] with w hw
      exact (hgf w fun x hx he =>
        hw ⟨x, ⟨mem_closedBall_zero_iff.2 hx, trivial⟩, he⟩).symm
  have hg1 : ∀ x : CircleModel, ‖x.1‖ < 1 / 2 → g (U x) = 1 := fun x hx => by
    rw [hgU, hμ1 x hx.le, one_mul, ← hL, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  obtain ⟨f₁, hf₁, hf₁k⟩ := exists_extension_surgery e hgc hg1
  exact ⟨f₁, hf₁, fun z hz => (hf₁k z fun ⟨x, hx, hxz⟩ =>
    hz x (by simp [show x.1 = 0 from hx]) hxz).trans (hgf z hz)⟩

variable {F F' : SphereModel → M.carrier} {T : CircleModel → Z.carrier}
  {T' : CircleModel → Z'.carrier} {h : Z.carrier → M.carrier} {h' : Z'.carrier → M.carrier}
  {U : CircleModel → M.carrier} {V : CircleModel → Z.carrier} {V' : CircleModel → Z'.carrier}
  {G : SphereModel → M₁.carrier} {k : M.carrier → M₁.carrier}

/-- The exchange after surgery, for thinner tubes. -/
private theorem exists_exchange_surgery (e : IsExchange Z M T F h) (hV : h ∘ V = U)
    (hVT : ∀ x, V x ∉ circleCore T) {G₁ : SphereModel → Z₁.carrier}
    {k₁ : Z.carrier → Z₁.carrier} (eV : IsExchange Z Z₁ V G₁ k₁) (eU : IsExchange M M₁ U G k)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ q : SphereModel, ‖q.2‖ < δ → F q ∉ U '' (closedBall 0 1 ×ˢ univ)) :
    ∃ T₁ h₁, IsExchange Z₁ M₁ T₁ (k ∘ thinSphere δ F) h₁ := by
  have heq : h ∘ thinCircle 1 V = thinCircle 1 U := funext fun x => congrFun hV _
  have eU' : IsExchange M M₁ (h ∘ thinCircle 1 V) (thinSphere 1 G) k :=
    heq ▸ eU.thin one_pos
  have hTV : Disjoint (range (thinCircle δ T)) (range (thinCircle 1 V)) := by
    refine disjoint_left.2 fun z ⟨⟨a, θ⟩, hz⟩ ⟨x, hx⟩ => ?_
    rcases eq_or_ne a 0 with rfl | ha
    · exact hVT (squash 1 x.1, x.2) ⟨(0, θ), rfl, by
        rw [show V (squash 1 x.1, x.2) = z from hx, ← hz, thinCircle, squash_zero]⟩
    · have hm : squash δ a ≠ 0 := mt (squash_eq_zero_iff hδ).1 ha
      refine hd (Schoenflies.sphereRetraction 2 (squash δ a), ‖squash δ a‖ • circleVector θ) ?_ ?_
      · rw [norm_smul, norm_norm, norm_circleVector, mul_one]
        exact norm_squash_lt hδ a
      · refine ⟨(squash 1 x.1, x.2),
          ⟨mem_closedBall_zero_iff.2 (norm_squash_lt one_pos x.1).le, trivial⟩, ?_⟩
        rw [← e.map_tube _ hm, ← congrFun hV (squash 1 x.1, x.2)]
        exact congrArg h (hx.trans hz.symm)
  obtain ⟨h₁, he₁, -⟩ := (e.thin hδ).exists_comm (eV.thin one_pos) eU' hTV
  exact ⟨_, h₁, he₁⟩

/-- The core of a thinned sphere after surgery is the image of the core. -/
theorem sphereCore_surgery {δ : ℝ} (hδ : 0 < δ) (F : SphereModel → M.carrier)
    (k : M.carrier → M₁.carrier) :
    sphereCore (W := M₁) (k ∘ thinSphere δ F) = k '' sphereCore F := by
  rw [← sphereCore_thinSphere F hδ]
  exact image_comp k _ _

/-- **The pair after surgery** along a tube off both spheres on which the map to the circle has
degree zero. -/
theorem IsSpherePair.exists_surgery (hp : IsSpherePair Z Z' M F F') {s : Finset S2}
    (hs : IsCrossed F F' s) (e : IsExchange Z M T F h) (e' : IsExchange Z' M T' F' h')
    (hV : h ∘ V = U) (hVT : ∀ x, V x ∉ circleCore T)
    (hV' : h' ∘ V' = U) (hVT' : ∀ x, V' x ∉ circleCore T')
    (hUF : ∀ x, U x ∉ sphereCore F ∪ sphereCore F')
    {G₁ : SphereModel → Z₁.carrier} {k₁ : Z.carrier → Z₁.carrier}
    (eV : IsExchange Z Z₁ V G₁ k₁) {G₁' : SphereModel → Z₁'.carrier}
    {k₁' : Z'.carrier → Z₁'.carrier} (eV' : IsExchange Z' Z₁' V' G₁' k₁')
    (eU : IsExchange M M₁ U G k) (hM₁ : SimplyConnectedSpace M₁.carrier)
    (hZ₁ : SimplyConnectedSpace Z₁.carrier ∧ HasEvenForm Z₁)
    (hZ₁' : SimplyConnectedSpace Z₁'.carrier ∧ HasEvenForm Z₁')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ)
    (hw : ∀ (x : S2) (r : ℝ), 0 < r → (∀ v : R2, ‖v‖ ≤ r → F (x, v) ∉ sphereCore F') →
      Circle.winding (fun z => f (F (x, planeVector z))) 0 r = 1)
    (hdeg : Circle.degree (⟨fun θ => f (U (0, θ)), hf.comp_continuous
      (eU.circleTube.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0))
      fun _ => hUF _⟩ : C(Circle, Circle)) = 0) :
    ∃ δ > 0, IsSpherePair Z₁ Z₁' M₁ (k ∘ thinSphere δ F) (k ∘ thinSphere δ F') ∧
      IsCrossed (k ∘ thinSphere δ F) (k ∘ thinSphere δ F') s := by
  classical
  have hF := hp.sphereTube
  have hF' := hp.sphereTube'
  have hUc := eU.circleTube.isLocalDiffeomorph.contMDiff.continuous
  let C : Set M.carrier := U '' (closedBall 0 1 ×ˢ univ)
  have hC : IsCompact C := ((isCompact_closedBall _ _).prod isCompact_univ).image hUc
  have hCF : Disjoint C (sphereCore F) := disjoint_left.2 fun _ ⟨x, _, hx⟩ h0 =>
    hUF x (Or.inl (hx ▸ h0))
  have hCF' : Disjoint C (sphereCore F') := disjoint_left.2 fun _ ⟨x, _, hx⟩ h0 =>
    hUF x (Or.inr (hx ▸ h0))
  obtain ⟨δ₁, hδ₁, hd₁⟩ := exists_thin_disjoint hF.isOpenEmbedding.continuous hC hCF
  obtain ⟨δ₂, hδ₂, hd₂⟩ := exists_thin_disjoint hF'.isOpenEmbedding.continuous hC hCF'
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hd : ∀ q : SphereModel, ‖q.2‖ < δ → F q ∉ C := fun q hq =>
    hd₁ q (hq.trans_le (min_le_left _ _))
  have hd' : ∀ q : SphereModel, ‖q.2‖ < δ → F' q ∉ C := fun q hq =>
    hd₂ q (hq.trans_le (min_le_right _ _))
  obtain ⟨T₁, g₁, eg⟩ := exists_exchange_surgery e hV hVT eV eU hδ hd
  obtain ⟨T₁', g₁', eg'⟩ := exists_exchange_surgery e' hV' hVT' eV' eU hδ hd'
  -- the images of the cores
  let K : Set M.carrier := sphereCore F ∪ sphereCore F'
  have hKU : ∀ y ∈ K, y ∉ circleCore U := by
    rintro y hy ⟨x, -, rfl⟩
    exact hUF x hy
  have hinter : sphereCore (k ∘ thinSphere δ F) ∩ sphereCore (k ∘ thinSphere δ F') =
      (fun p => (k ∘ thinSphere δ F) (p, 0)) '' ↑s := by
    rw [sphereCore_surgery hδ, sphereCore_surgery hδ,
      ← eU.injOn.image_inter (fun y hy => hKU y (Or.inl hy)) (fun y hy => hKU y (Or.inr hy)),
      hs.1, image_image]
    simp [thinSphere, squash_zero]
  have hcross : ∀ p ∈ s, ∃ W, IsOpen W ∧ (k ∘ thinSphere δ F) (p, 0) ∈ W ∧
      sphereCore (k ∘ thinSphere δ F') ∩ W = (k ∘ thinSphere δ F) '' ({p} ×ˢ univ) ∩ W := by
    intro p hps
    obtain ⟨W, hW, hpW, hWeq⟩ := hs.2 p hps
    let W' := W ∩ range (thinSphere δ F) ∩ Cᶜ
    have hW'U : ∀ y ∈ W', y ∉ circleCore U := by
      rintro _ ⟨-, hy⟩ ⟨x, hx, rfl⟩
      exact hy ⟨x, ⟨by simp [show x.1 = 0 from hx], trivial⟩, rfl⟩
    have hW'o : IsOpen W' :=
      (hW.inter (hF.thin hδ).isOpenEmbedding.isOpen_range).inter hC.isClosed.isOpen_compl
    refine ⟨k '' W', isOpen_iff_mem_nhds.2 ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [← map_nhds_eq eU (hW'U y hy)]
      exact image_mem_map (hW'o.mem_nhds hy)
    · refine ⟨F (p, 0), ⟨⟨hpW, (p, 0), by simp [thinSphere, squash_zero]⟩,
        hd _ (by simpa using hδ)⟩, ?_⟩
      simp [thinSphere, squash_zero]
    · rw [sphereCore_surgery hδ]
      ext y
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, b, hb, hbe⟩
        obtain rfl := eU.injOn (hW'U b hb) (hKU a (Or.inr ha)) hbe
        obtain ⟨q, hq⟩ := hb.1.2
        have hmem : b ∈ F '' ({p} ×ˢ univ) ∩ W := hWeq ▸ ⟨ha, hb.1.1⟩
        obtain ⟨q', hq', he'⟩ := hmem.1
        have h2 := hF.injective (hq.trans he'.symm)
        refine ⟨⟨q, ⟨?_, trivial⟩, congrArg k hq⟩, b, hb, rfl⟩
        show q.1 = p
        exact (congrArg Prod.fst h2).trans hq'.1
      · rintro ⟨⟨q, hq, rfl⟩, b, hb, hbe⟩
        have hqU : thinSphere δ F q ∉ circleCore U := fun ⟨x, hx, hxe⟩ =>
          hd (q.1, squash δ q.2) (norm_squash_lt hδ _)
            ⟨x, ⟨by simp [show x.1 = 0 from hx], trivial⟩, hxe⟩
        obtain rfl := eU.injOn (hW'U b hb) hqU hbe
        have hmem : thinSphere δ F q ∈ sphereCore F' ∩ W :=
          hWeq.symm ▸ ⟨⟨(q.1, squash δ q.2), ⟨hq.1, trivial⟩, rfl⟩, hb.1.1⟩
        exact ⟨⟨_, hmem.1, rfl⟩, _, hb, rfl⟩
  -- the map on the new manifold
  obtain ⟨f₁, hf₁, hf₁k⟩ := exists_circleMap_surgery eU (hF.isClosed_core.union hF'.isClosed_core)
    hUF hf hdeg
  have hKc : k '' K = sphereCore (k ∘ thinSphere δ F) ∪ sphereCore (k ∘ thinSphere δ F') := by
    rw [sphereCore_surgery hδ, sphereCore_surgery hδ, ← image_union]
  rw [hKc] at hf₁
  have hFk := eg.sphereTube
  have hfin₁ : (sphereCore (k ∘ thinSphere δ F) ∩ sphereCore (k ∘ thinSphere δ F')).Finite := by
    rw [hinter]
    exact s.finite_toSet.image _
  obtain ⟨x₀, r₀, hr₀, hd₀⟩ := hF.exists_meridian_avoiding hF'.isClosed_core
    (by rw [hs.1]; exact s.finite_toSet.image _)
  -- a meridian with its radius
  let r₁ := r₀ / δ
  have hr₁ : 0 < r₁ := div_pos hr₀ hδ
  let ρ : ℝ := δ / √(1 + r₁ ^ 2) * r₁
  have hρ : 0 < ρ := mul_pos (div_pos hδ (Real.sqrt_pos.2 (by positivity))) hr₁
  have hle : ∀ v : R2, ‖squash δ v‖ ≤ δ * ‖v‖ := fun v => by
    rw [norm_squash hδ]
    exact mul_le_mul_of_nonneg_right (div_le_self hδ.le (Real.one_le_sqrt.2
      (le_add_of_nonneg_right (sq_nonneg _)))) (norm_nonneg _)
  have hsq : ∀ v : R2, ‖v‖ ≤ r₁ → ‖squash δ v‖ ≤ r₀ := fun v hv =>
    (hle v).trans ((mul_le_mul_of_nonneg_left hv hδ.le).trans_eq (mul_div_cancel₀ _ hδ.ne'))
  have hd₁' : ∀ v : R2, ‖v‖ ≤ r₁ →
      (k ∘ thinSphere δ F) (x₀, v) ∉ sphereCore (k ∘ thinSphere δ F') := by
    intro v hv
    rw [sphereCore_surgery hδ]
    rintro ⟨a, ha, hae⟩
    refine hd₀ _ (hsq v hv) ?_
    have hvU : F (x₀, squash δ v) ∉ circleCore U := fun ⟨x, hx, hxe⟩ =>
      hd (x₀, squash δ v) (norm_squash_lt hδ _)
        ⟨x, ⟨by simp [show x.1 = 0 from hx], trivial⟩, hxe⟩
    rwa [← eU.injOn (hKU a (Or.inr ha)) hvU hae]
  have hρ₀ : ρ ≤ r₀ := by
    have h1 : ‖squash δ (r₁ • circleVector (1 : Circle))‖ = ρ := by
      rw [norm_squash hδ, norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hr₁.le]
    rw [← h1]
    exact hsq _ (by rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hr₁.le])
  have hwin : Circle.winding (fun z => f₁ ((k ∘ thinSphere δ F) (x₀, planeVector z))) 0 r₁ = 1 := by
    refine Eq.trans ?_ (hw x₀ ρ hρ fun v hv => hd₀ v (hv.trans hρ₀))
    have e : ∀ (t : ℝ) (u : Circle), planeVector (0 + t * u) = t • circleVector u := fun t u => by
      rw [zero_add, ← Complex.real_smul, map_smul]; rfl
    have hfun : (fun u : Circle => f₁ ((k ∘ thinSphere δ F) (x₀, planeVector (0 + r₁ * u)))) =
        fun u : Circle => f (F (x₀, planeVector (0 + ρ * u))) := by
      funext u
      show f₁ (k (F (x₀, squash δ (planeVector (0 + r₁ * u))))) = _
      rw [hf₁k _ fun x hx hxe =>
        hd (x₀, squash δ (planeVector (0 + r₁ * u))) (norm_squash_lt hδ _)
          ⟨x, ⟨mem_closedBall_zero_iff.2 hx, trivial⟩, hxe⟩, e, e]
      show f (F (x₀, squash δ (r₁ • circleVector u))) = _
      rw [squash, norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hr₁.le, smul_smul]
    unfold Circle.winding
    by_cases hc : Continuous fun u : Circle => f (F (x₀, planeVector (0 + ρ * u)))
    · rw [dif_pos (hfun ▸ hc), dif_pos hc]
      simp only [hfun]
    · rw [dif_neg (hfun ▸ hc), dif_neg hc]
  have hcl := classesOff_eq_of_circleMap hFk eg'.sphereTube hfin₁ (fun p hp' => by
      have hp2 : (k ∘ thinSphere δ F) (p, 0) ∈
          (fun p => (k ∘ thinSphere δ F) (p, 0)) '' ↑s := hinter ▸ ⟨⟨(p, 0), rfl, rfl⟩, hp'⟩
      obtain ⟨p', hps, hpe⟩ := hp2
      obtain rfl : p' = p := (Prod.ext_iff.1 (hFk.injective hpe)).1
      exact hcross p' hps)
    (@IsExchange.subsingleton_homologyOne_compl _ _ _ _ _ hZ₁.1 eg)
    (@IsExchange.subsingleton_homologyOne_compl _ _ _ _ _ hZ₁'.1 eg') hf₁
    fun x r hr hx => (hFk.winding_meridian_eq eg'.sphereTube.isClosed_core hfin₁ hf₁ hr hr₁ hx
      hd₁').trans hwin
  exact ⟨δ, hδ, ⟨hM₁, hZ₁, hZ₁', ⟨T₁, g₁, eg⟩, ⟨T₁', g₁', eg'⟩, hcl⟩, hinter, hcross⟩

end HandleCalculus.Wall
