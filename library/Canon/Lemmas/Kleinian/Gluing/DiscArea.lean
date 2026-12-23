/-
The area of the deformed surface of a disc is bounded independently of the deformation.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Kleinian.AreaBound.Deformed
import Canon.Lemmas.Kleinian.AreaBound.FuchsianCover
import Canon.Lemmas.Kleinian.FiniteArea.CompactCusps
import Canon.Lemmas.Kleinian.Gluing.Data
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Kleinian.Gluing.DiscTiling
import Canon.Lemmas.Kleinian.Gluing.ProjectiveGroup

/-!
# The area of a deformed surface

A Jordan disc of finite area modulo a discrete group has a Fuchsian model in a Riemann map, whose
cover by balls and horodiscs is finite up to the group.  The Riemann maps of the disc and of its
image under a homeomorphism extend to the closed unit disc, so between the closed discs there is
an equivariant map, and the area of the deformed surface is bounded by the number of members of
the cover up to the group, whatever the homeomorphism.

## Main results

* `Kleinian.Gluing.exists_discExtension`: a Riemann map extended to the closed unit disc.
* `Kleinian.Gluing.exists_discGroup`: the Fuchsian model and its cover.
* `Kleinian.Gluing.exists_area_bound`: the bound, for groups of bounded index.
* `Kleinian.Gluing.exists_tile_area_bound`: the bound for fundamental sets of the image.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open Kleinian.AreaBound Kleinian.FiniteArea Kleinian.PoincareSeries Kleinian.Skinning
  Kleinian.Uniformisation Kleinian.Univalent
open scoped ENNReal MatrixGroups OnePoint UpperHalfPlane

namespace Kleinian.Gluing

/-- **A Riemann map of a Jordan disc up to the circle.** -/
theorem exists_discExtension {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hi : InjOn h {z | 0 < z.im})
    (him : ((↑) ∘ h) '' {z : ℂ | 0 < z.im} = U) :
    ∃ E : ℂ → OnePoint ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      (∀ z : ℍ, E (discCoord UpperHalfPlane.I z) = (h z : OnePoint ℂ)) ∧
      E '' closedBall 0 1 = closure U ∧ ∀ u ∈ closedBall (0 : ℂ) 1, E u ∈ U ↔ u ∈ ball 0 1 := by
  set W := h '' {z : ℂ | 0 < z.im}
  have hW : ((↑) '' W : Set (OnePoint ℂ)) = U := by rw [← him, image_comp]
  have hWo : IsOpen W := OnePoint.isOpen_image_coe.1 (hW ▸ hU.isOpen)
  obtain ⟨F, hFc, hFi, hFh, -, hFcl⟩ := exists_riemann_extension
    hU.isSimpleClosedCurve_frontier hWo
    (fun z hz => disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hU.isOpen).symm
      (hW ▸ mem_image_of_mem _ hz)) (by rw [hW]) hd ⟨mapsTo_image _ _, hi, subset_rfl⟩
  rw [hW] at hFcl
  set C := (sphereMoebius cayley).symm
  have hC : C '' ((↑) '' closedBall (0 : ℂ) 1) = closedUpper := by
    rw [← image_cayley_closedUpper, image_image]
    simp [C]
  have hmaps : MapsTo (fun u : ℂ => C (u : OnePoint ℂ)) (closedBall (0 : ℂ) 1) closedUpper :=
    fun u hu => hC ▸ mem_image_of_mem _ (mem_image_of_mem _ hu)
  have himg : (fun u : ℂ => F (C (u : OnePoint ℂ))) '' closedBall (0 : ℂ) 1 = closure U := by
    rw [← hFcl, ← hC, image_image, image_image]
  have hcoord : ∀ z : ℍ, C ((discCoord UpperHalfPlane.I z : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) :=
    fun z => by
      have hne : (z : ℂ) + I ≠ 0 := fun e => by
        have := congrArg Complex.im e
        simp at this
        linarith [z.im_pos]
      rw [Homeomorph.symm_apply_eq, sphereMoebius_apply, cayley_smul_coe, if_neg hne]
      simp [discCoord, sub_eq_add_neg]
  have hE : ∀ z : ℍ, F (C ((discCoord UpperHalfPlane.I z : ℂ) : OnePoint ℂ)) =
      (h z : OnePoint ℂ) := fun z => by rw [hcoord, hFh _ z.im_pos]
  have hEi : InjOn (fun u : ℂ => F (C (u : OnePoint ℂ))) (closedBall (0 : ℂ) 1) :=
    hFi.comp (C.injective.comp OnePoint.coe_injective).injOn hmaps
  refine ⟨fun u : ℂ => F (C (u : OnePoint ℂ)), hFc.comp
    (C.continuous.comp OnePoint.continuous_coe).continuousOn hmaps, hEi, hE, himg,
    fun u hu => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · rw [← him] at h'
    obtain ⟨w, hw, hwu⟩ := h'
    have := hEi (ball_subset_closedBall (discCoord_mem_ball _ ⟨w, hw⟩)) hu
      ((hE ⟨w, hw⟩).trans hwu)
    exact this ▸ discCoord_mem_ball _ _
  · show F (C (u : OnePoint ℂ)) ∈ U
    rw [← discCoord_discChart UpperHalfPlane.I h', hE, ← him]
    exact ⟨_, mapsTo_discChart _ h', rfl⟩

/-- A matrix maps the closed disc into itself. -/
theorem mapsTo_discMoebius (x : SL(2, ℝ)) :
    MapsTo (discMoebius x) (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
  have h : MapsTo (discMoebius x) (ball (0 : ℂ) 1) (ball 0 1) := fun u hu => by
    rw [← discCoord_discChart UpperHalfPlane.I hu, discMoebius_discCoord]
    exact discCoord_mem_ball _ _
  intro u hu
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hu ⊢
  exact (((continuousOn_discMoebius x) u (closure_ball_subset_closedBall hu)).mono
    ball_subset_closedBall).mem_closure hu h

/-- Matrices that compose on the half-plane compose on the closed disc. -/
theorem discMoebius_eqOn {x y z : SL(2, ℝ)} (h : ∀ w : ℍ, x • w = y • z • w) :
    EqOn (discMoebius x) (discMoebius y ∘ discMoebius z) (closedBall 0 1) := by
  refine EqOn.of_subset_closure (fun u hu => ?_) (continuousOn_discMoebius x)
    ((continuousOn_discMoebius y).comp (continuousOn_discMoebius z) (mapsTo_discMoebius z))
    ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
  rw [comp_apply, ← discCoord_discChart UpperHalfPlane.I hu, discMoebius_discCoord,
    discMoebius_discCoord, discMoebius_discCoord, h]

/-- **The Fuchsian model of a disc of finite area**: in an extended Riemann map the elements that
preserve the disc act as real matrices, which have a cover of the disc finite up to them. -/
theorem exists_discGroup {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) :
    ∃ E : ℂ → OnePoint ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' closedBall 0 1 = closure U ∧ (∀ u ∈ closedBall (0 : ℂ) 1, E u ∈ U ↔ u ∈ ball 0 1) ∧
      (∀ g ∈ G ⊓ setStabiliser U ⊓ orientationPreserving, ∃ x : SL(2, ℝ), ∀ u ∈ ball (0 : ℂ) 1,
        E (discMoebius x u) = sphereMap g (E u)) ∧
      ∃ (A : Type) (S : A → Set ℂ) (s : A → ℂ) (A₀ : Finset A),
        (∀ a, s a ∈ closedBall (0 : ℂ) 1) ∧ (∀ a, IsOpen (S a)) ∧ ball (0 : ℂ) 1 ⊆ (⋃ a, S a) ∧
        (∀ ξ ∈ sphere (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < δ →
          ∀ a, z ∈ S a → dist (s a) ξ < ε) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∃ g ∈ G ⊓ setStabiliser U ⊓ orientationPreserving,
          ∃ x : SL(2, ℝ), (∀ u ∈ ball (0 : ℂ) 1, E (discMoebius x u) = sphereMap g (E u)) ∧
            ∀ a, z ∈ S a → ∃ a₀ ∈ A₀, s a = discMoebius x (s a₀) := by
  obtain ⟨B, h, D, hd, hi, him, hDsub, hDm, hDfin, hcov⟩ := hfa
  set W := h '' {z : ℂ | 0 < z.im}
  have hW : ((↑) '' W : Set (OnePoint ℂ)) = moebiusAtInfinity B '' U := by
    rw [← him, image_comp]
  -- the group in the normalisation of the map
  set Λ := (G ⊓ setStabiliser U).comap moebius
  set H := projectiveGroup (G ⊓ setStabiliser U) B
  have hH : DiscreteTopology H :=
    discreteTopology_projectiveGroup
      (DiscreteTopology.of_subset hG (Subgroup.comap_mono inf_le_left))
  have hact : ∀ M : SL(2, ℂ), ∀ p : OnePoint ℂ,
      Hyperbolic.sphereMoebius (QuotientGroup.mk' _ ((MulAut.conj B).toMonoidHom M)) p =
        moebiusAtInfinity B (moebiusAtInfinity M (moebiusAtInfinity B⁻¹ p)) := fun M p => by
    show moebiusAtInfinity (B * M * B⁻¹) p = _
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul]
  have hmemU : ∀ w ∈ W, moebiusAtInfinity B⁻¹ (w : OnePoint ℂ) ∈ U := fun w hw => by
    obtain ⟨p, hp, hpw⟩ := hW.subset (mem_image_of_mem _ hw)
    rwa [← hpw, moebiusAtInfinity_inv_apply]
  have hHV : ∀ a ∈ H, ∀ z ∈ W,
      ∃ w ∈ W, Hyperbolic.sphereMoebius a (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩ z hz
    have hp : moebiusAtInfinity M (moebiusAtInfinity B⁻¹ (z : OnePoint ℂ)) ∈ U := by
      rw [← sphereMap_moebius]
      exact (mem_setStabiliser.1 (Subgroup.mem_inf.1 hM).2).subset
        (mem_image_of_mem _ (hmemU z hz))
    obtain ⟨w, hw, hwe⟩ := hW.symm.subset (mem_image_of_mem (moebiusAtInfinity B) hp)
    exact ⟨w, hw, by rw [hact, hwe]⟩
  -- the real matrices
  obtain ⟨Γ, hΓ, hΓmem⟩ := exists_chartGroup hd hi rfl hHV hH
  have hmem : ∀ w : ℍ, h w ∈ W := fun w => mem_image_of_mem h w.im_pos
  have hplane : ∀ {M : SL(2, ℂ)}, M ∈ Λ → ∀ {x : SL(2, ℝ)},
      (∀ w : ℍ, h ↑(x • w) =
        planeMap (QuotientGroup.mk' _ ((MulAut.conj B).toMonoidHom M)) (h w)) →
      ∀ w : ℍ, moebiusAtInfinity B⁻¹ (h ↑(x • w) : OnePoint ℂ) =
        sphereMap (moebius M) (moebiusAtInfinity B⁻¹ (h w : OnePoint ℂ)) :=
    fun {M} hM {x} hx w => by
    rw [hx, (planeMap_mem hHV ⟨_, ⟨_, hM, rfl⟩, rfl⟩ (hmem w)).2.2, hact,
      moebiusAtInfinity_inv_apply, sphereMap_moebius]
  have hmatrix : ∀ g ∈ G ⊓ setStabiliser U ⊓ orientationPreserving, ∃ x ∈ Γ, ∀ w : ℍ,
      moebiusAtInfinity B⁻¹ (h ↑(x • w) : OnePoint ℂ) =
        sphereMap g (moebiusAtInfinity B⁻¹ (h w : OnePoint ℂ)) := by
    rintro _ ⟨hg, M, rfl⟩
    obtain ⟨x, hx⟩ := exists_chartMatrix hd hi rfl hHV ⟨_, ⟨M, hg, rfl⟩, rfl⟩
    exact ⟨x, (hΓmem x).2 ⟨_, ⟨_, ⟨M, hg, rfl⟩, rfl⟩, hx⟩, hplane hg hx⟩
  -- the finite area and the cover
  set D₀ : Set ℍ := UpperHalfPlane.coe ⁻¹' D
  have hD₀ : MeasurableSet D₀ := UpperHalfPlane.measurable_coe hDm
  have hfin : volume D₀ ≠ ⊤ := by
    rw [UpperHalfPlane.volume_eq_lintegral, show UpperHalfPlane.coe '' D₀ = D from
      image_preimage_eq_of_subset fun z hz => ⟨⟨z, hDsub hz⟩, rfl⟩]
    refine (lt_of_eq_of_lt (setLIntegral_congr_fun hDm fun z hz => ?_) hDfin).ne
    have hz0 : 0 < z.im := hDsub hz
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos hz0, div_pow, one_pow]
  have hmeet : ∀ z : ℍ, ∃ x ∈ Γ, x • z ∈ D₀ := fun z => by
    obtain ⟨g, hg, hgop, d, hdD, hd'⟩ := hcov _ (hmemU _ (hmem z))
    obtain ⟨x, hxΓ, hx⟩ := hmatrix g ⟨hg, hgop⟩
    refine ⟨x, hxΓ, ?_⟩
    show ((x • z : ℍ) : ℂ) ∈ D
    rwa [show ((x • z : ℍ) : ℂ) = d from hi (x • z).im_pos (hDsub hdD) (OnePoint.coe_injective (by
      rw [← hx, moebiusAtInfinity_apply_inv] at hd'
      exact hd'.symm))]
  obtain ⟨T, hT, hrep⟩ := exists_finset_isCuspChart Γ hD₀ hfin hmeet
  obtain ⟨R, hR⟩ := exists_dist_le_or_mem_horodisc Γ hD₀ hfin hmeet
  have hcover : ∀ z : ℍ, ∃ x ∈ Γ,
      x • z ∈ closedBall UpperHalfPlane.I R ∨ ∃ g ∈ T, x • z ∈ horodisc g := fun z => by
    rcases hR z with ⟨γ, hγ, hle⟩ | ⟨g, hg, hz⟩
    · refine ⟨γ⁻¹, inv_mem hγ, Or.inl ?_⟩
      rw [Metric.mem_closedBall, dist_comm, ← dist_smul γ, smul_inv_smul]
      exact hle
    · obtain ⟨g', hg', γ, hγ, e⟩ := hrep g hg
      refine ⟨γ⁻¹, inv_mem hγ, Or.inr ⟨g', hg', ?_⟩⟩
      rw [← ((hT g' hg').mul_left hγ).horodisc_eq hg e] at hz
      rwa [horodisc, mem_ofPred_eq, _root_.mul_inv_rev, mul_smul] at hz
  obtain ⟨A, S, s, A₀, hs, hSo, hScov, hlim, hSact⟩ :=
    exists_disc_cover Γ T hT hrep (isCompact_closedBall UpperHalfPlane.I R) hcover
  -- the extended map
  have hV : IsJordanDisc (moebiusAtInfinity B '' U) := by
    simpa only [sphereMap_moebius, funext (sphereMap_moebius B)] using
      hU.sphereMap_image (moebius B)
  obtain ⟨E, hEc, hEi, hEh, hEim, hEU⟩ := exists_discExtension hV hd hi him
  set Bh := moebiusHomeomorph B⁻¹
  have hBU : Bh '' (moebiusAtInfinity B '' U) = U := by
    simp [Bh, image_image, moebiusHomeomorph_apply, moebiusAtInfinity_inv_apply]
  have hequiv : ∀ {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {x : SL(2, ℝ)},
      (∀ w : ℍ, moebiusAtInfinity B⁻¹ (h ↑(x • w) : OnePoint ℂ) =
        sphereMap g (moebiusAtInfinity B⁻¹ (h w : OnePoint ℂ))) →
      ∀ u ∈ ball (0 : ℂ) 1, Bh (E (discMoebius x u)) = sphereMap g (Bh (E u)) := fun hx u hu => by
    rw [← discCoord_discChart UpperHalfPlane.I hu, discMoebius_discCoord, hEh, hEh]
    exact hx _
  refine ⟨fun u => Bh (E u), Bh.continuous.comp_continuousOn hEc,
    Bh.injective.injOn.comp hEi (mapsTo_univ _ _), ?_, fun u hu => ?_, fun g hg => ?_,
    A, S, s, A₀, hs, hSo, hScov, hlim, fun z hz => ?_⟩
  · rw [← image_image Bh, hEim, Bh.image_closure, hBU]
  · rw [← hEU u hu]
    conv_lhs => rw [← hBU]
    exact Bh.injective.mem_set_image
  · obtain ⟨x, -, hx⟩ := hmatrix g hg
    exact ⟨x, hequiv hx⟩
  · obtain ⟨γ, hγ⟩ := hSact z hz
    obtain ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, hx⟩ := (hΓmem γ).1 γ.2
    exact ⟨moebius M, ⟨hM, M, rfl⟩, γ, hequiv (hplane hM hx), hγ⟩

/-- **The uniform bound on the area of a deformed surface.**  Whatever homeomorphism of the sphere
carries a disc of finite area, the groups acting on the half-plane in a Riemann map of the image
as elements preserving the disc do, of index at most `N`, have fundamental domains of area at most
one bound. -/
theorem exists_area_bound {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) (N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (h : ℂ → ℂ),
      DifferentiableOn ℂ h {z | 0 < z.im} → InjOn h {z | 0 < z.im} →
      ((↑) ∘ h) '' {z : ℂ | 0 < z.im} = Φ '' U →
      ∀ (K : Type*) [Group K] [Countable K] [MulAction K ℍ]
        [SMulInvariantMeasure K ℍ (volume : Measure ℍ)] (ρ : K → SL(2, ℝ))
        (f : K → UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (R : Finset (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (F : Set ℍ),
      (∀ (a : K) (w : ℍ), a • w = ρ a • w) →
      (∀ a, f a ∈ G ⊓ setStabiliser U ⊓ orientationPreserving) →
      (∀ (a : K) (w : ℍ), (h ↑(a • w) : OnePoint ℂ) = Φ (sphereMap (f a) (Φ.symm (h w)))) →
      (∀ r ∈ R, r ∈ G ⊓ setStabiliser U ⊓ orientationPreserving) → R.card ≤ N →
      (∀ g ∈ G ⊓ setStabiliser U ⊓ orientationPreserving, ∃ a, ∃ r ∈ R, ∀ p ∈ U,
        sphereMap g p = sphereMap (f a) (sphereMap r p)) →
      IsFundamentalDomain K F (volume : Measure ℍ) → volume F ≤ C := by
  classical
  obtain ⟨E, hEc, hEi, hEim, hEU, hmatrix, A, S, s, A₀, hs, hSo, hScov, hlim, hSact⟩ :=
    exists_discGroup hG hU hfa
  obtain ⟨C, hC, hle⟩ := exists_volume_le_of_extension (N * A₀.card)
  refine ⟨C, hC, fun Φ h hd hi him K _ _ _ _ ρ f R F hρ hf hhf hR hRN hcoset hF => ?_⟩
  choose! x hx using hmatrix
  have hΦU : IsJordanDisc (Φ '' U) := by
    obtain ⟨ψ, rfl⟩ := hU
    exact ⟨ψ.trans Φ, by rw [← image_comp]; rfl⟩
  obtain ⟨E', hE'c, hE'i, hE'h, hE'im, hE'U⟩ := exists_discExtension hΦU hd hi him
  -- the map of the closed discs
  set g : ℂ → ℂ := fun u => invFunOn E' (closedBall 0 1) (Φ (E u))
  have hmemg : ∀ u ∈ closedBall (0 : ℂ) 1, Φ (E u) ∈ E' '' closedBall 0 1 := fun u hu => by
    rw [hE'im, ← Φ.image_closure]
    exact mem_image_of_mem _ (hEim ▸ mem_image_of_mem _ hu)
  have hg : ∀ u ∈ closedBall (0 : ℂ) 1, g u ∈ closedBall (0 : ℂ) 1 ∧ E' (g u) = Φ (E u) :=
    fun u hu => ⟨invFunOn_mem (hmemg u hu), invFunOn_eq (hmemg u hu)⟩
  have hball : ∀ u ∈ closedBall (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ↔ u ∈ ball (0 : ℂ) 1 :=
    fun u hu => by
      rw [← hE'U _ (hg u hu).1, (hg u hu).2, Φ.injective.mem_set_image, hEU u hu]
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hE'c hE'i).comp
      (Φ.continuous.comp_continuousOn hEc) hmemg
  have hgb : MapsTo g (ball 0 1) (ball 0 1) := fun u hu =>
    (hball u (ball_subset_closedBall hu)).2 hu
  have hgs : MapsTo g (sphere 0 1) (sphere 0 1) := fun u hu => by
    have hu' := sphere_subset_closedBall hu
    have hn : g u ∉ ball (0 : ℂ) 1 := fun hb => by
      have := mem_ball_zero_iff.1 ((hball u hu').1 hb)
      rw [mem_sphere_zero_iff_norm.1 hu] at this
      exact lt_irrefl _ this
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (mem_closedBall_zero_iff.1 (hg u hu').1)
      (not_lt.1 fun e => hn (mem_ball_zero_iff.2 e))
  have hgi : InjOn g (sphere 0 1) := fun u hu v hv e => hEi (sphere_subset_closedBall hu)
    (sphere_subset_closedBall hv) (Φ.injective (by
      rw [← (hg u (sphere_subset_closedBall hu)).2, e, (hg v (sphere_subset_closedBall hv)).2]))
  -- the cover enlarged by the representatives
  let S' : A ⊕ (R × A₀) → Set ℂ := Sum.elim S fun _ => ∅
  let s' : A ⊕ (R × A₀) → ℂ := Sum.elim s fun q => discMoebius (x q.1) (s q.2)
  refine hle K ρ F (A ⊕ (R × A₀)) S' s' ((Finset.univ).image Sum.inr)
    (fun a => discMoebius (x (f a))) g hρ hF
    (fun a => ⟨continuousOn_discMoebius _, mapsTo_discMoebius _⟩) hgc hgb hgs hgi ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · intro a u hu z hz
    have hu' := ball_subset_closedBall hu
    have hmov := mapsTo_discMoebius (x (f a)) hu'
    refine hE'i (hg _ hmov).1 (ball_subset_closedBall (discCoord_mem_ball _ _)) ?_
    rw [(hg _ hmov).2, hx _ (hf a) u hu, hE'h, hhf, ← hE'h, ← hz, (hg u hu').2,
      Φ.symm_apply_apply]
  · rintro (a | ⟨r, a₀⟩)
    exacts [hs a, mapsTo_discMoebius _ (hs a₀)]
  · rintro (a | _)
    exacts [hSo a, isOpen_empty]
  · intro u hu
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hScov hu)
    exact mem_iUnion.2 ⟨Sum.inl a, ha⟩
  · intro ξ hξ ε hε
    obtain ⟨δ, hδ, h⟩ := hlim ξ hξ ε hε
    refine ⟨δ, hδ, fun z hz hdist => ?_⟩
    rintro (a | _) ha
    exacts [h z hz hdist a ha, ha.elim]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact Nat.mul_le_mul_right _ hRN
  · intro z hz
    obtain ⟨γ, hγ, y, hy, hya⟩ := hSact z hz
    obtain ⟨a, r, hr, hgr⟩ := hcoset γ hγ
    refine ⟨a, ?_⟩
    rintro (b | _) hb
    swap
    · exact hb.elim
    obtain ⟨a₀, ha₀, hb₀⟩ := hya b hb
    refine ⟨Sum.inr (⟨r, hr⟩, ⟨a₀, ha₀⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    show s b = discMoebius (x (f a)) (discMoebius (x r) (s a₀))
    refine hb₀.trans (discMoebius_eqOn (fun w => ?_) (hs a₀))
    have hc := discCoord_mem_ball UpperHalfPlane.I w
    have hc' : discMoebius (x r) (discCoord UpperHalfPlane.I w) ∈ ball (0 : ℂ) 1 := by
      rw [discMoebius_discCoord]
      exact discCoord_mem_ball _ _
    have key : E (discMoebius y (discCoord UpperHalfPlane.I w)) =
        E (discMoebius (x (f a)) (discMoebius (x r) (discCoord UpperHalfPlane.I w))) := by
      rw [hy _ hc, hgr _ ((hEU _ (ball_subset_closedBall hc)).2 hc), hx _ (hf a) _ hc',
        hx _ (hR r hr) _ hc]
    rw [discMoebius_discCoord, discMoebius_discCoord, discMoebius_discCoord] at key
    have := hEi (ball_subset_closedBall (discCoord_mem_ball _ _))
      (ball_subset_closedBall (discCoord_mem_ball _ _)) key
    exact UpperHalfPlane.ext (by
      simpa only [discChart_discCoord] using congrArg (discChart UpperHalfPlane.I) this)

/-- **The bound for fundamental sets.**  A fundamental set of the deformed group in the image of
the disc has, in a Riemann map, area at most the bound. -/
theorem exists_tile_area_bound {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) (N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (h : ℂ → ℂ) (V D : Set ℂ),
      DifferentiableOn ℂ h {z | 0 < z.im} → InjOn h {z | 0 < z.im} →
      h '' {z : ℂ | 0 < z.im} = V → (↑) '' V = Φ '' U →
      ∀ (K : Type*) [Group K] [Countable K] (T : K → ℂ → ℂ)
        (f : K → UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (R : Finset (UpperHalfSpace ≃ᵢ UpperHalfSpace)),
      IsTiling T V D → (∀ a, f a ∈ G ⊓ setStabiliser U ⊓ orientationPreserving) →
      (∀ (a : K), ∀ z ∈ V, (T a z : OnePoint ℂ) = Φ (sphereMap (f a) (Φ.symm z))) →
      (∀ r ∈ R, r ∈ G ⊓ setStabiliser U ⊓ orientationPreserving) → R.card ≤ N →
      (∀ g ∈ G ⊓ setStabiliser U ⊓ orientationPreserving, ∃ a, ∃ r ∈ R, ∀ p ∈ U,
        sphereMap g p = sphereMap (f a) (sphereMap r p)) →
      volume ((fun τ : ℍ => h τ) ⁻¹' D) ≤ C := by
  obtain ⟨C, hC, hle⟩ := exists_area_bound hG hU hfa N
  refine ⟨C, hC, fun Φ h V D hd hi hV him K _ _ T f R htile hf hT hR hRN hcoset => ?_⟩
  obtain ⟨_, _, _, hM, hsmul, hF⟩ := exists_chartAction hd hi hV htile
  choose ρ hρ using hM
  exact hle Φ h hd hi (by rw [image_comp, hV, him]) K ρ f R _ hρ hf
    (fun a w => by rw [hsmul, hT a _ (hV ▸ mem_image_of_mem h w.im_pos)]) hR hRN hcoset hF

end Kleinian.Gluing
