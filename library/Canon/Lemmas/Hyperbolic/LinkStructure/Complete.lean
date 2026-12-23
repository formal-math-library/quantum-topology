/-
The complete hyperbolic structure on the complement of a link.
-/
import Canon.Hyperbolic.LinkConeVolume
import Canon.Hyperbolic.Volume
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantIntegral
import Canon.Lemmas.Hyperbolic.KillingHopf
import Canon.Lemmas.Hyperbolic.LinkStructure.PathMetric
import Canon.Lemmas.Topology.OrbitMetric

/-!
# The complete structure on a link complement

In a complete hyperbolic structure of finite volume on the complement of a link the small meridians
leave every compact set.  So they lie in the cusps, and their holonomy is parabolic or trivial.
Hence the complete structure is the deformed structure with all parameters `0`.

## Main results

* `Hyperbolic.CompleteStructure.hasMeridianHolonomy`
* `Hyperbolic.deformedLinkVolume_zero`
-/

open Set Metric Topology Real

noncomputable section

namespace Hyperbolic

open IsDeformedLinkStructure

variable {N : Type*} [TopologicalSpace N] {L : Set N}

namespace CompleteStructure

/-- A map from the plane times a line to a hyperbolic manifold lifts to hyperbolic space, and if the
map is periodic an element of the group carries the lift to itself. -/
theorem exists_lift_prod {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {q : ℂ × ℝ → X}
    (hq : Continuous q) (hper : ∀ w s, q (w + 2 * π * Complex.I, s) = q (w, s)) :
    ∃ D : ℂ × ℝ → UpperHalfSpace, Continuous D ∧ (∀ p, S.proj (D p) = q p) ∧
      ∃ γ ∈ S.Γ, ∀ w s, D (w + 2 * π * Complex.I, s) = γ (D (w, s)) := by
  obtain ⟨P, hP⟩ := S.proj_surj (q 0)
  obtain ⟨D, ⟨-, hD⟩, -⟩ := S.proj_isCoveringMap.existsUnique_continuousMap_lifts ⟨q, hq⟩ 0 P hP
  have hD' : ∀ p, S.proj (D p) = q p := congrFun hD
  obtain ⟨γ, hγ, h⟩ := S.proj_eq_iff_exists_mem.1 (show S.proj (D 0) =
    S.proj (D (0 + 2 * π * Complex.I, 0)) by rw [hD', hD', hper]; rfl)
  refine ⟨D, D.continuous, hD', γ, hγ, fun w s => ?_⟩
  have h1 : (fun p : ℂ × ℝ => D (p.1 + 2 * π * Complex.I, p.2)) = fun p => γ (D p) := by
    refine (T2Space.isSeparatedMap S.proj).eq_of_comp_eq
      S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective (by fun_prop)
      (γ.continuous.comp D.continuous) (funext fun p => ?_) 0 h.symm
    rw [Function.comp_apply, Function.comp_apply, S.proj_apply_of_mem hγ, hD', hD', hper]
  exact congrFun h1 (w, s)

/-- **Small loops lie in the cusps.** -/
theorem exists_translation_of_subset {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) {E : Set UpperHalfSpace} (hE : IsPreconnected E)
    (hsub : ∀ p ∈ E, S.proj p ∈ ⋃ i, S.deepCusp (g i) 1) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ S.Γ) {p : UpperHalfSpace} (hp : p ∈ E) (hp' : γ p ∈ E) :
    ∃ (F : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : ℂ),
      ∀ q, F (γ q) = UpperHalfSpace.shift w (F q) := by
  have key : ∀ i j, ∀ δ ∈ S.Γ, ∀ δ' ∈ S.Γ, (δ '' horoball (g i) ∩ δ' '' horoball (g j)).Nonempty →
      i = j ∧ δ'⁻¹ * δ ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
    rintro i j δ hδ δ' hδ' ⟨_, ⟨u, hu, rfl⟩, u', hu', he⟩
    refine h.eq_of_nonempty i j _ (S.Γ.mul_mem (S.Γ.inv_mem hδ') hδ) ⟨u', ⟨u, hu, ?_⟩, hu'⟩
    exact δ'.symm_apply_eq.2 he.symm
  let U : Fin k × S.Γ → Set UpperHalfSpace := fun i => i.2.1 '' horoball (g i.1)
  have hU : ∀ i j, U i = U j ∨ Disjoint (U i) (U j) := fun i j => by
    rcases (U i ∩ U j).eq_empty_or_nonempty with h0 | h0
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 h0)
    obtain ⟨h1, h2⟩ := key i.1 j.1 _ i.2.2 _ j.2.2 h0
    have h3 := image_horoball_of_mem_closure (h.shift_meridian i.1) (h.shift_longitude i.1) h2
    refine Or.inl ?_
    change i.2.1 '' horoball (g i.1) = j.2.1 '' horoball (g j.1)
    rw [← h1]
    conv_rhs => rw [← h3, image_image]
    exact image_congr fun x _ => (j.2.1.apply_symm_apply (i.2.1 x)).symm
  have hcov : E ⊆ ⋃ i, U i := fun q hq => by
    obtain ⟨i, u, hu, hq'⟩ := mem_iUnion.1 (hsub q hq)
    obtain ⟨δ, hδ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hq'
    exact mem_iUnion.2 ⟨(i, ⟨δ, hδ⟩), u, hu, rfl⟩
  obtain ⟨⟨i, δ, hδ⟩, hi⟩ := hE.exists_subset_of_subset_iUnion ⟨p, hp⟩
    (fun i => i.2.1.toHomeomorph.isOpenMap _ (isOpen_horoball _)) hU hcov
  obtain ⟨u, hu, rfl⟩ := hi hp
  obtain ⟨-, h1⟩ := key i i (γ * δ) (S.Γ.mul_mem hγ hδ) δ hδ ⟨_, ⟨u, hu, rfl⟩, hi hp'⟩
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) h1
  refine ⟨(δ * moebius (g i))⁻¹, w, fun q => ?_⟩
  obtain ⟨q, rfl⟩ := (δ * moebius (g i)).surjective q
  have h2 : γ ((δ * moebius (g i)) q) = (δ * moebius (g i)) (UpperHalfSpace.shift w q) :=
    δ.symm_apply_eq.1 (hw q)
  rw [h2]
  exact ((δ * moebius (g i)).symm_apply_apply _).trans
    (congrArg _ ((δ * moebius (g i)).symm_apply_apply q).symm)

/-- **The meridians of a complete structure of finite volume are parabolic or trivial.** -/
theorem hasMeridianHolonomy [T2Space N] {S : CompleteStructure ↥Lᶜ} (hS : S.IsOriented)
    (hvol : S.volume ≠ ⊤) {m : MetricSpace ↥Lᶜ} (hm : ∀ P, ∃ U ∈ 𝓝 P, ∀ Q ∈ U, ∀ Q' ∈ U,
      m.dist (S.proj Q) (S.proj Q') = dist Q Q') {y : N} (hyL : y ∈ L)
    {φ : OpenPartialHomeomorph N (ℂ × ℝ)} (hy : y ∈ φ.source) (htar : φ.target = univ)
    (hL : ∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0) : HasMeridianHolonomy L m y 0 := by
  have hφ : Continuous φ.symm := (φ.symm.isOpenEmbedding htar).continuous
  have hLv : ∀ v, φ.symm v ∈ L ↔ v.1 = 0 := fun v => by
    have hv : v ∈ φ.target := htar ▸ mem_univ v
    rw [hL _ (φ.map_target hv), φ.right_inv hv]
  let q : ℂ × ℝ → ↥Lᶜ := fun p => ⟨φ.symm (Complex.exp p.1, p.2), fun h =>
    Complex.exp_ne_zero _ ((hLv _).1 h)⟩
  have hq : Continuous q := (hφ.comp (by fun_prop)).subtype_mk _
  obtain ⟨D, hDc, hD, γ, hγ, hturn⟩ := S.exists_lift_prod hq fun w s => by
    simp only [q, Complex.exp_periodic w]
  obtain ⟨k, m', l, g, a, b, h⟩ := Checks.ChernSimonsMetric.exists_isCuspCoordinates hS hvol
  have hK := (h.isCompact_compl_iUnion_deepCusp 1).image continuous_subtype_val
  have hyφ : φ.symm (0, (φ y).2) = y := by
    rw [← (hL y hy).1 hyL, Prod.mk.eta, φ.left_inv hy]
  obtain ⟨c, hc, hball⟩ := Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl.preimage hφ)
    ((0 : ℂ), (φ y).2) (by
      rintro ⟨x, -, hx⟩
      exact x.2 ((hx.trans hyφ) ▸ hyL))
  let T : Set (ℂ × ℝ) := {z : ℂ | z.re < log c} ×ˢ ball (φ y).2 c
  have hT : IsPreconnected T := ((convex_halfSpace_re_lt _).prod (convex_ball _ _)).isPreconnected
  have hsub : ∀ P ∈ D '' T, S.proj P ∈ ⋃ i, S.deepCusp (g i) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hD]
    by_contra hp'
    refine hball (show (Complex.exp p.1, p.2) ∈ ball ((0 : ℂ), (φ y).2) c from ?_) ⟨q p, hp', rfl⟩
    rw [mem_ball, Prod.dist_eq, dist_zero_right, Complex.norm_exp]
    exact max_lt ((lt_log_iff_exp_lt hc).1 hp.1) hp.2
  have hp₀ : (((log c - 1 : ℝ) : ℂ), (φ y).2) ∈ T := ⟨by simp, mem_ball_self hc⟩
  obtain ⟨F, w, hF⟩ := exists_translation_of_subset h (hT.image D hDc.continuousOn) hsub hγ
    (mem_image_of_mem D hp₀) (by
      rw [← hturn]
      exact mem_image_of_mem D ⟨by simp, mem_ball_self hc⟩)
  refine ⟨φ, fun p => F (D p), ⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩, hy, htar, hL,
    fun p => ?_, rfl, by simp, fun w' s => ?_, fun h => (h rfl).elim⟩
  · obtain ⟨U, hU, h1⟩ := hm (D p)
    refine ⟨D ⁻¹' U, hDc.continuousAt hU, fun r hr r' hr' x x' hx hx' => ?_⟩
    obtain rfl : q r = x := Subtype.ext hx
    obtain rfl : q r' = x' := Subtype.ext hx'
    rw [F.dist_eq, ← h1 _ hr _ hr', hD, hD]
  · rw [moebius_translation]
    exact (congrArg F (hturn w' s)).trans (hF _)

/-- The volume of a complete structure is that of every metric for which the projection is a local
isometry. -/
theorem hausdorffVolume_eq_volume {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (S : CompleteStructure X) (e : X ≃ Y) (hloc : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ ball p r, ∀ q' ∈ ball p r, dist (e (S.proj q)) (e (S.proj q')) = dist q q') ∧
        (fun q => e (S.proj q)) '' ball p r = ball (e (S.proj p)) r) :
    hausdorffVolume 3 Y = S.volume := by
  have := FiniteTypeFoundations.countable_group S
  have := FiniteTypeFoundations.measurableConstSMul_group S
  have := FiniteTypeFoundations.smulInvariantMeasure_group S
  have : ContinuousConstSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.continuous⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.proj_isQuotientCoveringMap.disjoint
  have h1 : ∀ p ∈ F, ∀ γ ∈ S.Γ, γ p ∈ F → γ = 1 := fun p hp γ hγ h =>
    congrArg Subtype.val ((hF p).unique (y₁ := ⟨γ, hγ⟩) (y₂ := 1) h (by rwa [one_smul]))
  rw [hausdorffVolume_eq_of_locally_isometric 3 (fun p => e (S.proj p)) hloc hFm ?_ ?_,
    ← UpperHalfSpace.volume_eq_euclideanHausdorffMeasure]
  · refine le_antisymm (le_iSup₂_of_le F ⟨hFm, fun γ hγ hne => ?_⟩ le_rfl) (iSup₂_le fun B hB => ?_)
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ h
      exact hne (h1 p hp γ hγ h)
    · exact MeasureTheory.measure_le_of_forall_disjoint_of_covers (G := S.Γ) hB.1
        (fun γ hγ => hB.2 γ γ.2 fun h => hγ (Subtype.ext h)) hFm fun p => (hF p).exists
  · intro p hp q hq h
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 (e.injective h)
    rw [h1 p hp γ hγ hq]
    rfl
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨p, hp⟩ := S.proj_surj (e.symm y)
    obtain ⟨γ, hγ, -⟩ := hF p
    exact ⟨γ • p, hγ, (congrArg e ((S.proj_apply_of_mem γ.2 p).trans hp)).trans
      (e.apply_symm_apply y)⟩

end CompleteStructure

/-- **The complete structure on the complement of a link** is the deformed structure with all
parameters `0`. -/
theorem exists_isDeformedLinkStructure_zero [T2Space N] [PathConnectedSpace ↥Lᶜ] (hL : IsClosed L)
    (hflat : ∀ y ∈ L, ∃ φ : OpenPartialHomeomorph N (ℂ × ℝ), y ∈ φ.source ∧ φ.target = univ ∧
      ∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0)
    {S : CompleteStructure ↥Lᶜ} (hS : S.IsOriented) (hvol : S.volume ≠ ⊤) {Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] (e : ↥Lᶜ ≃ₜ Y) (hloc : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ ball p r, ∀ q' ∈ ball p r, dist (e (S.proj q)) (e (S.proj q')) = dist q q') ∧
        (fun q => e (S.proj q)) '' ball p r = ball (e (S.proj p)) r)
    (hfin : hausdorffVolume 3 Y < ⊤) :
    ∃ m, IsDeformedLinkStructure L (fun _ => 0) m ∧
      @deformedVolume.metricVolume _ m = hausdorffVolume 3 Y := by
  have hK : deformedLinkVolume.cusps L (fun _ => 0) = L :=
    Subset.antisymm (fun x ⟨h, _⟩ => h) fun x h => ⟨h, rfl⟩
  let e' := (Homeomorph.setCongr (congrArg compl hK)).trans e
  have he : e' '' {u | (u : N) ∈ L} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun u hu => u.2 (hK.ge hu))
  have hY : IsConeManifold Y (e' '' {u | (u : N) ∈ L}) 0 := by
    rw [he]
    refine ⟨fun y _ => ?_, fun y hy => (notMem_empty y hy).elim⟩
    obtain ⟨p, hp⟩ := S.proj_surj (e.symm y)
    obtain ⟨r, hr, h1, h2⟩ := hloc p
    have := ConeModel.HasSmoothChart.of_image_ball _ p hr h1 h2
    rwa [hp, e.apply_symm_apply] at this
  have : SecondCountableTopology ↥Lᶜ :=
    S.proj_isQuotientCoveringMap.toIsQuotientMap.secondCountableTopology
      S.proj_isCoveringMap.isLocalHomeomorph.isOpenMap
  have := e.symm.secondCountableTopology
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := Branched.exists_pathMetric hL hK.subset e' hY
  refine ⟨m, ⟨h1, h2, h3, h4.trans_lt hfin, fun y => ?_⟩, h4⟩
  obtain ⟨φ, hy, htar, hφ⟩ := hflat y y.2
  refine CompleteStructure.hasMeridianHolonomy hS hvol (fun P => ?_) y.2 hy htar hφ
  obtain ⟨r, hr, h6, h7⟩ := hloc P
  obtain ⟨r', hr', h8⟩ := h5 (e (S.proj P))
  refine ⟨ball P (min r r'), ball_mem_nhds P (lt_min hr hr'), fun Q hQ Q' hQ' => ?_⟩
  have hr₀ := ball_subset_ball (x := P) (min_le_left r r')
  have hmem : ∀ Q ∈ ball P (min r r'), e (S.proj Q) ∈ ball (e (S.proj P)) r' := fun Q hQ => by
    rw [mem_ball, h6 Q (hr₀ hQ) P (mem_ball_self hr)]
    exact hQ.trans_le (min_le_right _ _)
  let i : ↥Lᶜ → ↥(deformedLinkVolume.cusps L fun _ => 0)ᶜ := fun x => ⟨x, fun h => x.2 (hK.le h)⟩
  rw [← h6 Q (hr₀ hQ) Q' (hr₀ hQ')]
  exact h8 _ _ (i (S.proj Q)) (i (S.proj Q')) rfl rfl (hmem Q hQ) (hmem Q' hQ')

/-- With all parameters `0` the metric is complete. -/
theorem IsDeformedLinkStructure.completeSpace {m : MetricSpace ↥Lᶜ}
    (h : IsDeformedLinkStructure L (fun _ => 0) m) : @CompleteSpace _ m.toUniformSpace := by
  obtain ⟨-, -, ⟨m', -, hc, hm'⟩, -, -⟩ := h
  have hK : deformedLinkVolume.cusps L (fun _ => 0) = L :=
    Subset.antisymm (fun x ⟨h, _⟩ => h) fun x h => ⟨h, rfl⟩
  exact IsometryEquiv.completeSpace ⟨Equiv.setCongr (congrArg compl hK.symm),
    Isometry.of_dist_eq fun x x' => hm' _ _ x.2 x'.2⟩

/-- A complete metric which is hyperbolic near each point comes from a complete structure. -/
theorem exists_volume_eq_hausdorffVolume {X : Type*} [t : TopologicalSpace X] [ConnectedSpace X]
    (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    (hc : @CompleteSpace X m.toUniformSpace) (h : ∀ y, @ConeModel.HasSmoothChart X m y) :
    ∃ S : CompleteStructure X, S.volume = @hausdorffVolume 3 X m.toEMetricSpace := by
  subst hm
  obtain ⟨S, hS⟩ := KillingHopf.exists_completeStructure_of_hasSmoothChart X h
  exact ⟨S, (S.hausdorffVolume_eq_volume (Equiv.refl X) hS).symm⟩

/-- With all parameters `0` the volume is that of a complete structure. -/
theorem IsDeformedLinkStructure.exists_volume_eq [ConnectedSpace ↥Lᶜ] {m : MetricSpace ↥Lᶜ}
    (h : IsDeformedLinkStructure L (fun _ => 0) m) :
    ∃ S : CompleteStructure ↥Lᶜ, S.volume = @deformedVolume.metricVolume _ m :=
  exists_volume_eq_hausdorffVolume m h.1 h.completeSpace fun y => h.2.1.1.1 y (notMem_empty y)

/-- A complete structure of finite volume is the deformed structure with all parameters `0`, and its
volume is the volume of the metric. -/
theorem CompleteStructure.exists_isDeformedLinkStructure [T2Space N] [PathConnectedSpace ↥Lᶜ]
    (hL : IsClosed L) (hflat : ∀ y ∈ L, ∃ φ : OpenPartialHomeomorph N (ℂ × ℝ), y ∈ φ.source ∧
      φ.target = univ ∧ ∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0) {S : CompleteStructure ↥Lᶜ}
    (hS : S.IsOriented) (hvol : S.volume ≠ ⊤) :
    ∃ m, IsDeformedLinkStructure L (fun _ => 0) m ∧
      @deformedVolume.metricVolume _ m = S.volume := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
  obtain ⟨m, htop, -, hc, -, hloc⟩ := OrbitMetric.exists_metricSpace_of_homeomorph
    (G := S.Γ) (E := UpperHalfSpace)
    (hfin := fun c r => ((S.properlyDiscontinuous c r).preimage
      Subtype.val_injective.injOn).subset fun γ hγ => ⟨γ.2, hγ⟩)
    (fun γ p h => Subtype.ext (S.free γ γ.2 p h)) S.homeomorph
  let e := @Homeomorph.mk _ _ instTopologicalSpaceSubtype m.toUniformSpace.toTopologicalSpace
    (Equiv.refl ↥Lᶜ) (by rw [htop]; exact continuous_id) (by rw [htop]; exact continuous_id)
  have hv := @CompleteStructure.hausdorffVolume_eq_volume _ _ _ m S (Equiv.refl _) hloc
  obtain ⟨m', hm', h⟩ := @exists_isDeformedLinkStructure_zero _ _ _ _ _ hL hflat S hS hvol
    _ m hc e hloc (hv.trans_lt hvol.lt_top)
  exact ⟨m', hm', h.trans hv⟩

/-- **The complete structure.** With all parameters `0` the volume is the hyperbolic volume of the
complement. -/
theorem deformedLinkVolume_zero [T2Space N] [PathConnectedSpace ↥Lᶜ] (hL : IsClosed L)
    (hflat : ∀ y ∈ L, ∃ φ : OpenPartialHomeomorph N (ℂ × ℝ), y ∈ φ.source ∧ φ.target = univ ∧
      ∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0) (hor : ∀ S : CompleteStructure ↥Lᶜ, S.IsOriented) :
    deformedLinkVolume L (fun _ => 0) = Hyperbolic.volume ↥Lᶜ := by
  refine le_antisymm (le_iInf fun S => ?_) (le_iInf fun ⟨m, hm⟩ => ?_)
  · rcases eq_or_ne S.volume ⊤ with hvol | hvol
    · exact hvol ▸ le_top
    obtain ⟨m, hm, h⟩ := S.exists_isDeformedLinkStructure hL hflat (hor S) hvol
    exact (iInf_le (fun m : {m // IsDeformedLinkStructure L (fun _ => 0) m} =>
      @deformedVolume.metricVolume _ m.1) ⟨m, hm⟩).trans_eq h
  · obtain ⟨S, hS⟩ := hm.exists_volume_eq
    exact (iInf_le _ S).trans_eq hS

end Hyperbolic
