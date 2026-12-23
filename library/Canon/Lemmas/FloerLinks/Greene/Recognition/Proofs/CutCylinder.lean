/-
A handlebody of genus two cut into a cylinder over a band of its surface.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.BandCylinder
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Manifold3.SmoothHandlebody
import Canon.Models.InvarianceOfDomain.Final

/-!
# The cut cylinder over a band

Let a band of the surface of a handlebody of genus two be crossed once by a curve null in the
handlebody and let the rim of a disc of the handlebody miss both, the surface off the rim being
connected.  Dehn's lemma makes the crossing curve bound a disc, the band has the middle of the
band as a dual curve, so the two discs cut the handlebody into a ball, and the band, slit along the
crossing curve, is a seamed disc at the bottom of that ball.

## Main results

* `FloerLinks.Greene.exists_cylinderCut_of_crossing`: the cut cylinder.
-/

open Set Metric Topology BorderedFloer.Gluing FloerAnalysis.TwoHandleLink
open scoped Real Manifold ContDiff unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- A curve of the surface of a handlebody of the sphere which bounds a continuous disc in it
bounds an embedded one that meets the surface exactly along the curve. -/
theorem exists_embeddedDisc_of_null {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℕ}
    {H F : Set X} (Φ : H ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : H, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {γ : Circle → X} (hγ : IsEmbedding γ) (hγH : range γ ⊆ H) (hγF : range γ ⊆ F)
    {f : closedBall (0 : ℂ) 1 → X} (hf : Continuous f) (hfH : ∀ z, f z ∈ H)
    (hfγ : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → f z = γ u) :
    ∃ D : closedBall (0 : ℂ) 1 → X, IsEmbedding D ∧ range D ⊆ H ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧ D '' {z | ‖(z : ℂ)‖ = 1} = range γ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨V₁, V₂, hV⟩ := Manifold3.exists_isHeegaardSplitting_sphere g
  obtain ⟨e, he⟩ := hV.exists_homeomorph_fst
  let E : H ≃ₜ V₁ := Φ.trans e.symm
  have hE : ∀ x : H, (x : X) ∈ F ↔ (E x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ V₂ :=
    fun x => by simp [E, hΦ, he]
  let γ' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun u => E ⟨γ u, hγH (mem_range_self u)⟩
  have hγ' : IsEmbedding γ' :=
    IsEmbedding.subtypeVal.comp (E.isEmbedding.comp (hγ.codRestrict _ _))
  obtain ⟨D, hD, hDV, hDb, hDγ⟩ := Bridge.exists_attachingDisc hV hγ'
    (range_subset_iff.2 fun u => ⟨(E _).2, (hE _).1 (hγF (mem_range_self u))⟩)
    (f := fun z => (E ⟨f z, hfH z⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (continuous_subtype_val.comp (E.continuous.comp (hf.subtype_mk _)))
    (range_subset_iff.2 fun z => (E _).2)
    (fun z u hz => congrArg (fun x => (E x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (Subtype.ext (hfγ z u hz)))
  let D' : closedBall (0 : ℂ) 1 → X := fun z => E.symm ⟨D z, hDV (mem_range_self z)⟩
  refine ⟨D', IsEmbedding.subtypeVal.comp (E.symm.isEmbedding.comp (hD.codRestrict _ _)),
    range_subset_iff.2 fun z => (E.symm _).2, fun z => ?_, ?_⟩
  · rw [hE, E.apply_symm_apply, hDb]
  · have key : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D' z = γ u :=
      fun z u hz => by
        change (E.symm _ : X) = γ u
        simp only [hDγ z u hz, γ', Subtype.coe_eta, Homeomorph.symm_apply_apply]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩,
        (key z ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ rfl).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, Circle.norm_coe u,
        key _ u rfl⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A band of a surface with a curve across it: the middle of the band crosses the curve once, so
the curve and a closed set off both, whose complement is connected, do not separate. -/
theorem isConnected_compl_union_of_band {a : ℝ × ℝ → S} (hac : Continuous a)
    (haper : ∀ t x, a (t + 2 * π, x) = a (t, x))
    (hainj : ∀ s t x y, a (s, x) = a (t, y) → x = y ∧ ∃ m : ℤ, s - t = m * (2 * π))
    {K C : Set S} (hK : IsClosed K) (hKc : IsPreconnected Kᶜ) (hC : Surface.IsSimpleClosedCurve C)
    (hKC : Disjoint K C) (hKa : ∀ t, a (t, 0) ∉ K)
    (hCa : ∀ t x : ℝ, |x| ≤ 1 → (a (t, x) ∈ C ↔ ∃ m : ℤ, t = m * (2 * π))) :
    IsConnected (K ∪ C)ᶜ := by
  have hper : Function.Periodic (fun t => a (t, 0)) (2 * π) := fun t => haper t 0
  let γ : Circle → S := Manifold.circleDescent fun t => a (t, 0)
  have hexp : ∀ t, γ (Circle.exp t) = a (t, 0) := fun t => Manifold.circleDescent_exp hper t
  have hγc : Continuous γ := by
    refine (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.exp.continuous
      fun z => ⟨(z : ℂ).arg, Circle.exp_arg z⟩).continuous_iff.2 ?_
    exact (hac.comp (continuous_id.prodMk continuous_const)).congr fun t => (hexp t).symm
  have hγi : Function.Injective γ := fun u v h => by
    rw [← Circle.exp_arg u, ← Circle.exp_arg v, hexp, hexp] at h
    obtain ⟨-, m, hm⟩ := hainj _ _ _ _ h
    rw [← Circle.exp_arg u, ← Circle.exp_arg v, Circle.exp_eq_exp]
    exact ⟨m, by linarith⟩
  have hd : Surface.IsSimpleClosedCurve (range γ) :=
    ⟨γ, (hγc.isClosedEmbedding hγi).isEmbedding, rfl⟩
  have hdK : Disjoint (range γ) K := by
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩
    rw [← Circle.exp_arg u, hexp]
    exact hKa _
  have hbd : ∀ s : ℝ, |s.arctan| < π / 2 := fun s =>
    abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan s], Real.arctan_lt_pi_div_two s⟩
  have hx : ∀ s : ℝ, |s.arctan / 2| ≤ 1 := fun s => by
    rw [abs_div, abs_two]
    linarith [hbd s, Real.pi_lt_four]
  let φ : ℝ × ℝ → S := fun q => a (q.2.arctan, q.1.arctan / 2)
  have hφc : Continuous φ := hac.comp (by fun_prop)
  have hzero : ∀ (s : ℝ) (m : ℤ), |s| < 2 * π → s = m * (2 * π) → m = 0 := fun s m hs hm => by
    rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hs
    have : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have hφi : Function.Injective φ := fun q q' h => by
    obtain ⟨h1, m, hm⟩ := hainj _ _ _ _ h
    obtain rfl := hzero _ m (by
      linarith [abs_sub q.2.arctan q'.2.arctan, hbd q.2, hbd q'.2, Real.pi_pos]) hm
    refine Prod.ext (Real.arctan_injective (by linarith)) (Real.arctan_injective ?_)
    simpa [sub_eq_zero] using hm
  have hφo : IsOpenEmbedding φ := IsOpenEmbedding.of_continuous_injective_isOpenMap hφc hφi
    (InvarianceOfDomain.isOpenMap_of_charted (E := ℝ × ℝ) (F := EuclideanSpace ℝ (Fin 2))
      (by simp) hφc hφi)
  have hCφ : ∀ q, φ q ∈ C ↔ q.2 = 0 := fun q => by
    rw [hCa _ _ (hx q.1)]
    refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
    obtain rfl := hzero _ m (by linarith [hbd q.2, Real.pi_pos]) hm
    simpa [Real.arctan_eq_zero_iff] using hm
  have hcross : Surface.CrossOnce C (range γ) := by
    refine ⟨φ, hφo, ?_, Set.ext hCφ, Set.ext fun q => ⟨?_, ?_⟩⟩
    · ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨hy, u, rfl⟩
        rw [← Circle.exp_arg u, hexp] at hy ⊢
        obtain ⟨m, hm⟩ := (hCa _ _ (by simp)).1 hy
        rw [hm, hper.int_mul_eq m]
        simp [φ]
      · rintro rfl
        exact ⟨(hCφ _).2 rfl, 1, by simpa [φ] using hexp 0⟩
    · rintro ⟨u, hu⟩
      rw [← Circle.exp_arg u, hexp] at hu
      have := (hainj _ _ _ _ hu).1
      change q.1 = 0
      refine Real.arctan_injective ?_
      linarith [Real.arctan_zero]
    · intro h
      refine ⟨Circle.exp q.2.arctan, ?_⟩
      rw [hexp]
      simp [φ, show q.1 = 0 from h]
  refine ⟨⟨a (π, 0), ?_⟩, Surface.isPreconnected_compl_union_of_crossOnce
    (fun z => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) z).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph,
      mem_chart_source (EuclideanSpace ℝ (Fin 2)) z⟩) hK hKc hC hd hKC hdK hcross⟩
  rintro (h | h)
  · exact hKa π h
  · obtain ⟨m, hm⟩ := (hCa _ _ (by simp)).1 h
    have : ((2 * m : ℤ) : ℝ) = 1 := by
      push_cast
      nlinarith [Real.pi_pos]
    norm_cast at this
    omega

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The cut cylinder over the band.** -/
theorem exists_cylinderCut_of_crossing {H : Set S3} (hH : Manifold3.IsSmoothHandlebody 2 H)
    {a : ℝ → ℝ → S3}
    (hac : Continuous fun p : ℝ × ℝ => a p.1 p.2) (haper : ∀ t x, a (t + 2 * π) x = a t x)
    (hainj : ∀ s t x y, a s x = a t y → x = y ∧ ∃ m : ℤ, s - t = m * (2 * π))
    (haF : ∀ t x, a t x ∈ frontier H)
    {d : ℂ × ℝ → S3} (hd : IsOpenEmbedding d) (hdH : ∀ p, d p ∈ H ↔ ‖p.1‖ ≤ 1)
    (hdF : ∀ p, d p ∈ frontier H ↔ ‖p.1‖ = 1)
    (hda : ∀ p t x, |x| ≤ 1 → d p ≠ a t x)
    (hD : IsConnected (frontier H \ range fun z : Circle => d ((z : ℂ), 0)))
    {e : Circle → S3} (he : IsEmbedding e) (heF : range e ⊆ frontier H)
    (hed : ∀ u p, |p.2| ≤ 1 → e u ≠ d p)
    (hea : ∀ t x : ℝ, |x| ≤ 1 → (a t x ∈ range e ↔ ∃ m : ℤ, t = m * (2 * π)))
    {f : C(closedBall (0 : ℂ) 1, S3)} (hfH : ∀ z, f z ∈ H)
    (hfe : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → f z = e u) :
    ∃ Γ q, IsBandCylinder H (frontier H) a (fun _ : Unit => range fun z : Circle => d ((z : ℂ), 0))
      Γ q := by
  have hFH : frontier H ⊆ H := hH.isCompact.isClosed.frontier_subset
  obtain ⟨Φ, hΦ⟩ := hH.exists_homeomorph_handlebody
  set rim : Circle → S3 := fun z => d ((z : ℂ), 0)
  have hrc : Continuous rim := hd.continuous.comp (by fun_prop)
  -- the discs
  let D₀ : closedBall (0 : ℂ) 1 → S3 := fun z => d ((z : ℂ), 0)
  have hD₀ : IsEmbedding D₀ :=
    hd.isEmbedding.comp ((isEmbedding_prodMkLeft (0 : ℝ)).comp IsEmbedding.subtypeVal)
  have hD₀r : D₀ '' {z | ‖(z : ℂ)‖ = 1} = range rim := by
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, hzx⟩, fun ⟨u, hu⟩ => ?_⟩
    exact ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, Circle.norm_coe u, hu⟩
  obtain ⟨D₁, hD₁, hD₁H, hD₁F, hD₁r⟩ := exists_embeddedDisc_of_null Φ hΦ he
    (heF.trans hFH) heF f.continuous hfH hfe
  have hre : Disjoint (range rim) (range e) := by
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
    exact hed u ((z : ℂ), 0) (by simp) hu
  -- they cut the handlebody into a ball
  obtain ⟨hh⟩ := hH.nonempty_homeomorph_frontier
  let aS : ℝ × ℝ → Surface.standard 2 := fun q => hh ⟨a q.1 q.2, haF _ _⟩
  have hconn : IsConnected
      ((hh '' (Subtype.val ⁻¹' range rim)) ∪ hh '' (Subtype.val ⁻¹' range e))ᶜ := by
    refine isConnected_compl_union_of_band (a := aS) (hh.continuous.comp (hac.subtype_mk _))
      (fun t x => congrArg hh (Subtype.ext (haper t x)))
      (fun s t x y h => hainj s t x y (congrArg Subtype.val (hh.injective h)))
      (hh.isClosedMap _ ((isCompact_range hrc).isClosed.preimage continuous_subtype_val)) ?_
      ⟨fun u => hh ⟨e u, heF (mem_range_self u)⟩, hh.isEmbedding.comp (he.codRestrict _ _), ?_⟩
      ((disjoint_image_iff hh.injective).2 (hre.preimage _)) ?_ ?_
    · rw [← hh.image_compl]
      refine (IsEmbedding.subtypeVal.toIsInducing.isPreconnected_image.1 ?_).image _
        hh.continuous.continuousOn
      rw [← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq]
      exact hD.isPreconnected
    · rw [show (fun u => hh ⟨e u, heF (mem_range_self u)⟩) =
          hh ∘ fun u => ⟨e u, heF (mem_range_self u)⟩ from rfl, range_comp]
      congr 1
      ext y
      simp [Subtype.ext_iff]
    · intro t ht
      obtain ⟨z, hz⟩ := hh.injective.mem_set_image.1 ht
      exact hda ((z : ℂ), 0) t 0 (by simp) hz
    · intro t x hx
      exact (hh.injective.mem_set_image).trans (hea t x hx)
  set c : Unit ⊕ Unit → Set S3 := Sum.elim (fun _ : Unit => range rim) fun _ : Unit => range e
  have hk : IsConnected (frontier H \ ⋃ i, c i) := by
    have hc : ⋃ i, c i = range rim ∪ range e := by
      ext x
      simp [c, Sum.exists]
    have := hconn.image _ (continuous_subtype_val.comp hh.symm.continuous).continuousOn
    rwa [← image_union, ← hh.image_compl, image_comp,
      show hh.symm '' (hh '' _) = _ from hh.toEquiv.symm_image_image _, ← preimage_union,
      ← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq, ← hc] at this
  obtain ⟨G, δ, hcut⟩ := exists_isBallCut_of_discs hFH Φ hΦ (c := c)
    (finTwoEquiv.trans (Equiv.boolEquivPUnitSumPUnit))
    (by
      rintro (i | i)
      · exact ⟨D₀, hD₀, range_subset_iff.2 fun z => (hdH _).2 (mem_closedBall_zero_iff.1 z.2),
          fun z => hdF _, hD₀r⟩
      · exact ⟨D₁, hD₁, hD₁H, hD₁F, hD₁r⟩)
    (by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hij
      exacts [absurd rfl hij, hre, hre.symm, absurd rfl hij]) hk
  -- the band is a neighbourhood of its inner points
  refine exists_isBandCylinder hcut hac haper (hainj _ _ _ _) haF (fun t x hx => ?_)
    (fun _ t x hx => ?_) hea
  · set Q : Set (ℝ × ℝ) := Ioo (t - π) (t + π) ×ˢ Ioo (-1) 1
    have hiQ : InjOn aS Q := fun q hq q' hq' hqq => by
      obtain ⟨h2, m, hm⟩ := hainj _ _ _ _ (congrArg Subtype.val (hh.injective hqq))
      have h1 : (m : ℝ) < 1 := by nlinarith [hq.1.2, hq'.1.1, Real.two_pi_pos]
      have h0 : -1 < (m : ℝ) := by nlinarith [hq.1.1, hq'.1.2, Real.two_pi_pos]
      obtain rfl : m = 0 := by
        have h1' : m < 1 := by exact_mod_cast h1
        have h0' : -1 < m := by exact_mod_cast h0
        omega
      exact Prod.ext (by simpa [sub_eq_zero] using hm) h2
    have hopen : IsOpen (aS '' Q) := InvarianceOfDomain.isOpen_image_of_charted
      (E := ℝ × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (by simp) (isOpen_Ioo.prod isOpen_Ioo)
      (hh.continuous.comp (hac.subtype_mk _)).continuousOn hiQ
    refine Filter.mem_of_superset (mem_nhds_subtype_iff_nhdsWithin.1 ((hopen.preimage
      hh.continuous).mem_nhds (x := ⟨a t x, haF t x⟩) ⟨(t, x), ⟨⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩, abs_lt.1 hx⟩, rfl⟩)) ?_
    rintro _ ⟨y, ⟨q, hq, hqy⟩, rfl⟩
    obtain rfl := hh.injective hqy
    exact ⟨q, ⟨mem_univ _, Ioo_subset_Icc_self hq.2⟩, rfl⟩
  · rintro ⟨z, hz⟩
    exact hda _ _ _ hx hz

end FloerLinks.Greene

end
