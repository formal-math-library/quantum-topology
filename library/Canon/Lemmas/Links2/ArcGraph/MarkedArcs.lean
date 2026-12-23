/-
Ideal arcs of a punctured surface as arcs of the closed surface with marked points.
-/
import Canon.Lemmas.Checks.Teichmuller.IdealArcPaths
import Canon.Lemmas.Links2.ArcGraph.Extension
import Canon.Lemmas.Manifold.SphereBall
import Canon.MarkedSurface.TaggedArc.Arc
import Canon.Published2.ArcGraph

/-!
# Ideal arcs and marked points

Let `M` be a finite set of points of a closed surface `S`.  An ideal arc of the surface without the points of
`M` becomes an arc of `S` with the marked points `M` if its ends are added.
-/

namespace Published2.ArcGraph

open Set Topology Teichmuller

/-- The unit circle without one of its points is connected. -/
theorem isPreconnected_circle_diff (z₀ : Metric.closedBall (0 : ℂ) 1) (h₀ : ‖(z₀ : ℂ)‖ = 1) :
    IsPreconnected ({z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {z₀}) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have h := (Manifold.isConnected_compl_singleton_sphere 1
    (⟨z₀, by simpa using h₀⟩ : Metric.sphere (0 : ℂ) 1)).isPreconnected.image
      (fun z => (⟨z, Metric.sphere_subset_closedBall z.2⟩ : Metric.closedBall (0 : ℂ) 1))
      (by fun_prop)
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, hne⟩
    refine ⟨⟨z, by simpa using hz⟩, fun h => hne (Subtype.ext ?_), rfl⟩
    exact congrArg (fun w : Metric.sphere (0 : ℂ) 1 => (w : ℂ)) h
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by simp, fun h => hz (Subtype.ext ?_)⟩
    exact congrArg (fun w : Metric.closedBall (0 : ℂ) 1 => (w : ℂ)) h

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [BoundarylessManifold I S] [T2Space S] {M : Finset S}

omit [ChartedSpace H S] [BoundarylessManifold I S] [TopologicalSpace H] in
/-- A simple closed curve is no segment. -/
theorem eq_of_image_circle_eq_range {γ : unitInterval → S} (hγ : Continuous γ)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {d : Metric.closedBall (0 : ℂ) 1 → S} (hd : Continuous d) (hdi : Function.Injective d)
    (h : d '' {z | ‖(z : ℂ)‖ = 1} = range γ) : γ 0 = γ 1 := by
  by_contra hne
  have hγi : Function.Injective γ := fun s t hst => by
    rcases hinj s t hst with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact (hne hst).elim
    · exact (hne hst.symm).elim
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨z₂, hz₂, hdz₂⟩ : γ m ∈ d '' {z | ‖(z : ℂ)‖ = 1} := h ▸ mem_range_self m
  have hP := (isPreconnected_circle_diff z₂ hz₂).image d hd.continuousOn
  rw [image_sdiff hdi, h, image_singleton, hdz₂] at hP
  have hcl (K : Set unitInterval) (hK : IsClosed K) : IsClosed (γ '' K) := hγ.isClosedMap K hK
  obtain ⟨x, ⟨hx, hxm⟩, ⟨s, hs, rfl⟩, t, ht, hts⟩ := isPreconnected_closed_iff.1 hP (γ '' Iic m) (γ '' Ici m)
    (hcl _ isClosed_Iic) (hcl _ isClosed_Ici)
    (by
      rintro _ ⟨⟨t, rfl⟩, -⟩
      exact (le_total t m).imp (fun h => ⟨t, h, rfl⟩) fun h => ⟨t, h, rfl⟩)
    ⟨γ 0, ⟨⟨0, rfl⟩, fun h => by simpa [m, Subtype.ext_iff] using hγi h⟩, 0,
      (bot_le : ⊥ ≤ m), rfl⟩
    ⟨γ 1, ⟨⟨1, rfl⟩, fun h => by
      have := congrArg Subtype.val (hγi h)
      norm_num [m] at this⟩, 1, (le_top : m ≤ ⊤), rfl⟩
  obtain rfl := hγi hts
  exact hxm (congrArg γ (le_antisymm hs ht))

/-- A simple curve between marked points bounds a disc without marked points exactly when it cuts out an
unpunctured monogon. -/
theorem exists_disc_iff_cutsOut {γ : unitInterval → S} (hγ : Continuous γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hM : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) :
    (∃ d : C(Metric.closedBall (0 : ℂ) 1, S), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range γ ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ (M : Set S)ᶜ) ↔
      MarkedSurface.CutsOutUnpuncturedPolygon I M (range γ) := by
  have hend {t : unitInterval} (ht : γ t ∈ M) : γ t = γ 0 ∨ γ t = γ 1 := by
    by_contra! h
    exact hM t (fun h' => h.1 (congrArg γ h')) (fun h' => h.2 (congrArg γ h')) ht
  constructor
  · rintro ⟨d, hd, hC, hdM⟩
    have h01 := eq_of_image_circle_eq_range hγ hinj d.continuous hd.injective hC
    obtain ⟨z₀, hz₀, hdz₀⟩ : γ 0 ∈ d '' {z | ‖(z : ℂ)‖ = 1} := hC ▸ mem_range_self 0
    have hz₀' : ‖(z₀ : ℂ)‖ = 1 := hz₀
    have hne : (z₀ : ℂ) ≠ 0 := fun h => by simp [h] at hz₀'
    let r (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
      ⟨z₀ * z, by
        rw [mem_closedBall_zero_iff, norm_mul, hz₀', one_mul]
        exact mem_closedBall_zero_iff.1 z.2⟩
    have hr : Continuous r := by fun_prop
    have hri : Function.Injective r := fun z w h => Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val h))
    have hrn (z : Metric.closedBall (0 : ℂ) 1) : ‖(r z : ℂ)‖ = ‖(z : ℂ)‖ := by
      rw [norm_mul, hz₀', one_mul]
    refine ⟨fun z => d (r z), d.continuous.comp hr, fun z w h => Or.inl (hri (hd.injective h)), ?_, ?_, ?_⟩
    · rw [← hC]
      rintro _ ⟨w, hw, rfl⟩
      have hw' : ‖(w : ℂ)‖ = 1 := hw
      have hn : ‖(z₀ : ℂ)⁻¹ * w‖ = 1 := by rw [norm_mul, norm_inv, hz₀', hw', inv_one, one_mul]
      refine ⟨⟨(z₀ : ℂ)⁻¹ * w, by rw [mem_closedBall_zero_iff, hn]⟩, by simpa using hn, congrArg d ?_⟩
      exact Subtype.ext (mul_inv_cancel_left₀ hne _)
    · rintro _ ⟨z, hz, rfl⟩
      exact Or.inl (hC ▸ ⟨r z, (hrn z).trans (by simpa using hz), rfl⟩)
    · intro z hz
      have hrz : ‖(r z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 (r z).2)
        (not_lt.1 fun h => hdM ⟨r z, h, rfl⟩ hz)
      have hCz : d (r z) ∈ range γ := hC ▸ ⟨r z, hrz, rfl⟩
      refine ⟨Or.inl ?_, hCz⟩
      obtain ⟨t, ht⟩ := hCz
      have h2 : d (r z) = d z₀ := by
        rw [hdz₀, ← ht]
        exact (hend (ht ▸ hz)).elim id fun h => h.trans h01.symm
      have h3 : (z₀ : ℂ) * z = z₀ * 1 := by
        rw [mul_one]
        exact congrArg Subtype.val (hd.injective h2)
      exact mul_left_cancel₀ hne h3
  · rintro ⟨e, he, hei, hC, hC', heM⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty] at hC'
    simp only [mem_sphere_zero_iff_norm] at hC hC'
    have hcirc := hC'.antisymm hC
    have hinj' : Function.Injective e := by
      intro z w hzw
      by_contra hne
      have hzM := ((hei z w hzw).resolve_left hne).1
      have hne' : (z : ℂ) ≠ w := fun h => hne (Subtype.ext h)
      -- the two vertices are the marked point `e z`
      have hP {v : Metric.closedBall (0 : ℂ) 1} (hv : (v : ℂ) = 1 ∨ (v : ℂ) = -1) : e v = e z := by
        have key : v = z ∨ v = w := by
          rcases (heM z hzM).1 with h1 | h1 <;> rcases (heM w (hzw ▸ hzM)).1 with h2 | h2
          · exact (hne' (h1.trans h2.symm)).elim
          · exact hv.imp (fun h => Subtype.ext (h.trans h1.symm)) fun h => Subtype.ext (h.trans h2.symm)
          · exact hv.symm.imp (fun h => Subtype.ext (h.trans h1.symm)) fun h => Subtype.ext (h.trans h2.symm)
          · exact (hne' (h1.trans h2.symm)).elim
        rcases key with rfl | rfl
        · rfl
        · exact hzw.symm
      have hmem {v : Metric.closedBall (0 : ℂ) 1} (hv : ‖(v : ℂ)‖ = 1) (hv1 : (v : ℂ) ≠ 1)
          (hv2 : (v : ℂ) ≠ -1) : e v ∈ γ '' Ioo 0 1 := by
        obtain ⟨t, ht⟩ : e v ∈ range γ := hcirc ▸ ⟨v, hv, rfl⟩
        have hvM : e v ∉ M := fun h => (heM v h).1.elim hv1 hv2
        exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 fun h => hvM (ht ▸ h ▸ h0),
          unitInterval.lt_one_iff_ne_one.2 fun h => hvM (ht ▸ h ▸ h1)⟩, ht⟩
      have hcl (K : Set (Metric.closedBall (0 : ℂ) 1)) (hK : IsClosed K) : IsClosed (e '' K) :=
        he.isClosedMap K hK
      have hn : IsClosed {v : Metric.closedBall (0 : ℂ) 1 | ‖(v : ℂ)‖ = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have him : Continuous fun v : Metric.closedBall (0 : ℂ) 1 => (v : ℂ).im := by fun_prop
      obtain ⟨_, ⟨t, ht, rfl⟩, ⟨v, hv, hvt⟩, u, hu, hut⟩ := isPreconnected_closed_iff.1
        (isPreconnected_Ioo.image γ hγ.continuousOn)
        (e '' ({v | ‖(v : ℂ)‖ = 1} ∩ {v | 0 ≤ (v : ℂ).im})) (e '' ({v | ‖(v : ℂ)‖ = 1} ∩ {v | (v : ℂ).im ≤ 0}))
        (hcl _ (hn.inter (isClosed_le continuous_const him)))
        (hcl _ (hn.inter (isClosed_le him continuous_const)))
        (by
          rintro _ ⟨t, -, rfl⟩
          obtain ⟨v, hv, hvt⟩ : γ t ∈ e '' {v | ‖(v : ℂ)‖ = 1} := hcirc ▸ mem_range_self t
          exact (le_total 0 (v : ℂ).im).imp (fun h => ⟨v, ⟨hv, h⟩, hvt⟩) fun h => ⟨v, ⟨hv, h⟩, hvt⟩)
        ⟨e ⟨Complex.I, by simp⟩, hmem (by simp) (fun h => by simpa using congrArg Complex.im h)
          (fun h => by simpa using congrArg Complex.im h), _, ⟨by simp, by simp⟩, rfl⟩
        ⟨e ⟨-Complex.I, by simp⟩, hmem (by simp) (fun h => by simpa using congrArg Complex.im h)
          (fun h => by simpa using congrArg Complex.im h), _, ⟨by simp, by simp⟩, rfl⟩
      have htM := hM t ht.1.ne' ht.2.ne
      have hvu := (hei v u (hvt.trans hut.symm)).resolve_right fun h => htM (hvt ▸ h.1)
      have hv0 : (v : ℂ).im = 0 := le_antisymm (hvu ▸ hu.2) hv.2
      have hv1 : (v : ℂ) = 1 ∨ (v : ℂ) = -1 := by
        have h2 : |(v : ℂ).re| = 1 := by
          have h3 : ‖(v : ℂ)‖ = 1 := hv.1
          rwa [← Complex.re_add_im (v : ℂ), hv0, Complex.ofReal_zero, zero_mul, add_zero,
            Complex.norm_real] at h3
        exact (eq_or_eq_neg_of_abs_eq h2).imp (fun h => Complex.ext h hv0)
          fun h => Complex.ext (by simpa using h) (by simpa using hv0)
      exact htM (hvt ▸ hP hv1 ▸ hzM)
    refine ⟨⟨e, he⟩, (he.isClosedEmbedding hinj').isEmbedding, hcirc, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hzM
    have hz' : ‖(z : ℂ)‖ < 1 := hz
    rcases (heM z hzM).1 with h | h <;> simp [h] at hz'

variable [CompactSpace S]

/-- An ideal arc with its ends added is an arc between marked points. -/
theorem isSimpleArcCurve_closure {A : Set ↥(M : Set S)ᶜ}
    (hA : IsIdealArc (Subtype.val : ↥(M : Set S)ᶜ → S) A) :
    MarkedSurface.IsSimpleArcCurve I M (closure (Subtype.val '' A)) ∧
      Subtype.val ⁻¹' closure (Subtype.val '' A) = A := by
  obtain ⟨P, Q, γ, hP, hQ, hinj, himg, hd⟩ := (Checks.isIdealArc_iff_exists_path .subtypeVal A).1 hA
  rw [Subtype.range_coe, notMem_compl_iff] at hP hQ
  have hM (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) : γ t ∉ M := fun h => by
    obtain ⟨x, -, hx⟩ : γ t ∈ Subtype.val '' A := himg ▸
      ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩, rfl⟩
    exact x.2 (hx ▸ h)
  have hend {t : unitInterval} (h : t = 0 ∨ t = 1) : γ t ∈ M := by
    rcases h with rfl | rfl
    · exact γ.source.symm ▸ hP
    · exact γ.target.symm ▸ hQ
  have hinj' (s t : unitInterval) (h : γ s = γ t) : s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    by_cases hs : s = 0 ∨ s = 1
    · have ht : t = 0 ∨ t = 1 := by
        by_contra! ht
        exact hM t ht.1 ht.2 (h ▸ hend hs)
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    · have ht : ¬ (t = 0 ∨ t = 1) := fun ht => hM s (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))
        (h ▸ hend ht)
      rw [not_or] at hs ht
      exact Or.inl (hinj ⟨unitInterval.pos_iff_ne_zero.2 hs.1, unitInterval.lt_one_iff_ne_one.2 hs.2⟩
        ⟨unitInterval.pos_iff_ne_zero.2 ht.1, unitInterval.lt_one_iff_ne_one.2 ht.2⟩ h)
  have hpre : Subtype.val ⁻¹' range γ = A := by
    ext x
    constructor
    · rintro ⟨t, ht⟩
      have h0 : ¬ (t = 0 ∨ t = 1) := fun h => x.2 (ht ▸ hend h)
      rw [not_or] at h0
      obtain ⟨y, hy, hyx⟩ : γ t ∈ Subtype.val '' A := himg ▸
        ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 h0.1, unitInterval.lt_one_iff_ne_one.2 h0.2⟩, rfl⟩
      rwa [← Subtype.ext (hyx.trans ht)]
    · intro hx
      obtain ⟨t, -, ht⟩ : (x : S) ∈ γ '' Ioo 0 1 := himg.symm ▸ mem_image_of_mem _ hx
      exact ⟨t, ht⟩
  rw [← himg, ← Checks.range_eq_closure_image]
  refine ⟨⟨⟨γ, γ.continuous, rfl, hend (Or.inl rfl), hend (Or.inr rfl), hinj', fun t h0 h1 =>
    ⟨hM t h0 h1, ?_⟩⟩, ?_⟩, hpre⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact notMem_empty _
  · rw [Subtype.range_coe] at hd
    exact fun h => hd ((exists_disc_iff_cutsOut I γ.continuous (hend (Or.inl rfl)) (hend (Or.inr rfl))
      hinj' hM).2 h)

/-- An arc between marked points without its ends is an ideal arc. -/
theorem isIdealArc_preimage {C : Set S} (hC : MarkedSurface.IsSimpleArcCurve I M C) :
    IsIdealArc (Subtype.val : ↥(M : Set S)ᶜ → S) (Subtype.val ⁻¹' C) ∧
      closure (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥(M : Set S)ᶜ)) = C := by
  obtain ⟨⟨γ, hγ, rfl, h0, h1, hinj, hM⟩, hC⟩ := hC
  let δ : Path (γ 0) (γ 1) := ⟨⟨γ, hγ⟩, rfl, rfl⟩
  have himg : δ '' Ioo 0 1 = Subtype.val '' (Subtype.val ⁻¹' range γ : Set ↥(M : Set S)ᶜ) := by
    rw [Subtype.image_preimage_coe]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(hM t ht.1.ne' ht.2.ne).1, t, rfl⟩
    · rintro ⟨hx, t, rfl⟩
      exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 fun h => hx (h ▸ h0),
        unitInterval.lt_one_iff_ne_one.2 fun h => hx (h ▸ h1)⟩, rfl⟩
  refine ⟨(Checks.isIdealArc_iff_exists_path .subtypeVal _).2 ⟨γ 0, γ 1, δ, ?_, ?_, ?_, himg, ?_⟩, ?_⟩
  · rw [Subtype.range_coe, notMem_compl_iff]
    exact h0
  · rw [Subtype.range_coe, notMem_compl_iff]
    exact h1
  · intro s hs t ht h
    rcases hinj s t h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact (hs.1.ne' h).elim
    · exact (hs.2.ne h).elim
  · rw [Subtype.range_coe]
    exact fun h => hC ((exists_disc_iff_cutsOut I hγ h0 h1 hinj fun t ht ht' => (hM t ht ht').1).1 h)
  · rw [← himg, ← Checks.range_eq_closure_image]
    rfl

omit [BoundarylessManifold I S] [T2Space S] [CompactSpace S] [ChartedSpace H S] in
/-- Isotopies of the closed surface that fix the marked points are isotopies of the punctured surface. -/
theorem mk_preimage_eq {C C' : Set S} (h : MarkedSurface.AmbientIsotopic (↑M) C C') :
    IsotopyClass.mk (Subtype.val ⁻¹' C : Set ↥(M : Set S)ᶜ) = IsotopyClass.mk (Subtype.val ⁻¹' C') := by
  obtain ⟨h, hc, h0, hfix, rfl⟩ := h
  let k (t : unitInterval) : ↥(M : Set S)ᶜ ≃ₜ ↥(M : Set S)ᶜ := (h t).subtype fun x => not_congr
    ⟨fun hx => (hfix t x hx).symm ▸ hx, fun hx => (h t).injective (hfix t _ hx) ▸ hx⟩
  refine Quot.sound ⟨k 1, ContinuousMap.HomotopicWith.symm ⟨⟨⟨⟨fun p => k p.1 p.2, ?_⟩, fun x => ?_,
    fun _ => rfl⟩, fun t => (k t).isHomeomorph⟩⟩, ?_⟩
  · exact Continuous.subtype_mk (hc.comp (continuous_id.prodMap continuous_subtype_val)) _
  · exact Subtype.ext (congrArg (fun f : S ≃ₜ S => f x) h0)
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyM : y ∈ (M : Set S)ᶜ := fun hM => x.2 (hyx ▸ (hfix 1 y hM).symm ▸ hM)
      exact ⟨⟨y, hyM⟩, hy, Subtype.ext hyx⟩

/-- The arc between marked points `x` without its ends, as a vertex of the arc graph. -/
def unmark (x : MarkedSurface.Arc I M) : ArcClass (Subtype.val : ↥(M : Set S)ᶜ → S) :=
  Quot.lift (fun C : {C : Set S // MarkedSurface.IsSimpleArcCurve I M C} =>
    (⟨IsotopyClass.mk (Subtype.val ⁻¹' C.1), _, (isIdealArc_preimage I C.2).1, rfl⟩ :
      ArcClass (Subtype.val : ↥(M : Set S)ᶜ → S)))
    (fun _ _ h => Subtype.ext (mk_preimage_eq h)) x

variable [LocallyConnectedSpace S]

/-- The ideal arcs of the punctured surface are the arcs between the marked points. -/
theorem bijective_unmark : Function.Bijective (unmark I (S := S) (M := M)) := by
  have hf : (range (Subtype.val : ↥(M : Set S)ᶜ → S))ᶜ.Finite := by
    rw [Subtype.range_coe, compl_compl]
    exact M.finite_toSet
  constructor
  · intro x y hxy
    induction x using Quot.ind with | mk C => ?_
    induction y using Quot.ind with | mk C' => ?_
    obtain ⟨k, hk, hkC⟩ := IsotopyClass.isotopicArcs_of_mk_eq (congrArg Subtype.val hxy)
    obtain ⟨h, hc, h0, hfix, hh⟩ := exists_isotopy_extension .subtypeVal hf hk
    refine Quot.sound ⟨h, hc, h0, fun t x hx => hfix t x ?_, ?_⟩
    · rw [Subtype.range_coe]
      exact not_not.2 hx
    · rw [← (isIdealArc_preimage I C.2).2, ← (isIdealArc_preimage I C'.2).2, (h 1).image_closure, ← hkC,
        image_image, image_image]
      exact congrArg closure (image_congr fun x _ => hh x)
  · rintro ⟨_, A, hA, rfl⟩
    obtain ⟨h1, h2⟩ := isSimpleArcCurve_closure I hA
    exact ⟨MarkedSurface.Arc.mk _ h1, Subtype.ext (congrArg IsotopyClass.mk h2)⟩

/-- Neighbours in the arc graph are different compatible arcs. -/
theorem adj_unmark_iff {x y : MarkedSurface.Arc I M} :
    (arcGraph (Subtype.val : ↥(M : Set S)ᶜ → S)).Adj (unmark I x) (unmark I y) ↔ x ≠ y ∧ x.Compatible y := by
  have hf : (range (Subtype.val : ↥(M : Set S)ᶜ → S))ᶜ.Finite := by
    rw [Subtype.range_coe, compl_compl]
    exact M.finite_toSet
  refine (and_congr_left' (bijective_unmark I).injective.ne_iff).trans (and_congr_right fun hne => ?_)
  have key {x : MarkedSurface.Arc I M} {A : Set ↥(M : Set S)ᶜ} (hA : IsotopyClass.mk A = (unmark I x).1) :
      ∃ C, x.IsRepresentative C ∧ Subtype.val ⁻¹' C = A := by
    obtain ⟨A', hA', h⟩ := (unmark I x).2
    obtain ⟨h1, h2⟩ := isSimpleArcCurve_closure I (isIdealArc_of_mk_eq .subtypeVal hf (h.trans hA.symm) hA')
    exact ⟨_, ⟨h1, (bijective_unmark I).injective
      (Subtype.ext ((congrArg IsotopyClass.mk h2).trans hA))⟩, h2⟩
  constructor
  · rintro ⟨A, B, hA, hB, hd⟩
    obtain ⟨C, hC, rfl⟩ := key hA
    obtain ⟨C', hC', rfl⟩ := key hB
    refine Or.inr ⟨C, C', hC, hC', fun z hz => ?_⟩
    by_contra hzM
    have hz' : (⟨z, hzM⟩ : ↥(M : Set S)ᶜ) ∈ Subtype.val ⁻¹' C := hz.1
    exact disjoint_left.1 hd hz' hz.2
  · rintro (h | ⟨C, C', ⟨hC, rfl⟩, ⟨hC', rfl⟩, h⟩)
    · exact (hne h).elim
    · exact ⟨_, _, rfl, rfl, disjoint_left.2 fun z hz hz' => z.2 (h ⟨hz, hz'⟩)⟩

end Published2.ArcGraph
