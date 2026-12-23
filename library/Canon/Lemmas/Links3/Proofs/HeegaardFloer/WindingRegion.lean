import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingFrame
import Canon.Published3.HeegaardDiagram.WindingRegion

/-!
# Winding regions

The proofs about large surgeries wind a longitude in a band about the meridian, with coordinates
`(s, t)`, where the angle `s` counts modulo `2 π` and `|t| < 1`.  The band is an official winding
region, and the wound longitude is the official one in a region whose heights are chosen so that it
turns uniformly.

## Main definitions

* `Published3.Links.WindingRegion.region`: the parametrisation of the band by an annulus.

## Main results

* `Published3.Links.WindingRegion.isWindingRegion`: the winding region of a frame.
* `Published3.Links.WindingRegion.exists_windingFamily_eq`: the wound longitude.
-/

open Set Function Topology
open FloerAnalysis.Isotopy (IsBand)
open FloerAnalysis.Surgery (IsBandRadius IsMiddle windingCurve windingShift windingTurns)
open FurtherProofs.RationalSurgery.FloerAnalysis.Surgery (WindingFrame)

noncomputable section

namespace Published3.Links.WindingRegion

/-! ### Heights in the band -/

/-- An increasing function from `[-δ, δ]` onto `[-1, 1]` is inverted by an increasing function that
is defined on the line and has its values between `-1` and `1`. -/
theorem exists_height {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hm : StrictMonoOn f (Icc (-δ) δ)) (hl : f (-δ) = -1) (hr : f δ = 1) :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ Continuous θ ∧ (∀ t, |θ t| < 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, θ t ∈ Icc (-δ) δ ∧ f (θ t) = t := by
  have hδ : -δ ≤ δ := by linarith
  have himage : f '' Icc (-δ) δ = Icc (-1) 1 := by
    refine Subset.antisymm ?_ (hl ▸ hr ▸ intermediate_value_Icc hδ hf.continuousOn)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hl ▸ hm.monotoneOn (left_mem_Icc.2 hδ) hx hx.1,
      hr ▸ hm.monotoneOn hx (right_mem_Icc.2 hδ) hx.2⟩
  let e : Icc (-δ) δ ≃o Icc (-1 : ℝ) 1 :=
    (hm.orderIso f (Icc (-δ) δ)).trans (OrderIso.setCongr _ _ himage)
  let c : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  have hcm : Monotone fun t => t - (c t : ℝ) := by
    intro s t hst
    simp only [c, coe_projIcc, max_def, min_def]
    split_ifs <;> linarith
  have hδ' : 0 < 1 - δ := by linarith
  have hπ : 0 < 2 / Real.pi := by positivity
  let θ : ℝ → ℝ := fun t => (e.symm (c t) : ℝ) + (1 - δ) * (2 / Real.pi * Real.arctan (t - c t))
  refine ⟨θ, fun s t hst => ?_, ?_, fun t => ?_, fun t ht => ?_⟩
  · have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.arctan_strictMono.monotone (hcm hst.le)) hπ.le) hδ'.le
    rcases (monotone_projIcc (by norm_num : (-1 : ℝ) ≤ 1) hst.le).lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le (e.symm.strictMono h) ha
    · refine add_lt_add_of_le_of_lt (e.symm.monotone h.le) ?_
      refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) hπ) hδ'
      change s - (c s : ℝ) < t - c t
      rw [show c s = c t from h]
      linarith
  · have hc : Continuous c := continuous_projIcc
    have he : Continuous e.symm := e.symm.continuous
    fun_prop
  · have h2 : |2 / Real.pi * Real.arctan (t - c t)| < 1 := by
      rw [abs_mul, abs_of_pos hπ, ← lt_div_iff₀' hπ, one_div_div, abs_lt]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t - c t)], Real.arctan_lt_pi_div_two _⟩
    have h3 := (e.symm (c t)).2
    rw [abs_lt] at h2 ⊢
    constructor <;> nlinarith [h3.1, h3.2, h2.1, h2.2]
  · have hc : c t = ⟨t, ht⟩ := projIcc_of_mem _ ht
    have hθ : θ t = e.symm ⟨t, ht⟩ := by simp [θ, hc]
    rw [hθ]
    exact ⟨(e.symm ⟨t, ht⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩

/-- An increasing continuous function on the line is an open embedding. -/
theorem isOpenEmbedding_of_strictMono {θ : ℝ → ℝ} (h : StrictMono θ) (hc : Continuous θ) :
    IsOpenEmbedding θ := by
  have hr : OrdConnected (range θ) := (isPreconnected_range hc).ordConnected
  refine ⟨h.isEmbedding_of_ordConnected hr, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Filter.mem_of_superset (Icc_mem_nhds (h (sub_one_lt t)) (h (lt_add_one t)))
    (hr.out (mem_range_self _) (mem_range_self _))

/-! ### The region -/

variable {S : Type*}

/-- The parametrisation of a band by an annulus: the angle `s₀` of the band becomes the angle `0` of
the annulus, and the height `t` of the annulus is the height `θ t` of the band. -/
def region (G : ℝ × ℝ → S) (s₀ : ℝ) (θ : ℝ → ℝ) (p : Circle × ℝ) : S :=
  G (s₀ + Complex.arg p.1, θ p.2)

variable [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {s₀ : ℝ} {θ : ℝ → ℝ}

/-- The point of the band at an angle. -/
theorem region_exp (hG : IsBand G) (s t : ℝ) :
    region G s₀ θ (Circle.exp s, t) = G (s₀ + s, θ t) :=
  Manifold.circleDescent_exp (γ := fun s => G (s₀ + s, θ t))
    (fun s => by simpa only [add_assoc] using hG.periodic (s₀ + s) (θ t)) s

/-- The annulus is embedded as an open subset. -/
theorem isOpenEmbedding_region (hG : IsBand G) (hθ : StrictMono θ) (hc : Continuous θ)
    (h1 : ∀ t, |θ t| < 1) : IsOpenEmbedding (region G s₀ θ) := by
  have hq : IsOpenQuotientMap (Prod.map Circle.exp id : ℝ × ℝ → Circle × ℝ) :=
    IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩ .id
  have hA : IsOpenMap (Prod.map (s₀ + ·) θ) :=
    (Homeomorph.addLeft s₀).isOpenMap.prodMap (isOpenEmbedding_of_strictMono hθ hc).isOpenMap
  have he : region G s₀ θ ∘ Prod.map Circle.exp id = G ∘ Prod.map (s₀ + ·) θ :=
    funext fun p => region_exp hG p.1 p.2
  refine .of_continuous_injective_isOpenMap (hq.isQuotientMap.continuous_iff.2 ?_) ?_ ?_
  · rw [he]
    exact hG.contMDiff.continuous.comp ((continuous_const.add continuous_id).prodMap hc)
  · rintro ⟨z, t⟩ ⟨z', t'⟩ h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨s', rfl⟩ := Circle.exp_surjective z'
    rw [region_exp hG, region_exp hG] at h
    obtain ⟨h2, k, hk⟩ := hG.injective _ _ (h1 t) (h1 t') h
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨k, ?_⟩) (hθ.injective h2)
    linarith
  · intro O hO
    have hs := FloerAnalysis.Isotopy.isBandSystem (n := Unit) (fun _ => hG) fun _ _ _ _ _ _ _ => rfl
    convert hs.isOpen_image () _ (hA _ (hO.preimage hq.continuous)) ?_ using 1
    · rw [← image_comp, ← he, image_comp, image_preimage_eq _ hq.surjective]
    · rintro _ ⟨p, -, rfl⟩
      exact ⟨trivial, abs_lt.1 (h1 p.2)⟩

/-! ### The region of a frame -/

variable {d : ℕ} (F : WindingFrame S d)

/-- **Winding regions.**  In a frame for winding diagrams the band of the meridian is an official
winding region for the longitude, with the lower circles as the circles `β`.  The meridian of the
region is the circle of the band at the height `θ 0`; this is the core if `θ 0` is zero. -/
theorem isWindingRegion (hθ : StrictMono θ) (hc : Continuous θ) (h1 : ∀ t, |θ t| < 1) :
    IsWindingRegion (update F.core F.μ fun z => region (F.band F.μ) F.s₀ θ (z, 0)) F.lower F.μ
      F.long (region (F.band F.μ) F.s₀ θ) where
  isAnnularNeighbourhood :=
    ⟨isOpenEmbedding_region (F.isBand F.μ) hθ hc h1, fun z => by rw [update_self]⟩
  notMem_alpha i hi z t _ := by
    rw [update_of_ne hi]
    rintro ⟨u, hu⟩
    obtain ⟨s, -, hs⟩ := F.exists_core_eq i u
    exact hi (F.band_disjoint i F.μ _ _ (by simp) (h1 t) (hs.symm.trans hu))
  mem_beta_iff i z t _ := by
    rw [update_self]
    exact ((F.isRadial F.μ).mem_iff i _ (h1 t)).trans
      ((F.isRadial F.μ).mem_iff i (F.s₀ + Complex.arg z, θ 0) (h1 0)).symm
  isEmbedding := F.isRadius.isSmoothEmbedding.isEmbedding
  mem_longitude_iff z t _ := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨-, k, hk⟩ := F.eq_of_long_eq (h1 t) hu
      rw [← Circle.exp_arg z, ← Circle.exp_zero, Circle.exp_eq_exp]
      exact ⟨k, by linarith⟩
    · rintro rfl
      exact ⟨Circle.exp (θ t), by simp [region, F.isRadius.apply_exp _ (h1 t)]⟩
  notMem_beta i h := by
    rw [update_self] at h
    exact F.notMem_lower (h1 0) (mem_iUnion.2 ⟨i, by simpa [region] using h⟩)
  disjoint i hi := by
    rw [update_of_ne hi, disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨s, -, hs⟩ := F.exists_core_eq i v
    exact F.long_notMem_band i (s, 0) u hi (by simp) (hv.symm.trans hs)

/-! ### The wound longitude -/

/-- **The wound longitude.**  The longitude that the proofs wind around the meridian in a band is
the official one, for a parametrisation of the band in which it turns uniformly. -/
theorem exists_windingFamily_eq {γ : Fin d → Circle → S} {μ : Fin d} (hG : IsBand G)
    (hγ : IsBandRadius G (γ μ) s₀) {δ ε : ℝ} (h : IsMiddle δ ε) (hδ : δ < 1) (a b : ℕ) :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ Continuous θ ∧ (∀ t, |θ t| < 1) ∧
      FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.windingFamily G γ μ δ ε a b =
        Published3.windingFamily (region G s₀ θ) γ μ (γ μ) (-(a + b + 1)) := by
  have hN : (0 : ℝ) < a + b + 1 := by positivity
  set f : ℝ → ℝ := fun x => 2 * windingTurns δ ε a b x / (a + b + 1) - 1 with hfdef
  have hm : StrictMonoOn f (Icc (-δ) δ) := fun x hx y hy hxy => by
    have := h.strictMonoOn_windingTurns a b hx hy hxy
    simp only [hfdef]
    gcongr
  have hl : f (-δ) = -1 := by simp [hfdef, h.windingTurns_of_le a b le_rfl]
  have hr : f δ = 1 := by
    simp only [hfdef, h.windingTurns_of_ge a b le_rfl]
    field_simp
    ring
  have h0 : 0 < δ := h.pos.trans h.lt
  obtain ⟨θ, hθ, hθc, h1, hf⟩ := exists_height h0 hδ (f := f)
    (((FloerAnalysis.Surgery.contDiff_windingTurns δ ε a b).continuous.const_mul 2 |>.div_const _)
      |>.sub continuous_const) hm hl hr
  refine ⟨θ, hθ, hθc, h1, congrArg (update γ μ) (funext fun u => ?_)⟩
  have hinj : Injective fun t : Icc (-1 : ℝ) 1 => region G s₀ θ (1, t) := fun t t' e =>
    Subtype.ext (congrArg Prod.snd ((isOpenEmbedding_region hG hθ hθc h1).injective e))
  have hW (t : ℝ) : region G s₀ θ (1, t) = G (s₀, θ t) := by simp [region]
  by_cases hu : ∃ t : Icc (-1 : ℝ) 1, region G s₀ θ (1, t) = γ μ u
  · obtain ⟨t, ht⟩ := hu
    obtain rfl : u = Circle.exp (θ t) := by
      obtain ⟨x, hx, rfl⟩ := hγ.eq_exp u (s₀, θ t) (h1 t) (ht.symm.trans (hW t))
      rw [hγ.apply_exp x hx, hW] at ht
      rw [show θ t = x from (hG.injective _ _ (h1 t) hx ht).1]
    have ht' := (hf t t.2).2
    simp only [hfdef, sub_eq_iff_eq_add, div_eq_iff hN.ne'] at ht'
    rw [comp_apply, ← ht, hinj.extend_apply, region_exp hG, hγ.windingCurve_exp hG a b (h1 t),
      windingShift, mul_right_comm, ht']
    congr 3
    push_cast
    ring
  · rw [comp_apply, extend_apply' _ _ _ hu]
    refine hγ.windingCurve_eq hG a b h hδ fun x hx hux => hu ?_
    have hx' : x ∈ Icc (-δ) δ := ⟨(abs_lt.1 hx).1.le, (abs_lt.1 hx).2.le⟩
    have hfx : f x ∈ Icc (-1 : ℝ) 1 := ⟨hl ▸ hm.monotoneOn (left_mem_Icc.2 (by linarith)) hx' hx'.1,
      hr ▸ hm.monotoneOn hx' (right_mem_Icc.2 (by linarith)) hx'.2⟩
    exact ⟨⟨f x, hfx⟩, by
      rw [hW, hux, hγ.apply_exp x (hx.trans hδ), hm.injOn (hf _ hfx).1 hx' (hf _ hfx).2]⟩

end Published3.Links.WindingRegion
