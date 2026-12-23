/-
Parallel frames of adjoint bundles near surfaces around which the holonomy is trivial in the limit.
-/
import Canon.Lemmas.Covering.CodimensionTwo
import Canon.Lemmas.FurtherProofs.SingularCobordism.CylinderForm

/-!
# Parallel frames near surfaces of codimension two

The adjoint bundle of a flat connection over `ℝ × S³` has parallel frames off a surface.  They exist
near the surface if the holonomy around small circles tends to `-1`, also on branched covers, on
which circles go several times around the surface.

## Main definitions

* `FurtherProofs.InstantonKnot.HasAdjointFrames`: there are parallel frames near a point, which
  are unique up to constants.
* `FurtherProofs.InstantonKnot.IsDiscChart`: coordinates near a surface with discs across it.

## Main result

* `FurtherProofs.InstantonKnot.hasAdjointFrames_of_codimension_two`: frames near surfaces.
-/

open scoped Quaternion ContDiff Topology Real
open Filter SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]

/-- Frames only depend on the map near the point. -/
theorem IsAdjointFrame.congr_map {α : F → F →L[ℝ] ℍ[ℝ]} {p p' : N → F} {r : N → automorphisms}
    {x : N} (h : IsAdjointFrame α p r x) (hp : p =ᶠ[𝓝 x] p') : IsAdjointFrame α p' r x :=
  let ⟨O, W, g, hO, hx, hW, hr⟩ := h
  ⟨O, W, g, hO, hp.eq_of_nhds ▸ hx, hW, by filter_upwards [hr, hp] with z h1 h2; rwa [← h2]⟩

/-- Near `y` there are parallel frames on `D`, and two of them differ by a constant. -/
structure HasAdjointFrames (α : F → F →L[ℝ] ℍ[ℝ]) (p : N → F) (D : Set N) (y : N) : Prop where
  exists_frame : ∃ r, IsAdjointFrameNear α p D r y
  exists_eq_mul {r s : N → automorphisms} : IsAdjointFrameNear α p D r y →
    IsAdjointFrameNear α p D s y → ∃ g, ∀ᶠ z in 𝓝[D] y, s z = r z * g

theorem hasAdjointFrames_of_mem {α : F → F →L[ℝ] ℍ[ℝ]} {p : N → F} {D : Set N} {y : N}
    (hp : Continuous p) (hy : y ∈ D) (h : ∃ r, IsAdjointFrame α p r y) :
    HasAdjointFrames α p D y where
  exists_frame := let ⟨r, hr⟩ := h; ⟨r, (hr.eventually hp).mono fun _ h _ => h⟩
  exists_eq_mul hr hs :=
    let ⟨g, hg⟩ := (hr.self_of_nhds hy).exists_eventually_eq_mul (hs.self_of_nhds hy)
      hp.continuousAt
    ⟨g, hg.filter_mono nhdsWithin_le_nhds⟩

/-- **Frames exist** where a connection over `ℝ × S³` is flat. -/
theorem hasAdjointFrames_of_flat {A : PairPath} {W : ℝ → Set ℍ[ℝ]} {p : N → ℝ × ℍ[ℝ]} {y : N}
    (hA : ∀ μ, IsSmoothOver W (component A μ)) (hre : ∀ μ t, ∀ x ∈ W t, (component A μ t x).re = 0)
    (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1}) (hp : Continuous p)
    (h1 : ‖(p y).2‖ = 1) (hy : (p y).2 ∈ W (p y).1)
    (hflat : ∀ᶠ q in 𝓝 (p y), q.2 ∈ W q.1 → ∀ k,
      curvatureElectric A q.1 k q.2 = 0 ∧ curvatureForm (A q.1).2 k q.2 = 0) :
    HasAdjointFrames (cylinderForm A) p {u | (p u).2 ∈ W (p u).1} y := by
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 hflat
  have h2 : (p y).2 ≠ 0 := fun h => by simp [h] at h1
  have h3 : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (p y), q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ O ∧
      ‖q.2‖⁻¹ • q.2 ∈ W q.1 := by
    have h4 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (p y) :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 h2)).smul
        continuousAt_snd)
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h2,
      h4.preimage_mem_nhds (hOo.mem_nhds (by simpa [h1] using hyO)),
      hW.mem_nhds (by simpa [h1] using hy)] with q h5 h6 h7 using ⟨h5, h6, h7⟩
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 h3
  refine hasAdjointFrames_of_mem hp hy (exists_isAdjointFrame (isConnectionOn_cylinderForm hA hVo
    (fun q hq => ⟨(hV q hq).1, (hV q hq).2.2⟩) hre) hVo (fun q hq => ?_) hp.continuousAt hyV)
  exact formCurvature_cylinderForm hA hVo (fun q hq => ⟨(hV q hq).1, (hV q hq).2.2⟩)
    (fun q hq => hO _ (hV q hq).2.1 (hV q hq).2.2) hq

/-- An automorphism is trivial if it is conjugate to the conjugations by the powers of unit
quaternions which are near `-1`. -/
private theorem eq_one_of_frequently {h : automorphisms} {l : Filter ℍ[ℝ]} {m : ℕ}
    (hl : Tendsto (· ^ m) (l ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 (-1))) (hh : ∃ᶠ v in l, ‖v‖ = 1 ∧
      ∃ g : automorphisms, ∀ q, g.1 (h.1 q) = v ^ m * g.1 q * star (v ^ m)) : h = 1 := by
  refine Subtype.ext (LinearIsometryEquiv.ext fun q => sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
  have h1 : Tendsto (fun v : ℍ[ℝ] => 2 * ‖v ^ m + 1‖ * ‖q‖) (l ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 0) := by
    have h2 := ((hl.add_const 1).norm.const_mul 2).mul_const ‖q‖
    simpa using h2
  refine ge_of_tendsto_of_frequently h1 (frequently_inf_principal.2 (hh.mono ?_))
  rintro v ⟨hv, g, hg⟩
  have hv' : ‖v ^ m‖ = 1 := by rw [norm_pow, hv, one_pow]
  have h2 : g.1 (h.1 q - q) = (v ^ m + 1) * g.1 q * star (v ^ m) - g.1 q * star (v ^ m + 1) := by
    rw [map_sub, hg, star_add, star_one]
    noncomm_ring
  refine ⟨hv, ?_⟩
  calc ‖h.1 q - q‖ = ‖(v ^ m + 1) * g.1 q * star (v ^ m) - g.1 q * star (v ^ m + 1)‖ := by
        rw [← h2, g.1.norm_map]
    _ ≤ ‖(v ^ m + 1) * g.1 q * star (v ^ m)‖ + ‖g.1 q * star (v ^ m + 1)‖ := norm_sub_le _ _
    _ = 2 * ‖v ^ m + 1‖ * ‖q‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, hv', g.1.norm_map]
        ring

variable {X : Type*} [NormedAddCommGroup X] {A : PairPath} {p : N → ℝ × ℍ[ℝ]} {D : Set N}
  {y : N} {e : OpenPartialHomeomorph N (X × ℂ)} {f : X → ℂ → ℝ × ℍ[ℝ]} {m : ℕ} {l : Filter ℍ[ℝ]}

/-- **Discs across a surface.**  In the coordinates `e` near the point `y` the discs with constant
first coordinate go `m` times over the discs `f t` in `ℝ × S³`.  Some of them near that of `y` lie
in `D` up to their centres, and the holonomy around small circles in these tends to `l`. -/
structure IsDiscChart (A : PairPath) (p : N → ℝ × ℍ[ℝ]) (D : Set N) (m : ℕ) (l : Filter ℍ[ℝ])
    (e : OpenPartialHomeomorph N (X × ℂ)) (f : X → ℂ → ℝ × ℍ[ℝ]) (y : N) : Prop where
  ne_zero : m ≠ 0
  mem_source : y ∈ e.source
  apply_snd : (e y).2 = 0
  apply_symm {q : X × ℂ} : q ∈ e.target → p (e.symm q) = f q.1 (q.2 ^ m)
  exists_disc {ε : ℝ} : 0 < ε → ∃ t, ‖t - (e y).1‖ < ε ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e.symm (t, z) ∈ D) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (f t) z ∧ ‖(f t z).2‖ = 1) ∧
    Tendsto (fun ρ : ℝ => holonomyCylinder A fun τ => f t (ρ * Complex.exp (τ * Complex.I)))
      (𝓝[>] 0) l

/-- The circle of the radius `σ` in the disc with the first coordinate `t` lies in `D`, and the disc
`f t` is smooth near its image. -/
structure IsDiscCircle (D : Set N) (m : ℕ) (e : OpenPartialHomeomorph N (X × ℂ))
    (f : X → ℂ → ℝ × ℍ[ℝ]) (t : X) (σ : ℝ) : Prop where
  pos : 0 < σ
  mem {z : ℂ} : ‖z‖ = σ → (t, z) ∈ e.target ∧ e.symm (t, z) ∈ D
  contDiffAt {z : ℂ} : ‖z‖ = σ ^ m → ContDiffAt ℝ ∞ (f t) z ∧ ‖(f t z).2‖ = 1

/-- **Small circles** in the discs. -/
theorem IsDiscChart.exists_isDiscCircle (h : IsDiscChart A p D m l e f y) {ε : ℝ} (hε : 0 < ε)
    {K : Set ℍ[ℝ]} (hK : K ∈ l) : ∃ t σ, ‖t - (e y).1‖ < ε ∧ σ < ε ∧ IsDiscCircle D m e f t σ ∧
      holonomyCylinder A (fun τ => f t ((σ ^ m : ℝ) * Complex.exp (τ * Complex.I))) ∈ K := by
  obtain ⟨ε', hε', he⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source h.mem_source)
  obtain ⟨t, ht, htD, hts, hth⟩ := h.exists_disc (lt_min hε hε')
  rw [lt_min_iff] at ht
  have h1 : Tendsto (fun σ : ℝ => σ ^ m) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_pow m).tendsto' _ _ (zero_pow h.ne_zero)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) => pow_pos hσ m⟩
  obtain ⟨η, hη, hηD⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 htD)
  obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff.1 hts
  obtain ⟨σ, h2, h3, h4⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hε (lt_min hε' hη)))
    ((h1.eventually (Ioo_mem_nhdsGT hκ)).and ((hth.comp h1).eventually hK))).exists
  rw [lt_min_iff, lt_min_iff] at h2
  refine ⟨t, σ, ht.1, h2.2.1, ⟨h2.1, fun {z} hz => ⟨he ?_, hηD (by simpa [hz] using h2.2.2.2) ?_⟩,
    fun {z} hz => hκs (by simpa [hz] using h3.2)⟩, h4⟩
  · rw [← ball_prod_same, h.apply_snd]
    exact ⟨mem_ball_iff_norm.2 ht.2, mem_ball_zero_iff.2 (hz.trans_lt h2.2.2.1)⟩
  · exact norm_ne_zero_iff.1 (hz.trans_ne h2.1.ne')

/-- **Frames along circles** in the discs. -/
theorem IsDiscChart.isAdjointFrame (h : IsDiscChart A p D m l e f y) {t : X} {σ : ℝ}
    (ht : IsDiscCircle D m e f t σ) {R : ℝ → automorphisms} (hR : ∀ τ : ℝ, ∃ r,
      IsAdjointFrameNear (cylinderForm A) p D r (e.symm (t, σ * Complex.exp (τ * Complex.I))) ∧
        ∀ᶠ s in 𝓝 τ, R s = r (e.symm (t, σ * Complex.exp (s * Complex.I)))) :
    ∃ c : ℝ → ℝ × ℍ[ℝ], (c = fun τ : ℝ => f t ((σ ^ m : ℝ) * Complex.exp (τ * Complex.I))) ∧
      ContDiff ℝ ∞ c ∧ (∀ τ, ‖(c τ).2‖ = 1) ∧ (∀ τ, c (τ + 2 * π) = c τ) ∧
        ∀ τ, IsAdjointFrame (cylinderForm A) c (fun τ => R (τ / m)) τ := by
  set c : ℝ → ℝ × ℍ[ℝ] := fun τ => f t ((σ ^ m : ℝ) * Complex.exp (τ * Complex.I))
  set γ : ℝ → N := fun τ => e.symm (t, σ * Complex.exp (τ * Complex.I))
  have hn {r : ℝ} (hr : 0 < r) (τ : ℝ) : ‖(r * Complex.exp (τ * Complex.I) : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hσm : 0 < σ ^ m := pow_pos ht.pos m
  have hγ : Continuous γ := e.continuousOn_symm.comp_continuous (by fun_prop)
    fun τ => (ht.mem (hn ht.pos τ)).1
  have hpγ (τ : ℝ) : p (γ τ) = c (m * τ) := by
    refine (h.apply_symm (ht.mem (hn ht.pos τ)).1).trans (congrArg (f t) ?_)
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  refine ⟨c, rfl, contDiff_iff_contDiffAt.2 fun τ => (ht.contDiffAt (hn hσm τ)).1.comp τ
    (contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contDiffAt,
      fun τ => (ht.contDiffAt (hn hσm τ)).2, fun τ => ?_, fun s => ?_⟩
  · simp only [c]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨r, hr, hrR⟩ := hR (s / m)
  have h1 := ((hr.self_of_nhds (ht.mem (hn ht.pos _)).2).comp (f := γ) hγ.continuousAt).congr hrR
  have h2 := h1.comp (f := fun s : ℝ => s / m) (continuous_id.div_const _).continuousAt
  simpa only [hpγ, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.ne_zero : (m : ℝ) ≠ 0)] using h2

variable [NormedSpace ℝ X]

/-- **Parallel frames near a surface**, on a cover on which small circles go `m` times around it. -/
theorem hasAdjointFrames_of_codimension_two (he : IsDiscChart A p D m l e f y) (hDo : IsOpen D)
    (hDd : Dense D) (hl : Tendsto (· ^ m) (l ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 (-1)))
    (hDe : ∀ z ∈ e.source, z ∈ D → (e z).2 ≠ 0)
    (h : ∀ z ∈ e.source, (e z).2 ≠ 0 → HasAdjointFrames (cylinderForm A) p D z) :
    HasAdjointFrames (cylinderForm A) p D y where
  exists_frame := by
    refine Exists.imp ?_ (exists_frame_of_monodromy (D := D) (e := e) (y := y)
      (P := IsAdjointFrameNear (cylinderForm A) p D) (fun r x h => eventually_eventually_nhds.2 h)
      (fun r r' x h hr => by
        filter_upwards [h, (eventually_nhdsWithin_iff.1 hr).eventually_nhds] with z h1 h2 hz
        refine (h1 hz).congr ?_
        filter_upwards [h2, hDo.mem_nhds hz] with w h3 h4 using h3 h4)
      (fun r x g h => h.mono fun z hz hzD => (hz hzD).mul_const g) he.mem_source he.apply_snd
      (fun z _ => hDd z) (fun z hz hz0 r r' hr hr' => (h z hz hz0).exists_eq_mul hr hr')
      (fun z hz hz0 => (h z hz hz0).exists_frame) fun g ⟨ε, hε, hg⟩ => ?_)
    · intro r hr
      filter_upwards [hr, e.open_source.mem_nhds he.mem_source] with z h1 h2 h3
      exact (h1 (hDe z h2 h3)).self_of_nhds h3
    · refine eq_one_of_frequently hl (frequently_iff.2 fun {K} hK => ?_)
      obtain ⟨t, σ, ht, hσ, hc, hK⟩ := he.exists_isDiscCircle hε hK
      refine ⟨_, hK, ?_⟩
      obtain ⟨R, hR0, hR⟩ := hg t σ ht hc.pos hσ fun τ => (hc.mem (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hc.pos.le])).2
      obtain ⟨c, rfl, h1, h2, h3, h4⟩ := he.isAdjointFrame hc hR
      have h5 (q : ℍ[ℝ]) := IsAdjointFrame.apply_mul_two_pi_cylinderForm h1 h2 h3 h4 m q
      refine ⟨(h5 0).1, R 0, fun q => ?_⟩
      have h5 := (h5 q).2
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 he.ne_zero), hR0, zero_div] at h5
      exact h5
  exists_eq_mul {r s} hr hs := by
    obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 ((eventually_eventually_nhds.2 hr).and
      (eventually_eventually_nhds.2 hs))
    exact exists_eventually_eq_mul_of_codimension_two (e := e.restrOpen O hOo) ⟨he.mem_source, hyO⟩
      he.apply_snd (fun z _ => hDd z) (fun z hz => hDe z hz.1) fun z hz hz0 =>
        (h z hz.1 hz0).exists_eq_mul (hO z hz.2).1 (hO z hz.2).2

end FurtherProofs.InstantonKnot
