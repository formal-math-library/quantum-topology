/-
Sections of curve bundles with values in convex sets.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Cocycle
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Mathlib.Topology.PartitionOfUnity

/-!
# Sections of curve bundles

Let a convex set be given in every fibre of a curve bundle, so that isomorphisms of curves carry
the sets to each other.  If near the centre of every model family there is a continuous choice of
points of these sets, there is one for all curves, which isomorphisms respect and which is
continuous in the frames of all model families.  It is made of averages over the groups of the
charts of the moduli space by a partition of unity.

## Main definitions

* `GromovWitten.CurveBundle.IsSectionOn`: sections over a part of the moduli space.

## Main results

* `GromovWitten.CurveBundle.exists_section`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

namespace CurveBundle

variable {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- The vectors `s C` form a section over the part `O` of the moduli space: isomorphisms carry them
to each other, and in the frames of the model families they are continuous. -/
structure IsSectionOn (O : Set (StableNodalCurve.Moduli g n)) (s : ∀ C, V.fibre C) : Prop where
  map_eq : ∀ {C C' : StableNodalCurve g n}
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (he : IsNodalIso C C' e),
    StableNodalCurve.Moduli.mk C ∈ O → V.map e he (s C) = s C'
  continuousAt : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN), ∀ a ∈ V.base F hN,
    StableNodalCurve.Moduli.mk (F.curveFamily hN a) ∈ O →
      ContinuousAt (fun a => V.frame F hN a (s (F.curveFamily hN a))) a

variable {V}

/-- Converging isomorphisms carry converging vectors to converging vectors. -/
theorem tendsto_frame_map [Finite ι] {C C' : StableNodalCurve g n} {F : CoverDiscs C}
    {hN : ∃ f P r, F.Normalises f P r} {F' : CoverDiscs C'} {hN' : ∃ f P r, F'.Normalises f P r}
    {a : Fin F.paramDim → ℂ} (ha : a ∈ V.domain F hN) {a' : Fin F'.paramDim → ℂ}
    (ha' : a' ∈ V.domain F' hN') {p : ℕ → Fin F.paramDim → ℂ} {p' : ℕ → Fin F'.paramDim → ℂ}
    {h h'} (H : IsModelLimit F hN a p h) (H' : IsModelLimit F' hN' a' p' h')
    {e : ∀ k, RiemannSurface.Biholomorph (F.curveFamily hN (p k)).carrier
      (F'.curveFamily hN' (p' k)).carrier} (he : ∀ k, IsNodalIso _ _ (e k))
    {γ : RiemannSurface.Biholomorph (F.curveFamily hN a).carrier
      (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv)
    {x : ∀ k, V.fibre (F.curveFamily hN (p k))} {x₀ : V.fibre (F.curveFamily hN a)}
    (hx : Tendsto (fun k => V.frame F hN (p k) (x k)) atTop (𝓝 (V.frame F hN a x₀))) :
    Tendsto (fun k => V.frame F' hN' (p' k) (V.map (e k) (he k) (x k))) atTop
      (𝓝 (V.frame F' hN' a' (V.map γ hγ x₀))) := by
  classical
  have := Fintype.ofFinite ι
  have hsum : ∀ (b : Fin F.paramDim → ℂ) (b' : Fin F'.paramDim → ℂ)
      (f : V.fibre (F.curveFamily hN b) ≃ₗ[ℂ] V.fibre (F'.curveFamily hN' b'))
      (y : V.fibre (F.curveFamily hN b)), V.frame F' hN' b' (f y) =
        ∑ i, V.frame F hN b y i • V.frame F' hN' b' (f ((V.frame F hN b).symm (Pi.single i 1))) :=
    fun b b' f y => by
      conv_lhs => rw [← (V.frame F hN b).symm_apply_apply y, ← Finset.univ_sum_single
        (V.frame F hN b y)]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, ← map_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hsum _ _ (V.map γ hγ)]
  refine Tendsto.congr (fun k => (hsum _ _ (V.map (e k) (he k)) (x k)).symm) ?_
  exact tendsto_finsetSum _ fun i _ => ((continuous_apply i).continuousAt.tendsto.comp hx).smul
    (V.tendsto_frame F hN F' hN' a ha a' ha' p p' h h' H H' e he γ hγ hl _)

section Chart

variable {d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}

/-- Vectors over the points of a chart which isomorphisms carry to each other give a section. -/
theorem exists_isSectionOn_image [Finite ι] (K : CurveChart c) {S : Set (Fin d → ℂ)}
    (hS : IsOpen S) (hSc : S ⊆ c.source) (hSd : ∀ v ∈ S, K.param v ∈ V.domain K.discs K.normalises)
    {x : ∀ v, V.fibre (K.curve v)}
    (hx : ContinuousOn (fun v => V.frame K.discs K.normalises (K.param v) (x v)) S)
    (hmap : ∀ v ∈ S, ∀ v' ∈ S, ∀ e, ∀ he : IsNodalIso (K.curve v) (K.curve v') e,
      V.map e he (x v) = x v') :
    ∃ s : ∀ C, V.fibre C, V.IsSectionOn (c.toFun '' S) s ∧
      ∀ v ∈ S, ∀ C e, ∀ he : IsNodalIso (K.curve v) C e, V.map e he (x v) = s C := by
  classical
  let s : ∀ C, V.fibre C := fun C =>
    if h : ∃ v ∈ S, ∃ e, IsNodalIso (K.curve v) C e then
      V.map h.choose_spec.2.choose h.choose_spec.2.choose_spec (x h.choose) else 0
  have hs : ∀ v ∈ S, ∀ C e, ∀ he : IsNodalIso (K.curve v) C e, V.map e he (x v) = s C := by
    intro v hv C e he
    have h : ∃ v ∈ S, ∃ e, IsNodalIso (K.curve v) C e := ⟨v, hv, e, he⟩
    simp only [s, dif_pos h]
    rw [← hmap v hv _ h.choose_spec.1 _ (he.trans h.choose_spec.2.choose_spec.symm), ← V.map_trans]
    congr 2
    exact biholomorph_toEquiv_injective (Equiv.ext fun y => by simp [biholTrans, biholSymm])
  refine ⟨s, ⟨fun {C C'} e he hC => ?_, fun {C} F hN a ⟨ha, ha'⟩ hO => ?_⟩, hs⟩
  · obtain ⟨v, hv, hvC⟩ := hC
    rw [K.apply_eq v (hSc hv), StableMappingClass.Moduli.mk_eq_mk_iff] at hvC
    obtain ⟨e₀, he₀⟩ := hvC
    rw [← hs v hv C e₀ he₀, ← V.map_trans, hs v hv]
  · refine tendsto_iff_seq_tendsto.2 fun p hp => tendsto_of_subseq_tendsto fun φ hφ => ?_
    replace hp := hp.comp hφ
    obtain ⟨v, hv, hva⟩ := hO
    -- the curves are isomorphic to curves of the chart at points tending to `v`
    have hq := ((F.continuousOn_mk_curveFamily hN).continuousAt ((isOpen_lt
      F.paramEquiv.continuous.norm continuous_const).mem_nhds ha')).tendsto.comp hp
    rw [← hva, c.nhds_eq_map (hSc hv)] at hq
    obtain ⟨ψ, hψ, hu⟩ := extraction_forall_of_eventually
      (P := fun j k => ∃ u ∈ S ∩ Metric.ball v (1 / ((j : ℝ) + 1)),
        c.toFun u = StableNodalCurve.Moduli.mk (F.curveFamily hN (p (φ k)))) fun j =>
      hq (image_mem_map (inter_mem (hS.mem_nhds hv) (Metric.ball_mem_nhds v (by positivity))))
    choose u hu huq using hu
    have hut : Tendsto u atTop (𝓝 v) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
      (fun _ => dist_nonneg) (fun j => (hu j).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [fun j => K.apply_eq _ (hSc (hu j).1), StableMappingClass.Moduli.mk_eq_mk_iff] at huq
    choose e he using huq
    obtain ⟨h, H⟩ := exists_isModelLimit K.normalises (K.norm_param_lt v (hSc hv))
      ((K.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds (hSc hv))).tendsto.comp hut)
    obtain ⟨h', H'⟩ := exists_isModelLimit hN ha' (hp.comp hψ.tendsto_atTop)
    obtain ⟨χ, hχ, γ, hγ, hl⟩ := H.exists_subseq H' e he
    refine ⟨ψ ∘ χ, ?_⟩
    have ht := tendsto_frame_map (hSd v hv) ha (H.comp hχ) (H'.comp hχ) (fun k => he (χ k)) hγ hl
      (x := fun k => x (u (χ k))) (x₀ := x v)
      ((hx.continuousAt (hS.mem_nhds hv)).tendsto.comp (hut.comp hχ.tendsto_atTop))
    rw [hs v hv] at ht
    exact ht.congr fun k => congrArg (V.frame F hN (p (φ (ψ (χ k))))) (hs _ (hu _).1 _ _ _)

/-- The class of an inverse isomorphism is the inverse class. -/
private theorem cls_symm (K : CurveChart c) {v v' : Fin d → ℂ} (hv : v ∈ c.source)
    (hv' : v' ∈ c.source) {e} (he : IsNodalIso (K.curve v) (K.curve v') e) :
    K.cls v' v (biholSymm e) = (K.cls v v' e)⁻¹ := by
  have h1 := K.cls_trans v hv v hv v hv _ _ (isNodalIso_refl _) (isNodalIso_refl _)
  rw [show biholTrans (biholRefl (K.curve v).carrier) (biholRefl _) = biholRefl _ from
    biholomorph_toEquiv_injective rfl, left_eq_mul] at h1
  have h := K.cls_trans v hv v' hv' v hv e _ he he.symm
  rw [show biholTrans e (biholSymm e) = biholRefl _ from
    biholomorph_toEquiv_injective e.toEquiv.self_trans_symm, h1] at h
  exact eq_inv_of_mul_eq_one_left h.symm

variable {A : ∀ C, Set (V.fibre C)}

/-- The averages over the group of a chart of vectors over its points are invariant. -/
theorem exists_invariant [Finite ι] (K : CurveChart c) {S : Set (Fin d → ℂ)}
    (hS : IsOpen S) (hSc : S ⊆ c.source) (hSa : ∀ γ, ∀ v ∈ S, c.act γ v ∈ S)
    (hSd : ∀ v ∈ S, K.param v ∈ V.domain K.discs K.normalises) (hA : ∀ C, Convex ℝ (A C))
    (hmap : ∀ {C C'} (e) (he : IsNodalIso C C' e), MapsTo (V.map e he) (A C) (A C'))
    {x : ∀ v, V.fibre (K.curve v)} (hxA : ∀ v ∈ S, x v ∈ A (K.curve v))
    (hx : ContinuousOn (fun v => V.frame K.discs K.normalises (K.param v) (x v)) S) :
    ∃ x' : ∀ v, V.fibre (K.curve v), (∀ v ∈ S, x' v ∈ A (K.curve v)) ∧
      ContinuousOn (fun v => V.frame K.discs K.normalises (K.param v) (x' v)) S ∧
      ∀ v ∈ S, ∀ v' ∈ S, ∀ e, ∀ he : IsNodalIso (K.curve v) (K.curve v') e,
        V.map e he (x' v) = x' v' := by
  classical
  have := Fintype.ofFinite c.G
  choose i hi hiγ using K.exists_iso
  -- the vector at the translate by `γ`, carried back
  let t : ∀ (γ : c.G) (v), V.fibre (K.curve v) := fun γ v =>
    if hv : v ∈ c.source then V.map (biholSymm (i γ v hv)) (hi γ v hv).symm (x (c.act γ v)) else 0
  have ht : ∀ v ∈ S, ∀ u ∈ S, ∀ e, ∀ he : IsNodalIso (K.curve v) (K.curve u) e,
      V.map (biholSymm e) he.symm (x u) = t (K.cls v u e) v := by
    intro v hv u hu e he
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = K.cls v u e := ⟨_, rfl⟩
    obtain rfl : c.act γ v = u := by rw [hγ, K.act_cls v (hSc hv) u (hSc hu) e he]
    rw [← hγ]
    simp only [t, dif_pos (hSc hv)]
    obtain rfl := K.eq_of_cls_eq v (hSc hv) _ (hSc hu) _ _ he (hi γ v (hSc hv))
      (hγ.symm.trans (hiγ γ v (hSc hv)).symm)
    rfl
  have htv : ∀ γ, ∀ v (hv : v ∈ S), t γ v =
      V.map (biholSymm (i γ v (hSc hv))) (hi γ v (hSc hv)).symm (x (c.act γ v)) :=
    fun γ v hv => dif_pos (hSc hv)
  have htA : ∀ γ, ∀ v ∈ S, t γ v ∈ A (K.curve v) := fun γ v hv => by
    rw [htv γ v hv]
    exact hmap _ _ (hxA _ (hSa γ v hv))
  have htmap : ∀ v ∈ S, ∀ v' ∈ S, ∀ e, ∀ he : IsNodalIso (K.curve v) (K.curve v') e, ∀ γ,
      V.map e he (t γ v) = t (γ * (K.cls v v' e)⁻¹) v' := by
    intro v hv v' hv' e he γ
    have h := ht v' hv' _ (hSa γ v hv) _ (he.symm.trans (hi γ v (hSc hv)))
    rw [K.cls_trans v' (hSc hv') v (hSc hv) _ (hSc (hSa γ v hv)) _ _ he.symm (hi γ v (hSc hv)),
      hiγ, cls_symm K (hSc hv) (hSc hv') he] at h
    rw [← h, htv γ v hv, ← V.map_trans]
    congr 2
  have htc : ∀ γ, ContinuousOn (fun v => V.frame K.discs K.normalises (K.param v) (t γ v)) S := by
    intro γ v hv
    refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_iff_seq_tendsto.2 fun p hp => tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hp.comp hφ).eventually (hS.mem_nhds hv))
    obtain ⟨u, hu⟩ : ∃ u : ℕ → Fin d → ℂ, u = fun k => p (φ (k + k₀)) := ⟨_, rfl⟩
    have huS : ∀ k, u k ∈ S := fun k => hu ▸ hk₀ _ (Nat.le_add_left _ _)
    have hut : Tendsto u atTop (𝓝 v) := hu ▸ (hp.comp hφ).comp (tendsto_add_atTop_nat k₀)
    have hγt : Tendsto (fun k => c.act γ (u k)) atTop (𝓝 (c.act γ v)) :=
      ((c.act γ).continuous.tendsto v).comp hut
    have hpar : ∀ {y : ℕ → Fin d → ℂ} {y₀}, y₀ ∈ S → Tendsto y atTop (𝓝 y₀) →
        Tendsto (fun k => K.param (y k)) atTop (𝓝 (K.param y₀)) := fun hy₀ hy =>
      (K.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds (hSc hy₀))).tendsto.comp hy
    have hγv := hSa γ v hv
    obtain ⟨h, H⟩ := exists_isModelLimit K.normalises (K.norm_param_lt _ (hSc hγv)) (hpar hγv hγt)
    obtain ⟨h', H'⟩ := exists_isModelLimit K.normalises (K.norm_param_lt _ (hSc hv)) (hpar hv hut)
    obtain ⟨χ, hχ, η, hη, hl⟩ := H.exists_subseq H'
      (fun k => biholSymm (i γ (u k) (hSc (huS k)))) fun k => (hi γ _ (hSc (huS k))).symm
    obtain ⟨k, hk⟩ := (K.eventually_cls_eq _ (hSc hγv) v (hSc hv) (fun k => c.act γ (u (χ k)))
      (fun k => u (χ k)) (fun k => hSc (hSa γ _ (huS _))) (fun k => hSc (huS _)) _ _ (H.comp hχ)
      (H'.comp hχ) _ η (fun k => (hi γ _ (hSc (huS _))).symm) hη hl).exists
    have hinv : ∀ u (hu : u ∈ S), K.cls _ _ (biholSymm (i γ u (hSc hu))) = γ⁻¹ := fun u hu => by
      rw [cls_symm K (hSc hu) (hSc (hSa γ _ hu)) (hi γ _ _), hiγ]
    obtain rfl := K.eq_of_cls_eq _ (hSc hγv) v (hSc hv) _ _ (hi γ v (hSc hv)).symm hη
      ((hinv v hv).trans ((hinv _ (huS _)).symm.trans hk))
    refine ⟨fun k => χ k + k₀, ?_⟩
    have hlim := tendsto_frame_map (hSd _ hγv) (hSd v hv) (H.comp hχ) (H'.comp hχ)
      (fun k => (hi γ _ (hSc (huS (χ k)))).symm) hη hl
      (x := fun k => x (c.act γ (u (χ k)))) (x₀ := x (c.act γ v))
      ((hx.continuousAt (hS.mem_nhds hγv)).tendsto.comp (hγt.comp hχ.tendsto_atTop))
    rw [← htv γ v hv] at hlim
    refine hlim.congr fun k => ?_
    rw [← htv γ _ (huS _), hu]
    rfl
  refine ⟨fun v => ∑ γ, (((Fintype.card c.G : ℝ)⁻¹ : ℝ) : ℂ) • t γ v, fun v hv => ?_, ?_, ?_⟩
  · simp only [Complex.coe_smul]
    exact (hA _).sum_mem (fun _ _ => by positivity) (by simp) fun γ _ => htA γ v hv
  · simp only [map_sum, map_smul]
    refine continuousOn_finsetSum _ fun γ _ => ?_
    have h := htc γ
    fun_prop
  · intro v hv v' hv' e he
    simp only [map_sum, map_smul, htmap v hv v' hv' e he]
    exact Fintype.sum_equiv (Equiv.mulRight (K.cls v v' e)⁻¹) _ _ fun _ => rfl

end Chart

variable {A : ∀ C, Set (V.fibre C)}

/-- Near every curve there is a section with values in the given convex sets. -/
theorem exists_isSectionOn [Finite ι] (hg : 2 < 2 * g + n) (hA : ∀ C, Convex ℝ (A C))
    (hmap : ∀ {C C'} (e) (he : IsNodalIso C C' e), MapsTo (V.map e he) (A C) (A C'))
    (hloc : ∀ {C} (F : CoverDiscs C) (hN), ∃ N ∈ 𝓝 (0 : Fin F.paramDim → ℂ),
      ∃ x : ∀ a, V.fibre (F.curveFamily hN a),
        ContinuousOn (fun a => V.frame F hN a (x a)) N ∧ ∀ a ∈ N, x a ∈ A (F.curveFamily hN a))
    (C : StableNodalCurve g n) :
    ∃ O, IsOpen O ∧ StableNodalCurve.Moduli.mk C ∈ O ∧ ∃ s : ∀ C, V.fibre C, V.IsSectionOn O s ∧
      ∀ C', StableNodalCurve.Moduli.mk C' ∈ O → s C' ∈ A C' := by
  obtain ⟨c, h0, -, -, -, ⟨K⟩⟩ := exists_curveChart hg C
  obtain ⟨N, hN, x, hx, hxA⟩ := hloc K.discs K.normalises
  -- an invariant part of the chart over which the vectors are given
  have hT := K.continuousOn_param.isOpen_inter_preimage c.isOpen_source
    (isOpen_interior.inter (V.isOpen_domain K.discs K.normalises) : IsOpen (interior N ∩ _))
  set T := c.source ∩ K.param ⁻¹' (interior N ∩ V.domain K.discs K.normalises)
  obtain ⟨S, hS⟩ : ∃ S, S = ⋂ γ, c.act γ ⁻¹' T := ⟨_, rfl⟩
  have hSo : IsOpen S := hS ▸ isOpen_iInter_of_finite fun γ => hT.preimage (c.act γ).continuous
  have hST : S ⊆ T := fun v hv => by
    have h := mem_iInter.1 (hS ▸ hv) 1
    rwa [map_one] at h
  have hSa : ∀ γ, ∀ v ∈ S, c.act γ v ∈ S := fun γ v hv => by
    rw [hS, mem_iInter] at hv ⊢
    intro δ
    have h := hv (δ * γ)
    rwa [map_mul] at h
  have h0S : (0 : Fin (3 * g + n - 3) → ℂ) ∈ S := by
    rw [hS, mem_iInter]
    intro γ
    rw [mem_preimage, map_zero]
    refine ⟨c.zero_mem, ?_⟩
    rw [mem_preimage, K.param_zero]
    exact ⟨mem_interior_iff_mem_nhds.2 hN, V.zero_mem_domain _ _⟩
  obtain ⟨x', hx'A, hx', hx'm⟩ := exists_invariant K hSo (fun v hv => (hST hv).1) hSa
    (fun v hv => (hST hv).2.2) hA hmap (x := fun v => x (K.param v))
    (fun v hv => hxA _ (interior_subset (hST hv).2.1))
    (hx.comp (K.continuousOn_param.mono fun v hv => (hST hv).1)
      fun v hv => interior_subset (hST hv).2.1)
  obtain ⟨s, hs, hsv⟩ := exists_isSectionOn_image K hSo (fun v hv => (hST hv).1)
    (fun v hv => (hST hv).2.2) hx' hx'm
  refine ⟨c.toFun '' S, c.isOpen_image S (fun v hv => (hST hv).1) hSo, ⟨0, h0S, h0⟩, s, hs, ?_⟩
  rintro C' ⟨v, hv, hvC⟩
  rw [K.apply_eq v (hST hv).1, StableMappingClass.Moduli.mk_eq_mk_iff] at hvC
  obtain ⟨e, he⟩ := hvC
  exact hsv v hv C' e he ▸ hmap e he (hx'A v hv)

/-- **Sections with values in convex sets.**  Let the convex sets `A C` in the fibres be carried to
each other by isomorphisms of curves, and let there be continuous sections with values in them near
the centres of the model families.  Then there is such a section over the whole moduli space. -/
theorem exists_section [Finite ι] (hA : ∀ C, Convex ℝ (A C))
    (hmap : ∀ {C C'} (e) (he : IsNodalIso C C' e), MapsTo (V.map e he) (A C) (A C'))
    (hloc : ∀ {C} (F : CoverDiscs C) (hN), ∃ N ∈ 𝓝 (0 : Fin F.paramDim → ℂ),
      ∃ x : ∀ a, V.fibre (F.curveFamily hN a),
        ContinuousOn (fun a => V.frame F hN a (x a)) N ∧ ∀ a ∈ N, x a ∈ A (F.curveFamily hN a)) :
    ∃ s : ∀ C, V.fibre C, V.IsSectionOn univ s ∧ ∀ C, s C ∈ A C := by
  classical
  by_cases hg : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
    have : IsEmpty (StableNodalCurve g n) := ⟨fun C => isEmptyElim (StableNodalCurve.Moduli.mk C)⟩
    exact ⟨fun C => isEmptyElim C, ⟨fun {C} => isEmptyElim C, fun {C} => isEmptyElim C⟩,
      fun C => isEmptyElim C⟩
  have := compactSpace_moduli g n
  have := t2Space g n
  choose O hO hCO s hs hsA using exists_isSectionOn hg hA hmap hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun x _ => by
    obtain ⟨C, rfl⟩ := exists_mk_eq x
    exact mem_iUnion.2 ⟨C, hCO C⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t => O i)
    (fun i => hO i) (ht.trans (iUnion_subtype _ fun i : t => O i).ge)
  have hmem : ∀ i x, ρ i x ≠ 0 → x ∈ O i := fun i x hx => hρ i (subset_tsupport _ hx)
  refine ⟨fun C => ∑ i : t, (ρ i (StableNodalCurve.Moduli.mk C) : ℂ) • s i C,
    ⟨fun {C C'} e he _ => ?_, fun {C} F hN a ha _ => ?_⟩, fun C => ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, StableMappingClass.Moduli.mk_eq_mk_iff.2 ⟨e, he⟩]
    by_cases h0 : ρ i (StableNodalCurve.Moduli.mk C') = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [(hs i).map_eq e he (StableMappingClass.Moduli.mk_eq_mk_iff.2 ⟨e, he⟩ ▸ hmem i _ h0)]
  · have hc := (F.continuousOn_mk_curveFamily hN).continuousAt ((isOpen_lt
      F.paramEquiv.continuous.norm continuous_const).mem_nhds ha.2)
    simp only [map_sum, map_smul]
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : StableNodalCurve.Moduli.mk (F.curveFamily hN a) ∈ tsupport (ρ i)
    · exact (Complex.continuous_ofReal.continuousAt.comp
        ((ρ i).continuous.continuousAt.comp hc)).smul ((hs i).continuousAt F hN a ha (hρ i hi))
    · have h0 : ∀ᶠ b in 𝓝 a, ρ i (StableNodalCurve.Moduli.mk (F.curveFamily hN b)) = 0 :=
        (hc.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hi)).mono
          fun b hb => image_eq_zero_of_notMem_tsupport hb
      rw [h0.self_of_nhds, Complex.ofReal_zero, zero_smul]
      exact tendsto_const_nhds.congr' (h0.mono fun b hb => by
        simp only [hb, Complex.ofReal_zero, zero_smul])
  · simp only [Complex.coe_smul, ← finsum_eq_sum_of_fintype]
    exact (hA C).finsum_mem (fun i => ρ.nonneg i _) (ρ.sum_eq_one (mem_univ _))
      fun i hi => hsA i C (hmem i _ hi)

end CurveBundle

end GromovWitten
