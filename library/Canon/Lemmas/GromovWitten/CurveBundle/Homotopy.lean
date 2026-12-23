/-
Maps of the total spaces of curve bundles which depend on a parameter.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.Orbibundle.Topology

/-!
# Maps of total spaces with a parameter

A family of maps between the total spaces of two curve bundles is continuous when it is so in the
frames.  A map of fibres to a bundle and functions on the total space give, together with a vector
which is subtracted from the functions, a homotopy of maps to the sum with a trivial bundle.

## Main definitions

* `GromovWitten.CurveBundle.reindex`: the same bundle, the coordinates named differently.
* `GromovWitten.CurveBundle.Total.shift`: the maps of the homotopy.

## Main results

* `GromovWitten.CurveBundle.Total.continuous_of_frames`: continuity with a parameter.
* `GromovWitten.CurveBundle.Total.continuousOn_of_frames`: continuity on a set of vectors.
* `GromovWitten.CurveBundle.exists_homotopy`: the homotopy and its zeros.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- The same bundle with other names for the coordinates. -/
def reindex {κ : Type} (e : κ ≃ ι) : CurveBundle g n (w ∘ e) where
  fibre := V.fibre
  addCommGroup := V.addCommGroup
  module := V.module
  dilate := V.dilate
  map := V.map
  map_trans := V.map_trans
  map_dilate := V.map_dilate
  domain := V.domain
  isOpen_domain := V.isOpen_domain
  zero_mem_domain := V.zero_mem_domain
  frame F hN a := (V.frame F hN a).trans (LinearEquiv.funCongrLeft ℂ ℂ e)
  frame_dilate F hN a t v i := V.frame_dilate F hN a t v (e i)
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' γ hγ δ hδ hlim y :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 (V.tendsto_frame F hN F' hN' a ha a' ha' p p' h h'
      hp hp' γ hγ δ hδ hlim ((LinearEquiv.funCongrLeft ℂ ℂ e).symm y)) (e i)

namespace Total

variable {V}

/-- The frames are continuous near the centre of a model family. -/
theorem eventually_mem_base {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) : ∀ᶠ a in 𝓝 0, a ∈ V.base F hN :=
  ((V.isOpen_domain F hN).inter (isOpen_lt F.paramEquiv.continuous.norm
    continuous_const)).mem_nhds ⟨V.zero_mem_domain F hN, by simp⟩

/-- The frames over the family of a chart are open at its centre. -/
theorem nhds_le_map_ofFrame [Finite ι] {d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}
    (K : CurveChart c) (y : ι → ℂ) : 𝓝 (ofFrame V K.discs K.normalises (0, y)) ≤
      Filter.map (ofFrame V K.discs K.normalises) (𝓝 (0, y)) := fun W hW => by
  have := Fintype.ofFinite ι
  have h0K : (0 : Fin d → ℂ) ∈ V.chartBase K :=
    ⟨c.zero_mem, by rw [K.param_zero]; exact V.zero_mem_domain _ _⟩
  have hopen := (V.isOpen_chartBase K).prod (isOpen_univ (X := ι → ℂ))
  have h1 : ContinuousAt (fun q : (Fin d → ℂ) × (ι → ℂ) => (K.param q.1, q.2)) (0, y) :=
    ContinuousAt.prodMk (ContinuousAt.comp (g := K.param)
      (K.continuousOn_param.continuousAt (c.isOpen_source.mem_nhds c.zero_mem)) (by fun_prop))
        (by fun_prop)
  have h2 : V.ofChart K ⁻¹' W ∈ 𝓝 ((0 : Fin d → ℂ), y) := by
    have h3 : ofFrame V K.discs K.normalises ⁻¹' W ∈ 𝓝 (K.param 0, y) := by
      rwa [K.param_zero]
    exact h1 h3
  obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 (inter_mem h2 (hopen.mem_nhds ⟨h0K, mem_univ y⟩))
  refine mem_of_superset ((V.isOpen_image_ofChart K hOo fun q hq => (hO hq).2).mem_nhds
    ⟨_, hyO, by rw [ofChart, K.param_zero]⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (hO hq).1

/-- Every vector lies over the centre of a model family, in a frame which is open there. -/
theorem exists_nhds_le_map_ofFrame [Finite ι] (hg : 2 < 2 * g + n) (x : V.Total) :
    ∃ (C : StableNodalCurve g n) (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
      (y : ι → ℂ), ofFrame V F hN (0, y) = x ∧ 𝓝 x ≤ Filter.map (ofFrame V F hN) (𝓝 (0, y)) := by
  obtain ⟨C, v, rfl⟩ := exists_mk x
  obtain ⟨c, h0, -, -, -, ⟨K⟩⟩ := exists_curveChart hg C
  have h1 := h0.symm.trans (K.apply_eq 0 c.zero_mem)
  rw [K.param_zero] at h1
  obtain ⟨e, he⟩ := StableMappingClass.Moduli.mk_eq_mk_iff.1 h1
  have hx : ofFrame V K.discs K.normalises (0, V.frame _ _ _ (V.map e he v)) = mk v :=
    mk_eq_mk_iff.2 ⟨_, he.symm, by rw [LinearEquiv.symm_apply_apply, V.map_symm_map]⟩
  exact ⟨_, K.discs, K.normalises, _, hx, hx ▸ nhds_le_map_ofFrame K _⟩

/-- A map out of the total space, which may depend on a parameter, is continuous when it is so in
every frame at the vectors over the centre. -/
theorem continuous_of_frames [Finite ι] (hg : 2 < 2 * g + n) {S Z : Type*} [TopologicalSpace S]
    [TopologicalSpace Z] {f : V.Total × S → Z}
    (h : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN) (y : ι → ℂ) (s : S),
      ContinuousAt (fun q : ((Fin F.paramDim → ℂ) × (ι → ℂ)) × S =>
        f (ofFrame V F hN q.1, q.2)) ((0, y), s)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun ⟨x, s⟩ => ?_
  obtain ⟨C, F, hN, y, rfl, hy⟩ := exists_nhds_le_map_ofFrame hg x
  have h1 := h F hN y s
  rw [ContinuousAt, nhds_prod_eq] at h1 ⊢
  exact Tendsto.mono_left (tendsto_map'_iff.2 h1) ((Filter.prod_mono hy map_id.ge).trans_eq
    Filter.prod_map_map_eq)

/-- A map is continuous on a set of vectors when it is so in every frame at the vectors over the
centre. -/
theorem continuousOn_of_frames [Finite ι] (hg : 2 < 2 * g + n) {Z : Type*} [TopologicalSpace Z]
    {f : V.Total → Z} {S : Set V.Total}
    (h : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN) (y : ι → ℂ),
      ofFrame V F hN (0, y) ∈ S → ContinuousWithinAt (fun q => f (ofFrame V F hN q))
        (ofFrame V F hN ⁻¹' S) (0, y)) : ContinuousOn f S := by
  intro x hx
  obtain ⟨C, F, hN, y, rfl, hy⟩ := exists_nhds_le_map_ofFrame hg x
  exact Tendsto.mono_left (tendsto_map'_iff.2 (h F hN y hx)) ((inf_le_inf_right _ hy).trans
    (map_inf_principal_preimage ..).ge)

/-- A map of the total spaces is continuous when it is so in the frames near the centres. -/
theorem continuous_map_of_frames [Finite ι] (hg : 2 < 2 * g + n) {ι' : Type} {w' : ι' → ℕ}
    {V' : CurveBundle g n w'} {f : ∀ C, V.fibre C → V'.fibre C}
    {hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v)}
    (hc : ∀ {C} (F : CoverDiscs C) (hN), ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ)) : Continuous (map f hf) := by
  refine continuousOn_univ.1 (continuousOn_of_frames hg fun {C} F hN y _ => ?_)
  let A : (Fin F.paramDim → ℂ) × (ι → ℂ) → (Fin F.paramDim → ℂ) × (ι' → ℂ) :=
    fun q => (q.1, V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
  have hA : ContinuousAt A (0, y) := continuousAt_fst.prodMk ((hc F hN).continuousAt
    (prod_mem_nhds (inter_mem (eventually_mem_base F hN) (eventually_mem_base F hN)) univ_mem))
  have hW : V'.base F hN ×ˢ univ ∈ 𝓝 (A (0, y)) :=
    prod_mem_nhds (eventually_mem_base F hN) univ_mem
  exact ((((continuousOn_ofFrame (V := V') F hN).continuousAt hW).comp hA).congr
    (Eventually.of_forall fun q => congrArg mk (LinearEquiv.symm_apply_apply _ _)))
      |>.continuousWithinAt

/-! ### A homotopy of maps to the sum with a trivial bundle -/

variable {ι' κ θ : Type} {w' : ι' → ℕ} {V' : CurveBundle g n w'} {w'' : κ → ℕ}
  {e : θ ≃ ι' ⊕ κ} {f : ∀ C, V.fibre C → V'.fibre C}
  {hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v)}
  {Φ : V.Total → κ → ℂ}

variable (w'' e f hf Φ) in
/-- The map given by a map `f` of fibres and functions `Φ`, from which the vector `b` is
subtracted. -/
def shift (b : κ → ℂ) : V.Total → ((V'.sum (trivial g n w'')).reindex e).Total :=
  map (V' := (V'.sum (trivial g n w'')).reindex e) (fun C v => (f C v, Φ (mk v) - b))
    fun C C' e he v => Prod.ext (hf C C' e he v) (congrArg (fun x => Φ x - b)
      (mk_eq_mk_iff.2 ⟨_, he.symm, V.map_symm_map he v⟩))

/-- The map is continuous also in the vector. -/
theorem continuous_shift [Finite ι] (hg : 2 < 2 * g + n)
    (hc : ∀ {C} (F : CoverDiscs C) (hN), ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ))
    (hΦ : Continuous Φ) : Continuous fun p : V.Total × (κ → ℂ) => shift w'' e f hf Φ p.2 p.1 := by
  refine continuous_of_frames hg fun {C} F hN y b => ?_
  let W := (V'.sum (trivial g n w'')).reindex e
  let A : ((Fin F.paramDim → ℂ) × (ι → ℂ)) × (κ → ℂ) → (Fin F.paramDim → ℂ) × (θ → ℂ) :=
    fun q => (q.1.1, W.frame F hN q.1.1 (f _ ((V.frame F hN q.1.1).symm q.1.2),
      Φ (ofFrame V F hN q.1) - q.2))
  have hA : ContinuousAt A ((0, y), b) := by
    refine ContinuousAt.prodMk (by fun_prop) (continuousAt_pi.2 fun i => ?_)
    have h1 := ContinuousAt.comp (f := Prod.fst) (x := ((0, y), b)) ((hc F hN).continuousAt
      (prod_mem_nhds (inter_mem (eventually_mem_base F hN) (eventually_mem_base F hN)) univ_mem))
      continuousAt_fst
    have h2 := ContinuousAt.comp (f := Prod.fst) (x := ((0, y), b))
      (hΦ.continuousAt.comp ((continuousOn_ofFrame (V := V) F hN).continuousAt
        (prod_mem_nhds (eventually_mem_base F hN) univ_mem))) continuousAt_fst
    change ContinuousAt (fun q : ((Fin F.paramDim → ℂ) × (ι → ℂ)) × (κ → ℂ) =>
      Sum.elim (V'.frame F hN q.1.1 (f _ ((V.frame F hN q.1.1).symm q.1.2)))
        (Φ (ofFrame V F hN q.1) - q.2) (e i)) _
    cases e i with
    | inl j => exact continuousAt_pi.1 h1 j
    | inr k => exact continuousAt_pi.1 (h2.sub continuousAt_snd) k
  have hW : W.base F hN ×ˢ univ ∈ 𝓝 (A ((0, y), b)) :=
    prod_mem_nhds (eventually_mem_base (V := W) F hN) univ_mem
  refine (((continuousOn_ofFrame (V := W) F hN).continuousAt hW).comp hA).congr
    (Eventually.of_forall fun q => ?_)
  exact congrArg (mk (V := W)) (LinearEquiv.symm_apply_apply _ _)

theorem proj_shift (b : κ → ℂ) (x : V.Total) : proj (shift w'' e f hf Φ b x) = proj x :=
  proj_map x

/-- The map commutes with the scalars, which act also on the vector. -/
theorem shift_smul (hfs : ∀ C t v, f C (V.dilate C t v) = V'.dilate C t (f C v))
    (hΦs : ∀ (t : ℂ) x i, Φ (t • x) i = t ^ w'' i * Φ x i) (b : κ → ℂ) (t : ℂ) (x : V.Total) :
    shift w'' e f hf Φ (fun i => t ^ w'' i * b i) (t • x) = t • shift w'' e f hf Φ b x := by
  obtain ⟨C, v, rfl⟩ := exists_mk x
  refine congrArg (mk (V := (V'.sum (trivial g n w'')).reindex e)) (Prod.ext (hfs C t v)
    (funext fun i => ?_))
  change Φ (t • mk v) i - t ^ w'' i * b i = t ^ w'' i * (Φ (mk v) i - b i)
  rw [hΦs, mul_sub]

/-- A vector lies on the zero section only when it vanishes. -/
theorem mk_mem_range_zeroSection {C : StableNodalCurve g n} {v : V.fibre C} :
    mk v ∈ range V.zeroSection ↔ v = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨C', rfl⟩ := Quot.exists_rep b
    obtain ⟨e, he, h⟩ := mk_eq_mk_iff.1 hb
    rw [← h, map_zero]
  · rintro rfl
    exact ⟨_, V.zeroSection_mk C⟩

/-- The zeros of the map. -/
theorem shift_mem_range_zeroSection {b : κ → ℂ} {x : V.Total} :
    shift w'' e f hf Φ b x ∈ range ((V'.sum (trivial g n w'')).reindex e).zeroSection ↔
      map f hf x ∈ range V'.zeroSection ∧ Φ x = b := by
  obtain ⟨C, v, rfl⟩ := exists_mk x
  exact (mk_mem_range_zeroSection (V := (V'.sum (trivial g n w'')).reindex e)).trans
    (Prod.mk_eq_zero.trans (and_congr mk_mem_range_zeroSection.symm sub_eq_zero))

end Total

variable {v r k : ℕ} {w : Fin v → ℕ} {V : CurveBundle g n w} {ι' : Type} {w' : ι' → ℕ}
  {V' : CurveBundle g n w'} {w'' : Fin k → ℕ} {f : ∀ C, V.fibre C → V'.fibre C}

/-- **The homotopy of maps of orbibundles** which is given by a homogeneous map of fibres,
homogeneous functions without common zeros off the zero section, and values `b` of the functions. -/
theorem exists_homotopy (hg : 2 < 2 * g + n) (hw : ∀ i, 0 < w i) (e : Fin r ≃ ι' ⊕ Fin k)
    (hW : ∀ i, 0 < (Sum.elim w' w'' ∘ e) i)
    (hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v))
    (hc : ∀ {C} (F : CoverDiscs C) (hN), ContinuousOn (fun q : (Fin F.paramDim → ℂ) × _ =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ))
    (hfs : ∀ C t v, f C (V.dilate C t v) = V'.dilate C t (f C v))
    {Φ : V.Total → Fin k → ℂ} (hΦ : Continuous Φ)
    (hΦs : ∀ (t : ℂ) x, Φ (t • x) = weightScale w'' t (Φ x))
    (h0 : ∀ x, Total.map f hf x ∈ range V'.zeroSection → Φ x = 0 → x ∈ range V.zeroSection)
    (b : Fin k → ℂ) :
    let E := V.orbibundle hw hg
    let F := ((V'.sum (trivial g n w'')).reindex e).orbibundle hW hg
    ∃ H : C(unitInterval × E.Total, F.Total), (∀ t x, F.proj (H (t, x)) = E.proj x) ∧
      (∀ t x, H (0, E.scale t x) = F.scale t (H (0, x))) ∧
      (∀ x, H (0, x) ∈ range F.zero → x ∈ range E.zero) ∧
      (∀ x, H (1, x) = Total.shift w'' e f hf Φ b x) ∧
      (∀ x, H (1, x) ∈ range F.zero ↔ Total.map f hf x ∈ range V'.zeroSection ∧ Φ x = b) ∧
      ∀ t x, 0 < t → H (t, x) ∈ range F.zero →
        ∃ z, H (1, z) ∈ range F.zero ∧ x = E.scale (t : ℝ) z := by
  intro E F
  have hw'' : ∀ i, 0 < w'' i := fun i => by simpa using hW (e.symm (.inr i))
  let H : C(unitInterval × E.Total, F.Total) :=
    ⟨fun p => Total.shift w'' e f hf Φ (weightScale w'' (p.1 : ℝ) b) p.2,
      (Total.continuous_shift (hf := hf) hg hc hΦ).comp (continuous_snd.prodMk (by fun_prop))⟩
  have hH0 : ∀ x, H (0, x) = Total.shift w'' e f hf Φ 0 x := fun x =>
    congrArg (Total.shift w'' e f hf Φ · x) (funext fun i => by simp [weightScale, (hw'' i).ne'])
  have hH1 : ∀ x, H (1, x) = Total.shift w'' e f hf Φ b x := fun x =>
    congrArg (Total.shift w'' e f hf Φ · x) (funext fun i => by simp [weightScale])
  refine ⟨H, fun t x => Total.proj_shift (hf := hf) _ x, fun t x => ?_, fun x hx => ?_, hH1,
    fun x => ?_, fun t x ht hx => ⟨E.scale (t : ℝ)⁻¹ x, ?_, ?_⟩⟩
  · have h := Total.shift_smul (e := e) (hf := hf) hfs (fun t x => congrFun (hΦs t x)) 0 t x
    rw [hH0, hH0]
    refine Eq.trans (congrArg (Total.shift w'' e f hf Φ · _) (funext fun i => ?_)) h
    simp
  · rw [hH0] at hx
    exact (Total.shift_mem_range_zeroSection.1 hx).elim (h0 x)
  · rw [hH1]
    exact Total.shift_mem_range_zeroSection
  · have h := Total.shift_smul (e := e) (hf := hf) hfs (fun t x => congrFun (hΦs t x))
      (weightScale w'' (t : ℝ) b) (t : ℝ)⁻¹ x
    have ht' : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    have hb : (fun i => ((t : ℝ) : ℂ)⁻¹ ^ w'' i * weightScale w'' (t : ℝ) b i) = b :=
      funext fun i => by simp [weightScale, ht']
    rw [hb] at h
    rw [hH1]
    exact h ▸ (F.scale_mem_range_zero (inv_ne_zero ht')).2 hx
  · rw [← E.mul_scale, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (ne_of_gt ht)), E.one_scale]

end GromovWitten.CurveBundle
