/-
Branes on real three-space in ℂ³.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# Flat branes

Real three-space in `ℂ³` carries the field `c ∂/∂x₃` and the four-chain of the points
`(x₁, x₂ + i a (t), x₃ ± i b (t))` with `t ≥ 0`, for a profile `(a, b)` that leaves `0` in the
direction of `b` and tends to infinity.

## Main definitions

* `SkeinCount.Flat.IsProfile a b`: the profiles.
* `SkeinCount.Flat.chainMap`, `SkeinCount.Flat.brane`: the chain and the brane.
-/

open Filter Set
open SkeinsOnBranes.Flat (real field complexStructure Chain boundaryParam edge)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.Flat

/-- The functions `a`, `b` on `t ≥ 0` are a **profile** of a chain that starts at `L`. -/
structure IsProfile (a b : ℝ → ℝ) : Prop where
  contDiff_fst : ContDiff ℝ ∞ a
  contDiff_snd : ContDiff ℝ ∞ b
  fst_zero : a 0 = 0
  snd_zero : b 0 = 0
  deriv_fst : deriv a 0 = 0
  deriv_snd : deriv b 0 = 1
  ne_zero : ∀ t > 0, a t ≠ 0 ∨ b t ≠ 0
  tendsto : Tendsto (fun t => |a t| + |b t|) atTop atTop

/-- The map `v ↦ (v₁, v₂ + i a (v₀), v₃ + i e b (v₀))`. -/
def halfMap (e : ℝ) (a b : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℂ :=
  ![(v 1 : ℂ), (v 2 : ℂ) + (a (v 0) : ℂ) * Complex.I,
    (v 3 : ℂ) + ((e * b (v 0) : ℝ) : ℂ) * Complex.I]

/-- The imaginary part of the second coordinate of the chain. -/
theorem im_halfMap_one (e : ℝ) (a b : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    (halfMap e a b v 1).im = a (v 0) := by
  simp [halfMap]

/-- The imaginary part of the third coordinate of the chain. -/
theorem im_halfMap_two (e : ℝ) (a b : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    (halfMap e a b v 2).im = e * b (v 0) := by
  simp [halfMap]

/-- The map of the chain. -/
def chainMap (a b : ℝ → ℝ) : Chain → Fin 3 → ℂ :=
  Sum.elim (fun v => halfMap 1 a b v.val) fun v => halfMap (-1) a b v.val

variable {a b : ℝ → ℝ}

/-- The map is jointly smooth in a parameter. -/
theorem contDiff_halfMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ℝ)
    {a b : F → ℝ → ℝ} (ha : ContDiff ℝ ∞ fun q : F × ℝ => a q.1 q.2)
    (hb : ContDiff ℝ ∞ fun q : F × ℝ => b q.1 q.2) :
    ContDiff ℝ ∞ fun q : F × EuclideanSpace ℝ (Fin 4) => halfMap e (a q.1) (b q.1) q.2 := by
  have hp : ∀ k : Fin 4, ContDiff ℝ ∞ fun q : F × EuclideanSpace ℝ (Fin 4) => q.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have hq : ContDiff ℝ ∞ fun q : F × EuclideanSpace ℝ (Fin 4) => (q.1, q.2 0) :=
    contDiff_fst.prodMk (hp 0)
  have ho : ∀ f : F × EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q => (f q : ℂ) := fun f hf => Complex.ofRealCLM.contDiff.comp hf
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact ho _ (hp 1)
  · exact (ho _ (hp 2)).add ((ho _ (ha.comp hq)).mul contDiff_const)
  · exact (ho _ (hp 3)).add ((ho _ (contDiff_const.mul (hb.comp hq))).mul contDiff_const)

/-- The differential of the map. -/
theorem fderiv_halfMap (e : ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (v w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (halfMap e a b) v w = ![(w 1 : ℂ), (w 2 : ℂ) + (deriv a (v 0) * w 0 : ℝ) * Complex.I,
      (w 3 : ℂ) + ((e * (deriv b (v 0) * w 0) : ℝ) : ℂ) * Complex.I] := by
  have hp : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => (v + t • w) k) (w k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w k)).const_add (v k)
  have hc : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f ((v + t • w) 0)) (deriv f (v 0) * w 0) 0 := fun f hf => by
    have h := ((hf.differentiable (by simp)) ((v + (0 : ℝ) • w) 0)).hasDerivAt
    simpa [Function.comp_def] using h.comp (0 : ℝ) (hp 0)
  have hd : HasDerivAt (fun t : ℝ => halfMap e a b (v + t • w))
      ![(w 1 : ℂ), (w 2 : ℂ) + (deriv a (v 0) * w 0 : ℝ) * Complex.I,
        (w 3 : ℂ) + ((e * (deriv b (v 0) * w 0) : ℝ) : ℂ) * Complex.I] 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact (hp 1).ofReal_comp
    · exact (hp 2).ofReal_comp.add ((hc a ha).ofReal_comp.mul_const Complex.I)
    · exact (hp 3).ofReal_comp.add (((hc b hb).const_mul e).ofReal_comp.mul_const Complex.I)
  have hs : ContDiff ℝ ∞ (halfMap e a b) :=
    (contDiff_halfMap (F := ℝ) e (a := fun _ => a) (b := fun _ => b) (ha.comp contDiff_snd)
      (hb.comp contDiff_snd)).comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have h1 := ((hs.differentiable (by simp)) v).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  exact (h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)).unique hd

/-- The edge of the chain is `ℝ³`. -/
theorem halfMap_edge (e : ℝ) (h : IsProfile a b) (x : EuclideanSpace ℝ (Fin 3)) :
    halfMap e a b (edge x).val = real x := by
  rw [SkeinsOnBranes.Flat.edge_val]
  funext k
  fin_cases k <;> simp [halfMap, SkeinsOnBranes.Flat.edgeLinear_apply,
    SkeinsOnBranes.Flat.real_apply, h.fst_zero, h.snd_zero]

/-- The chain meets real three-space in its edge only. -/
theorem mem_range_edge_of_halfMap_mem {e : ℝ} (he : e ≠ 0) (h : IsProfile a b)
    {v : EuclideanHalfSpace 4} (hv : halfMap e a b v.val ∈ range real) : v ∈ range edge := by
  obtain ⟨x, hx⟩ := hv
  rw [SkeinsOnBranes.Flat.range_edge, SkeinsOnBranes.Flat.mem_boundary_iff]
  by_contra h0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  simp only [halfMap, SkeinsOnBranes.Flat.real_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val] at h1 h2
  have h1' := congrArg Complex.im h1
  have h2' := congrArg Complex.im h2
  simp at h1' h2'
  rcases h.ne_zero _ (lt_of_le_of_ne v.2 (Ne.symm h0)) with h3 | h3
  · exact h3 h1'.symm
  · exact (mul_ne_zero he h3) (by simpa [or_comm] using h2'.symm)

/-- The map of the chain is smooth. -/
theorem contMDiff_chainMap (h : IsProfile a b) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (chainMap a b) := by
  have hs : ∀ e : ℝ, ContDiff ℝ ∞ (halfMap e a b) := fun e =>
    (contDiff_halfMap (F := ℝ) e (a := fun _ => a) (b := fun _ => b)
      (h.contDiff_fst.comp contDiff_snd) (h.contDiff_snd.comp contDiff_snd)).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  exact ContMDiff.sumElim ((hs 1).contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))
    ((hs (-1)).contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))

/-- A box in the half-space is compact. -/
theorem isCompact_box (T : ℝ) :
    IsCompact {v : EuclideanHalfSpace 4 | ∀ k, v.val k ∈ Icc (-T) T} := by
  have h1 : IsCompact {v : EuclideanSpace ℝ (Fin 4) | ∀ k, v k ∈ Icc (-T) T} := by
    have h := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -T) (b := T)).image
      (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ)
    refine h.of_isClosed_subset ?_ fun v hv => ⟨v.ofLp, fun k _ => hv k, rfl⟩
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have h2 := isClosed_le (continuous_const (y := (0 : ℝ)))
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  exact h2.isClosedEmbedding_subtypeVal.isCompact_preimage h1

/-- A family of chains is proper together with the parameter when the profiles tend to infinity
locally uniformly. -/
theorem isProperMap_chainMap {a b : ℝ → ℝ → ℝ} (ha : Continuous fun q : ℝ × ℝ => a q.1 q.2)
    (hb : Continuous fun q : ℝ × ℝ => b q.1 q.2)
    (h : ∀ R, ∃ T, ∀ s, |s| ≤ R → ∀ t, 0 ≤ t → |a s t| ≤ R → |b s t| ≤ R → t ≤ T) :
    IsProperMap fun q : ℝ × Chain => (q.1, chainMap (a q.1) (b q.1) q.2) := by
  have hc : Continuous fun q : ℝ × Chain => chainMap (a q.1) (b q.1) q.2 := by
    have hv : ∀ k : Fin 4, Continuous fun q : ℝ × EuclideanHalfSpace 4 => q.2.val k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have h1 := ha.comp (continuous_fst.prodMk (hv 0))
    have h2 := hb.comp (continuous_fst.prodMk (hv 0))
    have hh : ∀ e : ℝ, Continuous fun q : ℝ × EuclideanHalfSpace 4 =>
        halfMap e (a q.1) (b q.1) q.2.val := fun e => continuous_pi fun k => by
      fin_cases k
      · exact Complex.continuous_ofReal.comp (hv 1)
      · exact (Complex.continuous_ofReal.comp (hv 2)).add
          ((Complex.continuous_ofReal.comp h1).mul continuous_const)
      · exact (Complex.continuous_ofReal.comp (hv 3)).add
          ((Complex.continuous_ofReal.comp (h2.const_mul e)).mul continuous_const)
    have h2 := ((hh 1).sumElim (hh (-1))).comp (Homeomorph.prodSumDistrib
      (X := ℝ) (Y := EuclideanHalfSpace 4) (Z := EuclideanHalfSpace 4)).continuous
    refine h2.congr fun q => ?_
    rcases q with ⟨s, v | v⟩ <;> rfl
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_fst.prodMk hc, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨T, hT⟩ := h R
  have hbox := isCompact_box (max R T)
  refine (((isCompact_Icc (a := -R) (b := R)).prod ((hbox.image continuous_inl).union
    (hbox.image continuous_inr))).of_isClosed_subset
      (hK.isClosed.preimage (continuous_fst.prodMk hc)) ?_)
  rintro ⟨s, w⟩ hw
  have h1 := hR _ hw
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h1
  obtain ⟨hs, h1⟩ := h1
  refine ⟨abs_le.1 hs, ?_⟩
  have key : ∀ (e : ℝ), |e| = 1 → ∀ v : EuclideanHalfSpace 4, ‖halfMap e (a s) (b s) v.val‖ ≤ R →
      ∀ k, v.val k ∈ Icc (-max R T) (max R T) := by
    intro e he v hv k
    have h0 := (norm_le_pi_norm _ 0).trans hv
    have h1 := (norm_le_pi_norm _ 1).trans hv
    have h2 := (norm_le_pi_norm _ 2).trans hv
    have h1r := (Complex.abs_re_le_norm _).trans h1
    have h1i := (Complex.abs_im_le_norm _).trans h1
    have h2r := (Complex.abs_re_le_norm _).trans h2
    have h2i := (Complex.abs_im_le_norm _).trans h2
    simp [halfMap, abs_mul, he] at h0 h1r h1i h2r h2i
    have h3 := hT s hs _ v.2 h1i h2i
    refine abs_le.1 ?_
    fin_cases k
    · exact (abs_of_nonneg v.2).le.trans (h3.trans (le_max_right _ _))
    · exact h0.trans (le_max_left _ _)
    · exact h1r.trans (le_max_left _ _)
    · exact h2r.trans (le_max_left _ _)
  rcases w with v | v
  · exact Or.inl ⟨v, key 1 (by simp) v h1, rfl⟩
  · exact Or.inr ⟨v, key (-1) (by simp) v h1, rfl⟩

/-- The derivative of the map of the chain. -/
theorem mfderiv_chainMap (h : IsProfile a b) (w : Chain) (ν : EuclideanSpace ℝ (Fin 4)) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap a b) w ν) =
      fderiv ℝ (halfMap (Sum.elim (fun _ => 1) (fun _ => -1) w) a b)
        (Sum.elim Subtype.val Subtype.val w) ν := by
  have hs : ∀ e : ℝ, ContDiff ℝ ∞ (halfMap e a b) := fun e =>
    (contDiff_halfMap (F := ℝ) e (a := fun _ => a) (b := fun _ => b)
      (h.contDiff_fst.comp contDiff_snd) (h.contDiff_snd.comp contDiff_snd)).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have hd : ∀ (e : ℝ) (v : EuclideanHalfSpace 4),
      mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun u : EuclideanHalfSpace 4 => halfMap e a b u.val) v ν =
        fderiv ℝ (halfMap e a b) v.val ν := fun e v =>
    DFunLike.congr_fun ((((hs e).differentiable (by simp)) v.val).hasFDerivAt.hasMFDerivAt.comp v
      ((𝓡∂ 4).hasMFDerivAt (x := v))).mfderiv ν
  have hb := (contMDiff_chainMap h).mdifferentiable (by simp)
  rcases w with v | v
  · have h1 := mfderiv_comp v (hb (Sum.inl v)) (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) v)
    rw [mfderiv_sumInl (q := v) (p := Sum.inl v)] at h1
    exact (DFunLike.congr_fun h1 ν).symm.trans (hd 1 v)
  · have h1 := mfderiv_comp v (hb (Sum.inr v)) (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) v)
    rw [mfderiv_sumInr (q' := v)] at h1
    exact (DFunLike.congr_fun h1 ν).symm.trans (hd (-1) v)

/-- The outward vector `-c ∂/∂t` goes to `∓ i c ∂/∂x₃`. -/
theorem exists_ray (h : IsProfile a b) {c : ℝ} (hc : 0 < c)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) ν ∧
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap a b) (boundaryParam m) ν) =
        Sum.elim (-turnedField (IM := 𝓡 3) complexStructure real fun _ => c • field)
          (turnedField (IM := 𝓡 3) complexStructure real fun _ => c • field) m := by
  have hbd : (𝓡∂ 4).IsBoundaryPoint (boundaryParam m) := by
    have h1 := SkeinsOnBranes.Flat.isBoundary_boundaryParam.2.2.1
    exact (h1 ▸ mem_range_self m : boundaryParam m ∈ (𝓡∂ 4).boundary Chain)
  refine ⟨EuclideanSpace.single 0 (-c), (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
    ⟨hbd, by simpa using hc⟩, (mfderiv_chainMap h _ _).trans ?_⟩
  have hj : ∀ x, turnedField (IM := 𝓡 3) complexStructure real (fun _ => c • field) x =
      Complex.I • real (c • field) := fun x => by
    refine congrArg (fun v : Fin 3 → ℂ => Complex.I • v) ?_
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  rw [fderiv_halfMap _ h.contDiff_fst h.contDiff_snd]
  have h0 :
      (Sum.elim Subtype.val Subtype.val (boundaryParam m) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    rcases m with x | x <;> simp [boundaryParam, SkeinsOnBranes.Flat.edge_val,
      SkeinsOnBranes.Flat.edgeLinear_apply]
  rw [h0, h.deriv_fst, h.deriv_snd]
  rcases m with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, hj] <;> funext k <;>
    fin_cases k <;> simp [boundaryParam, field, SkeinsOnBranes.Flat.real_apply, mul_comm]

/-- A family of constant fields is smooth when its length is. -/
theorem contMDiff_field_iff {g : ℝ → ℝ} : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (⟨q.2, (g q.1 • field : EuclideanSpace ℝ (Fin 3))⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ↔ ContDiff ℝ ∞ g := by
  have h : ∀ p : ℝ × EuclideanSpace ℝ (Fin 3), (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p.2
        ⟨q.2, (g q.1 • field : EuclideanSpace ℝ (Fin 3))⟩).2) = fun q => g q.1 • field := by
    intro p
    funext q
    simp
  constructor
  · intro hg
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 • field := fun p => by
      have h1 := (Bundle.contMDiffAt_totalSpace.1 (hg p)).2
      rwa [h p] at h1
    have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => g s • field :=
      h1.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 3)))))
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h2.contDiff (n := ∞)
    have h4 : (fun s => (g s • field) 2) = g := funext fun s => by simp [field]
    exact h4 ▸ h3
  · intro hg p
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_snd, ?_⟩
    rw [h p]
    exact ((hg.smul contDiff_const).contMDiff.comp contMDiff_fst) p

/-- The map is a chain that starts at `L` in the directions `± J ∂/∂x₃`. -/
theorem isFourChain (h : IsProfile a b) {c : ℝ} (hc : 0 < c) : IsFourChain complexStructure real
    (Manifold.Orientation.euclidean 3) (fun _ => (c • field : EuclideanSpace ℝ (Fin 3)))
    SkeinsOnBranes.Flat.chainOrientation (chainMap a b) boundaryParam where
  isAlmostComplexStructure := SkeinsOnBranes.Flat.isAlmostComplexStructure
  exists_isLagrangianEmbedding :=
    ⟨_, SkeinsOnBranes.Flat.isTamed, SkeinsOnBranes.Flat.isLagrangian⟩
  contMDiff_field := (contMDiff_field_iff.2 (contDiff_const (c := c))).comp
    (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  field_ne_zero _ := smul_ne_zero hc.ne' SkeinsOnBranes.Flat.field_ne_zero
  contMDiff := contMDiff_chainMap h
  isProperMap := by
    have h1 := isProperMap_chainMap (h.contDiff_fst.continuous.comp continuous_snd)
      (h.contDiff_snd.continuous.comp continuous_snd) fun R => by
        obtain ⟨T, hT⟩ :=
          (h.tendsto.eventually (eventually_gt_atTop (R + R))).exists_forall_of_atTop
        exact ⟨T, fun _ _ t _ h1 h2 => le_of_not_ge fun h3 => (hT t h3).not_ge (add_le_add h1 h2)⟩
    refine isProperMap_iff_isCompact_preimage.2 ⟨(contMDiff_chainMap h).continuous, fun K hK => ?_⟩
    convert (h1.isCompact_preimage
      ((isCompact_singleton (x := (0 : ℝ))).prod hK)).image continuous_snd using 1
    exact subset_antisymm (fun w hw => ⟨(0, w), ⟨rfl, hw⟩, rfl⟩)
      (image_subset_iff.2 fun _ hq => hq.2)
  isBoundary := SkeinsOnBranes.Flat.isBoundary_boundaryParam
  apply_edge m := by rcases m with x | x <;> exact halfMap_edge _ h x
  mem_range w hw := by
    rcases w with v | v
    · obtain ⟨x, rfl⟩ := mem_range_edge_of_halfMap_mem one_ne_zero h hw
      exact ⟨Sum.inl x, rfl⟩
    · obtain ⟨x, rfl⟩ := mem_range_edge_of_halfMap_mem (neg_ne_zero.2 one_ne_zero) h hw
      exact ⟨Sum.inr x, rfl⟩
  exists_ray := exists_ray h hc

/-- The flat brane with the field `c ∂/∂x₃` and the chain with the profile `(a, b)`. -/
def brane (h : IsProfile a b) {c : ℝ} (hc : 0 < c)
    {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 3)}
    (𝔰 : Manifold.SpinStructureB (Manifold.Orientation.euclidean 3) p₀) :
    Brane complexStructure real 𝔰 where
  field _ := (c • field : EuclideanSpace ℝ (Fin 3))
  chain :=
    { isFourChain h hc with
      carrier := Chain
      orientation := SkeinsOnBranes.Flat.chainOrientation
      toFun := chainMap a b
      edge := boundaryParam }

end SkeinCount.Flat
