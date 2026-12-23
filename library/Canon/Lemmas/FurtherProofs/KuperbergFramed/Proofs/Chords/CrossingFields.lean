/-
Fields which cross a meridian disc, for a path of framings.
-/
import Mathlib.Topology.Separation.Connected
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ShearedPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TangentNormal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.VectorProduct
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.ChartVector
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DiscPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SideAngle

/-!
# Fields which cross a disc

Let a path of framings be given whose first vectors leave the base point of a circle on both sides.
Near the base point there is a path of vector fields which cross the disc of the circle; along the
circle they are tangent to the surface and, in the metric of the framing, orthogonal to the circle.
So the first vector is not in the plane of the normal and of the field.

## Main definitions

* `FurtherProofs.KuperbergFramed.frameChange`: a framing read in another one.

## Main results

* `FurtherProofs.KuperbergFramed.exists_inner_gradVec_rim`: a meridian disc is transverse to the
  surface.
* `FurtherProofs.KuperbergFramed.exists_crossing_field_path`: the fields.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open TranslationFilling (inner_three)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- **The orthogonal complement of two vectors** of three-space is a line. -/
theorem exists_eq_smul_of_inner_eq_zero {a b x y : VecThree} (hab : vecCross a b ≠ 0) (hx : x ≠ 0)
    (hax : inner ℝ a x = 0) (hbx : inner ℝ b x = 0) (hay : inner ℝ a y = 0)
    (hby : inner ℝ b y = 0) : ∃ c : ℝ, y = c • x := by
  have h0 : inner ℝ (vecCross a b) (vecCross a b) ≠ 0 := inner_self_ne_zero.2 hab
  have key {y : VecThree} (ha : inner ℝ a y = 0) (hb : inner ℝ b y = 0) :
      inner ℝ (vecCross a b) (vecCross a b) • y = inner ℝ (vecCross a b) y • vecCross a b := by
    rw [inner_three] at ha hb
    ext i
    fin_cases i <;> simp only [inner_three, vecCross, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · linear_combination 
        ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb -
        ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
    · linear_combination 
        ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb -
        ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
    · linear_combination 
        ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb -
        ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha
  have hx1 : inner ℝ (vecCross a b) x ≠ 0 := fun h => by
    have h1 := key hax hbx
    rw [h, zero_smul] at h1
    exact smul_ne_zero h0 hx h1
  refine ⟨inner ℝ (vecCross a b) y / inner ℝ (vecCross a b) x, ?_⟩
  refine smul_right_injective _ h0 ?_
  dsimp only
  rw [smul_comm, key hay hby, key hax hbx, smul_smul, div_mul_cancel₀ _ hx1]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The velocity of a circle on which a function is constant is orthogonal to the gradient. -/
theorem inner_gradVec_frameVelocity {c : Circle → M} {τ : ℝ} {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (c (Circle.exp τ))) (h0 : ∀ z, f (c z) = 0) :
    inner ℝ (gradVec F f (c (Circle.exp τ))) (frameVelocity F c τ) = 0 := by
  by_cases hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ
  · have h1 := sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt (F := F) hf hc h0
    simpa [PiLp.inner_apply, gradVec_apply] using h1
  · rw [frameVelocity, mfderiv_zero_of_not_mdifferentiableAt hc]
    exact (congrArg (inner ℝ _) (map_zero (F _).symm)).trans (inner_zero_right _)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {k : M → ℝ} {δ : ℝ}

/-- **The discs are transverse to the surface** along their rims: there are directions of the
surface which cross the disc. -/
theorem exists_inner_gradVec_rim (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart k e) {p : M}
    (hp : p ∈ meridianDisc e) (hp0 : k p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) :
    ∃ u : VecThree, inner ℝ (gradVec E k p) u = 0 ∧
      inner ℝ (gradVec E (fun q => (e.symm q).2) p) u ≠ 0 := by
  obtain ⟨φ, hφ, hpφ, -, hφe⟩ := exists_rimChart hk he hp hp0 hreg
  have key {f : M → ℝ} {i : Fin 3} (hf : ∀ x ∈ φ.source, φ x i = f x) (X : VecThree) :
      inner ℝ (gradVec E f p) (chartVector E φ p X) = X i := by
    have h1 : f =ᶠ[𝓝 p] fun x => φ x i := by
      filter_upwards [φ.open_source.mem_nhds hpφ] with x hx using (hf x hx).symm
    have h2 : φ ∘ φ.symm =ᶠ[𝓝 (φ p)] id := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hpφ)] with x hx using φ.right_inv hx
    have h3 : gradVec E f p = gradVec E (fun x => φ x i) p := by
      ext j
      rw [gradVec_apply, gradVec_apply, frameGradient, frameGradient, h1.mfderiv_eq]
      rfl
    rw [h3, inner_gradVec_coord hφ hpφ hφ hpφ, h2.fderiv_eq, fderiv_id]
    rfl
  refine ⟨chartVector E φ p (EuclideanSpace.single 0 1), ?_, ?_⟩
  · rw [key (i := 1) fun x hx => (hφe x hx).2]
    simp
  · rw [key (i := 0) fun x hx => (hφe x hx).1]
    simp

section Circle

variable {c : Circle → M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The neighbourhoods of the base point on an embedded circle. -/
theorem map_nhdsWithin_circle (hc : IsEmbedding c) :
    map c (𝓝[≠] 1) = 𝓝[range c \ {c 1}] (c 1) := by
  rw [hc.map_nhdsWithin_eq, image_compl_eq_range_sdiff_image hc.injective, image_singleton]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The base point of an embedded circle is not isolated on the circle. -/
theorem neBot_nhdsWithin_circle (hc : IsEmbedding c) : NeBot (𝓝[range c \ {c 1}] (c 1)) := by
  have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
    have h1 := congrArg (fun u : Circle => (u : ℂ)) h
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I, Complex.ext_iff] at h1⟩
  rw [← map_nhdsWithin_circle hc]
  infer_instance

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- What holds at small angles holds on the circle near the base point. -/
theorem eventually_nhdsWithin_circle (hc : IsEmbedding c) {Q : M → Prop}
    (h : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ≠ 0 → Q (c (Circle.exp τ))) :
    ∀ᶠ p in 𝓝[range c \ {c 1}] (c 1), Q p := by
  rw [← map_nhdsWithin_circle hc, eventually_map, eventually_nhdsWithin_iff, ← Circle.exp_zero]
  refine isLocalHomeomorph_circleExp.isOpenMap.nhds_le 0 (h.mono fun τ hτ h1 => hτ ?_)
  rintro rfl
  exact h1 rfl

end Circle

/-- The framing `F`, read in the framing `E`. -/
def frameChange (E F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : M) :
    VecThree →L[ℝ] VecThree := ((F p).trans (E p).symm).toContinuousLinearEquiv

omit [IsManifold (𝓡 3) ∞ M] in
/-- It is an isomorphism. -/
theorem bijective_frameChange (E F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (p : M) : Bijective (frameChange E F p) := ((F p).trans (E p).symm).bijective

omit [IsManifold (𝓡 3) ∞ M] in
/-- The two gradients of a function. -/
theorem inner_gradVec_frameChange (f : M → ℝ) (p : M) (v : VecThree) :
    inner ℝ (gradVec F f p) v = inner ℝ (gradVec E f p) (frameChange E F p v) :=
  inner_gradVec_of_comp (fun v => ((E p).apply_symm_apply (F p v)).symm) v

omit [IsManifold (𝓡 3) ∞ M] in
/-- The two gradients of a function. -/
theorem gradVec_eq_adjoint (f : M → ℝ) (p : M) :
    gradVec F f p = (frameChange E F p).adjoint (gradVec E f p) :=
  ext_inner_right ℝ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradVec_frameChange]

variable {L : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- It depends continuously on the framing. -/
theorem continuous_frameChange (hE : IsFraming o E)
    (hL : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun q : unitInterval × M => frameChange E (L q.1) q.2 :=
  continuous_clm_apply.2 fun _ =>
    hE.continuous_symm.comp (hL.comp (continuous_id.prodMk continuous_const))

/-- The gradients of a function in a path of framings. -/
theorem continuousAt_gradVec_family (hE : IsFraming o E)
    (hL : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) {f : M → ℝ} {p : M}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f p) (t : unitInterval) :
    ContinuousAt (fun q : unitInterval × M => gradVec (L q.1) f q.2) (t, p) := by
  have h1 := (ContinuousLinearMap.adjoint.continuous.comp
    (continuous_frameChange hE hL)).continuousAt (x := (t, p))
  refine (h1.clm_apply ((continuousAt_gradVec hE (hf.of_le (by simp))).comp
    (x := (t, p)) continuousAt_snd)).congr (.of_forall fun q => ?_)
  exact (gradVec_eq_adjoint f q.2).symm

/-- **Fields which cross a disc** near the base point of its rim, for a path of framings which leave
the base point: in the metric of the framing the field is orthogonal to the rim, so the first vector
of the framing is not in the plane of the normal and of the field. -/
theorem exists_crossing_field_path [T2Space M] [CompactSpace M] (hE : IsFraming o E)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0)
    (hL : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) {c : Circle → M} (hc : IsEmbedding c)
    {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart k e)
    (hrim : e '' (sphere 0 1 ×ˢ {0}) = range c) (hδ : 0 < δ)
    (hleave : ∀ t, ∀ τ ∈ Ioo 0 δ, 0 < frameVelocity (L t) c τ 0 ∧ frameVelocity (L t) c (-τ) 0 < 0)
    {a₀ : unitInterval → M → VecThree}
    (ha₀ : ∀ t, t = 0 ∨ t = 1 → (∀ᶠ q in 𝓝 (c 1), ContinuousAt (a₀ t) q ∧
        0 < inner ℝ (gradVec E (fun q => (e.symm q).2) q) (a₀ t q)) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ),
        inner ℝ (gradVec E k (c (Circle.exp τ))) (a₀ t (c (Circle.exp τ))) = 0 ∧
        inner ℝ ((L t (c (Circle.exp τ))).symm (E (c (Circle.exp τ))
          (a₀ t (c (Circle.exp τ))))) (frameVelocity (L t) c τ) = 0) :
    ∃ a : unitInterval × M → VecThree, Continuous a ∧ ∀ᶠ p in 𝓝 (c 1), ∀ t,
      0 < inner ℝ (gradVec E (fun q => (e.symm q).2) p) (a (t, p)) ∧
      (t = 0 ∨ t = 1 → ∃ x : ℝ, 0 < x ∧ a (t, p) = x • a₀ t p) ∧
      (p ∈ range c → inner ℝ (gradVec E k p) (a (t, p)) = 0 ∧ (p ≠ c 1 → ∀ x y : ℝ,
        frameChange E (L t) p (EuclideanSpace.single 0 1) ≠
          x • frameChange E (L t) p (gradVec (L t) k p) + y • a (t, p))) := by
  let f : M → ℝ := fun q => (e.symm q).2
  have hct (z : Circle) : c z ∈ meridianDisc e ∧ c z ∈ e.target ∧ k (c z) = 0 ∧ f (c z) = 0 := by
    obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, hwz⟩ := hrim.superset (mem_range_self z)
    obtain rfl : s = 0 := hs
    have h1 : (w, (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ {0} := ⟨sphere_subset_closedBall hw, rfl⟩
    have h2 := he.disc_subset h1
    rw [← hwz]
    exact ⟨mem_image_of_mem e h1, e.map_source h2,
      (he.eq_zero_iff _ h2).2 (mem_sphere_zero_iff_norm.1 hw), congrArg Prod.snd (e.left_inv h2)⟩
  have hf {p : M} (hp : p ∈ e.target) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f p :=
    contMDiffAt_symm_snd he hp
  have ht : ∀ᶠ p in 𝓝 (c 1), p ∈ e.target := e.open_target.eventually_mem (hct 1).2.1
  -- the direction which crosses the disc at right angles
  let P : unitInterval → M → VecThree := fun t p =>
    tangentPart (gradVec (L t) k p) (gradVec (L t) f p)
  let K : unitInterval × M → VecThree := fun q => frameChange E (L q.1) q.2 (P q.1 q.2)
  have hP (t : unitInterval) (z : Circle) : 0 < inner ℝ (gradVec (L t) f (c z)) (P t (c z)) := by
    obtain ⟨u, hu, hu'⟩ := exists_inner_gradVec_rim (E := L t) hk he (hct z).1 (hct z).2.2.1
      (hreg _ (hct z).2.2.1)
    exact inner_tangentPart_pos (gradVec_ne_zero (hreg _ (hct z).2.2.1)) hu hu'
  have hK : ∀ᶠ p in 𝓝 (c 1), ∀ t, ContinuousAt K (t, p) := ht.mono fun p hp t => by
    have h1 : ContinuousAt (fun q : unitInterval × M => P q.1 q.2) (t, p) :=
      continuous_tangentPart.continuousAt.comp (f := fun q : unitInterval × M =>
        (gradVec (L q.1) k q.2, gradVec (L q.1) f q.2)) ((continuousAt_gradVec_family hE hL
          hk.contMDiffAt t).prodMk (continuousAt_gradVec_family hE hL (hf hp) t))
    exact (continuous_frameChange hE hL).continuousAt.clm_apply h1
  -- the velocity of the rim
  have hV {τ : ℝ} (hτ : |τ| < δ) (hτ0 : τ ≠ 0) (t : unitInterval) : frameVelocity (L t) c τ 0 ≠ 0 ∧
      inner ℝ (gradVec (L t) k (c (Circle.exp τ))) (frameVelocity (L t) c τ) = 0 ∧
      inner ℝ (P t (c (Circle.exp τ))) (frameVelocity (L t) c τ) = 0 := by
    have h1 := inner_gradVec_frameVelocity (F := L t) (c := c) (τ := τ)
      (hk.mdifferentiableAt (by simp)) fun z => (hct z).2.2.1
    have h2 := inner_gradVec_frameVelocity (F := L t) (c := c) (τ := τ)
      ((hf (hct _).2.1).mdifferentiableAt (by simp)) fun z => (hct z).2.2.2
    refine ⟨?_, h1, by rw [inner_tangentPart_left h1, h2, mul_zero]⟩
    rcases lt_or_gt_of_ne hτ0 with h | h
    · have h3 := (hleave t (-τ) ⟨neg_pos.2 h, (neg_le_abs τ).trans_lt hτ⟩).2
      rw [neg_neg] at h3
      exact h3.ne
    · exact (hleave t τ ⟨h, (le_abs_self τ).trans_lt hτ⟩).1.ne'
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < δ := by
    have h1 : Tendsto (fun τ : ℝ => |τ|) (𝓝 0) (𝓝 |0|) := continuous_abs.tendsto 0
    rw [abs_zero] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  have hKa (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      ∀ᶠ p in 𝓝[range c \ {c 1}] (c 1), ∃ x : ℝ, a₀ t p = x • K (t, p) := by
    refine eventually_nhdsWithin_circle hc ?_
    filter_upwards [(ha₀ t ht).2, hsmall] with τ h1 hτ hτ0
    obtain ⟨h2, h3, h4⟩ := hV hτ hτ0 t
    set p := c (Circle.exp τ) with hp
    have hp0 : P t p ≠ 0 := fun h => by
      have h5 := hP t (Circle.exp τ)
      rw [← hp, h, inner_zero_right] at h5
      exact h5.false
    obtain ⟨v, hv⟩ := (bijective_frameChange E (L t) p).surjective (a₀ t p)
    have h5 : (L t p).symm (E p (a₀ t p)) = v := by
      rw [← hv]
      exact ((L t p).symm_apply_eq.2 ((E p).apply_symm_apply _))
    rw [h5] at h1
    have h6 : vecCross (gradVec (L t) k p) (frameVelocity (L t) c τ) ≠ 0 := fun h => by
      have h7 := inner_vecCross_self (gradVec (L t) k p) (frameVelocity (L t) c τ)
      rw [h, inner_zero_left, h3, zero_pow two_ne_zero, sub_zero, eq_comm, mul_eq_zero,
        inner_self_eq_zero, inner_self_eq_zero] at h7
      refine h7.elim (gradVec_ne_zero (hreg _ (hct _).2.2.1)) fun h8 => h2 ?_
      rw [h8, PiLp.zero_apply]
    obtain ⟨x, hx⟩ := exists_eq_smul_of_inner_eq_zero h6 hp0 (inner_tangentPart _ _)
      ((real_inner_comm _ _).trans h4) (y := v)
      (by rw [inner_gradVec_frameChange (E := E), hv, h1.1]) ((real_inner_comm _ _).trans h1.2)
    exact ⟨x, by rw [← hv, hx, map_smul]⟩
  have := neBot_nhdsWithin_circle hc
  obtain ⟨a, hac, ha⟩ := exists_crossing_field (isCompact_range hc.continuous).isClosed
    (mem_range_self 1) (r := gradVec E f)
    (ht.mono fun p hp => continuousAt_gradVec hE ((hf hp).of_le (by simp))) hK
    (fun t => by
      rw [← inner_gradVec_frameChange]
      exact hP t 1) (fun t ht => (ha₀ t ht).1) hKa
  refine ⟨a, hac, ?_⟩
  have hVp : ∀ᶠ p in 𝓝[range c \ {c 1}] (c 1), ∀ t, ∃ V : VecThree, V 0 ≠ 0 ∧
      inner ℝ (gradVec (L t) k p) V = 0 ∧ inner ℝ (P t p) V = 0 :=
    eventually_nhdsWithin_circle hc (hsmall.mono fun τ hτ hτ0 t => ⟨_, hV hτ hτ0 t⟩)
  filter_upwards [ha, eventually_nhdsWithin_iff.1 hVp] with p h1 h2 t
  refine ⟨(h1 t).1, (h1 t).2.1, fun hp => ?_⟩
  obtain ⟨z, hz⟩ := (h1 t).2.2 hp
  refine ⟨?_, fun hp1 x y h3 => ?_⟩
  · rw [hz, real_inner_smul_right, ← inner_gradVec_frameChange, inner_tangentPart, mul_zero]
  · obtain ⟨V, hV0, hV1, hV2⟩ := h2 ⟨hp, hp1⟩ t
    have h4 : (EuclideanSpace.single 0 1 : VecThree) = x • gradVec (L t) k p + (y * z) • P t p := by
      refine (bijective_frameChange E (L t) p).injective ?_
      rw [h3, hz, map_add, map_smul, map_smul, smul_smul]
    have h5 := congrArg (inner ℝ · V) h4
    simp only [inner_add_left, real_inner_smul_left, hV1, hV2, mul_zero, add_zero,
      EuclideanSpace.inner_single_left, map_one, one_mul] at h5
    exact hV0 h5

end FurtherProofs.KuperbergFramed
