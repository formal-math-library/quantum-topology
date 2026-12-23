/-
The frame of a four-manifold near an end which is a half cylinder over a three-torus.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Torus ends

An end of a framed four-manifold which is `T³ × (0, ∞)` as a manifold, with a group that acts by
translations of the torus, becomes a torus end in the sense of `FurtherProofs.PropertyP.TorusEnd`
when the frame is changed far out.  The lengths of the sides of the torus are arbitrary.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusTube I s Φ`: coordinates on an end; the group acts by the
  translations `s`.

## Main results

* `FurtherProofs.PropertyP.IsTorusTube.exists_torusEnd`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Manifold.ClosedBall

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]

/-- The map `Φ` gives coordinates on an open part of the manifold which is a half cylinder over a
three-torus, on which the group acts by the translations `s`. -/
structure IsTorusTube (s : G → Fin 3 → ℝ) (Φ : ℝ × (Fin 3 → ℝ) → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ Φ {p | 0 < p.1}
  bijective_mfderiv (p : ℝ × (Fin 3 → ℝ)) : 0 < p.1 →
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p)
  eq_iff (t t' : ℝ) (x y : Fin 3 → ℝ) : 0 < t → 0 < t' →
    (Φ (t, x) = Φ (t', y) ↔ t = t' ∧ ∃ n : Fin 3 → ℤ, ∀ i, x i = y i + n i)
  smul (g : G) (t : ℝ) (x : Fin 3 → ℝ) : 0 < t → g • Φ (t, x) = Φ (t, fun i => x i + s g i)
  isClosed_image (a : ℝ) : 0 < a → IsClosed (Φ '' {p | a ≤ p.1})

variable {I} {s : G → Fin 3 → ℝ} {Φ : ℝ × (Fin 3 → ℝ) → M}

namespace IsTorusTube

theorem isOpen_pos : IsOpen {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} :=
  isOpen_lt continuous_const continuous_fst

theorem isLocalDiffeomorphAt [FiniteDimensional ℝ E] [IsManifold I ∞ M] (h : IsTorusTube I s Φ)
    (p : ℝ × (Fin 3 → ℝ)) (hp : 0 < p.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ Φ p :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (by
      filter_upwards [isOpen_pos.mem_nhds hp] with q hq
      exact h.contMDiffOn.contMDiffAt (isOpen_pos.mem_nhds hq)) (h.bijective_mfderiv p hp)

/-- The differentials at two points over the same point agree. -/
theorem mfderiv_eq (h : IsTorusTube I s Φ) {p p' : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) (hp' : 0 < p'.1)
    (hpp' : Φ p = Φ p') (v : ℝ × (Fin 3 → ℝ)) :
    (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p v : E) = mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p' v := by
  obtain ⟨h1, n, hn⟩ := (h.eq_iff p.1 p'.1 p.2 p'.2 hp hp').1 hpp'
  let τ : ℝ × (Fin 3 → ℝ) := (0, fun i => n i)
  have h2 : p = p' + τ := Prod.ext (by simpa [τ] using h1) (funext hn)
  have h3 : Φ =ᶠ[𝓝 p'] fun q => Φ (q + τ) := by
    filter_upwards [isOpen_pos.mem_nhds hp'] with q hq
    have hq' : 0 < q.1 := hq
    exact (h.eq_iff q.1 (q + τ).1 q.2 (q + τ).2 hq (by simpa [τ] using hq')).2
      ⟨by simp [τ], fun i => -n i, fun i => by simp [τ]⟩
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (fun q => q + τ) p'
      (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → ℝ))) :=
    ((hasFDerivAt_id p').add_const τ).hasMFDerivAt
  have h5 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (p' + τ) := by
    rw [← h2]
    exact (h.contMDiffOn.contMDiffAt (isOpen_pos.mem_nhds hp)).mdifferentiableAt (by simp)
  have h6 := (h5.hasMFDerivAt.comp p' h4).mfderiv
  rw [h3.mfderiv_eq]
  subst h2
  exact (congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] E => L v) h6).symm

/-- The group moves the coordinate fields. -/
theorem mfderiv_smul_mfderiv (h : IsTorusTube I s Φ) {g : G}
    (hg : ContMDiff I I ∞ fun x : M => g • x) {t : ℝ} (ht : 0 < t) (x : Fin 3 → ℝ)
    (v : ℝ × (Fin 3 → ℝ)) :
    mfderiv I I (fun x : M => g • x) (Φ (t, x)) (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t, x) v) =
      (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t, fun i => x i + s g i) v : E) := by
  let τ : ℝ × (Fin 3 → ℝ) := (0, s g)
  have h1 : (t, fun i => x i + s g i) = ((t, x) : ℝ × (Fin 3 → ℝ)) + τ := by
    refine Prod.ext (by simp [τ]) (funext fun i => ?_)
    simp [τ]
  have hd : ∀ q : ℝ × (Fin 3 → ℝ), 0 < q.1 →
      MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ q := fun q hq =>
    (h.contMDiffOn.contMDiffAt (isOpen_pos.mem_nhds hq)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (fun q => q + τ) (t, x)
      (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → ℝ))) :=
    ((hasFDerivAt_id ((t, x) : ℝ × (Fin 3 → ℝ))).add_const τ).hasMFDerivAt
  have h3 : (fun q => g • Φ q) =ᶠ[𝓝 ((t, x) : ℝ × (Fin 3 → ℝ))] fun q => Φ (q + τ) := by
    filter_upwards [isOpen_pos.mem_nhds (show (t, x) ∈ {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} from ht)]
      with q hq
    refine (h.smul g q.1 q.2 hq).trans (congrArg Φ (Prod.ext (by simp [τ]) (funext fun i => ?_)))
    simp [τ]
  have h4 := ((hg _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, x)
    (hd (t, x) ht).hasMFDerivAt
  have h5 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ ((t, x) + τ) := by
    rw [← h1]
    exact hd _ ht
  have h6 := (h5.hasMFDerivAt.comp (t, x) h2).congr_of_eventuallyEq h3
  rw [h1]
  exact congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] E => L v) (hasMFDerivAt_unique h4 h6)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {q : G → ℍ[ℝ]}

/-- **A torus end.**  If the coordinates are positively oriented, the frame may be changed far out
so that the end becomes a torus end with given lengths of the sides of the torus. -/
theorem exists_torusEnd (h : IsTorusTube I s Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hpos : ∀ p : ℝ × (Fin 3 → ℝ), 0 < p.1 → 0 < (Matrix.of fun i j =>
      he.coeff j (Φ p) (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p (endBasis i))).det)
    {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ e' : Fin 4 → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧ IsTwist e' q ∧
      (∀ x, frameVectors he e' x ∈ PositiveFrames 4) ∧
      (∀ x, x ∉ Φ '' {p | 1 ≤ p.1} → ∀ i, e' i x = e i x) ∧
      ∃ T : TorusEnd e' G, (∀ p, T.toFun p = Φ (p.1 + 2, p.2)) ∧ T.length = a ∧ T.shift = s := by
  let S : Set (ℝ × (Fin 3 → ℝ)) := {p | 0 < p.1}
  have hS : IsOpen S := isOpen_pos
  let c : Fin 4 → ℝ := Fin.cons 1 a
  have hc : ∀ i, 0 < c i := Fin.cases one_pos ha
  -- the unit coordinate fields
  have h1 : ∀ i, ∃ f : (x : M) → TangentSpace I x,
      (∀ p ∈ S, f (Φ p) = mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p ((c i)⁻¹ • endBasis i)) ∧
      ∀ p ∈ S, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, f x⟩ : TangentBundle I M)) (Φ p) :=
    fun i => exists_descend_field hS h.isLocalDiffeomorphAt
      (v := fun _ => (c i)⁻¹ • endBasis i) (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
      fun p hp p' hp' hpp' => h.mfderiv_eq hp hp' hpp' _
  choose f hf hfs using h1
  -- the cut-off and the motion along the end
  let lam : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hlam : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  let χ : ℝ → ℝ := fun t => (1 - lam t) * t + lam t * 3
  have hχ : ContDiff ℝ ∞ χ :=
    ((contDiff_const.sub hlam).mul contDiff_id).add (hlam.mul contDiff_const)
  have hχ0 : ∀ t, 0 < t → 0 < χ t := fun t ht => by
    have h2 := Real.smoothTransition.nonneg (t - 1)
    have h3 := Real.smoothTransition.le_one (t - 1)
    show 0 < (1 - Real.smoothTransition (t - 1)) * t + Real.smoothTransition (t - 1) * 3
    rcases h3.lt_or_eq with h4 | h4
    · have := mul_pos (sub_pos.2 h4) ht
      linarith
    · rw [h4]
      norm_num
  obtain ⟨l, hl, hl0, hls⟩ := exists_descend (K := 𝓘(ℝ)) (Q := ℝ) hS h.isLocalDiffeomorphAt
    (F := fun p => lam p.1) (hlam.comp contDiff_fst).contMDiff.contMDiffOn
    (fun p hp p' hp' hpp' => congrArg lam ((h.eq_iff p.1 p'.1 p.2 p'.2 hp hp').1 hpp').1) fun _ => 0
  obtain ⟨r, hr, hr0, hrs⟩ := exists_descend (K := I) (Q := M) hS h.isLocalDiffeomorphAt
    (F := fun p => Φ (χ p.1, p.2))
    (h.contMDiffOn.comp ((hχ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun p hp => hχ0 p.1 hp)
    (fun p hp p' hp' hpp' => by
      obtain ⟨h2, h3⟩ := (h.eq_iff p.1 p'.1 p.2 p'.2 hp hp').1 hpp'
      exact (h.eq_iff _ _ _ _ (hχ0 _ hp) (hχ0 _ hp')).2 ⟨by rw [h2], h3⟩) id
  have hlC : ∀ x, x ∉ Φ '' {p | 1 ≤ p.1} → l x = 0 := fun x hx => by
    by_cases hxS : x ∈ Φ '' S
    · obtain ⟨p, hp, rfl⟩ := hxS
      rw [hl p hp]
      refine Real.smoothTransition.zero_of_nonpos ?_
      by_contra h2
      exact hx ⟨p, by show 1 ≤ p.1; linarith, rfl⟩
    · exact hl0 x hxS
  have hCS : Φ '' {p | 1 ≤ p.1} ⊆ Φ '' S :=
    image_mono fun p (hp : 1 ≤ p.1) => one_pos.trans_le hp
  have hlt : tsupport l ⊆ Φ '' {p | 1 ≤ p.1} :=
    closure_minimal (fun x hx => by_contra fun h2 => hx (hlC x h2)) (h.isClosed_image 1 one_pos)
  have hlsm : ContMDiff I 𝓘(ℝ) ∞ l := fun x => by
    by_cases hx : x ∈ Φ '' {p | 1 ≤ p.1}
    · obtain ⟨p, hp, rfl⟩ := hCS hx
      exact hls p hp
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(h.isClosed_image 1 one_pos).isOpen_compl.mem_nhds hx] with y hy
      exact hlC y hy
  have hl1 : ∀ x, l x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ Φ '' S
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hl p hp]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [hl0 x hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hV : IsOpen (Φ '' S) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact image_mem_nhds hS h.isLocalDiffeomorphAt hp
  have hfpos : ∀ x ∈ Φ '' S, frameVectors he f x ∈ PositiveFrames 4 := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_positiveFrames_iff.2 (lt_of_lt_of_eq (mul_pos
      (Finset.prod_pos fun i (_ : i ∈ Finset.univ) => inv_pos.2 (hc i)) (hpos p hp)) ?_)
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    have h2 : f i (Φ p) = (c i)⁻¹ • mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p (endBasis i) :=
      (hf i p hp).trans ((mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ p).map_smul _ _)
    show (c i)⁻¹ * he.coeff j (Φ p) _ = he.coeff j (Φ p) (f i (Φ p))
    rw [h2, map_smul, smul_eq_mul]
  obtain ⟨e', he', hpos', heq, hturn, hinv⟩ := exists_normalForm he hV
    (fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact hfs i p hp) hfpos hlsm hl1 (hlt.trans hCS)
    (r := r) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact (hrs p hp).contMDiffWithinAt) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hr p hp]
      exact ⟨_, hχ0 _ hp, rfl⟩) fun x hx hxl => by
      obtain ⟨p, hp, rfl⟩ := hx
      have h2 : lam p.1 = 0 := (hl p hp).symm.trans (image_eq_zero_of_notMem_tsupport hxl)
      rw [hr p hp]
      simp [χ, h2]
  have hgS : ∀ (g : G) (x : M), g • x ∈ Φ '' S ↔ x ∈ Φ '' S := by
    have h2 : ∀ (g : G) (x : M), x ∈ Φ '' S → g • x ∈ Φ '' S := by
      rintro g _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, fun i => p.2 i + s g i), hp, (h.smul g p.1 p.2 hp).symm⟩
    exact fun g x => ⟨fun hx => by simpa using h2 g⁻¹ _ hx, h2 g x⟩
  have hsm : ∀ g : G, ∀ i x, mfderiv I I (fun x : M => g • x) x (e' i x) = e' i (g • x) := by
    intro g
    refine hinv (fun x => g • x) (ht.mfderiv_smul g) (hgS g) ?_ (fun x => ?_) ?_
    · rintro i _ ⟨p, hp, rfl⟩
      have h2 := h.mfderiv_smul_mfderiv (ht.contMDiff_smul g) (t := p.1) hp p.2
        ((c i)⁻¹ • endBasis i)
      rw [hf i p hp, h.smul g p.1 p.2 hp, hf i (p.1, fun i => p.2 i + s g i) hp]
      exact h2
    · by_cases hx : x ∈ Φ '' S
      · obtain ⟨p, hp, rfl⟩ := hx
        rw [h.smul g p.1 p.2 hp, hl p hp, hl (p.1, fun i => p.2 i + s g i) hp]
      · rw [hl0 x hx, hl0 _ fun h2 => hx ((hgS g x).1 h2)]
    · rintro _ ⟨p, hp, rfl⟩
      rw [h.smul g p.1 p.2 hp, hr p hp, hr (p.1, fun i => p.2 i + s g i) hp,
        h.smul g _ _ (hχ0 _ hp)]
  have hturn' : ∀ (t : ℝ) (x : Fin 3 → ℝ), 0 < t → ∀ i, f i (Φ (t + 2, x)) =
      ∑ j, frameRotation he f (Φ (3, x)) i j • e' j (Φ (t + 2, x)) := fun t x ht0 i => by
    have h2 : ((t + 2, x) : ℝ × (Fin 3 → ℝ)) ∈ S := by show 0 < t + 2; linarith
    have h3 : lam (t + 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h4 := hturn _ ⟨_, h2, rfl⟩ ((hl _ h2).trans h3) i
    rw [hr _ h2] at h4
    simpa [χ, h3] using h4
  refine ⟨e', he', ⟨ht.contMDiff_smul, ht.eq_one_of_smul_eq, hsm, ht.norm_eq_one, ht.mul⟩, hpos',
    fun x hx => heq x fun h2 => hx (hlt h2), ⟨fun p => Φ (p.1 + 2, p.2), a,
      fun x => frameRotation he f (Φ (3, x)), s, ha, fun i j => ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩,
    fun _ => rfl, rfl, rfl⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    have h2 : ((3, x) : ℝ × (Fin 3 → ℝ)) ∈ S := by show (0 : ℝ) < 3; norm_num
    have h3 := (contMDiffAt_frameRotation he (fun i => hfs i _ h2) (hfpos _ ⟨_, h2, rfl⟩)).2 i j
    exact (h3.comp x ((h.contMDiffOn.contMDiffAt (hS.mem_nhds h2)).comp x
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)).contDiffAt
  · exact frameRotation_mem he (hfpos _ ⟨_, by show (0 : ℝ) < 3; norm_num, rfl⟩)
  · exact h.contMDiffOn.comp ((contDiff_fst.add contDiff_const).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun p (hp : 0 < p.1) => by
        show 0 < p.1 + 2
        linarith
  · intro t x i ht0
    have h2 : 0 < t + 2 := by linarith
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ))
        (fun p : ℝ × (Fin 3 → ℝ) => (p.1 + 2, p.2)) (t, x)
        (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → ℝ))) := by
      have h7 := (hasFDerivAt_id (𝕜 := ℝ) ((t, x) : ℝ × (Fin 3 → ℝ))).add_const
        ((2 : ℝ), (0 : Fin 3 → ℝ))
      have h8 : (fun p : ℝ × (Fin 3 → ℝ) => (p.1 + 2, p.2)) = fun p => id p + (2, 0) :=
        funext fun p => Prod.ext rfl (add_zero p.2).symm
      rw [h8]
      exact h7.hasMFDerivAt
    have h4 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t + 2, x) :=
      (h.contMDiffOn.contMDiffAt (hS.mem_nhds h2)).mdifferentiableAt (by simp)
    have h5 := (h4.hasMFDerivAt.comp (t, x) h3).mfderiv
    have h6 : (c i) • f i (Φ (t + 2, x)) =
        mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t + 2, x) (endBasis i) := by
      rw [hf i (t + 2, x) h2]
      refine ((mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t + 2, x)).map_smul _ _).symm.trans ?_
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ (t + 2, x))
        (smul_inv_smul₀ (hc i).ne' (endBasis i))
    rw [← hturn' t x ht0 i]
    exact (congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] E => L (endBasis i)) h5).trans h6.symm
  · intro t t' x y ht0 ht0'
    exact (h.eq_iff _ _ _ _ (by linarith) (by linarith)).trans (by rw [add_left_inj])
  · intro g t x ht0
    exact h.smul g _ _ (by linarith)

end IsTorusTube

end FurtherProofs.PropertyP
