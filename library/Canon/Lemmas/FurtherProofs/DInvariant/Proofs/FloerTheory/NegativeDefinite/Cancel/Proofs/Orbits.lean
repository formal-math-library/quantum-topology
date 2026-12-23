import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Composite

/-!
# Orbits across the seam

For the field of a gluing with a trace an orbit of the band which reaches the upper end goes on
along the line of the trace through the point where it arrives.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_flow_eq_of_image`: orbits carried by
  a map;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_collar_point`: the orbit below the
  upper level;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_rise`: the orbit across the seam. -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
  [IsManifold (𝓡 4) ∞ P] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {f : M → ℝ} {Y : M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → M → M}
  {h : P → ℝ} {X : P → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → P → P}

omit [T2Space P] [T2Space M] in
/-- A point on an orbit with value between the levels of a band lies in it when a later point
with value between them does. -/
theorem mem_band_of_flow {O : Set P} {b c : ℝ} (hband : HandleCalculus.IsHeightBand 4 h O b c)
    (hX : IsPseudoGradient h X) (hF : IsFlowOf φ X) (hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    {x : P} {t : ℝ} (ht : 0 ≤ t) (hx : h x ∈ Ioo b c) (hy : φ t x ∈ O) :
    ∀ s ∈ Icc (0 : ℝ) t, φ s x ∈ O := by
  have hsub := hband.subset_of_isPreconnected ((isPreconnected_Icc (a := (0 : ℝ)) (b := t)).image
    _ (hF.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun s => φ s x).continuousOn) (by
    rintro _ ⟨s, hs', rfl⟩
    have h1 := hX.monotone_height hF hs x hs'.1
    have h2 := hX.monotone_height hF hs x hs'.2
    simp only [hF.map_zero] at h1
    exact ⟨hx.1.trans_le h1, h2.trans_lt (hband.mem_Ioo _ hy).2⟩)
    ⟨_, mem_image_of_mem _ (right_mem_Icc.2 ht), hy⟩
  exact fun s hs' => hsub (mem_image_of_mem _ hs')

omit [T2Space P] in
/-- Where the field is carried by a map, the map carries orbits into orbits. -/
theorem exists_flow_eq_of_image (hY : IsPseudoGradient f Y) (hG : IsFlowOf ψ Y)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hF : IsFlowOf φ X) {a : P → M} {S : Set P}
    (hS : IsOpen S) (ha : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ a x)
    (hYa : ∀ x ∈ S, Y (a x) = differential (𝓡 4) (𝓡 4) a x (X x))
    (hX0 : ∀ x ∈ S, X x ≠ 0) {x : P} {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ s ∈ Icc (0 : ℝ) t, φ s x ∈ S) :
    ∃ τ, 0 ≤ τ ∧ ψ τ (a x) = a (φ t x) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ fun s => φ s x :=
    hF.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hd : ∀ s, φ s x ∈ S →
      differential 𝓘(ℝ, ℝ) (𝓡 4) (fun s => a (φ s x)) s 1 = Y (a (φ s x)) := fun s hs => by
    rw [hYa _ hs]
    have h1 := (((ha _ hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      (hF.isIntegralCurve x s))
    refine (DFunLike.congr_fun h1.mfderiv (1 : ℝ)).trans ?_
    show differential (𝓡 4) (𝓡 4) a (φ s x) ((1 : ℝ) • X (φ s x)) = _
    rw [one_smul]
  obtain ⟨τ, hτ, h⟩ := exists_flow_eq_of_velocity hY hG hf (γ := fun s => a (φ s x)) ht
    (hS.preimage hc.continuous) hseg
    (fun s hs => ((ha _ hs).contMDiffAt.comp s (hc s)).contMDiffWithinAt)
    (fun s hs => ⟨1, one_pos, (hd s hs).trans (one_smul _ _).symm⟩) fun s hs hcr => by
      have h0 := hY.eq_zero _ hcr
      rw [hYa _ hs] at h0
      exact hX0 _ hs (((ha _ hs).mfderivToContinuousLinearEquiv (by simp)).injective
        ((DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (ha _ hs)
          (by simp)) _).trans (h0.trans (map_zero _).symm)))
  refine ⟨τ, hτ, ?_⟩
  simpa only [hF.map_zero] using h

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- An injective differential carries no non-zero vector to zero. -/
theorem differential_ne_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [IsManifold I ∞ A] {g : A → M} {x : A}
    (hg : IsLocalDiffeomorphAt I (𝓡 4) ∞ g x) {v : TangentSpace I x} (hv : v ≠ 0) :
    differential I (𝓡 4) g x v ≠ 0 := fun h0 =>
  hv ((hg.mfderivToContinuousLinearEquiv (by simp)).injective
    ((DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hg (by simp))
      _).trans (h0.trans (map_zero _).symm)))

variable {A B B' : BordismB.ClosedOrientedManifold 3} {W : BordismB A B} {V : BordismB B B'}
  {U : BordismB A B'} {jW : W.carrier → U.carrier} {jV : V.carrier → U.carrier}

/-- The orbit of the point of the upper level over `y` comes from the points of the collar just
below the level. -/
theorem exists_collar_point {F : W.carrier → ℝ} {δW : ℝ} (hW : IsCollaredHeight W F δW)
    {j : W.carrier → P} {O : Set P} {b : ℝ} (hb : 0 < b) (hj : IsBandCopy W F b j h O)
    (hg : ∀ w, F w ∈ Icc b (1 - b) → h ∘ j =ᶠ[𝓝 w] F) (hX : IsPseudoGradient h X)
    (hF : IsFlowOf φ X) {ε δ' : ℝ} (hεb : ε < b) (hδ' : δ' ≤ δW)
    (hout : ∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 ∈ Ioo ε δ' →
      X (j (W.outCollar p)) = -differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ W.outCollar) p
        (EuclideanSpace.single 0 1, 0))
    {u : ℝ} (hu : u ∈ Ioo b δ') (y : B.carrier) :
    j (W.outCollar (Manifold.halfLineMk u, y)) ∈ O ∧
      h (j (W.outCollar (Manifold.halfLineMk u, y))) = 1 - u ∧
      ∃ t, 0 ≤ t ∧ φ t (j (W.outCollar (Manifold.halfLineMk u, y))) =
        j (W.outCollar (Manifold.halfLineMk b, y)) := by
  have hhs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hj.isMorse.1
  have hbu := hu.1
  have hδ8 := hW.le_eighth
  have hcoord : ∀ {s : ℝ}, 0 ≤ s → (Manifold.halfLineMk s).1 0 = s := fun hs =>
    Manifold.halfLineCoord_mk_of_nonneg hs
  have hWint : ∀ {w}, F w ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 4).IsInteriorPoint w := hW.isInteriorPoint
  have hFo : ∀ {s}, 0 ≤ s → s < δ' → F (W.outCollar (Manifold.halfLineMk s, y)) = 1 - s :=
    fun {s} h0 h1 => by rw [hW.outCollar _ (by rw [hcoord h0]; linarith), hcoord h0]
  set c : ℝ → P := fun s => j (W.outCollar (Manifold.halfLineMk (-s), y))
  have hcw : ∀ s ∈ Ioo (-δ') (-(max ε 0)),
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j (W.outCollar (Manifold.halfLineMk (-s), y)) :=
    fun s hs => by
    have h0 : 0 ≤ -s := by linarith [hs.2, le_max_right ε 0]
    refine hj.isLocalDiffeomorphAt _ (hWint ?_)
    rw [hFo h0 (by linarith [hs.1])]
    constructor <;> linarith [hs.1, hs.2, le_max_right ε 0]
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) ∞ c (Ioo (-δ') (-(max ε 0))) := fun s hs => by
    have h0 : 0 < -s := by linarith [hs.2, le_max_right ε 0]
    have hl : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 3)) ∞
        (fun s : ℝ => (Manifold.halfLineMk (-s), y)) (Ioo (-δ') (-(max ε 0))) := by
      refine ContMDiffOn.prodMk ?_ contMDiffOn_const
      rw [Manifold.contMDiffOn_iff_halfLineCoord_comp]
      exact contMDiff_id.neg.contMDiffOn.congr fun s hs => Manifold.halfLineCoord_mk_of_nonneg
        (show 0 ≤ -s by linarith [hs.2, le_max_right ε 0])
    exact (((hcw s hs).contMDiffAt.comp _ (W.isLocalDiffeomorph_outCollar _).contMDiffAt).comp s
      (hl.contMDiffAt (isOpen_Ioo.mem_nhds hs))).contMDiffWithinAt
  have hcd : ∀ s ∈ Ioo (-δ') (-(max ε 0)), differential 𝓘(ℝ, ℝ) (𝓡 4) c s 1 = X (c s) :=
    fun s hs => by
    have h0 : s < 0 := by linarith [hs.2, le_max_right ε 0]
    have hjo : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ W.outCollar)
        (Manifold.halfLineMk (-s), y) :=
      ((hcw s hs).mdifferentiableAt (by simp)).comp _
        ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
    rw [hout _ (by
      rw [hcoord (neg_nonneg.2 h0.le)]
      exact ⟨by linarith [hs.2, le_max_left ε 0], by linarith [hs.1]⟩)]
    exact differential_collarCurve_neg (β := j ∘ W.outCollar) h0 hjo
  have hXne : ∀ s ∈ Ioo (-δ') (-(max ε 0)), ¬Canon.IsCriticalPoint (𝓡 4) h (c s) :=
    fun s hs hc => by
    have h0 : s < 0 := by linarith [hs.2, le_max_right ε 0]
    have h1 := hX.eq_zero _ hc
    rw [hout _ (by
      rw [hcoord (neg_nonneg.2 h0.le)]
      exact ⟨by linarith [hs.2, le_max_left ε 0], by linarith [hs.1]⟩), neg_eq_zero] at h1
    have hlo := (W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk (-s), y)).comp
      (K := 𝓡 4) (P := P) (hcw s hs)
    refine differential_ne_zero hlo (fun h2 => ?_) h1
    have h3 := congrArg (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => q.1 0) h2
    simp at h3
    exact one_ne_zero h3
  have hεu : max ε 0 < b := max_lt hεb hb
  obtain ⟨t₂, ht₂, hct⟩ := exists_flow_eq_of_velocity hX hF hhs (γ := c) (u := -u) (v := -b)
    (by linarith) isOpen_Ioo (fun s hs => ⟨by linarith [hs.1, hu.2], by linarith [hs.2]⟩) hcs
    (fun s hs => ⟨1, one_pos, (hcd s hs).trans (one_smul _ _).symm⟩) hXne
  set z' := c (-u)
  have hz'O : z' ∈ O := by
    refine hj.eq_image ▸ ⟨_, ?_, rfl⟩
    simp only [neg_neg]
    rw [mem_ofPred_eq, hFo (hb.trans hu.1).le hu.2]
    constructor <;> linarith [hu.2]
  have hz'v : h z' = 1 - u := by
    have e := hFo (hb.trans hu.1).le hu.2
    simp only [z', c, neg_neg]
    exact ((hg _ (by rw [e]; constructor <;> linarith [hu.2])).eq_of_nhds).trans e
  refine ⟨by simpa only [z', c, neg_neg] using hz'O, by simpa only [z', c, neg_neg] using hz'v,
    t₂, ht₂, ?_⟩
  simpa only [z', c, neg_neg] using hct

/-- **The orbit across the seam.**  An orbit of the band which reaches the upper end at `y` goes
on to the points of the line of the trace over `y` up to the height three quarters. -/
theorem exists_rise [CompactSpace P] (hglue : BordismB.IsGluing W V U jW jV) {F : W.carrier → ℝ}
    {δW : ℝ}
    (hW : IsCollaredHeight W F δW) {τ : Circle × ℂ → B.carrier} {ξ : B.carrier → B'.carrier}
    {FV : BordismB.AdaptedMorseFunction V} {δV : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)}
    {L : ℝ × B.carrier → V.carrier} {e : ℂ × ℂ → V.carrier} {r : ℝ}
    (hT : Trace.IsTraceFlow τ ξ V FV δV Z L e r) {G : U.carrier → ℝ} {χ : ℝ → ℝ}
    (hχ : StrictMono χ) (hχ1 : χ 1 = χ 0 + 1 / 2)
    (hGW : ∀ w, G (jW w) = χ (F w)) (hGV : ∀ w, G (jV w) = χ (FV.toFun w) + 1 / 2)
    {j : W.carrier → P} {O : Set P} {b : ℝ} (hb : 0 < b) (hj : IsBandCopy W F b j h O)
    (hg : ∀ w, F w ∈ Icc b (1 - b) → h ∘ j =ᶠ[𝓝 w] F) (hX : IsPseudoGradient h X)
    (hF : IsFlowOf φ X) {ε δ' : ℝ} (hεb : ε < b) (hbδ : b < δ') (hδ' : δ' ≤ δW)
    (hout : ∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 ∈ Ioo ε δ' →
      X (j (W.outCollar p)) = -differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ W.outCollar) p
        (EuclideanSpace.single 0 1, 0))
    {b₁ : ℝ} {k : U.carrier → M}
    (hk : ∀ u, χ b₁ ≤ G u → G u ≤ χ (3 / 4) + 1 / 2 →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ k u)
    {a : P → M} (ha : ∀ w, a (j w) = k (jW w))
    (hal : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ a z)
    (hY : IsPseudoGradient f Y) (hG : IsFlowOf ψ Y) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    {S : Set M} (hSo : IsOpen S)
    (hS : ∀ u, χ b₁ ≤ G u → G u ≤ χ (3 / 4) + 1 / 2 → k u ∈ S)
    (hSA : ∀ z ∈ O, a z ∈ S → Y (a z) = differential (𝓡 4) (𝓡 4) a z (X z))
    (hSS : ∀ s y, s ∈ Ioo (-δ') δV → k (bicollar W V jW jV (s, y)) ∈ S →
      Y (k (bicollar W V jW jV (s, y))) = differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
        (k ∘ bicollar W V jW jV) (s, y) ((1 : ℝ), 0))
    (hSV : ∀ v, FV.toFun v ∈ Ioo 0 (7 / 8 : ℝ) → k (jV v) ∈ S →
      Y (k (jV v)) = differential (𝓡∂ 4) (𝓡 4) (k ∘ jV) v (Z v))
    {z : P} (hz : z ∈ O) (hzb : b₁ ≤ h z) {t : ℝ} {y : B.carrier}
    (hzy : φ t z = j (W.outCollar (Manifold.halfLineMk b, y))) {v : ℝ} (hv : 0 < v)
    (hv' : v ≤ 3 / 4) (hvy : (v, y) ∈ Trace.lineDomain τ) :
    ∃ s, ψ s (a z) = k (jV (L (v, y))) := by
  classical
  have hhs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hj.isMorse.1
  have hband := hj.isBand
  have hδ8 := hW.le_eighth
  have hzlt : h z < 1 - b := (hband.mem_Ioo z hz).2
  have hcoord : ∀ {s : ℝ}, 0 ≤ s → (Manifold.halfLineMk s).1 0 = s := fun hs =>
    Manifold.halfLineCoord_mk_of_nonneg hs
  have hFo : ∀ {s}, 0 ≤ s → s < δ' → F (W.outCollar (Manifold.halfLineMk s, y)) = 1 - s :=
    fun {s} h0 h1 => by rw [hW.outCollar _ (by rw [hcoord h0]; linarith), hcoord h0]
  -- a point of the collar just below the upper level
  obtain ⟨u, hbu, hu⟩ := exists_between (lt_min hbδ (show b < 1 - h z by linarith))
  rw [lt_min_iff] at hu
  obtain ⟨hz'O, hz'v, t₂, ht₂, hct⟩ := exists_collar_point hW hb hj hg hX hF hεb hδ' hout
    ⟨hbu, hu.1⟩ y
  set z' := j (W.outCollar (Manifold.halfLineMk u, y)) with hz'
  have hct' : φ t₂ z' = φ t z := by rw [hzy, hct]
  have hz'z : φ (t - t₂) z = z' := by
    rw [sub_eq_neg_add, hF.map_add, ← hct', ← hF.map_add, neg_add_cancel, hF.map_zero]
  have htt : 0 ≤ t - t₂ := le_of_not_gt fun hlt => by
    have h1 := hX.monotone_height hF hhs z hlt.le
    simp only [hF.map_zero, hz'z, hz'v] at h1
    linarith
  -- up to the collar
  have hseg : ∀ s ∈ Icc (0 : ℝ) (t - t₂), φ s z ∈ O :=
    mem_band_of_flow hband hX hF hhs htt (hband.mem_Ioo z hz) (hz'z.symm ▸ hz'O)
  have hlow : ∀ {x}, x ∈ O → b₁ ≤ h x → a x ∈ S := fun {x} hx hxb => by
    obtain ⟨w, hw, rfl⟩ := hj.eq_image.subset hx
    have e : h (j w) = F w := (hg w (Ioo_subset_Icc_self hw)).eq_of_nhds
    rw [ha]
    refine hS _ (by rw [hGW]; exact hχ.monotone (e ▸ hxb)) ?_
    rw [hGW]
    linarith [hχ (show F w < 1 by linarith [hw.2]), hχ.monotone (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
  set R : Set P := {x | x ∈ O ∧ ¬Canon.IsCriticalPoint (𝓡 4) h x} ∩
    (O ∩ a ⁻¹' S)
  obtain ⟨s₁, -, hs₁⟩ : ∃ s₁, 0 ≤ s₁ ∧ ψ s₁ (a z) = a z' := by
    by_cases hzc : Canon.IsCriticalPoint (𝓡 4) h z
    · refine ⟨0, le_rfl, ?_⟩
      rw [hG.map_zero, ← hz'z, hX.flow_eq_self hF hzc]
    have hao : IsOpen (O ∩ a ⁻¹' S) := ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hal x hx).contMDiffAt.continuousAt.continuousWithinAt) hband.isOpen hSo
    have hRo : IsOpen R := by
      refine IsOpen.inter ?_ hao
      exact hband.isOpen.inter
        hj.isMorse.finite_setOf_isCriticalPoint.isClosed.isOpen_compl
    rw [← hz'z]
    refine exists_flow_eq_of_image hY hG hf hF hRo (fun x hx => hal x hx.2.1)
      (fun x hx => hSA x hx.2.1 hx.2.2) (fun x hx h0 => ?_) htt fun s hs => ?_
    · have := hX.pos x hx.1.2
      rw [h0, map_zero] at this
      exact lt_irrefl _ this
    · refine ⟨⟨hseg s hs, fun hc => hzc ?_⟩, hseg s hs, hlow (hseg s hs) ?_⟩
      · have e := hX.flow_eq_self hF hc (t := -s)
        rw [← hF.map_add, neg_add_cancel, hF.map_zero] at e
        exact e.symm ▸ hc
      · have h1 := hX.monotone_height hF hhs z hs.1
        simp only [hF.map_zero] at h1
        exact hzb.trans h1
  -- across the seam
  have hδV := hT.height.pos
  have hδV8 := hT.height.le_eighth
  obtain ⟨v₀, hv₀, hv₀v, hv₀δ⟩ : ∃ v₀, 0 < v₀ ∧ v₀ ≤ v ∧ v₀ < δV :=
    ⟨min v (δV / 2), lt_min hv (half_pos hδV), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hδV)⟩
  have hσG : ∀ s, -u ≤ s → s ≤ v₀ →
      χ b₁ ≤ G (bicollar W V jW jV (s, y)) ∧
        G (bicollar W V jW jV (s, y)) ≤ χ (3 / 4) + 1 / 2 := fun s h1 h2 => by
    have hw := hband.mem_Ioo z hz
    have h3 : χ 1 ≤ χ (3 / 4) + 1 / 2 := by
      rw [hχ1]; linarith [hχ (show (0 : ℝ) < 3 / 4 by norm_num)]
    rcases le_or_gt s 0 with h0 | h0
    · rw [bicollar_of_nonpos h0, hGW,
        hFo (neg_nonneg.2 h0) (by linarith [hu.1]), sub_neg_eq_add]
      exact ⟨hχ.monotone (by linarith), le_trans (hχ.monotone (by linarith)) h3⟩
    · rw [bicollar_of_pos h0, hGV,
        hT.height.inCollar _ (by rw [hcoord h0.le]; linarith), hcoord h0.le]
      refine ⟨le_trans (hχ.monotone (show b₁ ≤ 1 by linarith)) ?_, ?_⟩
      · rw [hχ1]; linarith [hχ h0]
      · linarith [hχ.monotone (show s ≤ 3 / 4 by linarith)]
  set σ : ℝ × B.carrier → M := k ∘ bicollar W V jW jV
  have hσl : ∀ q : ℝ × B.carrier, χ b₁ ≤ G (bicollar W V jW jV q) →
      G (bicollar W V jW jV q) ≤ χ (3 / 4) + 1 / 2 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ σ q := fun q h1 h2 =>
    (hglue.isLocalDiffeomorph_bicollar q).comp _ _ (hk _ h1 h2)
  set T : Set ℝ := {s | s ∈ Ioo (-δ') δV ∧
    σ (s, y) ∈ S ∧ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ σ (s, y)}
  have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun s : ℝ => (s, y) :=
    contMDiff_id.prodMk contMDiff_const
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun s ⟨h1, h2, h3⟩ => by
    obtain ⟨Φ, hΦ, hΦe⟩ := h3
    have hc : ContinuousAt (fun s : ℝ => σ (s, y)) s :=
      ((Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hΦ)).congr
        (hΦe.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)).symm).comp_of_eq
        hline.continuous.continuousAt rfl
    filter_upwards [isOpen_Ioo.mem_nhds h1, hc.eventually (hSo.eventually_mem h2),
      hline.continuous.continuousAt.eventually (Φ.open_source.eventually_mem hΦ)] with r r1 r2 r3
    exact ⟨r1, r2, Φ, r3, hΦe⟩
  have hTv : ∀ s ∈ T, differential 𝓘(ℝ, ℝ) (𝓡 4) (fun s => σ (s, y)) s 1 = Y (σ (s, y)) :=
    fun s hs => by
    rw [show Y (σ (s, y)) = _ from hSS s y hs.1 hs.2.1]
    exact DFunLike.congr_fun ((hs.2.2.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const y s) :
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) s _)).mfderiv (1 : ℝ)
  obtain ⟨s₂, -, hs₂⟩ := exists_flow_eq_of_velocity hY hG hf (γ := fun s => σ (s, y))
    (show -u ≤ v₀ by linarith) hTo
    (fun s hs => ⟨⟨by linarith [hs.1, hu.1], by linarith [hs.2]⟩,
      hS _ (hσG s hs.1 hs.2).1 (hσG s hs.1 hs.2).2, hσl _ (hσG s hs.1 hs.2).1 (hσG s hs.1 hs.2).2⟩)
    (fun s hs => ((hs.2.2.contMDiffAt.comp s (hline s))).contMDiffWithinAt)
    (fun s hs => ⟨1, one_pos, (hTv s hs).trans (one_smul _ _).symm⟩) fun s hs hc => by
      have h0 := hY.eq_zero _ hc
      rw [show Y (σ (s, y)) = _ from hSS s y hs.1 hs.2.1] at h0
      exact differential_ne_zero hs.2.2 (v := ((1 : ℝ), 0))
        (fun h2 => one_ne_zero (congrArg Prod.fst h2)) h0
  have hσu : σ (-u, y) = a z' := by
    simp only [σ, comp_apply, bicollar_of_nonpos
      (show -u ≤ 0 by linarith), neg_neg, hz', ha]
  have hσv : σ (v₀, y) = k (jV (L (v₀, y))) := by
    simp only [σ, comp_apply, bicollar_of_pos hv₀]
    have e := hT.line_inCollar (Manifold.halfLineMk v₀, y) (by rw [hcoord hv₀.le]; exact hv₀δ)
    rw [hcoord hv₀.le] at e
    rw [e]
  -- along the line
  have hdom : ∀ s ∈ Icc v₀ v, (s, y) ∈ Trace.lineDomain τ := fun s hs =>
    ⟨⟨by linarith [hs.1], hs.2.trans hvy.1.2⟩, hvy.2.imp (fun h => hs.2.trans_lt h) id⟩
  set T' : Set ℝ := {s | s ∈ Ioo (0 : ℝ) (7 / 8) ∧ (s, y) ∈ Trace.lineDomain τ ∧
    k (jV (L (s, y))) ∈ S ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ (k ∘ jV) (L (s, y))}
  have hLd : ∀ s ∈ T', IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ L (s, y) :=
    fun s hs => hT.isLocalDiffeomorphAt_line _ hs.2.1 ⟨hs.1.1, by linarith [hs.1.2]⟩
  have hTo' : IsOpen T' := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨h1, h2, h3, Φ, hΦ, hΦe⟩ := hs
    obtain ⟨Ψ, hΨ, hΨe⟩ := hLd s ⟨h1, h2, h3, Φ, hΦ, hΦe⟩
    have hcL : ContinuousAt (fun s : ℝ => L (s, y)) s :=
      ((Ψ.contMDiffOn_toFun.continuousOn.continuousAt (Ψ.open_source.mem_nhds hΨ)).congr
        (hΨe.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hΨ)).symm).comp_of_eq
        hline.continuous.continuousAt rfl
    have hck : ContinuousAt (k ∘ jV) (L (s, y)) :=
      (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hΦ)).congr
        (hΦe.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)).symm
    have hdm : ∀ᶠ r in 𝓝 s, (r, y) ∈ Trace.lineDomain τ := by
      rcases h2.2 with h | h
      · filter_upwards [isOpen_Ioo.mem_nhds h1, eventually_lt_nhds h] with r r1 r2
        exact ⟨⟨r1.1.le, by linarith [r1.2]⟩, .inl r2⟩
      · filter_upwards [isOpen_Ioo.mem_nhds h1] with r r1
        exact ⟨⟨r1.1.le, by linarith [r1.2]⟩, .inr h⟩
    filter_upwards [isOpen_Ioo.mem_nhds h1, hdm,
      (hck.comp (f := fun s : ℝ => L (s, y)) hcL).eventually (hSo.eventually_mem h3),
      hcL.eventually (Φ.open_source.eventually_mem hΦ)] with r r1 r2 r3 r4
    exact ⟨r1, r2, r3, Φ, r4, hΦe⟩
  have hVseam : ∀ {w}, 0 < FV.toFun w → w ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
    rintro _ hw ⟨p, hp, rfl⟩
    rw [hT.height.inCollar p ((show p.1.1 0 = 0 from hp).trans_lt hδV),
      show p.1.1 0 = 0 from hp] at hw
    exact lt_irrefl _ hw
  have hmem : Icc v₀ v ⊆ T' := fun s hs => by
    have h0 : 0 < s := hv₀.trans_le hs.1
    have e : FV.toFun (L (s, y)) = s := hT.height_line _ (hdom s hs)
    have h1 : χ b₁ ≤ G (jV (L (s, y))) := by
      rw [hGV, e]
      linarith [hχ h0, hχ.monotone (show b₁ ≤ 1 by linarith [(hband.mem_Ioo z hz).2])]
    have h2 : G (jV (L (s, y))) ≤ χ (3 / 4) + 1 / 2 := by
      rw [hGV, e]
      linarith [hχ.monotone (show s ≤ 3 / 4 by linarith [hs.2])]
    exact ⟨⟨h0, by linarith [hs.2]⟩, hdom s hs, hS _ h1 h2,
      (hglue.isLocalDiffeomorphAt_right _ (hVseam (by rw [e]; exact h0))).comp _ _ (hk _ h1 h2)⟩
  obtain ⟨s₃, -, hs₃⟩ := exists_flow_eq_of_velocity hY hG hf (γ := fun s => k (jV (L (s, y))))
    hv₀v hTo' hmem
    (fun s hs => ((hs.2.2.2.contMDiffAt.comp (f := fun s : ℝ => L (s, y)) s
      ((hLd s hs).contMDiffAt.comp s (hline s)))).contMDiffWithinAt)
    (fun s hs => by
      obtain ⟨l, hl, hlZ⟩ := hT.field_line _ hs.2.1 ⟨hs.1.1, by linarith [hs.1.2]⟩
      refine ⟨l⁻¹, inv_pos.2 hl, ?_⟩
      rw [show Y (k (jV (L (s, y)))) = _ from
        hSV _ (by rw [hT.height_line _ hs.2.1]; exact hs.1) hs.2.2.1, hlZ, map_smul, smul_smul,
        inv_mul_cancel₀ hl.ne', one_smul]
      exact DFunLike.congr_fun (((hs.2.2.2.mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (f := fun s : ℝ => L (s, y)) s (((hLd s hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const y s) :
          HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) s _)))).mfderiv (1 : ℝ))
    fun s hs hc => by
      obtain ⟨l, hl, hlZ⟩ := hT.field_line _ hs.2.1 ⟨hs.1.1, by linarith [hs.1.2]⟩
      have h0 := hY.eq_zero _ hc
      rw [show Y (k (jV (L (s, y)))) = _ from
        hSV _ (by rw [hT.height_line _ hs.2.1]; exact hs.1) hs.2.2.1, hlZ, map_smul] at h0
      exact differential_ne_zero ((hLd s hs).comp (K := 𝓡 4) (P := M) hs.2.2.2)
        (v := ((1 : ℝ), 0)) (fun h2 => one_ne_zero (congrArg Prod.fst h2))
        ((DFunLike.congr_fun (mfderiv_comp _ (hs.2.2.2.mdifferentiableAt (by simp))
          ((hLd s hs).mdifferentiableAt (by simp))) _).trans
          ((smul_eq_zero.1 h0).resolve_left hl.ne'))
  refine ⟨s₃ + (s₂ + s₁), ?_⟩
  rw [hG.map_add, hG.map_add, hs₁, ← hσu, hs₂, hσv, hs₃]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
