import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.Proofs.ConnectedHandles.BandCopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Pieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.PlaneToHalfCylinder

/-!
# A field on a gluing which continues those of the pieces

A field on the band of a bordism, the collar direction near its upper level, and the field of a
trace glued to it are continued across the seam.  A point of the band on its way up and a line of
the trace are then joined by orbits.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.differential_image`: rates read through a
  map;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_composite_field`: the field, in
  pieces. -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

section Rates

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- The rate of a function along an image vector, when through the map it reads as a change of
variable of another function. -/
theorem differential_image {g : Q → ℝ} {Φ : P → Q} {f : P → ℝ} {φ : ℝ → ℝ} {x : P}
    (hΦ : MDifferentiableAt I J Φ x) (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (Φ x))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hφ : DifferentiableAt ℝ φ (f x))
    (he : g ∘ Φ =ᶠ[𝓝 x] φ ∘ f) (v : TangentSpace I x) :
    differential J 𝓘(ℝ, ℝ) g (Φ x) (differential I J Φ x v) =
      deriv φ (f x) * differential I 𝓘(ℝ, ℝ) f x v := by
  have h1 := hg.hasMFDerivAt.comp x hΦ.hasMFDerivAt
  have h2 := (hφ.hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).congr_of_eventuallyEq
    he
  have := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
  refine this.trans ?_
  show (differential I 𝓘(ℝ, ℝ) f x v) • deriv φ (f x) = _
  rw [smul_eq_mul, mul_comm]

/-- The velocity of the collar curve of a map on a collar. -/
theorem differential_collarCurve [IsManifold J ∞ Q] {L : Type*} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] {β : EuclideanHalfSpace 1 × L → Q} {s : ℝ} {y : L}
    (hs : 0 < s) (hβ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) J β (Manifold.halfLineMk s, y)) :
    differential 𝓘(ℝ, ℝ) J (fun t => β (Manifold.halfLineMk t, y)) s 1 =
      differential ((𝓡∂ 1).prod (𝓡 3)) J β (Manifold.halfLineMk s, y)
        (EuclideanSpace.single 0 1, 0) := by
  have h1 := (Manifold.hasMFDerivWithinAt_halfLineMk hs.le).hasMFDerivAt (Ici_mem_nhds hs)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 3))
      (fun t : ℝ => (Manifold.halfLineMk t, y)) s
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) := h1.prodMk (hasMFDerivAt_const y s)
  rw [show differential 𝓘(ℝ, ℝ) J (fun t => β (Manifold.halfLineMk t, y)) s = _ from
    (hβ.hasMFDerivAt.comp s h2).mfderiv]
  show differential _ J β _ ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) = _
  rw [one_smul]

/-- The velocity of the collar curve run backwards. -/
theorem differential_collarCurve_neg [IsManifold J ∞ Q] {L : Type*} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] {β : EuclideanHalfSpace 1 × L → Q} {s : ℝ} {y : L}
    (hs : s < 0) (hβ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) J β (Manifold.halfLineMk (-s), y)) :
    differential 𝓘(ℝ, ℝ) J (fun t => β (Manifold.halfLineMk (-t), y)) s 1 =
      -differential ((𝓡∂ 1).prod (𝓡 3)) J β (Manifold.halfLineMk (-s), y)
        (EuclideanSpace.single 0 1, 0) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t => β (Manifold.halfLineMk t, y)) (-s) :=
    hβ.comp (-s) (((Manifold.hasMFDerivWithinAt_halfLineMk (neg_nonneg.2 hs.le)).hasMFDerivAt
      (Ici_mem_nhds (neg_pos.2 hs))).mdifferentiableAt.prodMk mdifferentiableAt_const)
  have h := hd.hasMFDerivAt.comp s (hasFDerivAt_id s).neg.hasMFDerivAt
  rw [show differential 𝓘(ℝ, ℝ) J (fun t => β (Manifold.halfLineMk (-t), y)) s = _ from h.mfderiv]
  show differential 𝓘(ℝ, ℝ) J (fun t => β (Manifold.halfLineMk t, y)) (-s) (-(1 : ℝ)) = _
  rw [map_neg, differential_collarCurve (neg_pos.2 hs) hβ]

end Rates

variable {M N N' : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {V : BordismB N N'}
  {U : BordismB M N'} {jW : W.carrier → U.carrier} {jV : V.carrier → U.carrier}
  {D : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
  [IsManifold (𝓡 4) ∞ D]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q] [IsManifold (𝓡 4) ∞ Q]

omit [T2Space D] in
/-- **The field on the double of the gluing.**  Above the level `b₁` of the band, across the seam
and up to the height three quarters of the trace, it is the fields of the pieces. -/
theorem exists_composite_field (hglue : BordismB.IsGluing W V U jW jV) {F : W.carrier → ℝ}
    {δW : ℝ} (hW : IsCollaredHeight W F δW)
    {τ : Circle × ℂ → N.carrier} {ψ : N.carrier → N'.carrier}
    {FV : BordismB.AdaptedMorseFunction V} {δV : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)}
    {L : ℝ × N.carrier → V.carrier} {e : ℂ × ℂ → V.carrier} {r : ℝ}
    (hT : Trace.IsTraceFlow τ ψ V FV δV Z L e r)
    {G : U.carrier → ℝ} {δU : ℝ} (hU : IsCollaredHeight U G δU) (hGc : Continuous G) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (hφ1 : φ 1 = φ 0 + 1 / 2)
    (hGW : ∀ w, G (jW w) = φ (F w)) (hGV : ∀ w, G (jV w) = φ (FV.toFun w) + 1 / 2)
    {j : W.carrier → D} {g₀ g : D → ℝ} {O : Set D} {b : ℝ} (hb : 0 < b)
    (hj : IsBandCopy W F b j g₀ O) (hg : ∀ w, F w ∈ Icc b (1 - b) → g ∘ j =ᶠ[𝓝 w] F)
    {X : D → EuclideanSpace ℝ (Fin 4)} (hX : IsPseudoGradient g X)
    (hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) {ε δ' : ℝ} (hεb : ε < b) (hbδ : b < δ') (hδ' : δ' ≤ δW)
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 ∈ Ioo ε δ' →
      X (j (W.outCollar p)) = -differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ W.outCollar) p
        (EuclideanSpace.single 0 1, 0))
    {k : U.carrier → Q} {q₀ q : Q → ℝ} {OQ : Set Q} {c : ℝ} (hc : 0 < c)
    (hk : IsBandCopy U G c k q₀ OQ) (hq : ∀ u, G u ∈ Icc c (1 - c) → q ∘ k =ᶠ[𝓝 u] G)
    {Y₀ : Q → EuclideanSpace ℝ (Fin 4)} (hY₀ : IsPseudoGradient q Y₀)
    (hqs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ q) (hcb : c ≤ φ b) (hcu : φ (7 / 8) + 1 / 2 ≤ 1 - c)
    {a : D → Q} (ha : ∀ w, a (j w) = k (jW w)) {b₁ : ℝ} (hb₁ : b < b₁) :
    (∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ a z) ∧ InjOn a O ∧
    (∀ z ∈ O, q (a z) = φ (g z)) ∧
    ∃ (Y : Q → EuclideanSpace ℝ (Fin 4)) (S : Set Q), IsPseudoGradient q Y ∧ IsOpen S ∧
      (∀ u, φ b₁ ≤ G u → G u ≤ φ (3 / 4) + 1 / 2 → k u ∈ S) ∧
      (∀ z ∈ O, a z ∈ S → Y (a z) = differential (𝓡 4) (𝓡 4) a z (X z)) ∧
      (∀ s y, s ∈ Ioo (-δ') δV → k (bicollar W V jW jV (s, y)) ∈ S →
        Y (k (bicollar W V jW jV (s, y))) = differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
          (k ∘ bicollar W V jW jV) (s, y) ((1 : ℝ), 0)) ∧
      ∀ v, FV.toFun v ∈ Ioo 0 (7 / 8 : ℝ) → k (jV v) ∈ S →
        Y (k (jV v)) = differential (𝓡∂ 4) (𝓡 4) (k ∘ jV) v (Z v) := by
  classical
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφdiff : ∀ t, DifferentiableAt ℝ φ t := fun t => (hφ.differentiable (by simp)) t
  have hWint : ∀ {w}, F w ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 4).IsInteriorPoint w := hW.isInteriorPoint
  have hδ8 := hW.le_eighth
  have hb2 : b < 1 - b := by linarith
  -- from the band into the double of the gluing
  have hO : ∀ {z}, z ∈ O → ∃ w, F w ∈ Ioo b (1 - b) ∧ j w = z := fun hz => hj.eq_image.subset hz
  have hWin : ∀ {w}, F w ∈ Ioo b (1 - b) → G (jW w) ∈ Ioo c (1 - c) := fun {w} hw => by
    rw [hGW]
    exact ⟨hcb.trans_lt (hmono hw.1), by
      linarith [hmono (show F w < 1 by linarith [hw.2]),
        hmono.monotone (show (0 : ℝ) ≤ 7 / 8 by norm_num)]⟩
  have hUint : ∀ {u}, G u ∈ Ioo c (1 - c) → (𝓡∂ 4).IsInteriorPoint u := fun hu =>
    hU.isInteriorPoint ⟨hc.trans hu.1, by linarith [hu.2]⟩
  have hnseam : ∀ {w}, F w ∈ Ioo b (1 - b) → w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
    rintro _ hw ⟨p, hp, rfl⟩
    rw [hW.outCollar p ((show p.1.1 0 = 0 from hp).trans_lt hW.pos), show p.1.1 0 = 0 from hp] at hw
    linarith [hw.2]
  have ha' : ∀ {w}, F w ∈ Ioo b (1 - b) → ∀ hl : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j w,
      a =ᶠ[𝓝 (j w)] k ∘ jW ∘ hl.localInverse := fun hw hl => by
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with z hz
    conv_lhs => rw [← hl.localInverse_right_inv hz]
    exact ha _
  have hal : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ a z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hO hz
    have hl := hj.isLocalDiffeomorphAt w (hWint ⟨hb.trans hw.1, by linarith [hw.2]⟩)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (ha' hw hl).symm
    have h1 := hl.localInverse_isLocalDiffeomorphAt
    have e := hl.localInverse_left_inv hl.localInverse_mem_target
    refine h1.comp (g := k ∘ jW) (𝓡 4) Q ?_
    rw [e]
    exact (hglue.isLocalDiffeomorphAt_left w (hnseam hw)).comp _ _
      (hk.isLocalDiffeomorphAt _ (hUint (hWin hw)))
  have hai : InjOn a O := fun z hz z' hz' h => by
    obtain ⟨w, hw, rfl⟩ := hO hz
    obtain ⟨w', hw', rfl⟩ := hO hz'
    rw [ha, ha] at h
    rw [hglue.injective_left (hk.injective h)]
  have haev : ∀ {w}, F w ∈ Ioo b (1 - b) →
      q ∘ k ∘ jW =ᶠ[𝓝 w] φ ∘ F := fun {w} hw => by
    filter_upwards [(hq _ (Ioo_subset_Icc_self (hWin hw))).comp_tendsto
      hglue.continuous_left.continuousAt] with v hv
    exact hv.trans (hGW v)
  have haval : ∀ z ∈ O, q (a z) = φ (g z) := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hO hz
    rw [ha, show g (j w) = F w from (hg w (Ioo_subset_Icc_self hw)).eq_of_nhds]
    exact (haev hw).eq_of_nhds
  refine ⟨hal, hai, haval, ?_⟩
  -- the three pieces
  have hOQ : ∀ {u}, G u ∈ Ioo c (1 - c) → q ∘ k =ᶠ[𝓝 u] G := fun hu =>
    hq _ (Ioo_subset_Icc_self hu)
  set σ : ℝ × N.carrier → Q := k ∘ bicollar W V jW jV
  set PS : Set (ℝ × N.carrier) := Ioo (-δ') δV ×ˢ univ
  have hneg : ∀ {s} {y : N.carrier}, -δ' < s → s ≤ 0 →
      F (W.outCollar (Manifold.halfLineMk (-s), y)) = 1 + s := fun {s y} h1 h2 => by
    have e : (Manifold.halfLineMk (-s)).1 0 = -s :=
      Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 h2)
    rw [hW.outCollar _ (by rw [e]; linarith), e, sub_neg_eq_add]
  have hVin : ∀ {s} {y : N.carrier}, 0 ≤ s → s < δV →
      FV.toFun (V.inCollar (Manifold.halfLineMk s, y)) = s := fun {s y} h1 h2 => by
    have e : (Manifold.halfLineMk s).1 0 = s := Manifold.halfLineCoord_mk_of_nonneg h1
    rw [hT.height.inCollar _ (by rw [e]; exact h2), e]
  have hGS : ∀ {s y}, (s, y) ∈ PS →
      G (bicollar W V jW jV (s, y)) = (if s ≤ 0 then φ (1 + s) else φ s + 1 / 2) :=
    fun {s y} h => by
    split_ifs with h0
    · rw [bicollar_of_nonpos h0, hGW, hneg h.1.1 h0]
    · rw [bicollar_of_pos (not_le.1 h0), hGV, hVin (not_le.1 h0).le h.1.2]
  have hSin : ∀ {p}, p ∈ PS → G (bicollar W V jW jV p) ∈ Ioo c (1 - c) := fun {p} hp => by
    obtain ⟨s, y⟩ := p
    rw [hGS hp]
    have hV8 := hT.height.le_eighth
    have h78 := hmono (show δV < 7 / 8 by linarith)
    split_ifs with h0
    · have h1 := hmono (show b < 1 + s by linarith [hp.1.1])
      have h2 := hmono.monotone (show 1 + s ≤ 1 by linarith)
      have h3 := hmono (show (0 : ℝ) < 7 / 8 by norm_num)
      exact ⟨by linarith, by linarith⟩
    · have h1 := hmono (not_le.1 h0)
      have h2 := hmono.monotone (show b ≤ 1 by linarith)
      have h3 := hmono hp.1.2
      exact ⟨by linarith, by linarith⟩
  have hσl : ∀ p ∈ PS, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ σ p := fun p hp =>
    (hglue.isLocalDiffeomorph_bicollar p).comp _ _
      (hk.isLocalDiffeomorphAt _ (hUint (hSin hp)))
  have hσi : InjOn σ PS := (hk.injective.comp hglue.injective_bicollar).injOn
  set PV : Set V.carrier := FV.toFun ⁻¹' Ioo 0 (7 / 8)
  set κ : V.carrier → Q := k ∘ jV
  have hVseam : ∀ {v}, v ∈ PV → v ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
    rintro _ hv ⟨p, hp, rfl⟩
    have h' : FV.toFun (V.inCollar p) ∈ Ioo (0 : ℝ) (7 / 8) := hv
    rw [hT.height.inCollar p ((show p.1.1 0 = 0 from hp).trans_lt hT.height.pos),
      show p.1.1 0 = 0 from hp] at h'
    exact lt_irrefl _ h'.1
  have hVG : ∀ {v}, v ∈ PV → G (jV v) ∈ Ioo c (1 - c) := fun {v} hv => by
    rw [hGV]
    exact ⟨by linarith [hmono hv.1, hmono.monotone (show b ≤ 1 by linarith)],
      by linarith [hmono hv.2]⟩
  have hκl : ∀ v ∈ PV, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ κ v := fun v hv =>
    (hglue.isLocalDiffeomorphAt_right v (hVseam hv)).comp _ _
      (hk.isLocalDiffeomorphAt _ (hUint (hVG hv)))
  have hκi : InjOn κ PV := (hk.injective.comp hglue.injective_right).injOn
  -- as partial diffeomorphisms
  have hOo : IsOpen O := hj.isBand.isOpen
  have hSo : IsOpen PS := isOpen_Ioo.prod isOpen_univ
  have hVo : IsOpen PV := isOpen_Ioo.preimage FV.contMDiff_toFun.continuous
  obtain ⟨ΦA, hA⟩ : ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) D Q ∞,
      Φ.source = O ∧ ∀ z, Φ z = a z := by
    rcases isEmpty_or_nonempty D with hD | hD
    · obtain ⟨w, hw, hjw⟩ := hj.isBand.exists_eq_low
      exact (hD.false w).elim
    exact ⟨IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (n := ∞) (fun y : O => hal y y.2)
      hai hOo, rfl, fun _ => rfl⟩
  obtain ⟨hAs, hAf⟩ := hA
  obtain ⟨ΦS, hSs, hSf⟩ : ∃ Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (ℝ × N.carrier) Q ∞, Φ.source = PS ∧ ∀ p, Φ p = σ p := by
    have : Nonempty (ℝ × N.carrier) := ⟨(0, τ (1, 0))⟩
    exact ⟨IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (n := ∞) (fun y : PS => hσl y y.2)
      hσi hSo, rfl, fun _ => rfl⟩
  obtain ⟨ΦV, hVs, hVf⟩ : ∃ Φ : PartialDiffeomorph (𝓡∂ 4) (𝓡 4) V.carrier Q ∞,
      Φ.source = PV ∧ ∀ v, Φ v = κ v := by
    have : Nonempty V.carrier := ⟨e 0⟩
    exact ⟨IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (n := ∞) (fun y : PV => hκl y y.2)
      hκi hVo, rfl, fun _ => rfl⟩
  have hAd : ∀ z, differential (𝓡 4) (𝓡 4) ΦA z = differential (𝓡 4) (𝓡 4) a z := fun z => by
    rw [show (ΦA : D → Q) = a from funext hAf]
  have hSd : ∀ p, differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ΦS p =
      differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) σ p := fun p => by
    rw [show (ΦS : ℝ × N.carrier → Q) = σ from funext hSf]
  have hVd : ∀ v, differential (𝓡∂ 4) (𝓡 4) ΦV v = differential (𝓡∂ 4) (𝓡 4) κ v := fun v => by
    rw [show (ΦV : V.carrier → Q) = κ from funext hVf]
  -- the fields of the pieces
  let CA : Q → EuclideanSpace ℝ (Fin 4) := fun x =>
    differential (𝓡 4) (𝓡 4) ΦA (ΦA.symm x) (X (ΦA.symm x))
  let CS : Q → EuclideanSpace ℝ (Fin 4) := fun x =>
    differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ΦS (ΦS.symm x) ((1 : ℝ), 0)
  let CV : Q → EuclideanSpace ℝ (Fin 4) := fun x =>
    differential (𝓡∂ 4) (𝓡 4) ΦV (ΦV.symm x) (Z (ΦV.symm x))
  have hCA : ∀ z ∈ O, CA (a z) = differential (𝓡 4) (𝓡 4) a z (X z) := fun z hz => by
    have e : ΦA.symm (a z) = z :=
      (hAf z) ▸ ΦA.left_inv (hAs.symm ▸ hz)
    simp only [CA]
    rw [e, hAd]
  have hCS : ∀ p ∈ PS, CS (σ p) = differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) σ p ((1 : ℝ), 0) :=
    fun p hp => by
    have e : ΦS.symm (σ p) = p :=
      (hSf p) ▸ ΦS.left_inv (hSs.symm ▸ hp)
    simp only [CS]
    rw [e, hSd]
  have hCV : ∀ v ∈ PV, CV (κ v) = differential (𝓡∂ 4) (𝓡 4) κ v (Z v) := fun v hv => by
    have e : ΦV.symm (κ v) = v :=
      (hVf v) ▸ ΦV.left_inv (hVs.symm ▸ hv)
    simp only [CV]
    rw [e, hVd]
  have hAmem : ∀ {x}, x ∈ ΦA.target → ∃ z ∈ O, a z = x := fun {x} hx =>
    ⟨_, hAs ▸ ΦA.map_target hx, (hAf _).symm.trans (ΦA.right_inv hx)⟩
  have hSmem : ∀ {x}, x ∈ ΦS.target → ∃ p ∈ PS, σ p = x := fun {x} hx =>
    ⟨_, hSs ▸ ΦS.map_target hx, (hSf _).symm.trans (ΦS.right_inv hx)⟩
  have hVmem : ∀ {x}, x ∈ ΦV.target → ∃ v ∈ PV, κ v = x := fun {x} hx =>
    ⟨_, hVs ▸ ΦV.map_target hx, (hVf _).symm.trans (ΦV.right_inv hx)⟩
  -- agreement
  have hAS : ∀ z ∈ O, ∀ p ∈ PS, a z = σ p → CA (a z) = CS (σ p) := fun z hz p hp he => by
    obtain ⟨s, y⟩ := p
    obtain ⟨w, hw, rfl⟩ := hO hz
    rw [ha] at he
    have he' : jW w = bicollar W V jW jV (s, y) := hk.injective he
    rcases lt_trichotomy s 0 with hs | hs | hs
    · rw [bicollar_of_nonpos hs.le] at he'
      obtain rfl := hglue.injective_left he'
      rw [hneg hp.1.1 hs.le] at hw
      rw [hCA _ hz, hCS _ hp]
      have hsm : (Manifold.halfLineMk (-s), y).1.1 0 = -s :=
        Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs.le)
      have hl := hj.isLocalDiffeomorphAt _ (hWint (w := W.outCollar (Manifold.halfLineMk (-s), y))
        (by rw [hneg hp.1.1 hs.le]; exact ⟨by linarith [hw.1], by linarith⟩))
      have hjo : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ W.outCollar)
          (Manifold.halfLineMk (-s), y) :=
        (hl.mdifferentiableAt (by simp)).comp _
          ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      set c₀ : ℝ → D := fun t => (j ∘ W.outCollar) (Manifold.halfLineMk (-t), y)
      rw [hout _ (by rw [hsm]; exact ⟨by linarith [hw.2], by linarith [hp.1.1]⟩),
        ← differential_collarCurve_neg hs hjo]
      have hc₀ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) c₀ s := by
        refine MDifferentiableAt.comp (g := j ∘ W.outCollar) s hjo ?_
        exact ((((Manifold.hasMFDerivWithinAt_halfLineMk (neg_nonneg.2 hs.le)).hasMFDerivAt
          (Ici_mem_nhds (neg_pos.2 hs))).comp s
            (hasFDerivAt_id s).neg.hasMFDerivAt).mdifferentiableAt
          ).prodMk mdifferentiableAt_const
      have hσd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) σ (s, y) :=
        (hσl _ hp).mdifferentiableAt (by simp)
      have h1 := ((hal _ hz).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hc₀.hasMFDerivAt
      have h2 := hσd.hasMFDerivAt.comp s
        ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const y s) :
          HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) s _)
      have hev : σ ∘ (fun t : ℝ => (t, y)) =ᶠ[𝓝 s] a ∘ c₀ := by
        filter_upwards [eventually_lt_nhds hs] with t ht
        simp only [σ, comp_apply, c₀, bicollar_of_nonpos ht.le, ha]
      exact (DFunLike.congr_fun (hasMFDerivAt_unique (h1.congr_of_eventuallyEq hev) h2) (1 : ℝ))
    · obtain rfl := hs
      rw [bicollar_of_nonpos le_rfl] at he'
      rw [hglue.injective_left he', hneg hp.1.1 le_rfl] at hw
      linarith [hw.2]
    · rw [bicollar_of_pos hs] at he'
      obtain ⟨y', h1, -⟩ := (hglue.eq_iff _ _).1 he'
      exact absurd ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, h1.symm⟩ (hnseam hw)
  have hAV : ∀ z ∈ O, ∀ v ∈ PV, a z ≠ κ v := fun z hz v hv he => by
    obtain ⟨w, hw, rfl⟩ := hO hz
    rw [ha] at he
    obtain ⟨y', h1, -⟩ := (hglue.eq_iff _ _).1 (hk.injective he)
    exact hnseam hw ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, h1.symm⟩
  have hSV : ∀ p ∈ PS, ∀ v ∈ PV, σ p = κ v → CS (σ p) = CV (κ v) := fun p hp v hv he => by
    obtain ⟨s, y⟩ := p
    have he' : bicollar W V jW jV (s, y) = jV v := hk.injective he
    rcases le_or_gt s 0 with hs | hs
    · rw [bicollar_of_nonpos hs] at he'
      obtain ⟨y', -, h2⟩ := (hglue.eq_iff _ _).1 he'
      exact absurd ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, h2.symm⟩ (hVseam hv)
    rw [bicollar_of_pos hs] at he'
    obtain rfl := hglue.injective_right he'
    rw [hCS _ hp, hCV _ hv]
    have hsm : (Manifold.halfLineMk s, y).1.1 0 = s := Manifold.halfLineCoord_mk_of_nonneg hs.le
    rw [hT.field_inCollar _ (by rw [hsm]; exact hp.1.2)]
    have hκd : MDifferentiableAt (𝓡∂ 4) (𝓡 4) κ (V.inCollar (Manifold.halfLineMk s, y)) :=
      (hκl _ hv).mdifferentiableAt (by simp)
    have hin : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) V.inCollar (Manifold.halfLineMk s, y) :=
      (V.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)
    rw [← differential_collarCurve hs hin]
    have h1 := hκd.hasMFDerivAt.comp s (MDifferentiableAt.comp (g := V.inCollar) s hin
      (((Manifold.hasMFDerivWithinAt_halfLineMk hs.le).hasMFDerivAt
          (Ici_mem_nhds hs)).mdifferentiableAt.prodMk mdifferentiableAt_const)).hasMFDerivAt
    have h2 := ((hσl _ hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const y s) :
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) s _)
    have hev : σ ∘ (fun t : ℝ => (t, y)) =ᶠ[𝓝 s]
        κ ∘ fun t => V.inCollar (Manifold.halfLineMk t, y) := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      simp only [σ, κ, comp_apply, bicollar_of_pos ht]
    exact (DFunLike.congr_fun (hasMFDerivAt_unique (h1.congr_of_eventuallyEq hev) h2) (1 : ℝ)).symm
  -- the rates
  have hrA : ∀ z ∈ O, differential (𝓡 4) 𝓘(ℝ, ℝ) q (a z) (CA (a z)) =
      deriv φ (g z) * differential (𝓡 4) 𝓘(ℝ, ℝ) g z (X z) := fun z hz => by
    rw [hCA z hz]
    refine differential_image ((hal z hz).mdifferentiableAt (by simp))
      (hqs.mdifferentiable (by simp) _) (hgs.mdifferentiable (by simp) _) (hφdiff _) ?_ _
    filter_upwards [hOo.mem_nhds hz] with y hy using haval y hy
  have hrV : ∀ v ∈ PV, differential (𝓡 4) 𝓘(ℝ, ℝ) q (κ v) (CV (κ v)) =
      deriv φ (FV.toFun v) * differential (𝓡∂ 4) 𝓘(ℝ, ℝ) FV.toFun v (Z v) := fun v hv => by
    rw [hCV v hv]
    have hd : deriv (fun t => φ t + 1 / 2) (FV.toFun v) = deriv φ (FV.toFun v) := deriv_add_const _
    rw [← hd]
    refine differential_image ((hκl v hv).mdifferentiableAt (by simp))
      (hqs.mdifferentiable (by simp) _) (FV.contMDiff_toFun.mdifferentiable (by simp) _)
      ((hφdiff _).add_const _) ?_ _
    filter_upwards [(hOQ (hVG hv)).comp_tendsto hglue.continuous_right.continuousAt] with u hu
    exact hu.trans (hGV u)
  have hrS : ∀ p ∈ PS, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) q (σ p) (CS (σ p)) := fun p hp => by
    obtain ⟨s, y⟩ := p
    rw [hCS _ hp]
    have hσd := ((hσl _ hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const y s) :
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) s _)
    have hqd := (hqs.mdifferentiable (by simp) (σ (s, y))).hasMFDerivAt.comp s hσd
    have hval : ∀ᶠ t in 𝓝 s, q (σ (t, y)) =
        if t ≤ 0 then φ (1 + t) else φ t + 1 / 2 := by
      have hc' : Continuous fun t : ℝ => (t, y) := continuous_id.prodMk continuous_const
      filter_upwards [(hc'.tendsto s).eventually (hSo.eventually_mem hp)] with t ht
      rw [← hGS ht]
      exact (hOQ (hSin ht)).eq_of_nhds
    have key : ∀ {ψ' : ℝ → ℝ}, DifferentiableAt ℝ ψ' s → (∀ᶠ t in 𝓝 s, q (σ (t, y)) = ψ' t) →
        differential (𝓡 4) 𝓘(ℝ, ℝ) q (σ (s, y))
          (differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) σ (s, y) ((1 : ℝ), 0)) = deriv ψ' s :=
      fun {ψ'} hd he => by
      have h3 := hd.hasDerivAt.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq he
      refine (DFunLike.congr_fun (hasMFDerivAt_unique hqd h3) (1 : ℝ)).trans ?_
      show (1 : ℝ) • deriv ψ' s = _
      rw [one_smul]
    rcases lt_trichotomy s 0 with hs | hs | hs
    · rw [key (ψ' := fun t => φ (1 + t))
        (((hφdiff _).hasDerivAt.comp_const_add 1 s).differentiableAt) (by
        filter_upwards [hval, eventually_lt_nhds hs] with t ht ht'
        rw [ht, if_pos ht'.le]), deriv_comp_const_add]
      exact hφd _
    · subst hs
      -- at the seam both readings have the same rate
      have hh : HasDerivWithinAt (fun t => q (σ (t, y))) (deriv φ 1) (Iic 0) 0 := by
        have h := ((hφdiff (1 + 0)).hasDerivAt.comp_const_add 1 0).hasDerivWithinAt (s := Iic 0)
        rw [add_zero] at h
        refine h.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds hval, self_mem_nhdsWithin] with t ht ht'
          rw [ht, if_pos (show t ≤ 0 from ht')]
        · rw [hval.self_of_nhds, if_pos le_rfl]
      have hq' : DifferentiableAt ℝ (fun t => q (σ (t, y))) 0 :=
        mdifferentiableAt_iff_differentiableAt.1 hqd.mdifferentiableAt
      rw [key hq' (Eventually.of_forall fun _ => rfl)]
      rw [(uniqueDiffWithinAt_Iic 0).eq_deriv _ hq'.hasDerivAt.hasDerivWithinAt hh]
      exact hφd _
    · rw [key ((hφdiff _).add_const _) (by
        filter_upwards [hval, eventually_gt_nhds hs] with t ht ht'
        rw [ht, if_neg (not_le.2 ht')]), deriv_add_const]
      exact hφd _
  -- the closed set
  set K : Set Q := k '' {u | G u ∈ Icc (φ b₁) (φ (3 / 4) + 1 / 2)}
  have hK : IsClosed K :=
    ((isClosed_Icc.preimage hGc).isCompact.image hk.continuous).isClosed
  let P : Fin 3 → Set Q := ![ΦA.target, ΦS.target, ΦV.target]
  let C : Fin 3 → Q → EuclideanSpace ℝ (Fin 4) := ![CA, CS, CV]
  have hKP : K ⊆ ⋃ i, P i := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hglue.exists_eq u with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · rw [mem_ofPred_eq, hGW] at hu
      have h1 : b < F w := hb₁.trans_le (hmono.le_iff_le.1 hu.1)
      rcases lt_or_ge (F w) (1 - b) with h2 | h2
      · refine mem_iUnion.2 ⟨0, ?_⟩
        show k (jW w) ∈ ΦA.target
        rw [← ha, ← hAf]
        exact ΦA.map_source (hAs.symm ▸ hj.eq_image ▸ ⟨w, ⟨h1, h2⟩, rfl⟩)
      · obtain ⟨⟨h, y⟩, hp, rfl⟩ := hW.exists_outCollar (x := w) (by linarith)
        refine mem_iUnion.2 ⟨1, ?_⟩
        show k _ ∈ ΦS.target
        have hh : h.1 0 = 1 - F (W.outCollar (h, y)) := hp
        have e : Manifold.halfLineMk (h.1 0) = h := Manifold.halfLineMk_coord h
        have hm : (-h.1 0, y) ∈ PS := ⟨⟨by linarith, by linarith [h.2, hT.height.pos]⟩, trivial⟩
        rw [show k (jW (W.outCollar (h, y))) = σ (-h.1 0, y) by
          simp only [σ, comp_apply, bicollar_of_nonpos (neg_nonpos.2 h.2),
            neg_neg, e],
          ← hSf]
        exact ΦS.map_source (hSs.symm ▸ hm)
    · rw [mem_ofPred_eq, hGV] at hu
      have h2 : FV.toFun v ≤ 3 / 4 := hmono.le_iff_le.1 (by linarith [hu.2])
      rcases (hT.height.mem_unitInterval v).1.lt_or_eq with h0 | h0
      · refine mem_iUnion.2 ⟨2, ?_⟩
        show k (jV v) ∈ ΦV.target
        rw [show k (jV v) = κ v from rfl, ← hVf]
        exact ΦV.map_source (hVs.symm ▸ ⟨h0, h2.trans_lt (by norm_num)⟩)
      · obtain ⟨⟨h, y⟩, hp, rfl⟩ := hT.height.exists_inCollar (x := v)
          (h0 ▸ hT.height.pos)
        have hh : h.1 0 = 0 := hp.trans h0.symm
        have e : h = Manifold.halfLineMk 0 := by rw [← hh]; exact (Manifold.halfLineMk_coord h).symm
        refine mem_iUnion.2 ⟨1, ?_⟩
        show k _ ∈ ΦS.target
        have hm : ((0 : ℝ), y) ∈ PS := ⟨⟨by linarith, hT.height.pos⟩, trivial⟩
        rw [show k (jV (V.inCollar (h, y))) = σ (0, y) by
          simp only [σ, comp_apply, bicollar_of_nonpos le_rfl, neg_zero, e]
          exact congrArg k ((hglue.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm, ← hSf]
        exact ΦS.map_source (hSs.symm ▸ hm)
  obtain ⟨Y, S, hY, hS, hKS, hYC⟩ := exists_isPseudoGradient_pieces hY₀ (P := P) (C := C)
    (fun i => by
      fin_cases i
      exacts [ΦA.open_target, ΦS.open_target, ΦV.open_target])
    (fun i => by
      fin_cases i
      · exact contMDiffOn_image_field ΦA (hX.contMDiff_field.contMDiffOn)
      · refine contMDiffOn_image_field ΦS (v := fun _ => ((1 : ℝ), 0)) ?_
        have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
            fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
          contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
        exact (contMDiff_equivTangentBundleProd_symm.comp ((h0.comp contMDiff_fst).prodMk
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := N.carrier))).comp
            contMDiff_snd)) :).contMDiffOn
      · exact contMDiffOn_image_field ΦV (hT.contMDiff_field.contMDiffOn))
    (fun i l x hi hl => by
      fin_cases i <;> fin_cases l <;> try rfl
      · obtain ⟨z, hz, rfl⟩ := hAmem hi
        obtain ⟨p, hp, e⟩ := hSmem hl
        exact (hAS z hz p hp e.symm).trans (congrArg CS e)
      · obtain ⟨z, hz, rfl⟩ := hAmem hi
        obtain ⟨v, hv, e⟩ := hVmem hl
        exact absurd e.symm (hAV z hz v hv)
      · obtain ⟨z, hz, rfl⟩ := hAmem hl
        obtain ⟨p, hp, e⟩ := hSmem hi
        exact ((hAS z hz p hp e.symm).trans (congrArg CS e)).symm
      · obtain ⟨p, hp, rfl⟩ := hSmem hi
        obtain ⟨v, hv, e⟩ := hVmem hl
        exact (hSV p hp v hv e.symm).trans (congrArg CV e)
      · obtain ⟨z, hz, rfl⟩ := hAmem hl
        obtain ⟨v, hv, e⟩ := hVmem hi
        exact absurd e.symm (hAV z hz v hv)
      · obtain ⟨p, hp, rfl⟩ := hSmem hl
        obtain ⟨v, hv, e⟩ := hVmem hi
        exact ((hSV p hp v hv e.symm).trans (congrArg CV e)).symm)
    (fun i x hi hc => by
      have hd : ∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ) q x v = 0 := fun v => by
        show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) q x v = 0
        rw [hc.2]; rfl
      fin_cases i
      · obtain ⟨z, hz, rfl⟩ := hAmem hi
        show CA (a z) = 0
        rw [hCA z hz]
        have hz0 : Canon.IsCriticalPoint (𝓡 4) g z := by_contra fun h => by
          have h1 := mul_pos (hφd (g z)) (hX.pos z h)
          rw [← hrA z hz, hd] at h1
          exact lt_irrefl _ h1
        rw [hX.eq_zero z hz0]
        exact map_zero _
      · obtain ⟨p, hp, rfl⟩ := hSmem hi
        exact absurd (hd _) (hrS p hp).ne'
      · obtain ⟨v, hv, rfl⟩ := hVmem hi
        show CV (κ v) = 0
        rw [hCV v hv]
        have hv0 : v = e 0 := by_contra fun h => by
          have h1 := mul_pos (hφd (FV.toFun v)) (hT.rate_pos v h)
          rw [← hrV v hv, hd] at h1
          exact lt_irrefl _ h1
        have hZ0 := hT.field_coord 0 (Metric.mem_ball_self hT.radius_pos)
        simp at hZ0
        rw [hv0, hZ0]
        exact (congrArg _ (map_zero _)).trans (map_zero _))
    (fun i x hi hc => by
      fin_cases i
      · obtain ⟨z, hz, rfl⟩ := hAmem hi
        show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) q (a z) (CA (a z))
        rw [hrA z hz]
        refine mul_pos (hφd _) (hX.pos z fun h => hc ⟨hqs.mdifferentiable (by simp) _, ?_⟩)
        ext v
        obtain ⟨u₀, hu₀⟩ :=
          ((hal z hz).mfderivToContinuousLinearEquiv (by simp)).surjective v
        have hu : differential (𝓡 4) (𝓡 4) a z u₀ = v := (DFunLike.congr_fun
          (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hal z hz) (by simp))
          u₀).symm.trans hu₀
        rw [← hu]
        refine (differential_image ((hal z hz).mdifferentiableAt (by simp))
          (hqs.mdifferentiable (by simp) _) (hgs.mdifferentiable (by simp) _) (hφdiff _)
          (by filter_upwards [hOo.mem_nhds hz] with y hy using haval y hy) u₀).trans ?_
        rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) g z = 0 from h.2]
        exact mul_zero _
      · obtain ⟨p, hp, rfl⟩ := hSmem hi
        exact hrS p hp
      · obtain ⟨v, hv, rfl⟩ := hVmem hi
        show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) q (κ v) (CV (κ v))
        rw [hrV v hv]
        refine mul_pos (hφd _) (hT.rate_pos v fun h => hc ⟨hqs.mdifferentiable (by simp) _, ?_⟩)
        ext u
        obtain ⟨u₀, hu₀⟩ :=
          ((hκl v hv).mfderivToContinuousLinearEquiv (by simp)).surjective u
        have hu : differential (𝓡∂ 4) (𝓡 4) κ v u₀ = u := (DFunLike.congr_fun
          (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hκl v hv) (by simp))
          u₀).symm.trans hu₀
        rw [← hu]
        refine (differential_image (φ := fun t => φ t + 1 / 2)
          ((hκl v hv).mdifferentiableAt (by simp))
          (hqs.mdifferentiable (by simp) _) (FV.contMDiff_toFun.mdifferentiable (by simp) _)
          ((hφdiff _).add_const _) (by
            filter_upwards [(hOQ (hVG hv)).comp_tendsto hglue.continuous_right.continuousAt]
              with u hu
            exact hu.trans (hGV u)) u₀).trans ?_
        rw [show differential (𝓡∂ 4) 𝓘(ℝ, ℝ) FV.toFun v = 0 from
          ((hT.isCriticalPoint_iff v).2 h).2]
        simp only [deriv_add_const]
        exact mul_zero _)
    hK hKP
  refine ⟨Y, S, hY, hS, fun u h1 h2 => hKS ⟨u, ⟨h1, h2⟩, rfl⟩, fun z hz hzS => ?_,
    fun s y hs hS' => ?_, fun v hv hS' => ?_⟩
  · rw [hYC 0 _ hzS (show a z ∈ ΦA.target by rw [← hAf]; exact ΦA.map_source (hAs.symm ▸ hz))]
    exact hCA z hz
  · have hm : (s, y) ∈ PS := ⟨hs, trivial⟩
    rw [show k (bicollar W V jW jV (s, y)) = σ (s, y) from rfl] at hS' ⊢
    rw [hYC 1 _ hS' (show σ (s, y) ∈ ΦS.target by rw [← hSf]; exact ΦS.map_source (hSs.symm ▸ hm))]
    exact hCS _ hm
  · rw [show k (jV v) = κ v from rfl] at hS' ⊢
    rw [hYC 2 _ hS' (show κ v ∈ ΦV.target by rw [← hVf]; exact ΦV.map_source (hVs.symm ▸ hv))]
    exact hCV _ hv

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
