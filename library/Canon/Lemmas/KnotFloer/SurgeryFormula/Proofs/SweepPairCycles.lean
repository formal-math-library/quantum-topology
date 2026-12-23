/-
The cycles of the pairs of the first two steps of a sweep.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.BandPairTopCycles
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SweepPurity
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SweepRow

/-!
# The cycles of the first two steps of a sweep

The cores, the dipped family and the pushed family are graphs in the bands, carried by the push,
and those of one pair cross twice in every band.  A point of the row of the height a quarter is
off these bands once they are squeezed between the heights `-1/2` and `1/4`.  So at such a point
the tuple through the tops of the tunnels and the crossing where the difference rises is a cycle
of the twisted sums, and the pair has the periodic classes of the meridian there.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.holdsForGenericPath_cycle`: two graphs carried along.
* `KnotFloer.SurgeryFormula.holdsForGenericPath_cycle_dip`: the pair of the first step.
* `KnotFloer.SurgeryFormula.IsFingerPush.holdsForGenericPath_cycle_low`: that of the second.
* `KnotFloer.SurgeryFormula.HasMeridianClasses.of_isPreconnected`: classes at another point.
* `KnotFloer.SurgeryFormula.exists_isPreconnected_across`: the row continued across the strand.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Weighted HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsTwoCrossing wave periodic_wave contDiff_wave
  abs_wave_le topPoint topAngle waveArg)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

omit [RiemannSurface S] in
/-- **The periodic classes at another point** of the same region. -/
theorem HasMeridianClasses.of_isPreconnected [RiemannSurface S] [Nonempty S]
    {B C : Fin (t + 1) → Circle → S} (hB : IsCurveFamily B) (hC : IsCurveFamily C) {p p' : S}
    {T : Set S} {y : Gen B C} (h : HasMeridianClasses F B C p T y) {R : Set S}
    (hR : IsPreconnected R) (hRC : R ⊆ (circleSet B ∪ circleSet C)ᶜ) (hp : p ∈ R) (hp' : p' ∈ R) :
    HasMeridianClasses F B C p' T y := fun n => by
  obtain ⟨π', g, hg, hμ, hj, hT⟩ := h n
  have e : g p' = g p := eq_of_domain_component hB hC hg p (hRC hp) p'
    (hR.subset_connectedComponentIn hp hRC hp')
  exact ⟨π', g, hg, by rwa [e], hj, fun hle => hT fun q hq => e ▸ hle q hq⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- **A region continued across a strand** along a segment of a band. -/
theorem exists_isPreconnected_across {G : ℝ × ℝ → S} (hG : Continuous G) {y v : ℝ} (hv : 0 ≤ v)
    {z : S} {C R : Set S} (hR : IsPreconnected R) (hRC : R ⊆ Cᶜ) (hz : z ∈ R)
    (hleft : G (y, -v) ∈ R) (hacross : ∀ u : ℝ, |u| ≤ v → G (y, u) ∉ C) :
    ∃ R', IsPreconnected R' ∧ R' ⊆ Cᶜ ∧ z ∈ R' ∧ G (y, -v) ∈ R' ∧ G (y, v) ∈ R' := by
  refine ⟨R ∪ (fun u => G (y, u)) '' Icc (-v) v, hR.union _ hleft ⟨-v, ⟨le_rfl, by linarith⟩, rfl⟩
    (isPreconnected_Icc.image _ (hG.comp (continuous_const.prodMk continuous_id)).continuousOn),
    union_subset hRC ?_, Or.inl hz, Or.inl hleft, Or.inr ⟨v, ⟨by linarith, le_rfl⟩, rfl⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hacross u (abs_le.2 hu)

omit [RiemannSurface S] in
/-- The first zero of a twice crossing function is the only one in an interval short of the second
and within a period of it. -/
theorem eq_left_of_zero {φ : ℝ → ℝ} {a b l r x : ℝ} (hX : IsTwoCrossing φ a b)
    (hb : r ≤ b) (hx : x ∈ Ioo l r) (hx0 : φ x = 0) (hbl : b < l + 2 * π) : x = a := by
  rcases eq_or_ne x a with e | hne
  · exact e
  exfalso
  have hπ := Real.pi_gt_three
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hX.neg (x + 2 * π) ⟨by linarith [hx.1], by linarith⟩
    rw [hX.periodic x, hx0] at h
    exact lt_irrefl _ h
  · exact (hX.pos x ⟨hgt, hx.2.trans_le hb⟩).ne' hx0

variable [Nonempty S]

/-- **Two graphs that cross twice, carried along**: at a carried point of the row of the height a
quarter the tuple through the tops and the crossing where the difference rises is a cycle. -/
theorem IsMovePair.holdsForGenericPath_cycle {v v' : ℝ × ℝ} {γ γ' : Circle → S}
    (h : IsMovePair F v v' γ γ') (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hdet : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (hfix : ∀ x ∈ halfBands F, e x = x) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfp : Periodic f (2 * π)) (hgp : Periodic g (2 * π))
    (hfb : ∀ s, f s ∈ Ioo (-(1 / 2) : ℝ) (1 / 4)) (hgb : ∀ s, g s ∈ Ioo (-(1 / 2) : ℝ) (1 / 4))
    {a b : ℝ} (hX : IsTwoCrossing (fun s => g s - f s) a b)
    (hγ : γ = ⇑e ∘ graphCircle (F.band F.μ) f) (hγ' : γ' = ⇑e ∘ graphCircle (F.band F.μ) g)
    {p : S} {s₁ : ℝ} (hps : e (F.band F.μ (s₁, 1 / 4)) = p)
    (hp : p ∉ circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'))
    {θ : Gen (waveFamily F v γ) (waveFamily F v' γ')}
    (hθ : θ.1 = moveTuple F v v' (e (F.band F.μ (a, f a)))) {w : Fin 3 → S} (h0 : w 0 = p)
    {R : Set S} (hR : IsPreconnected R)
    (hRC : R ⊆ (circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'))ᶜ)
    (h1 : w 1 ∈ R) (h2 : w 2 ∈ R) (A : AnalyticData (h.diagram hp)) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ N m : ℕ, ∀ y,
        discSum (twistedValue N m) (waveFamily F v γ) (waveFamily F v' γ') w J θ y = 0 := by
  set sq : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, 3 / 8 * x.2 - 1 / 8)
  have hsq : ContDiff ℝ ∞ sq :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hsd : ∀ x, HasFDerivAt sq ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((3 / 8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := fun x =>
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul _).sub_const _)
  set B : Fin (t + 1) → ℝ × ℝ → S := fun j x => e (F.band j x) with hB
  have hBb : ∀ j, IsBand (B j) := fun j => isBand_diffeomorph_comp e (F.isBand j)
  have hBpos : ∀ j, Isotopy.IsPositiveAt (B j) 0 := fun j =>
    (F.transport e hdet).isPositiveAt_band j
  have hsq1 : ∀ x : ℝ × ℝ, |x.2| < 1 → (sq x).2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 4) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    constructor <;> simp only [sq] <;> linarith
  set G : Fin (t + 1) → ℝ × ℝ → S := update B F.μ (B F.μ ∘ sq)
  have hGμ : G F.μ = B F.μ ∘ sq := update_self ..
  have hGj : ∀ {j}, j ≠ F.μ → G j = B j := fun hj => update_of_ne hj ..
  have hGband : IsBand (G F.μ) := by
    rw [hGμ]
    refine ⟨(hBb F.μ).contMDiff.comp hsq.contMDiff, fun u s => ?_, fun x hx => ?_,
      fun x y hx hy he => ?_⟩
    · simp only [comp_apply, sq]
      exact (hBb F.μ).periodic _ _
    · obtain ⟨h₁, h₂⟩ := hsq1 x hx
      refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_ ((hBb F.μ).isLocalDiffeomorphAt (sq x)
        (abs_lt.2 ⟨by linarith, by linarith⟩))
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => hsq.contMDiff y) ?_
      rw [mfderiv_eq_fderiv, (hsd x).fderiv]
      show Bijective fun u : ℝ × ℝ => (u.1, 3 / 8 * u.2)
      exact bijective_iff_has_inverse.2 ⟨fun u : ℝ × ℝ => (u.1, 8 / 3 * u.2),
        fun u : ℝ × ℝ => Prod.ext rfl (by ring), fun u : ℝ × ℝ => Prod.ext rfl (by ring)⟩
    · obtain ⟨h₁, h₂⟩ := hsq1 x hx
      obtain ⟨h₃, h₄⟩ := hsq1 y hy
      obtain ⟨e₂, k, e₁⟩ := (hBb F.μ).injective (sq x) (sq y)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) he
      simp only [sq] at e₁ e₂
      exact ⟨by linarith, k, e₁⟩
  have hin : ∀ j (x : ℝ × ℝ), |x.2| < 1 → ∃ y : ℝ × ℝ, |y.2| < 1 ∧ G j x = e (F.band j y) ∧
      (j = F.μ → y.2 < 1 / 4) := fun j x hx => by
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨h₁, h₂⟩ := hsq1 x hx
      exact ⟨sq x, abs_lt.2 ⟨by linarith, by linarith⟩, by rw [hGμ]; rfl, fun _ => h₂⟩
    · exact ⟨x, hx, by rw [hGj hj], fun e' => absurd e' hj⟩
  have hfam : IsBandFamily (range (h.diagram hp).w) G := by
    refine ⟨fun j => ?_, fun i j x y hx hy he => ?_, fun j x hx => ?_⟩
    · rcases eq_or_ne j F.μ with rfl | hj
      exacts [hGband, hGj hj ▸ hBb j]
    · obtain ⟨x', hx', ex, -⟩ := hin i x hx
      obtain ⟨y', hy', ey, -⟩ := hin j y hy
      exact F.band_disjoint i j x' y' hx' hy' (e.injective (ex.symm.trans (he.trans ey)))
    · obtain ⟨x', hx', ex, hlt⟩ := hin j x hx
      rintro ⟨m, hm⟩
      have he : F.band j x' = F.band F.μ (s₁, 1 / 4) :=
        e.injective (ex.symm.trans (hm.symm.trans hps.symm))
      obtain rfl := F.band_disjoint j F.μ x' (s₁, 1 / 4) hx' (by norm_num) he
      exact (hlt rfl).ne
        ((F.isBand F.μ).injective x' (s₁, 1 / 4) hx' (by norm_num) he).1
  have hpos : ∀ j, Isotopy.IsPositiveAt (G j) 0 := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [hGμ]
      refine ((hBb F.μ).isPositiveAt_comp (hsd _).differentiableAt (by norm_num [sq]) ?_).2
        (hBpos _)
      rw [(hsd _).fderiv]
      norm_num
    · exact hGj hj ▸ hBpos j
  -- the heights in the squeezed band
  have hscale : ∀ {x : ℝ}, x ∈ Ioo (-(1 / 2) : ℝ) (1 / 4) → |8 / 3 * (x + 1 / 8)| < 1 :=
    fun hx => abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsv : |v.1| + |v.2| ≤ 1 / 2 := h.small.trans (by norm_num)
  have hsv' : |v'.1| + |v'.2| ≤ 1 / 2 := h.small'.trans (by norm_num)
  have hwave : ∀ {u : ℝ × ℝ} {j}, j ≠ F.μ → |u.1| + |u.2| ≤ 1 / 2 → ∀ s,
      F.band j (s, wave u s) = e (F.band j (s, wave u s)) := fun hj hu s =>
    (hfix _ (band_mem_halfBands hj ((abs_wave_le _ s).trans hu))).symm
  set height : ℝ × ℝ → (ℝ → ℝ) → Fin (t + 1) → ℝ → ℝ := fun u k =>
    update (fun _ => wave u) F.μ fun s => 8 / 3 * (k s + 1 / 8)
  have hμ : ∀ u k, height u k F.μ = fun s => 8 / 3 * (k s + 1 / 8) := fun _ _ => update_self ..
  have hne : ∀ {u k j}, j ≠ F.μ → height u k j = wave u := fun hj => update_of_ne hj ..
  have hspec : ∀ {u : ℝ × ℝ} {c : Circle → S} {k : ℝ → ℝ}, |u.1| + |u.2| ≤ 1 / 2 →
      ContDiff ℝ ∞ k → Periodic k (2 * π) → (∀ s, k s ∈ Ioo (-(1 / 2) : ℝ) (1 / 4)) →
      c = ⇑e ∘ graphCircle (F.band F.μ) k → ∀ j, ContDiff ℝ ∞ (height u k j) ∧
        Periodic (height u k j) (2 * π) ∧ (∀ s, |height u k j s| < 1) ∧
        range (waveFamily F u c j) = range fun s => G j (s, height u k j s) := by
    intro u c k hu hks hk hkb hc j
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [hμ]
      refine ⟨contDiff_const.mul (hks.add contDiff_const), fun s => by simp [hk s],
        fun s => hscale (hkb s), ?_⟩
      rw [waveFamily_self, hc, range_comp, range_graphCircle ((F.isBand F.μ).periodic_graph hk),
        ← range_comp]
      refine congrArg range (funext fun s => ?_)
      simp only [comp_apply, hGμ, hB, sq]
      ring_nf
    · rw [hne hj]
      refine ⟨contDiff_wave u, periodic_wave u,
        fun s => ((abs_wave_le u s).trans hu).trans_lt (by norm_num), ?_⟩
      rw [← Circle.exp_surjective.range_comp (waveFamily F u c j)]
      refine congrArg range (funext fun s => ?_)
      simp only [comp_apply, hGj hj, waveFamily_exp _ _ hj, hB]
      exact hwave hj hu s
  have hB₁ := hspec hsv hf hfp hfb hγ
  have hC₁ := hspec hsv' hg hgp hgb hγ'
  set a' : Fin (t + 1) → ℝ := update (fun _ => waveArg v v') F.μ a
  set b' : Fin (t + 1) → ℝ := update (fun _ => waveArg v v' + π) F.μ b
  have hab : ∀ j, IsTwoCrossing (fun s => height v' g j s - height v f j s) (a' j) (b' j) :=
    fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simp only [hμ, a', b', update_self]
      convert hX.const_mul (c := 8 / 3) (by norm_num) using 1
      funext s; ring
    · simp only [hne hj, a', b', update_of_ne hj]
      exact Isotopy.isTwoCrossing_wave h.ne
  refine holdsForGenericPath_cycle_of_graphs (D := h.diagram hp) rfl hfam hpos
    (fun j => (hB₁ j).1) (fun j => (hC₁ j).1) (fun j => (hB₁ j).2.1) (fun j => (hC₁ j).2.1)
    (fun j => (hB₁ j).2.2.1) (fun j => (hC₁ j).2.2.1) hab (fun j => (hB₁ j).2.2.2)
    (fun j => (hC₁ j).2.2.2) (θ := θ) ?_ (i₀ := (0 : Fin 1)) h0 hR hRC h1 h2 A
  refine hθ.trans (congrArg SymmetricProductSpace.mk (funext fun j => ?_))
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [update_self, hμ, a', hGμ, comp_apply, hB, sq]
    ring_nf
  · simp only [update_of_ne hj, hne hj, a', hGj hj, hB, topPoint, topAngle,
      if_pos (F.isPositiveAt_band j), add_zero]
    exact hwave hj hsv _

/-- **The cycle of the first step** at a point of the row. -/
theorem holdsForGenericPath_cycle_dip {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ < 1 / 8)
    (h : IsMovePair F 0 dipWave (F.core F.μ) (graphCircle (F.band F.μ) (dipHeight κ F.s₀)))
    {p : S} {s₁ : ℝ} (hps : F.band F.μ (s₁, 1 / 4) = p)
    (hp : p ∉ circleSet (waveFamily F 0 (F.core F.μ)) ∪ circleSet (dipFamily F κ))
    {Z : ℝ} (hZ : Z ∈ Ioo (8 / 5 : ℝ) 2) (hZ0 : dippedHeight κ Z = 0)
    {θ : Gen F.core (dipFamily F κ)}
    (hθ : θ.1 = moveTuple F 0 dipWave (F.band F.μ (F.s₀ + π + Z, 0))) {w : Fin 3 → S}
    (h0 : w 0 = p) {R : Set S} (hR : IsPreconnected R)
    (hRC : R ⊆ (circleSet F.core ∪ circleSet (dipFamily F κ))ᶜ) (h1 : w 1 ∈ R) (h2 : w 2 ∈ R)
    (A : AnalyticData (h.diagram hp)) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ N m : ℕ, ∀ y, discSum (twistedValue N m) F.core (dipFamily F κ) w J θ y = 0 := by
  obtain ⟨⟨hgs, hgp⟩, -⟩ := moveHeight_spec κ 0 F.s₀
  obtain ⟨Z₁, hZ₁, hX⟩ := exists_isTwoCrossing_dippedHeight hκ
  obtain rfl : Z = Z₁ := eq_left_of_zero hX (by linarith [hZ₁.2]) hZ hZ0
    (by linarith [hZ₁.1, Real.pi_gt_three])
  suffices ∀ B, B = waveFamily F 0 (F.core F.μ) → ∀ θ : Gen B (dipFamily F κ),
      θ.1 = moveTuple F 0 dipWave (F.band F.μ (F.s₀ + π + Z, 0)) →
      R ⊆ (circleSet B ∪ circleSet (dipFamily F κ))ᶜ →
      A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
        ∀ N m : ℕ, ∀ y, discSum (twistedValue N m) B (dipFamily F κ) w J θ y = 0 from
    this _ waveFamily_core.symm θ hθ hRC
  rintro _ rfl θ hθ hRC
  refine h.holdsForGenericPath_cycle (Diffeomorph.refl _ S ∞) (fun x => ?_) (fun _ _ => rfl)
    (f := fun _ => 0) contDiff_const hgs (fun _ => rfl) hgp (fun _ => by norm_num)
    (fun s => ?_) (a := Z + (F.s₀ + π)) (b := 4 - Z + (F.s₀ + π)) ?_ rfl rfl hps hp ?_ h0 hR hRC
    h1 h2 A
  · simp only [Diffeomorph.coe_refl, mfderiv_id]
    show (0 : ℝ) < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact one_pos
  · obtain ⟨h₁, h₂⟩ := (productHeight_mem (δ := 0) hκ le_rfl (s - (F.s₀ + π))).1
    exact ⟨show _ < dippedHeight κ _ by linarith, show dippedHeight κ _ < _ by linarith⟩
  · simp only [sub_zero]
    exact isTwoCrossing_comp_sub hX (F.s₀ + π)
  · rw [hθ, Diffeomorph.coe_refl, id, add_comm Z]

/-- **The cycle of the second step** at a point of the row that the push fixes. -/
theorem IsFingerPush.holdsForGenericPath_cycle_low {κ ν a₀ δ₀ : ℝ} {q : ℕ} {i : ℤ}
    {δ : Circle → S} {Z₀ : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z₀ G e) (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)
    (h : IsMovePair F dipWave lowWave (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (hdip : ∀ u, e (graphCircle (F.band F.μ) (dipHeight κ F.s₀) u) =
      graphCircle (F.band F.μ) (dipHeight κ F.s₀) u)
    {p : S} {s₁ : ℝ} (hps : F.band F.μ (s₁, 1 / 4) = p) (hpe : e p = p)
    (hp : p ∉ circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e))
    {Z : ℝ} (hZ : Z ∈ Ioo (1 / 2 : ℝ) (3 / 4))
    (hZ0 : loweredHeight κ ν Z = dippedHeight κ Z)
    {θ : Gen (dipFamily F κ) (pushedFamily F κ ν e)}
    (hθ : θ.1 = moveTuple F dipWave lowWave (F.band F.μ (F.s₀ + π + Z, -(1 / 8))))
    {w : Fin 3 → S} (h0 : w 0 = p) {R : Set S} (hR : IsPreconnected R)
    (hRC : R ⊆ (circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e))ᶜ) (h1 : w 1 ∈ R)
    (h2 : w 2 ∈ R) (A : AnalyticData (h.diagram hp)) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ N m : ℕ, ∀ y,
        discSum (twistedValue N m) (dipFamily F κ) (pushedFamily F κ ν e) w J θ y = 0 := by
  obtain ⟨⟨hfs, hfp⟩, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  obtain ⟨Z₁, hZ₁, hX⟩ := exists_isTwoCrossing_loweredHeight κ hν
  obtain rfl : Z = Z₁ := eq_left_of_zero hX (by linarith [hZ₁.2]) hZ
    (sub_eq_zero.2 hZ0) (by linarith [hZ₁.1, Real.pi_gt_three])
  have hm := fun s => productHeight_mem (δ := ν) hκ hν.le (s - (F.s₀ + π))
  have he : F.band F.μ (F.s₀ + π + Z, -(1 / 8)) =
      e (F.band F.μ (Z + (F.s₀ + π), dipHeight κ F.s₀ (Z + (F.s₀ + π)))) := by
    have h1 := hdip (Circle.exp (Z + (F.s₀ + π)))
    rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hfp)] at h1
    rw [h1, dipHeight, add_sub_cancel_right,
      (productHeight_of_le (κ := κ) (δ := ν) (u := Z) (by linarith [hZ.1])
        (by linarith [hZ.2])).1, add_comm Z]
  exact h.holdsForGenericPath_cycle e P.det_pos (fun x hx => P.apply_eq_self (Or.inl (Or.inr hx)))
    hfs hgs hfp hgp
    (fun s => ⟨show _ < dippedHeight κ _ by linarith [(hm s).1.1],
      show dippedHeight κ _ < _ by linarith [(hm s).1.2]⟩)
    (fun s => ⟨show _ < loweredHeight κ ν _ by linarith [(hm s).2.1],
      show loweredHeight κ ν _ < _ by linarith [(hm s).2.2]⟩)
    (isTwoCrossing_comp_sub hX (F.s₀ + π)) (funext fun u => (hdip u).symm) rfl
    (by rw [hps, hpe]) hp (hθ.trans (by rw [he])) h0 hR hRC h1 h2 A

end KnotFloer.SurgeryFormula

end
