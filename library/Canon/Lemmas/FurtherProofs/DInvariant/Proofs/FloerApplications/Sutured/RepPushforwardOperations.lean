import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.RepPushforward

/-!
# Operations on carried representatives

Carrying by a diffeomorphism commutes with gluing, keeps continuous families, carries the
passage between two frames to the same passage and sums with spheres to sums with spheres.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Sutured.pushRep_glue`: gluing.
* `FurtherProofs.DInvariant.FarFloer.Sutured.isContinuousFamily_pushRep`: continuous families.
* `FurtherProofs.DInvariant.FarFloer.Sutured.transport_reframe_pushRep`: borders in another frame.
* `FurtherProofs.DInvariant.FarFloer.Sutured.isSphereSum_pushRep`: sums with spheres.
-/

open Set Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Sutured

open _root_.HeegaardFloer HeegaardFloer.ModuliTransport _root_.HeegaardFloer.Conjugation
  FurtherProofs.DInvariant.HeegaardFloer.Conjugation _root_.FloerAnalysis SingularInstanton

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}

/-- A static representative stays static. -/
theorem isStaticBeyond_pushRep {r : StripRep d X} {R : ℝ} (h : r.IsStaticBeyond R) :
    (pushRep Φ r).IsStaticBeyond R := fun s t t' htt ht ht' => by
  obtain ⟨h1, h2, h3⟩ := h s t t' htt ht ht'
  exact ⟨congrArg Φ h1, by
    show (diffeoDeriv Φ (r.map (s, t))).comp (r.frame (s, t)) = _
    rw [h1, h2]
    rfl, h3⟩

/-- Carrying commutes with gluing. -/
theorem pushRep_glue (r r' : StripRep d X) (T : ℝ) :
    pushRep Φ (r.glue r' T) = (pushRep Φ r).glue (pushRep Φ r') T := by
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun p => ?_) rfl)) <;>
  · by_cases hp : p.2 ≤ 0 <;>
      simp only [pushRep, StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe, if_pos,
        if_neg, hp, not_false_eq_true]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Tα Tβ : Set X}
  {x y z : X} {φ : WhitneyClass Tα Tβ x y}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Static representatives that meet with one frame have carried frames that meet. -/
theorem frame_pushRep_seam {φ' : WhitneyClass Tα Tβ y z} {r r' : StripRep d X} {R : ℝ}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (pushRep Φ r).frame (s, |R|) = (pushRep Φ r').frame (s, -|R|) := by
  show (diffeoDeriv Φ (r.map (s, |R|))).comp (r.frame (s, |R|)) =
    (diffeoDeriv Φ (r'.map (s, -|R|))).comp (r'.frame (s, -|R|))
  rw [(FloerAnalysis.Orientation.eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).1,
    hseam s hs]

/-- The carried family settles down uniformly at an end. -/
theorem hasUniformEnd_pushRep {r : ℝ → StripRep d X} (hc : StripRep.IsContinuousFamily r x y)
    {σ : ℤˣ} (hu : StripRep.HasUniformEnd r z σ)
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) :
    StripRep.HasUniformEnd (fun τ => pushRep Φ (r τ)) (Φ z) σ := by
  obtain ⟨l, hl, -, hlim⟩ := FloerAnalysis.Orientation.exists_frame_end hc hu he
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set G := chartMap (E := Fin d → ℂ) Φ z (Φ z)
  set D := chartMapDomain (E := Fin d → ℂ) Φ z (Φ z)
  have hcD : e z ∈ D := by
    refine ⟨e.map_source (mem_extChartAt_source z), ?_⟩
    show Φ (e.symm (e z)) ∈ (chartAt (Fin d → ℂ) (Φ z)).source
    rw [e.left_inv (mem_extChartAt_source z)]
    exact mem_chart_source _ _
  have hDo : IsOpen D := isOpen_chartMapDomain Φ.continuous z (Φ z)
  have hGc : ContDiffOn ℝ ∞ G D := contDiffOn_chartMap Φ.contMDiff z (Φ z)
  have hG : ContinuousAt G (e z) := hGc.continuousOn.continuousAt (hDo.mem_nhds hcD)
  have hDG : ContinuousAt (fderiv ℝ G) (e z) :=
    ((hGc.fderiv_of_isOpen hDo (m := ∞) le_rfl).continuousOn).continuousAt (hDo.mem_nhds hcD)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hl
  set K : ℝ := max B 0 + ‖fderiv ℝ G (e z)‖ + 2 with hK
  have hK0 : 0 < K := by positivity
  intro ε hε
  set η : ℝ := min 1 (ε / (16 * K))
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨ρ₁, hρ₁, hGρ⟩ := Metric.continuousAt_iff.1 hG (ε / 4) (by positivity)
  obtain ⟨ρ₂, hρ₂, hDρ⟩ := Metric.continuousAt_iff.1 hDG η hη
  obtain ⟨ρ₃, hρ₃, hDball⟩ := Metric.mem_nhds_iff.1 (hDo.mem_nhds hcD)
  set ρ := min ρ₁ (min ρ₂ ρ₃)
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  obtain ⟨R₀, hR₀⟩ := hlim (min (ρ / 2) η) (lt_min (half_pos hρ) hη)
  obtain ⟨R₁, hR₁⟩ := hu ε hε
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ ((r τ).map p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)).source ∧
      ‖extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ ((r τ).map p)) - G (e z)‖ < ε / 4 ∧
      ‖(pushRep Φ (r τ)).frameInChart (Φ z) p - (fderiv ℝ G (e z)).comp (l (τ, p.1))‖ <
        ε / 4 := by
    intro τ hτ p hp hpR
    obtain ⟨hsrc, hmap, hfr⟩ := hR₀ τ hτ p hp hpR
    set w := e ((r τ).map p)
    have hw : dist w (e z) < ρ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hmap.trans (min_le_left _ _)) (half_lt_self hρ)
    have hwD : w ∈ D := hDball (Metric.mem_ball.2
      (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    have hsrc' : Φ ((r τ).map p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)).source := by
      have h1 : Φ (e.symm w) ∈ (chartAt (Fin d → ℂ) (Φ z)).source := hwD.2
      rwa [e.left_inv hsrc, ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at h1
    refine ⟨hsrc', ?_, ?_⟩
    · rw [← dist_eq_norm,
        show extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ ((r τ).map p)) = G w by
          show _ = extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ (e.symm w))
          rw [e.left_inv hsrc]]
      exact hGρ (hw.trans_le (min_le_left _ _))
    · have hF : (pushRep Φ (r τ)).frameInChart (Φ z) p =
          (fderiv ℝ G w).comp ((r τ).frameInChart z p) :=
        ContinuousLinearMap.ext fun v => (fderiv_chartMap_extChartAt Φ.contMDiff hsrc hsrc' _).symm
      have hA : ‖fderiv ℝ G w - fderiv ℝ G (e z)‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hDρ (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
      have hF' : ‖(r τ).frameInChart z p - l (τ, p.1)‖ ≤ η := hfr.trans (min_le_right _ _)
      have hFb : ‖(r τ).frameInChart z p‖ ≤ K := by
        refine (norm_le_norm_add_norm_sub' _ (l (τ, p.1))).trans ?_
        have := hB (τ, p.1) ⟨hτ, hp.1⟩
        have := norm_nonneg (fderiv ℝ G (e z))
        linarith [le_max_left B 0, min_le_left (1 : ℝ) (ε / (16 * K))]
      rw [hF, show (fderiv ℝ G w).comp ((r τ).frameInChart z p) -
          (fderiv ℝ G (e z)).comp (l (τ, p.1)) =
            (fderiv ℝ G w - fderiv ℝ G (e z)).comp ((r τ).frameInChart z p) +
              (fderiv ℝ G (e z)).comp ((r τ).frameInChart z p - l (τ, p.1)) by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
        abel]
      refine (norm_add_le _ _).trans_lt ?_
      have hGK : ‖fderiv ℝ G (e z)‖ ≤ K := by linarith [le_max_right B 0]
      have h1 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ G w - fderiv ℝ G (e z))
        ((r τ).frameInChart z p)).trans (mul_le_mul hA hFb (norm_nonneg _) hη.le)
      have h2 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ G (e z))
        ((r τ).frameInChart z p - l (τ, p.1))).trans
          (mul_le_mul hGK hF' (norm_nonneg _) hK0.le)
      have hηK : η * K ≤ ε / 16 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hK0.le).trans_eq ?_
        field_simp
      linarith [mul_comm η K]
  refine ⟨max R₀ R₁, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpt τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht)
  obtain ⟨-, h2', h3'⟩ := hpt τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht')
  obtain ⟨-, -, -, h4⟩ := hR₁ τ hτ s hs t t' ((le_max_right _ _).trans ht)
    ((le_max_right _ _).trans ht')
  refine ⟨h1, ?_, ?_, h4⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (G (e z)) _).trans_lt ?_
    rw [norm_sub_rev (G (e z))]
    show ‖extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ ((r τ).map (s, t))) - G (e z)‖ +
      ‖extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ ((r τ).map (s, t'))) - G (e z)‖ < ε
    linarith
  · refine (norm_sub_le_norm_sub_add_norm_sub _ ((fderiv ℝ G (e z)).comp (l (τ, s))) _).trans_lt ?_
    rw [norm_sub_rev ((fderiv ℝ G (e z)).comp (l (τ, s)))]
    linarith

/-- **Continuous families are carried to continuous families.** -/
theorem isContinuousFamily_pushRep {r : ℝ → StripRep d X}
    (hc : StripRep.IsContinuousFamily r x y) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) :
    StripRep.IsContinuousFamily (fun τ => pushRep Φ (r τ)) (Φ x) (Φ y) :=
  ⟨(Φ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).continuous.comp_continuousOn hc.1, hc.2.1,
    hasUniformEnd_pushRep hc hc.2.2.1 fun τ hτ => (hr τ hτ).2.2.2.2.2.1,
    hasUniformEnd_pushRep hc hc.2.2.2 fun τ hτ => (hr τ hτ).2.2.2.2.2.2⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The passage between the carried frames is the passage between the frames, where the maps
agree. -/
theorem reframe_pushRep {r r' : StripRep d X} {c : ℝ} {p : ℝ × ℝ}
    (h : r'.map p = r.map (p.1, p.2 - c)) (ξ : ℝ × ℝ → Fin d → ℂ) :
    (pushRep Φ r).reframe (pushRep Φ r') c ξ p = r.reframe r' c ξ p := by
  show r'.coframe p (diffeoDeriv Φ.symm (Φ (r'.map p))
    (diffeoDeriv Φ (r.map (p.1, p.2 - c)) (r.frame (p.1, p.2 - c) (ξ (p.1, p.2 - c))))) = _
  rw [h, diffeoDeriv_symm_diffeoDeriv]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The passage between frames keeps being zero off the strip. -/
theorem reframe_eq_zero_of_notMem {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    (r r' : StripRep d Y) (c : ℝ) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ p ∉ strip, ξ p = 0)
    {p : ℝ × ℝ} (hp : p ∉ strip) : r.reframe r' c ξ p = 0 := by
  show r'.coframe p (r.frame _ (ξ (p.1, p.2 - c))) = 0
  rw [hξ (p.1, p.2 - c) fun h => hp ⟨h.1, mem_univ _⟩, map_zero, map_zero]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- **A framing written in another frame is the same for carried representatives.** -/
theorem transport_reframe_pushRep {r : StripRep d X} {q : StripRep d X × ℝ}
    (hq : ∀ p ∈ strip, q.1.map p = r.map (p.1, p.2 - q.2)) {b : StripBorder d}
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    b.transport (r.reframe q.1 q.2) (q.1.reframe r (-q.2)) =
      b.transport ((pushRep Φ r).reframe (pushRep Φ q.1) q.2)
        ((pushRep Φ q.1).reframe (pushRep Φ r) (-q.2)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  have hψ : (fun j => r.reframe q.1 q.2 (ψ j)) =
      fun j => (pushRep Φ r).reframe (pushRep Φ q.1) q.2 (ψ j) := by
    refine funext fun j => funext fun p => ?_
    by_cases hp : p ∈ strip
    · exact (reframe_pushRep (hq p hp) _).symm
    · exact (reframe_eq_zero_of_notMem r q.1 q.2 (hb.1 j).1 hp).trans
        (reframe_eq_zero_of_notMem (pushRep Φ r) (pushRep Φ q.1) q.2 (hb.1 j).1 hp).symm
  have hQ : (fun u => Q (q.1.reframe r (-q.2) u)) =
      fun u => Q ((pushRep Φ q.1).reframe (pushRep Φ r) (-q.2) u) := by
    refine funext fun u => funext fun i => ?_
    obtain ⟨p, ℓ, hp, heq⟩ := hb.2.1 i
    have h : ∀ w, Q w i = ℓ (w p) := congrFun heq
    rw [h, h, reframe_pushRep]
    rw [hq (p.1, p.2 - -q.2) ⟨hp.1, mem_univ _⟩]
    simp
  show (⟨m, n, fun j => r.reframe q.1 q.2 (ψ j), fun u => Q (q.1.reframe r (-q.2) u), M⟩ :
    StripBorder d) = ⟨m, n, fun j => (pushRep Φ r).reframe (pushRep Φ q.1) q.2 (ψ j),
      fun u => Q ((pushRep Φ q.1).reframe (pushRep Φ r) (-q.2) u), M⟩
  rw [hψ, hQ]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- A map with a sphere attached, carried. -/
theorem attachSphere_comp (u : ℝ × ℝ → X) (S : OnePoint ℂ → X) (c : ℝ × ℝ) (ρ : ℝ)
    (q : ℝ × ℝ) :
    StripRep.attachSphere (Φ ∘ u) (Φ ∘ S) c ρ q = Φ (StripRep.attachSphere u S c ρ q) := by
  simp only [StripRep.attachSphere, Function.comp_apply, apply_ite Φ]

/-- The carried frame is smooth and invertible when the frame is. -/
theorem isFramed_pushRep {r : StripRep d X} (h : r.IsFramed) : (pushRep Φ r).IsFramed := by
  refine ⟨fun q hq => ?_,
    (Φ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn h.2⟩
  obtain ⟨h1, h2⟩ := h.1 q hq
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
  · show diffeoDeriv Φ _ (r.frame q (r.coframe q (diffeoDeriv Φ.symm _ v))) = v
    rw [show r.frame q (r.coframe q (diffeoDeriv Φ.symm (Φ (r.map q)) v)) = _ from
      DFunLike.congr_fun h1 _]
    exact diffeoDeriv_diffeoDeriv_symm Φ _ v
  · show r.coframe q (diffeoDeriv Φ.symm _ (diffeoDeriv Φ _ (r.frame q v))) = v
    rw [diffeoDeriv_symm_diffeoDeriv]
    exact DFunLike.congr_fun h2 v

/-- **A sum with spheres is carried to a sum with spheres.** -/
theorem isSphereSum_pushRep {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (h : Intertwines Φ J J') {r r' : StripRep d X}
    {n : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (hS : r.IsSphereSum J r' M p v) :
    (pushRep Φ r).IsSphereSum J' (pushRep Φ r') M p v := by
  have hcoef : ∀ (r₀ : StripRep d X) (q : ℝ × ℝ) (w : Fin d → ℂ),
      (pushRep Φ r₀).coframe q (J' q.1 ((pushRep Φ r₀).map q) ((pushRep Φ r₀).frame q w)) =
        r₀.coframe q (J q.1 (r₀.map q) (r₀.frame q w)) := by
    intro r₀ q w
    show r₀.coframe q (diffeoDeriv Φ.symm (Φ (r₀.map q)) (J' q.1 (Φ (r₀.map q))
      (diffeoDeriv Φ (r₀.map q) (r₀.frame q w)))) = _
    have h1 := h q.1 (r₀.map q) (r₀.frame q w)
    unfold diffeoDeriv
    erw [← h1]
    erw [diffeoDeriv_symm_diffeoDeriv Φ (r₀.map q)]
  refine {
    almostComplex := fun s hs m' w' => ?_
    isFramed := ⟨isFramed_pushRep hS.isFramed.1, isFramed_pushRep hS.isFramed.2⟩
    exists_sphere := ?_
    injective := hS.injective
    contDiffOn := hS.contDiffOn
    map_complexStructure := fun q hq w => by
      rw [hcoef, hcoef]
      exact hS.map_complexStructure q hq w
    bijective := hS.bijective
    surjective := hS.surjective
    eq_zero_iff := hS.eq_zero_iff
    simpleZero := hS.simpleZero
    apply_complexStructure := fun k w => by
      rw [hcoef]
      exact hS.apply_complexStructure k w
    operator_comp := fun ξ hξ => by
      rw [operator_pushRep h, operator_pushRep h]
      exact hS.operator_comp ξ hξ }
  · obtain ⟨m, rfl⟩ := Φ.surjective m'
    obtain ⟨w, rfl⟩ := mfderiv_surjective Φ m w'
    show J' s (Φ m) (J' s (Φ m) _) = _
    rw [← h s m w, ← h, show J s m (J s m w) = -w from hS.almostComplex s hs m w, map_neg]
    rfl
  · obtain ⟨S, c, ρ, ⟨hρ, hin, hinf, H, hH, hH'⟩, hp, hout⟩ := hS.exists_sphere
    refine ⟨(Φ.toHomeomorph : C(X, X')).comp S, c, ρ, ⟨hρ, hin, congrArg Φ hinf,
      fun τ q => Φ (H τ q), Φ.continuous.comp_continuousOn hH, fun q hq => ?_⟩, hp,
      fun q hq hd => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := hH' q hq
      exact ⟨(congrArg Φ h0).trans (attachSphere_comp _ _ c ρ q).symm, congrArg Φ h1,
        fun hd τ hτ => congrArg Φ (h2 hd τ hτ)⟩
    · obtain ⟨h1, h2⟩ := hout q hq hd
      refine ⟨congrArg Φ h1, ?_⟩
      rw [h2]
      refine ContinuousLinearMap.ext fun w => ?_
      show r'.coframe q (r.frame q w) = r'.coframe q (diffeoDeriv Φ.symm (Φ (r'.map q))
        (diffeoDeriv Φ (r.map q) (r.frame q w)))
      rw [h1, diffeoDeriv_symm_diffeoDeriv]

end FurtherProofs.DInvariant.FarFloer.Sutured
