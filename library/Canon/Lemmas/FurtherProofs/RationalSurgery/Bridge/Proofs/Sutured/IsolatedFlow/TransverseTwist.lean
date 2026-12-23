/-
A field twisted so that traces on a hypersurface flow out across finitely many curves.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twist
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.HitPieces

/-!
# Traces flowed across curves

A twist of a field in a thin slab just past a hypersurface makes the orbits from traces on it meet
finitely many given curves only off the exceptional points of the traces, and transversally: a
chart about the foot of such an orbit has the hypersurface as a coordinate plane, with the trace
in one of its lines and the curve flowed back in the other.  Outside the slab the field is
unchanged, and a
function that increased along it near the traces still does.  Points of the hypersurface move as
little as wanted, so that no new hit appears where the old orbits miss the curves with a margin.

## Main results

* `Canon.Sutured.exists_transverseTwist`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Z : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N} {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The inverse stages of an isotopy form one. -/
theorem IsEdgeIsotopy.symm {L : Set N} {Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : IsEdgeIsotopy h L Φ) : IsEdgeIsotopy h L fun t => (Φ t).symm where
  contMDiff := hΦ.contMDiff_symm
  contMDiff_symm := hΦ.contMDiff
  zero y := by
    conv_lhs => rw [← hΦ.zero y]
    exact (Φ 0).symm_apply_apply y
  height_eq t y := by
    conv_rhs => rw [← (Φ t).apply_symm_apply y, hΦ.height_eq]
  fix t y hy := hΦ.symm_fix t hy

/-- Near a compact part of a hypersurface from which the orbits stay below it up to the time `τ`
and leave it downwards, they do so, for some positive time at least. -/
theorem exists_open_forall_neg (hψ : IsFlowOf ψ Z)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {T : Set N} (hT : IsCompact T)
    (hTr : ∀ y ∈ T, rateAlong Z h y < 0) {τ : ℝ}
    (hout : ∀ y ∈ T, ∀ t ∈ Ioc 0 τ, h (ψ t y) < 0) :
    ∃ (η : ℝ) (U : Set N), 0 < η ∧ IsOpen U ∧ T ⊆ U ∧
      ∀ z ∈ U, h z = 0 → ∀ t ∈ Ioc 0 (max τ η), h (ψ t z) < 0 := by
  set R := {x | rateAlong Z h x < 0}
  have hRo : IsOpen R := isOpen_lt (contMDiff_rateAlong hh hZ).continuous continuous_const
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_mem (τ := fun q : ℝ × N => ψ q.1 q.2) hψ.continuous hT hRo
      (v₀ := (0 : ℝ)) fun x hx => by simpa [hψ.map_zero, R] using hTr x hx)
  set η := η₀ / 2
  have hη : 0 < η := by positivity
  have hopen : ∀ (I : Set ℝ), IsCompact I → ∀ V : Set N, IsOpen V →
      IsOpen {z | ∀ t ∈ I, ψ t z ∈ V} := fun I hI V hV => isOpen_iff_mem_nhds.2 fun z hz =>
    eventually_forall_mem (τ := fun q : N × ℝ => ψ q.2 q.1)
      (hψ.continuous.comp continuous_swap) hI hV hz
  set U := {z | ∀ t ∈ Icc 0 η, ψ t z ∈ R} ∩ {z | ∀ t ∈ Icc η τ, ψ t z ∈ {x | h x < 0}}
  refine ⟨η, U, hη, (hopen _ isCompact_Icc _ hRo).inter (hopen _ isCompact_Icc _
    (isOpen_lt hh.continuous continuous_const)), fun y hy => ⟨fun t ht => ?_, fun t ht =>
      hout y hy t ⟨hη.trans_le ht.1, ht.2⟩⟩, fun z hz hz0 t ht => ?_⟩
  · refine hball ?_ y hy
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have h2 : t ≤ η₀ / 2 := ht.2
    linarith
  rcases le_or_gt t η with hle | hgt
  swap
  · exact hz.2 t ⟨hgt.le, (le_max_iff.1 ht.2).resolve_right (not_le.2 hgt)⟩
  have hd : ∀ r, HasDerivAt (fun r => h (ψ r z)) (rateAlong Z h (ψ r z)) r := fun r =>
    hψ.hasDerivAt_comp (hh.mdifferentiable (by simp)) z r
  have hanti : StrictAntiOn (fun r => h (ψ r z)) (Icc 0 t) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r hr => by
        rw [interior_Icc] at hr
        rw [(hd r).deriv]
        exact hz.1 r ⟨hr.1.le, hr.2.le.trans hle⟩
  simpa [hψ.map_zero, hz0] using
    hanti (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1

variable [T2Space N] [CompactSpace N]

/-- **Traces flowed across curves.**  A field for which `H` increases near traces on `h = 0`
changes in a compact subset of a given neighbourhood, reached inside it from `h = 0` and below,
to one for which `H` still increases there.  The orbits from the traces stay below up to the time
`τ` and meet the curves by then only away from the exceptional points and transversally.  An
orbit from any other point of `h = 0` is from half that time on the old one of a `D`-close point,
and meets a curve only where that one did. -/
theorem exists_transverseTwist (o : Manifold.Orientation (𝓡 3) N) (hψ : IsFlowOf ψ Z)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {s H : N → ℝ} (hs : Continuous s)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {U : Set N} (hU : IsOpen U)
    (hrate : ∀ x ∈ U, 0 < rateAlong Z H x) {T Q : Set N} (hT : IsCompact T) (hTU : T ⊆ U)
    (hT0 : ∀ y ∈ T, h y = 0) (hTs : ∀ y ∈ T, s y ≠ 0) (hTr : ∀ y ∈ T, rateAlong Z h y < 0)
    (hQ : Q.Finite) (hQT : Q ⊆ T)
    (hchart : ∀ x ∈ T, x ∉ Q → ∃ e, IsTraceChart h T e ∧ x ∈ e.source)
    {τ : ℝ} (hτ : 0 < τ) (hout : ∀ y ∈ T, ∀ t ∈ Ioc 0 τ, h (ψ t y) < 0)
    {ι : Type} [Finite ι] {a : ι → ℝ → N} (ha : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a k))
    {J : Set ℝ} (hJ : IsCompact J) (hah : ∀ k, ∀ u ∈ J, h (a k u) ≠ 0)
    {D : Set (N × N)} (hD : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) :
    ∃ (Z' : N → EuclideanSpace ℝ (Fin 3)) (ψ' : ℝ → N → N) (M : Set N),
      IsFlowOf ψ' Z' ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 3) N)) ∧
      IsCompact M ∧ M ⊆ U ∧
      (∀ x ∈ M, h x < 0 ∧ ∃ y ∈ U, h y = 0 ∧ ∃ t ∈ Ioc 0 τ, ψ' t y = x ∧
        ∀ r ∈ Icc 0 t, ψ' r y ∈ U) ∧
      (∀ x ∉ M, Z' x = Z x) ∧
      (∀ x ∈ U, 0 < rateAlong Z' H x) ∧
      (∀ y ∈ T, ∀ t ∈ Ioc 0 τ, h (ψ' t y) < 0) ∧
      (∀ y, h y = 0 → (∀ t ∈ Ioc 0 τ, h (ψ t y) < 0) →
        ∃ z, (y, z) ∈ D ∧ h z = 0 ∧ (∀ t ∈ Icc (τ / 2) τ, ψ' t y = ψ t z) ∧
          ∀ t ∈ Icc 0 τ, ∀ k, ∀ u ∈ J, ψ' t y = a k u → ψ t z = a k u) ∧
      ∀ y ∈ T, ∀ t ∈ Icc 0 τ, ∀ k, ∀ u ∈ J, ψ' t y = a k u → y ∉ Q ∧
        ∀ V₀ ∈ 𝓝 u, ∀ δ > 0, ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, y ∈ e.source ∧ e y = 0 ∧
          ∀ z ∈ e.source, e z 0 = h z ∧ (h z = 0 → (z ∈ T → e z 1 = 0) ∧
            (e z 2 = 0 → ∃ w ∈ V₀, ∃ r, |r - t| < δ ∧ ψ' r z = a k w)) := by
  classical
  obtain ⟨η, U₁, hη, hU₁, hTU₁, hneg⟩ := exists_open_forall_neg hψ hZ hh hT hTr hout
  obtain ⟨W, ε₀, S₀, time, hTW, hB₀⟩ :=
    exists_flowSlab hψ hZ hh hT fun y hy => (hTr y hy).ne
  obtain ⟨K, hK, hTK, hKsub⟩ := exists_compact_between hT ((hB₀.isOpen_base.inter hU).inter hU₁)
    fun y hy => ⟨⟨hTW hy, hTU hy⟩, hTU₁ hy⟩
  set E₀ := K ∩ {y | h y = 0}
  have hE₀ : IsCompact E₀ := hK.inter_right (isClosed_eq hh.continuous continuous_const)
  have hA : IsCompact (⋃ k, a k '' J) := isCompact_iUnion fun k => hJ.image (ha k).continuous
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_mem (τ := fun q : ℝ × N => ψ q.1 q.2) hψ.continuous hE₀
      (hU.inter hA.isClosed.isOpen_compl) (v₀ := (0 : ℝ)) fun z hz => by
        rw [hψ.map_zero]
        refine ⟨(hKsub hz.1).1.2, fun hm => ?_⟩
        obtain ⟨k, u, hu, he⟩ := mem_iUnion.1 hm
        exact hah k u hu (by rw [he]; exact hz.2))
  set ε := min (min ε₀ η) (min (ε₁ / 2) (τ / 2)) with hεdef
  have hεpos : 0 < ε := lt_min (lt_min hB₀.pos hη) (lt_min (by linarith) (half_pos hτ))
  have hεη : ε ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hετ : ε ≤ τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hB := hB₀.restrict hψ hB₀.isOpen_base Subset.rfl hεpos
    ((min_le_left _ _).trans (min_le_left _ _))
  set S := S₀ ∩ slabFoot ψ time ⁻¹' W ∩ time ⁻¹' Ioo (-ε) ε
  have hnear : ∀ z ∈ E₀, ∀ t, |t| ≤ ε → ψ t z ∈ U ∧ ∀ k, ∀ u ∈ J, ψ t z ≠ a k u := by
    intro z hz t ht
    obtain ⟨h1, h2⟩ := hball (by rw [dist_zero_right, Real.norm_eq_abs]; linarith) z hz
    exact ⟨h1, fun k u hu he => h2 (mem_iUnion.2 ⟨k, u, hu, he.symm⟩)⟩
  set M := (fun q : ℝ × N => ψ q.1 q.2) '' (Icc (ε / 8) (5 * ε / 8) ×ˢ E₀)
  have hMc : IsCompact M := (isCompact_Icc.prod hE₀).image hψ.continuous
  have hMh : ∀ x ∈ M, h x < 0 := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact hneg z (hKsub hz.1).2 hz.2 t
      ⟨by linarith [ht.1], le_max_of_le_right (by linarith [ht.2])⟩
  have hMU : M ⊆ U := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact (hnear z hz t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  have hLM : ∀ {L : Set N}, L ⊆ interior K →
      (fun q : ℝ × N => ψ q.1 q.2) '' (Icc (ε / 8) (5 * ε / 8) ×ˢ (L ∩ {y | h y = 0})) ⊆ M :=
    fun hL => image_mono (prod_mono_right (inter_subset_inter_left _
      (hL.trans interior_subset)))
  have hLW : ∀ {L : Set N}, L ⊆ interior K → L ∩ {y | h y = 0} ⊆ W :=
    fun hL y hy => (hKsub (interior_subset (hL hy.1))).1.1
  -- the curves on the hypersurface to be moved across the traces
  obtain ⟨ι', hι', k', θ, Vθ, hpiece, hhit⟩ := exists_hitPieces hψ hB hE₀
    (fun z hz => (hKsub hz.1).1.1) (fun z hz => hz.2) ha hJ τ
  let b : ι' → ℝ → N := fun l w => ψ (-θ l w) (a (k' l) w)
  have hb : ∀ l, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (b l) := fun l =>
    hψ.contMDiff.comp ((hpiece l).1.neg.contMDiff.prodMk (ha (k' l)))
  let R : (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) → Prop := fun Ψ => ∃ (L : Set N) (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N),
    IsCompact L ∧ L ⊆ interior K ∧ IsEdgeIsotopy h L Φ ∧ Φ 1 = Ψ ∧
      (∀ x, (x, (Φ 1).symm x) ∈ D) ∧
        ∀ x ∈ M, 0 < rateAlong (twistField ψ time S ε fun t => (Φ t).symm) H x
  have hR₀ : R (Diffeomorph.refl (𝓡 3) N ∞) := by
    have hid : IsEdgeIsotopy h (∅ : Set N) fun _ : ℝ => Diffeomorph.refl (𝓡 3) N ∞ :=
      ⟨contMDiff_snd, contMDiff_snd, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨∅, _, isCompact_empty, empty_subset _, hid, rfl, hdiag, fun x hx => ?_⟩
    rw [rateAlong, twistField_eq hψ hh.continuous hB isCompact_empty (hLW (empty_subset _))
      hid.symm (by simp)]
    exact hrate x (hMU hx)
  have hR : ∀ Ψ, R Ψ → ∀ σ, IsPushFamily o h s (interior K) σ →
      ∀ᶠ v in 𝓝 0, v 0 = 0 → R (Ψ.trans (σ v)) := by
    rintro Ψ ⟨L, Φ, hL, hLK, hΦ, rfl, hclose, hpos⟩ σ hσ
    obtain ⟨L', hL', hL'K, hfix⟩ := hσ.fix
    let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 -
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hP : ∀ v : E3, P v 0 = 0 := fun v => by simp [P]
    let G : E3 → ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun v t => (Φ t).trans (σ (t • P v))
    have hp : ContMDiff (𝓘(ℝ, E3 × ℝ).prod (𝓡 3)) 𝓘(ℝ, E3) ∞
        fun q : (E3 × ℝ) × N => q.1.2 • P q.1.1 :=
      (contDiff_snd.smul (P.contDiff.comp contDiff_fst)).contMDiff.comp contMDiff_fst
    have htime : ContMDiff (𝓘(ℝ, E3 × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun q : (E3 × ℝ) × N => q.1.2 := contDiff_snd.contMDiff.comp contMDiff_fst
    have hGs : ContMDiff (𝓘(ℝ, E3 × ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun q : (E3 × ℝ) × N => G q.1.1 q.1.2 q.2 :=
      hσ.contMDiff.comp (hp.prodMk (hΦ.contMDiff.comp (htime.prodMk contMDiff_snd)))
    have hGs' : ContMDiff (𝓘(ℝ, E3 × ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun q : (E3 × ℝ) × N => (G q.1.1 q.1.2).symm q.2 :=
      hΦ.contMDiff_symm.comp (htime.prodMk (hσ.contMDiff_symm.comp (hp.prodMk contMDiff_snd)))
    have hG : ∀ v, IsEdgeIsotopy h (L ∪ L') (G v) := fun v =>
      { contMDiff := hGs.comp
          ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)
        contMDiff_symm := hGs'.comp
          ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)
        zero := fun y => by
          show σ ((0 : ℝ) • P v) (Φ 0 y) = y
          rw [zero_smul, hσ.zero, hΦ.zero]
        height_eq := fun t y => ((hσ.move _ (by simp [hP])).height_eq _).trans (hΦ.height_eq t y)
        fix := fun t y hy => by
          show σ (t • P v) (Φ t y) = y
          rw [hΦ.fix t y fun h1 => hy (Or.inl h1), hfix _ _ fun h1 => hy (Or.inr h1)] }
    have hG0 : (fun t => (G 0 t).symm) = fun t => (Φ t).symm := funext fun t => by
      refine congrArg Diffeomorph.symm (Diffeomorph.ext fun y => ?_)
      show σ (t • P 0) (Φ t y) = Φ t y
      rw [map_zero, smul_zero, hσ.zero]
    have hc := continuous_rateAlong_twistField hψ hh.continuous hB (hL.union hL')
      (hLW (union_subset hLK hL'K)) (Φ := fun v t => (G v t).symm) (fun v => (hG v).symm)
      hGs' hGs hH
    have hev := eventually_forall_mem (τ := fun q : E3 × N =>
        rateAlong (twistField ψ time S ε fun t => (G q.1 t).symm) H q.2) hc hMc
      (isOpen_Ioi (a := (0 : ℝ))) (v₀ := (0 : E3)) fun x hx => by
        show 0 < rateAlong (twistField ψ time S ε fun t => (G 0 t).symm) H x
        rw [hG0]; exact hpos x hx
    have hev' := eventually_forall_mem (τ := fun q : E3 × N => (q.2, (G q.1 1).symm q.2))
      (continuous_snd.prodMk (hGs'.continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))) isCompact_univ hD
      (v₀ := (0 : E3)) fun x _ => by
        show (x, (G 0 1).symm x) ∈ D
        rw [congrFun hG0 1]; exact hclose x
    refine (hev.and hev').mono fun v hv hv0 => ⟨L ∪ L', G v, hL.union hL',
      union_subset hLK hL'K, hG v, Diffeomorph.ext fun y => ?_, fun x => hv.2 x trivial, hv.1⟩
    have hPv : P v = v := PiLp.ext fun i => by
      fin_cases i <;> simp [P, hv0]
    show σ ((1 : ℝ) • P v) (Φ 1 y) = σ v (Φ 1 y)
    rw [one_smul, hPv]
  obtain ⟨Ψ, -, ⟨L, Φ, hL, hLK, hΦ, rfl, hclose, hpos⟩, hcross, -⟩ := exists_edgeMove_generic o hb
    (hJ.union isCompact_singleton : IsCompact (J ∪ {(0 : ℝ)})) isOpen_interior hR₀ hR hh hs hT hQ
    hTs (fun q hq => ⟨hTK (hQT hq), hTs q (hQT hq), fun h0 => (hTr q (hQT hq)).ne (by
      rw [rateAlong, h0]; rfl)⟩) hTK hchart ⟨0, Or.inr rfl⟩ finite_empty
  set Z' := twistField ψ time S ε fun t => (Φ t).symm
  have hZ' := contMDiff_twistField hψ hh.continuous hB hL (hLW hLK) hΦ.symm
  have heq : ∀ x ∉ M, Z' x = Z x := fun x hx =>
    twistField_eq hψ hh.continuous hB hL (hLW hLK) hΦ.symm fun h1 => hx (hLM hLK h1)
  obtain ⟨ψ', hψ'⟩ := exists_isFlowOf hZ'
  have hmove : ∀ r, ∀ z ∈ K, h z = 0 → (Φ r).symm z ∈ E₀ := fun r z hz hz0 =>
    ⟨hΦ.symm.apply_mem (fun y hy => interior_subset (hLK hy.1)) r hz hz0,
      (hΦ.symm.height_eq r z).trans hz0⟩
  have hfast : ∀ z ∈ K, h z = 0 → ∀ t, |t| < ε →
      ψ' t z = ψ t ((Φ (twistProfile ε t)).symm z) := fun z hz hz0 t ht =>
    (flow_twist hψ hh.continuous hB hL (hLW hLK) hΦ.symm hψ' (hKsub hz).1.1 hz0).1 t
      (abs_lt.1 ht)
  have hlate : ∀ z ∈ K, h z = 0 → ∀ t ∈ Ioo (ε / 2) (max τ η + ε / 8),
      ψ' t z = ψ t ((Φ 1).symm z) := fun z hz hz0 t ht => by
    refine (flow_twist hψ hh.continuous hB hL (hLW hLK) hΦ.symm hψ' (hKsub hz).1.1 hz0).2 _
      (fun r hr hm => ?_) t ht
    obtain ⟨⟨r', z'⟩, ⟨hr', hz'⟩, he⟩ := hm
    have h1 : ψ (r - r') ((Φ 1).symm z) = z' := by
      rw [show r - r' = -r' + r by ring, hψ.map_add, ← he, ← hψ.map_add, neg_add_cancel,
        hψ.map_zero]
    have h2 := hneg _ (hKsub (hmove 1 z hz hz0).1).2 (hmove 1 z hz hz0).2 (r - r')
      ⟨by linarith [hr.1, hr'.2], by linarith [hr.2, hr'.1]⟩
    rw [h1] at h2
    exact h2.ne hz'.2
  -- a hit is late, so it is an old hit of the moved point
  have hlanded : ∀ y ∈ K, h y = 0 → ∀ t ∈ Icc 0 τ, ∀ k, ∀ u ∈ J, ψ' t y = a k u →
      ε ≤ t ∧ ψ t ((Φ 1).symm y) = a k u := by
    intro y hy hy0 t ht k u hu he
    have hge : ε ≤ t := by
      by_contra hlt
      have habs : |t| < ε := abs_lt.2 ⟨by linarith [ht.1], not_le.1 hlt⟩
      exact (hnear _ (hmove _ y hy hy0) t habs.le).2 k u hu
        ((hfast y hy hy0 t habs).symm.trans he)
    have htmem : t ∈ Ioo (ε / 2) (max τ η + ε / 8) :=
      ⟨by linarith, by linarith [le_max_left τ η, ht.2]⟩
    exact ⟨hge, (hlate y hy hy0 t htmem).symm.trans he⟩
  -- a point that is not moved keeps its orbit as long as that stays below
  have hstay : ∀ y ∉ K, h y = 0 → (∀ t ∈ Ioc 0 τ, h (ψ t y) < 0) → ∀ t ∈ Icc 0 τ,
      ψ' t y = ψ t y := by
    intro y hy hy0 hyneg t ht
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (γ := fun r => ψ' r y)
      (γ' := fun r => ψ r y) (t₀ := 0) (a := -(ε / 8)) (b := τ + ε / 8)
      ⟨by linarith, by linarith⟩ (hZ'.of_le (by simp))
      ((hψ'.isIntegralCurve y).isMIntegralCurveOn _) (fun r hr => ?_)
      (by simp [hψ'.map_zero, hψ.map_zero]) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hoff : Z' (ψ r y) = Z (ψ r y) := by
      refine twistField_eq hψ hh.continuous hB hL (hLW hLK) hΦ.symm ?_
      rintro ⟨⟨r', z'⟩, ⟨hr', hz'L, hz'0⟩, he⟩
      rcases lt_trichotomy r r' with hlt | rfl | hgt
      · have h1 := hneg z' (hKsub (interior_subset (hLK hz'L))).2 hz'0 (r' - r)
          ⟨by linarith, le_max_of_le_right (by linarith [hr.1, hr'.2])⟩
        rw [show r' - r = -r + r' by ring, hψ.map_add, show ψ r' z' = ψ r y from he,
          ← hψ.map_add, neg_add_cancel, hψ.map_zero] at h1
        exact h1.ne hy0
      · have h1 : z' = y := by
          rw [← hψ.map_zero z', ← neg_add_cancel r, hψ.map_add, show ψ r z' = ψ r y from he,
            ← hψ.map_add, neg_add_cancel, hψ.map_zero]
        exact hy (interior_subset (hLK (h1 ▸ hz'L)))
      · have h1 := hyneg (r - r') ⟨by linarith, by linarith [hr.2, hr'.1]⟩
        rw [show r - r' = -r' + r by ring, hψ.map_add, ← show ψ r' z' = ψ r y from he,
          ← hψ.map_add, neg_add_cancel, hψ.map_zero] at h1
        exact h1.ne hz'0
    show HasMFDerivAt _ _ _ _ ((1 : ℝ →L[ℝ] ℝ).smulRight (Z' (ψ r y)))
    rw [hoff]
    exact hψ.isIntegralCurve y r
  have hT' : ∀ y ∈ T, y ∈ K := fun y hy => interior_subset (hTK hy)
  have hτmem : ∀ t, ε ≤ t → t ≤ τ → t ∈ Ioo (ε / 2) (max τ η + ε / 8) := fun t h1 h2 =>
    ⟨by linarith, by linarith [le_max_left τ η]⟩
  have hMh' : ∀ x ∈ M, h x < 0 ∧ ∃ y ∈ U, h y = 0 ∧ ∃ t ∈ Ioc 0 τ, ψ' t y = x ∧
      ∀ r ∈ Icc 0 t, ψ' r y ∈ U := by
    intro x hx
    refine ⟨hMh x hx, ?_⟩
    obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩ := hx
    have hyK : Φ (twistProfile ε t) z ∈ K :=
      hΦ.apply_mem (fun y hy => interior_subset (hLK hy.1)) _ hz.1 hz.2
    have hy0 : h (Φ (twistProfile ε t) z) = 0 := (hΦ.height_eq _ z).trans hz.2
    have hr : ∀ r ∈ Icc 0 t, |r| < ε := fun r hr =>
      abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
    refine ⟨_, (hKsub hyK).1.2, hy0, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_,
      fun r hrt => ?_⟩
    · rw [hfast _ hyK hy0 t (hr t ⟨by linarith [ht.1], le_rfl⟩), (Φ _).symm_apply_apply]
    · rw [hfast _ hyK hy0 r (hr r hrt)]
      exact (hnear _ (hmove _ _ hyK hy0) r (hr r hrt).le).1
  refine ⟨Z', ψ', M, hψ', hZ', hMc, hMU, hMh', heq, fun x hx => ?_, fun y hy t ht => ?_,
    fun y hy0 hyneg => ?_, fun y hy t ht k u hu he => ?_⟩
  · by_cases hxM : x ∈ M
    · exact hpos x hxM
    · rw [rateAlong, heq x hxM]; exact hrate x hx
  · rcases lt_or_ge t ε with hlt | hge
    · rw [hfast y (hT' y hy) (hT0 y hy) t (abs_lt.2 ⟨by linarith [ht.1], hlt⟩)]
      obtain ⟨h1, h2⟩ := hmove (twistProfile ε t) y (hT' y hy) (hT0 y hy)
      exact hneg _ (hKsub h1).2 h2 t ⟨ht.1, le_max_of_le_left ht.2⟩
    · rw [hlate y (hT' y hy) (hT0 y hy) t (hτmem t hge ht.2)]
      obtain ⟨h1, h2⟩ := hmove 1 y (hT' y hy) (hT0 y hy)
      exact hneg _ (hKsub h1).2 h2 t ⟨ht.1, le_max_of_le_left ht.2⟩
  · by_cases hyK : y ∈ K
    · exact ⟨(Φ 1).symm y, hclose y, (hΦ.symm.height_eq 1 y).trans hy0,
        fun t ht => hlate y hyK hy0 t (hτmem t (hετ.trans ht.1) ht.2),
        fun t ht k u hu he => (hlanded y hyK hy0 t ht k u hu he).2⟩
    · exact ⟨y, hdiag y, hy0, fun t ht => hstay y hyK hy0 hyneg t ⟨by linarith [ht.1], ht.2⟩,
        fun t ht k u hu he => (hstay y hyK hy0 hyneg t ht).symm.trans he⟩
  -- the foot of the curve lies on the moved trace
  obtain ⟨hge, he⟩ := hlanded y (hT' y hy) (hT0 y hy) t ht k u hu he
  obtain ⟨l, rfl, hul, hθu⟩ := hhit _ (hmove 1 y (hT' y hy) (hT0 y hy)) t ht k u hu he
  have hbu : Φ 1 (b l u) = y := by
    show Φ 1 (ψ (-θ l u) (a (k' l) u)) = y
    rw [hθu, ← he, ← hψ.map_add, neg_add_cancel, hψ.map_zero, (Φ 1).apply_symm_apply]
  obtain ⟨hnQ, hcr⟩ := hcross l u (Or.inl hu)
  refine ⟨by rwa [hbu] at hnQ, fun V₀ hV₀ δ hδ => ?_⟩
  set β : ℝ → N := fun w => Φ 1 (b l w)
  have hβu : β u = y := hbu
  have hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ β := (Φ 1).contMDiff.comp (hb l)
  obtain ⟨c, hc, hcu, hd⟩ := hcr (show Φ 1 (b l u) ∈ T by rw [hbu]; exact hy)
  have hV0 : ∀ w ∈ Vθ l, h (β w) = 0 := fun w hw =>
    (hΦ.height_eq 1 _).trans ((hpiece l).2.2 w hw).2
  obtain ⟨e₀, he₀, hye₀, hy0, hread⟩ :=
    exists_crossedTraceChart hc hβ hcu (show β u ∈ T by rw [hβu]; exact hy) hd
      (mem_of_superset ((hpiece l).2.1.mem_nhds hul) hV0)
  rw [hβu] at hye₀ hy0
  set ρ := min (ε / 8) δ
  have hρ : 0 < ρ := lt_min (by linarith) hδ
  set G : Set ℝ := interior V₀ ∩ Vθ l ∩ β ⁻¹' interior K ∩ θ l ⁻¹' Metric.ball t ρ
  have hGo : IsOpen G := ((isOpen_interior.inter (hpiece l).2.1).inter
    (isOpen_interior.preimage hβ.continuous)).inter
      (Metric.isOpen_ball.preimage (hpiece l).1.continuous)
  have huG : u ∈ G := ⟨⟨⟨mem_interior_iff_mem_nhds.2 hV₀, hul⟩,
    by show β u ∈ interior K; rw [hβu]; exact hTK hy⟩, by
      show θ l u ∈ Metric.ball t ρ
      rw [hθu]; exact Metric.mem_ball_self hρ⟩
  set P := e₀.source ∩ e₀ ⁻¹' {p | u + p 1 ∈ G}
  have hPo : IsOpen P := e₀.isOpen_inter_preimage
    (hGo.preimage (continuous_const.add (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous))
  have hyP : y ∈ P := ⟨hye₀, by
    show u + e₀ y 1 ∈ G
    simpa [hy0] using huG⟩
  set e := e₀.restrOpen P hPo
  refine ⟨e, e₀.restrOpen P hPo |>.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he₀).mono fun z hz => hz.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono fun p hp => hp.1),
    ⟨hye₀, hyP⟩, hy0, fun z hz => ?_⟩
  obtain ⟨hze, -, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  refine ⟨(hread z hze).1, fun hz0 => ?_⟩
  obtain ⟨htr, hcurve⟩ := (hread z hze).2 hz0
  refine ⟨htr, fun hz2 => ⟨u + e₀ z 1, interior_subset h1, θ l (u + e₀ z 1), ?_, ?_⟩⟩
  · rw [← Real.dist_eq]
    exact lt_of_lt_of_le h4 (min_le_right _ _)
  · have h5 : |θ l (u + e₀ z 1) - t| < ε / 8 := by
      rw [← Real.dist_eq]
      exact lt_of_lt_of_le h4 (min_le_left _ _)
    obtain ⟨hlo, hhi⟩ := abs_lt.1 h5
    refine (congrArg (ψ' _) (hcurve hz2).symm).trans ?_
    rw [hlate _ (interior_subset h3) (hV0 _ h2) _
      ⟨by linarith, by linarith [le_max_left τ η, ht.2]⟩, (Φ 1).symm_apply_apply,
      ← hψ.map_add, add_neg_cancel, hψ.map_zero]

end FurtherProofs.RationalSurgery.Canon.Sutured

end
