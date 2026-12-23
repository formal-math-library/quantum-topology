/-
Product neighbourhoods of the crossings of a transverse curve with a fibre.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.GaugeAnalysis.Irreducible.LevelCharts
import Canon.Lemmas.GaugeAnalysis.Irreducible.Meridian
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Boxes round the crossings

A closed curve transverse to the regular fibre of a map to the circle is, near a crossing, a
continuous graph over the imaginary part of the map.  So the crossings are finite in number, and
each has a product neighbourhood whose axis is the curve and whose central slice is the fibre, read
in any given coordinate of the fibre.

## Main results

* `GaugeAnalysis.exists_crossing`: the curve is a graph near a crossing.
* `GaugeAnalysis.finite_crossings`: there are finitely many crossings.
* `GaugeAnalysis.exists_box`: the product neighbourhood.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {θ : M → ℂ} {w : Set M}

/-- **The curve near a crossing.**  In coordinates with the imaginary part of `θ` first a curve
transverse to the fibre over `1` is near a crossing the graph of a continuous function of the
first coordinate. -/
theorem exists_crossing (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hw : IsTransverseCurve I θ w)
    (Ψ : LevelChart A θ) {m : M} (hm : θ m = 1) (hmw : m ∈ w) (hms : m ∈ Ψ.coord.source) :
    ∃ (O : Set M) (T : Set ℝ) (γ : ℝ → ℂ), IsOpen O ∧ m ∈ O ∧ O ⊆ Ψ.coord.source ∧ IsOpen T ∧
      (0 : ℝ) ∈ T ∧ ContinuousOn γ T ∧
      ∀ z ∈ O, (Ψ.coord z).1 ∈ T ∧ (z ∈ w ↔ (Ψ.coord z).2 = γ (Ψ.coord z).1) := by
  obtain ⟨n, c, hemb, hdis, hweq, hder⟩ := hw
  obtain ⟨k, u₀, rfl⟩ := by rw [hweq] at hmw; exact mem_iUnion.1 hmw
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u₀
  set e : ℝ → M := fun s => c k (Circle.exp s) with he
  have hed : ContMDiff 𝓘(ℝ, ℝ) I ∞ e := (c k).contMDiff.comp (contMDiff_circleExp (m := ∞))
  set F : ℝ → ℝ := fun s => (θ (e s)).im with hF
  have hFs : ContDiff ℝ ∞ F := Complex.imCLM.contDiff.comp (hθ.comp hed).contDiff
  -- the derivative of the first coordinate along the curve
  have hF0 : deriv F s₀ ≠ 0 := by
    intro h0
    obtain ⟨-, h2⟩ := hder k s₀
    refine h2 hm ?_
    have h1 : deriv F s₀ = ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
        mfderiv I 𝓘(ℝ, ℂ) θ (e s₀)) (mfderiv 𝓘(ℝ, ℝ) I e s₀ (1 : ℝ))).im := by
      have hd : DifferentiableAt ℝ (θ ∘ e) s₀ :=
        (hθ.comp hed).contDiff.differentiable (by simp) s₀
      rw [← fderiv_apply_one_eq_deriv, show F = Complex.imCLM ∘ (θ ∘ e) from rfl,
        fderiv_comp s₀ Complex.imCLM.differentiableAt hd, ContinuousLinearMap.fderiv,
        ← mfderiv_eq_fderiv, mfderiv_comp s₀ ((hθ _).mdifferentiableAt (by simp))
          ((hed _).mdifferentiableAt (by simp))]
      rfl
    rw [h0] at h1
    show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (e s₀)) *
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (e s₀))
        (mfderiv 𝓘(ℝ, ℝ) I e s₀ (1 : ℝ))).im = 0
    rw [show θ (e s₀) = 1 from hm, map_one, one_mul, ← h1, mul_zero]
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ ≃L[ℝ] ℝ, (T₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ F s₀ :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hF0), by
      refine ContinuousLinearMap.ext_ring ?_
      show (1 : ℝ) * deriv F s₀ = fderiv ℝ F s₀ 1
      rw [one_mul, fderiv_apply_one_eq_deriv]⟩
  have hFd : HasFDerivAt F (T₀ : ℝ →L[ℝ] ℝ) s₀ := by
    rw [hT₀]
    exact (hFs.differentiable (by simp) s₀).hasFDerivAt
  set J : Set ℝ := e ⁻¹' Ψ.coord.source
  have hJ : IsOpen J := Ψ.coord.open_source.preimage hed.continuous
  set τ := ((hFs.contDiffAt (x := s₀)).toOpenPartialHomeomorph F hFd (by simp)).restrOpen J hJ
  have hs₀ : s₀ ∈ τ.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hFs.contDiffAt hFd (by simp), hms⟩
  have hτF : ∀ s, τ s = F s := fun s => rfl
  have hF00 : F s₀ = 0 := by simp [hF, show θ (e s₀) = 1 from hm]
  -- an open set that meets the curve only in the branch
  obtain ⟨O₁, hO₁, hO₁e⟩ := (hemb k).isInducing.isOpen_iff.1
    (isLocalHomeomorph_circleExp.isOpenMap τ.source τ.open_source)
  set O₂ : Set M := (⋃ l ∈ ({k}ᶜ : Set (Fin n)), range (c l))ᶜ
  have hO₂ : IsOpen O₂ := by
    refine (Set.Finite.isClosed_biUnion (Set.toFinite _) fun l _ => ?_).isOpen_compl
    exact (isCompact_range (c l).2.continuous).isClosed
  set O : Set M := Ψ.coord.source ∩ Ψ.coord ⁻¹' (τ.target ×ˢ (univ : Set ℂ)) ∩ (O₁ ∩ O₂)
  refine ⟨O, τ.target, fun t => (Ψ.coord (e (τ.symm t))).2,
    (Ψ.coord.isOpen_inter_preimage (τ.open_target.prod isOpen_univ)).inter (hO₁.inter hO₂),
    ⟨⟨hms, ⟨?_, trivial⟩⟩, ?_, ?_⟩, fun z hz => hz.1.1, τ.open_target, ?_, ?_, fun z hz => ?_⟩
  · rw [Ψ.coord_fst hms]
    exact τ.map_source hs₀
  · have h : Circle.exp s₀ ∈ c k ⁻¹' O₁ := by
      rw [hO₁e]
      exact mem_image_of_mem _ hs₀
    exact h
  · intro h
    obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hdis hl) ⟨v, hv⟩ (mem_range_self _)
  · rw [← hF00, ← hτF]
    exact τ.map_source hs₀
  · refine continuous_snd.comp_continuousOn (Ψ.coord.continuousOn.comp
      (hed.continuous.comp_continuousOn τ.continuousOn_symm) fun t ht => ?_)
    exact (τ.map_target ht).2
  · obtain ⟨⟨hzs, hzt, -⟩, hz₁, hz₂⟩ := hz
    refine ⟨hzt, fun hzw => ?_, fun hz2 => ?_⟩
    · rw [hweq] at hzw
      obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hzw
      have hlk : l = k := by
        by_contra hne
        exact hz₂ (mem_iUnion₂.2 ⟨l, hne, mem_range_self _⟩)
      subst hlk
      have hv : v ∈ Circle.exp '' τ.source := hO₁e ▸ hz₁
      obtain ⟨s, hs, rfl⟩ := hv
      show _ = (Ψ.coord (e (τ.symm (Ψ.coord (c l (Circle.exp s))).1))).2
      rw [Ψ.coord_fst hzs, show (θ (c l (Circle.exp s))).im = τ s from rfl, τ.left_inv hs]
    · have hs := τ.map_target hzt
      have hsrc : e (τ.symm (Ψ.coord z).1) ∈ Ψ.coord.source := hs.2
      have h1 : (Ψ.coord (e (τ.symm (Ψ.coord z).1))).1 = (Ψ.coord z).1 := by
        rw [Ψ.coord_fst hsrc]
        exact τ.right_inv hzt
      rw [Ψ.coord.injOn hzs hsrc (Prod.ext h1.symm hz2), hweq]
      exact mem_iUnion.2 ⟨k, mem_range_self _⟩

/-- A transverse curve meets the fibre in finitely many points. -/
theorem finite_crossings [CompactSpace M] (hA : ∀ p : M, θ p = 1 → ∃ Ψ : LevelChart A θ,
      p ∈ Ψ.coord.source) (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ m, ‖θ m‖ = 1)
    (hw : IsTransverseCurve I θ w) : (w ∩ {m | θ m = 1}).Finite := by
  have hwc : IsClosed w := by
    obtain ⟨n, c, -, -, hweq, -⟩ := hw
    rw [hweq]
    exact isClosed_iUnion_of_finite fun k => (isCompact_range (c k).2.continuous).isClosed
  refine ((hwc.inter (isClosed_eq hθ.continuous continuous_const)).isCompact.finite ?_)
  refine isDiscrete_iff_nhdsNE.2 fun m hm => ?_
  obtain ⟨Ψ, hΨ⟩ := hA m hm.2
  obtain ⟨O, T, γ, hO, hmO, hOs, -, -, -, hOw⟩ := exists_crossing hθ hw Ψ hm.2 hm.1 hΨ
  refine inf_principal_eq_bot.2 ?_
  filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hmO), self_mem_nhdsWithin] with z hzO hne hz
  refine hne ?_
  have h1 := (Ψ.coord_fst_eq_zero_iff hθ1 (hOs hzO)).2 hz.2
  have h2 := (Ψ.coord_fst_eq_zero_iff hθ1 hΨ).2 hm.2
  have e1 := (hOw z hzO).2.1 hz.1
  have e2 := (hOw m hmO).2.1 hm.1
  rw [h1] at e1
  rw [h2] at e2
  exact Ψ.coord.injOn (hOs hzO) hΨ (Prod.ext (h1.trans h2.symm) (e1.trans e2.symm))

/-- The shift of the plane by a continuous function of the first coordinate. -/
def shearHomeo (g : ℝ → ℂ) {T : Set ℝ} (hT : IsOpen T) (hg : ContinuousOn g T) :
    OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  source := T ×ˢ univ
  target := T ×ˢ univ
  map_source' p hp := ⟨hp.1, trivial⟩
  map_target' p hp := ⟨hp.1, trivial⟩
  left_inv' p _ := by simp
  right_inv' p _ := by simp
  open_source := hT.prod isOpen_univ
  open_target := hT.prod isOpen_univ
  continuousOn_toFun := continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.sub
    (hg.comp continuous_fst.continuousOn fun p hp => hp.1))
  continuousOn_invFun := continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add
    (hg.comp continuous_fst.continuousOn fun p hp => hp.1))

/-- **A box round a crossing.**  Inside a given neighbourhood of a crossing there is a product
neighbourhood with the curve as axis, whose central slice is the fibre in a given coordinate `φ`. -/
theorem exists_box (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ m, ‖θ m‖ = 1)
    (hw : IsTransverseCurve I θ w) (Ψ : LevelChart A θ) {q : {m // θ m = 1}} (hqw : q.1 ∈ w)
    (hqs : q.1 ∈ Ψ.coord.source) (φ : OpenPartialHomeomorph {m // θ m = 1} ℂ)
    (hq : q ∈ φ.source) {O' : Set M} (hO' : O' ∈ 𝓝 q.1) :
    ∃ (Ψ' : OpenPartialHomeomorph M (ℝ × ℂ)), ∃ δ > 0, modelBox δ ⊆ Ψ'.target ∧
      Ψ'.symm '' modelBox δ ⊆ O' ∧ (∀ p ∈ modelBox δ, Ψ'.symm p ∈ w ↔ p.2 = 0) ∧
      ∀ z ∈ ball (0 : ℂ) δ, Ψ'.symm (0, z) = (φ.symm (φ q + z)).1 := by
  obtain ⟨O, T, γ, hO, hmO, hOs, hT, h0T, hγ, hOw⟩ := exists_crossing hθ hw Ψ q.2 hqw hqs
  obtain ⟨O'', hsub'', hO'', hmO''⟩ := mem_nhds_iff.1 hO'
  set sc := Ψ.surfaceChart hθ1 q
  set h := sc.symm.trans φ with hh
  have hq1 : (Ψ.coord q.1).1 = 0 := (Ψ.coord_fst_eq_zero_iff hθ1 hqs).2 q.2
  have hγ0 : γ 0 = sc q := by
    have := (hOw q.1 hmO).2.1 hqw
    rw [hq1] at this
    exact this.symm
  have hhq : sc q ∈ h.source := ⟨sc.map_source hqs, by
    show sc.symm (sc q) ∈ φ.source
    rw [sc.left_inv hqs]; exact hq⟩
  have hhval : h (sc q) = φ q := congrArg φ (sc.left_inv hqs)
  set T' : Set ℝ := T ∩ γ ⁻¹' h.source
  have hT' : IsOpen T' := hγ.isOpen_inter_preimage hT h.open_source
  have hg : ContinuousOn (fun t => h (γ t)) T' :=
    h.continuousOn.comp (hγ.mono inter_subset_left) fun t ht => ht.2
  set Ψ' := ((Ψ.coord.restrOpen (O ∩ O'') (hO.inter hO'')).trans
    ((OpenPartialHomeomorph.refl ℝ).prod h)).trans (shearHomeo (fun t => h (γ t)) hT' hg) with hΨ'
  have hsrc : q.1 ∈ Ψ'.source := by
    refine ⟨⟨⟨hqs, hmO, hmO''⟩, trivial, hhq⟩, ⟨?_, trivial⟩⟩
    show (Ψ.coord q.1).1 ∈ T'
    rw [hq1]
    exact ⟨h0T, by rw [mem_preimage, hγ0]; exact hhq⟩
  have hval : Ψ' q.1 = (0, 0) := by
    show ((Ψ.coord q.1).1, h (Ψ.coord q.1).2 - h (γ (Ψ.coord q.1).1)) = _
    rw [hq1, hγ0, show (Ψ.coord q.1).2 = sc q from rfl, sub_self]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Ψ'.open_target.mem_nhds (hval ▸ Ψ'.map_source hsrc))
  have hbox : modelBox δ ⊆ Ψ'.target := fun p hp => hball <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [abs_lt] using hp.1, by simpa using hp.2⟩
  -- the points of the box
  have hpts : ∀ p ∈ modelBox δ, ∃ z b, Ψ'.symm p = z ∧ z ∈ O ∧ z ∈ O'' ∧
      Ψ.coord z = (p.1, b) ∧ b ∈ h.source ∧ γ p.1 ∈ h.source ∧ p.2 = h b - h (γ p.1) := by
    intro p hp
    have hz := Ψ'.map_target (hbox hp)
    have hr := Ψ'.right_inv (hbox hp)
    set z := Ψ'.symm p
    obtain ⟨⟨⟨-, hzO, hzO''⟩, -, hb⟩, hzT, -⟩ := hz
    have hr' : ((Ψ.coord z).1, h (Ψ.coord z).2 - h (γ (Ψ.coord z).1)) = p := hr
    have h1 : (Ψ.coord z).1 = p.1 := by rw [← hr']
    have h2 : h (Ψ.coord z).2 - h (γ (Ψ.coord z).1) = p.2 := by rw [← hr']
    rw [h1] at h2
    refine ⟨z, (Ψ.coord z).2, rfl, hzO, hzO'', Prod.ext h1 rfl, hb, ?_, h2.symm⟩
    have := hzT.2
    rw [mem_preimage] at this
    rwa [← h1]
  refine ⟨Ψ', δ, hδ, hbox, ?_, fun p hp => ?_, fun z hz => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, -, he, -, hz'', -⟩ := hpts p hp
    exact he ▸ hsub'' hz''
  · obtain ⟨z, b, he, hzO, -, hc, hb, hγs, hp2⟩ := hpts p hp
    rw [he, (hOw z hzO).2, hc]
    exact ⟨fun e => by rw [hp2, show b = γ p.1 from e, sub_self],
      fun e => h.injOn hb hγs (sub_eq_zero.1 (hp2 ▸ e))⟩
  · have hp : ((0 : ℝ), z) ∈ modelBox δ := ⟨⟨by linarith, hδ⟩, hz⟩
    obtain ⟨m, b, he, hmO₁, -, hc, hb, -, hp2⟩ := hpts _ hp
    have hms : m ∈ Ψ.coord.source := hOs hmO₁
    have hmR : θ m = 1 := (Ψ.coord_fst_eq_zero_iff hθ1 hms).1 (congrArg Prod.fst hc)
    have hb' : sc ⟨m, hmR⟩ = b := congrArg Prod.snd hc
    have hφ : φ ⟨m, hmR⟩ = φ q + z := by
      rw [show z = h b - h (γ 0) from hp2, hγ0, hhval, add_sub_cancel, ← hb']
      exact (congrArg φ (sc.left_inv (show (⟨m, hmR⟩ : {m // θ m = 1}) ∈ sc.source from hms))).symm
    have hmφ : (⟨m, hmR⟩ : {m // θ m = 1}) ∈ φ.source := by
      have h' : sc.symm b ∈ φ.source := hb.2
      rw [← hb', sc.left_inv (show (⟨m, hmR⟩ : {m // θ m = 1}) ∈ sc.source from hms)]
        at h'
      exact h'
    rw [he, ← hφ, φ.left_inv hmφ]

end GaugeAnalysis
