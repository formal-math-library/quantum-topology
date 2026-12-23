/-
A flat connection with an odd marking has no parallel section.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.TransverseBox
import Canon.Lemmas.GaugeAnalysis.Irreducible.SurfaceParity

/-!
# Odd markings and reducible flat connections

Along a fibre of a map to the circle a parallel section of a flat marked connection without zeros
reduces the marking to a circle valued cocycle on the fibre less its crossings with the curve,
whose transport round each crossing is a half turn.  The transports round the punctures of a
closed surface sum to zero, so the crossings are even in number.  For an odd curve on a connected
manifold a parallel section therefore vanishes: flat connections are irreducible.

## Main results

* `GaugeAnalysis.FlatSection.even_ncard_inter`: the crossings are even in number.
* `GaugeAnalysis.FlatSection.eq_zero_of_odd`: with an odd curve a parallel section vanishes.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Topology Real
open Set Filter Metric InstantonWeb InstantonFloer.Admissible FloerAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {θ : M → ℂ} {w : Set M} {c : MarkedConnection A univ w}

namespace FlatSection

variable (σ : FlatSection c)

/-- **The crossings are even in number.**  If a parallel section of a flat marked connection
vanishes nowhere on the regular fibre over `1` of a map to the circle, the curve of the marking
meets that fibre in an even number of points. -/
theorem even_ncard_inter (hA : A.IsOriented) (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (hθ1 : ∀ m, ‖θ m‖ = 1) (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0)
    (hw : IsTransverseCurve I θ w) (hne : ∀ m, θ m = 1 → m ∈ σ.support) :
    Even (w ∩ {m | θ m = 1}).ncard := by
  classical
  obtain ⟨cs, hR⟩ := exists_riemannSurface_fibre hA hθ hθ1 hreg
  have : CompactSpace {m // θ m = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hθ.continuous continuous_const).isCompact
  have hfin := finite_crossings (A := A) (fun p hp => exists_levelChart hθ hreg hp) hθ hθ1 hw
  have hfin' : {q : {m // θ m = 1} | q.1 ∈ w}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun q hq => ⟨hq, q.2⟩
  set P : Finset {m // θ m = 1} := hfin'.toFinset with hP
  set U : TopologicalSpace.Opens {m // θ m = 1} :=
    ⟨(P : Set {m // θ m = 1})ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩ with hU
  have hoff : ∀ q : U, q.1.1 ∈ σ.offCurve := fun q =>
    ⟨hne _ q.1.2, fun h => q.2 (by simpa [hP] using h)⟩
  set f : U → σ.offCurve := fun q => ⟨q.1.1, hoff q⟩
  have hfc : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨Θ, χ, hΘ, hχ, hp⟩ := σ.exists_transport
  set Θ' : ∀ ⦃x y : U⦄, Path x y → Additive Circle := fun _ _ p => Θ (p.map hfc) with hΘ'
  have hΘ'i : IsPathInvariant Θ' :=
    { trans := fun {x y z} p q => by
        simp only [hΘ', Path.map_trans, hΘ.trans]
      homotopic := fun {x y p q} h => hΘ.homotopic (h.map ⟨f, hfc⟩) }
  have hsum := sum_circle_eq_zero (P := P) (U := U) rfl hΘ'i
    (a := fun _ => Additive.ofMul (Circle.exp π)) fun q hq => by
    have hqw : q.1 ∈ w := by simpa [hP] using hq
    obtain ⟨Ψ, hΨ⟩ := exists_levelChart (A := A) hθ hreg q.2
    obtain ⟨i, x, hx, hxq⟩ := A.exists_chart q.1
    obtain ⟨k₀, hk₀, hxk, -⟩ := exists_frame (σ := σ) hx (hxq ▸ hne _ q.2)
      (W := univ) univ_mem
    have hO' : σ.support ∩ frameSet k₀ ∈ 𝓝 q.1 :=
      inter_mem (σ.isOpen_support.mem_nhds (hne _ q.2))
        ((isOpen_frameSet k₀).mem_nhds ⟨x, hxk, by rw [hk₀, hxq]⟩)
    obtain ⟨Ψ', δ, hδ, hbox, hsub, haxis, hslice⟩ := exists_box hθ hθ1 hw Ψ hqw hΨ
      (chartAt ℂ q) (mem_chart_source ℂ q) hO'
    refine ⟨(chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) δ,
      ((chartAt ℂ q).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ q, mem_ball_self hδ⟩, fun r hr htgt hdisc cv hcv hcvr => ?_⟩
    have hrδ : r < δ := by
      have hmem : chartAt ℂ q q + (r : ℂ) ∈ closedBall (chartAt ℂ q q) r := by
        simp [dist_eq_norm, abs_of_pos hr]
      have h := (hdisc (mem_image_of_mem _ hmem)).2
      rw [mem_preimage, (chartAt ℂ q).right_inv (htgt hmem), mem_ball, dist_eq_norm] at h
      simpa [abs_of_pos hr] using h
    have hcvΨ : ∀ z : Circle, ((f ∘ cv) z : M) = Ψ'.symm (0, r * (z : ℂ)) := fun z => by
      rw [hslice _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe,
        mul_one, Real.norm_eq_abs, abs_of_pos hr]; exact hrδ)]
      exact congrArg Subtype.val (hcvr z)
    rw [← transport_meridian hΘ hχ hp Ψ' hbox (fun m hm => (hsub hm).1) (fun m hm => (hsub hm).2)
      haxis hr hrδ (hfc.comp hcv) hcvΨ]
    exact IsPathInvariant.congr Θ _ _ fun t => rfl
  rw [Finset.sum_const] at hsum
  have hpow : (-1 : ℂ) ^ P.card = 1 := by
    have h := congrArg (fun d : Additive Circle => (d.toMul : ℂ)) hsum
    simpa [Complex.exp_pi_mul_I, Circle.coe_exp] using h
  have hcard : (w ∩ {m | θ m = 1}).ncard = P.card := by
    rw [← Set.ncard_coe_finset, hP, hfin'.coe_toFinset,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext m
    exact ⟨fun h => ⟨⟨m, h.2⟩, h.1, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.2⟩⟩
  rw [hcard]
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 hpow

omit [T2Space M] [CompactSpace M] in
/-- The points where a parallel section of a flat connection vanishes form an open set. -/
theorem isClosed_support : IsClosed σ.support := by
  refine ⟨isOpen_iff_mem_nhds.2 fun m hm => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  have hux : σ.toSection i x = 0 := by
    by_contra h
    exact hm ⟨i, x, hx, rfl, h⟩
  obtain ⟨r, hr, g, hsub, hg, -⟩ :=
    exists_flatGauge c.isConnection (σ.flat i) (univ_mem (f := 𝓝 x)) hx
  have hbd : ball x r ⊆ A.domain i := fun y hy => (hsub hy).1
  refine Filter.mem_of_superset ((A.isOpen_image i _ isOpen_ball hbd).mem_nhds
    (mem_image_of_mem _ (mem_ball_self hr))) ?_
  rintro _ ⟨y, hy, rfl⟩ hys
  refine ne_zero_of_mem_support (hbd hy) hys (spinValue_eq_zero (σ.isZeroForm.2.2.1 i y) ?_)
  have h := flatGauge_section_const c.isConnection σ.isZeroForm
    (fun x hx => σ.parallel i x (hbd hx)) hbd hg (mem_ball_self hr) hy
  rw [hux, show spinValue (0 : End3) = 0 from
    map_zero FarTopology.Excision.ParallelFrame.spinCLM, mul_zero, zero_mul] at h
  rcases mul_eq_zero.1 h.symm with h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd (hg y hy).1 (by simp [h''])
    · exact h''
  · exact absurd (hg y hy).1 (by simp [star_eq_zero.1 h'])

/-- **With an odd curve a parallel section vanishes.**  On a connected manifold a flat connection
marked by a curve that crosses a regular fibre of a map to the circle an odd number of times has
no parallel section but zero. -/
theorem eq_zero_of_odd [PreconnectedSpace M] (hA : A.IsOriented) (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (hθ1 : ∀ m, ‖θ m‖ = 1) (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0)
    (hw : IsTransverseCurve I θ w) (hodd : Odd (w ∩ {m | θ m = 1}).ncard) :
    σ.toSection = 0 := by
  rcases isClopen_iff.1 ⟨σ.isClosed_support, σ.isOpen_support⟩ with h | h
  · funext i x
    by_cases hx : x ∈ A.domain i
    · by_contra hne
      have : A.chart i x ∈ σ.support := ⟨i, x, hx, rfl, hne⟩
      rw [h] at this
      exact notMem_empty _ this
    · exact σ.isZeroForm.2.1 i x hx
  · exact absurd (σ.even_ncard_inter hA hθ hθ1 hreg hw fun m _ => h ▸ mem_univ m)
      (Nat.not_even_iff_odd.2 hodd)

end FlatSection

end GaugeAnalysis
