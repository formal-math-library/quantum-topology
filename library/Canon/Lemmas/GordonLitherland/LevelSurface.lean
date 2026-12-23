/-
A surface with the edge of given surfaces that crosses each of them in circles.
-/
import Canon.Lemmas.GordonLitherland.EdgeChart
import Canon.Lemmas.GordonLitherland.LineLink
import Canon.Lemmas.GordonLitherland.LinkAngle
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.GordonLitherland.SurfaceRegularValue
import Canon.Lemmas.Knot.SeifertRegularLevel
import Canon.Lemmas.Knot.TubeAngleEdge
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A level surface crossing given surfaces

Let finitely many surfaces have a link as edge and leave it along the zero direction of a tube
whose parallels have linking integral zero with the link.  A regular level of the angle of the
link, transverse to each surface, crosses each of them as in `IsCrossedPair`.

## Main results

* `Knot.GordonLitherland.exists_crossedPairs`: the level surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory AddCircle

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n}

/-- A number at distance at least one from the multiples of `4π` in `[1, 4π - 1]` has not the
class of a number of modulus less than one. -/
theorem coe_ne_of_mem_Ioo {c s : ℝ} (hc : c ∈ Ioo 1 (4 * Real.pi - 1)) (hs : |s| < 1) :
    (s : AddCircle (4 * Real.pi)) ≠ c := by
  intro h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul] at hk
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  rcases le_or_gt k (-1) with hk1 | hk1
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    nlinarith [hc.1, hc.2, Real.pi_pos]
  · have : (0 : ℝ) ≤ k := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
    nlinarith [hc.1, hc.2, Real.pi_pos]

/-- **The crossed pairs of a level surface.**  If the parallels of the tube `T` have linking
integral zero with the whole link, there is a compact surface `S` with edge `L` such that every
surface of a given finite family, each with edge `L` and leaving it along a vector on which the
disc coordinate of `T` has a nonzero real derivative, forms a crossed pair with `S`. -/
theorem exists_crossedPairs {κ : Type*} [Finite κ] (T : Tube L)
    (hT : ∀ j, ∑ i, linkingIntegral (L i) (fun t => T j (t, 1)) = 0) (F : κ → Set E3)
    (hcpt : ∀ k, IsCompact (F k)) (hint : ∀ k, ∀ p ∈ F k \ L.carrier, IsSurfaceAt (F k) p)
    (hedge : ∀ k, ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt (F k) L.carrier p)
    (hdir : ∀ k j t, ∃ a ∈ posTangentConeAt (F k) (L j t), ∃ r : ℝ, r ≠ 0 ∧
      fderiv ℝ (T.discCoordE j) (L j t) a = (r : ℂ)) :
    ∃ S : Set E3, ∀ k, ∃ (m : ℕ) (c : Link (𝓡 3) E3 m), IsCrossedPair L c (F k) S := by
  classical
  obtain ⟨σ, ψ, hσ, hψ, hψT, R, hfar⟩ := exists_angleMap T hT
  have hKc : IsClosed L.carrier := L.isClosed_carrier
  -- the value
  have hae : ∀ᵐ c : ℝ, IsRegularValueOn ψ L.carrierᶜ (c : AddCircle (4 * Real.pi)) ∧
      (∀ k, ∀ p ∈ F k \ L.carrier, ψ p = (c : AddCircle (4 * Real.pi)) →
        ∀ (U : Set E3) (f : E3 → ℝ), IsOpen U → p ∈ U → ContDiffOn ℝ ∞ f U →
        (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) →
          ∃ w ∈ tangentConeAt ℝ (F k) p, fderiv ℝ f p w ≠ 0) ∧ c ≠ 2 * Real.pi :=
    (ae_isRegularValueOn hψ).and ((eventually_all.2 fun k =>
      ae_exists_tangent_fderiv_ne_zero (hint k) hψ).and
        (compl_mem_ae_iff.2 (measure_singleton (2 * Real.pi))))
  have hpos : volume (Ioo (1 : ℝ) (4 * Real.pi - 1)) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume ⟨2, by norm_num, by linarith [Real.pi_gt_three]⟩).ne'
  obtain ⟨c, hcI, hreg, hregF, hc2⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hae)
  set S : Set E3 := L.carrier ∪ {x | ψ x = (c : AddCircle (4 * Real.pi))} with hS
  have hScl : IsClosed S := isClosed_union_levelSet_of_hasSmoothLiftsOn hKc hψ _
  have hSb : Bornology.IsBounded S := by
    refine L.isCompact_carrier.isBounded.union ((Metric.isBounded_ball (x := (0 : E3))
      (r := R)).subset fun x hx => ?_)
    rw [mem_ball_zero_iff]
    by_contra hle
    obtain ⟨s, hs, hsx⟩ := hfar x (not_lt.1 hle)
    exact coe_ne_of_mem_Ioo hcI hs (hsx.trans hx)
  have hScpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hSb
  have hLS : L.carrier ⊆ S := subset_union_left
  -- the chart at a point of the edge
  have hedge' : ∀ k, ∀ p ∈ L.carrier, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
      p ∈ φ.source ∧ φ '' (φ.source ∩ F k) = φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} ∧
        φ '' (φ.source ∩ S) = φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} ∧
        φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} := by
    intro k p hp
    obtain ⟨j, t, rfl⟩ : ∃ j t, L j t = p := by
      simpa [Link.carrier] using hp
    set e : ℂ := Complex.exp (-(σ j * c / 2 : ℝ) * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have heim : e.im ≠ 0 := by
      have h1 : e.im = -Real.sin (σ j * c / 2) := by
        rw [he, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      have hsin : Real.sin (c / 2) ≠ 0 := by
        intro h
        rw [Real.sin_eq_zero_iff] at h
        obtain ⟨m, hm⟩ := h
        have h0 : (0 : ℝ) < m := by nlinarith [hcI.1, Real.pi_pos]
        have h2 : (m : ℝ) < 2 := by nlinarith [hcI.2, Real.pi_pos]
        obtain rfl : m = 1 := by
          have h0' : (0 : ℤ) < m := by exact_mod_cast h0
          have h2' : m < (2 : ℤ) := by exact_mod_cast h2
          omega
        exact hc2 (by push_cast at hm; linarith)
      rcases hσ j with h | h <;> rw [h1, h] <;> simp [neg_div, hsin]
    set W : E3 → ℂ := T.discCoordE j with hW
    let Lf : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (e • (1 : ℂ →L[ℝ] ℂ))
    let Lh : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (e • (1 : ℂ →L[ℝ] ℂ))
    set U : Set E3 := T j '' (univ ×ˢ Metric.ball (0 : ℂ) 1) with hU
    have hUo : IsOpen U := T.isOpen_image_prod j Metric.isOpen_ball
    have hUr : U ⊆ range (T j) := image_subset_range _ _
    have hpU : L j t ∈ U := ⟨(t, 0), ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, T.core j t⟩
    have hWd : DifferentiableAt ℝ W (L j t) :=
      ((T.contDiffOn_discCoordE j).contDiffAt
        ((T.isOpen_range j).mem_nhds (hUr hpU))).differentiableAt (by simp)
    have hWU : ContDiffOn ℝ ∞ W U := (T.contDiffOn_discCoordE j).mono hUr
    have key : ∀ x ∈ U, (x ∈ L.carrier ↔ Lf (W x) = 0 ∧ Lh (W x) = 0) ∧
        (x ∈ S ↔ Lf (W x) = 0 ∧ 0 ≤ Lh (W x)) := by
      rintro _ ⟨⟨u, z⟩, ⟨-, hz⟩, rfl⟩
      have hval : Lf (W (T j (u, z))) = (e * z).im ∧ Lh (W (T j (u, z))) = (e * z).re := by
        simp [Lf, Lh, hW]
      rw [hval.1, hval.2]
      have hcar : T j (u, z) ∈ L.carrier ↔ z = 0 := by
        refine ⟨fun h => ?_, fun h => by rw [h, T.core]; exact L.apply_mem_carrier j u⟩
        obtain ⟨i, s, hs⟩ : ∃ i s, L i s = T j (u, z) := by simpa [Link.carrier] using h
        rw [← T.core i s] at hs
        exact (T.injective hs).2.1.symm
      by_cases hz0 : z = 0
      · have hmem := hcar.2 hz0
        simp [hz0] at hmem ⊢
        exact ⟨hmem, hLS hmem⟩
      · refine ⟨iff_of_false (fun h => hz0 (hcar.1 h)) fun h =>
          hz0 ((mul_eq_zero.1 (Complex.ext h.2 h.1)).resolve_left he0), ?_⟩
        rw [← Tube.coe_two_mul_arg_eq_iff (hσ j) hz0 c,
          ← hψT j u z hz0 (mem_ball_zero_iff.1 hz).le]
        simp [hS, mt hcar.1 hz0]
    obtain ⟨a, ha, r, hr, har⟩ := hdir k j t
    obtain ⟨b, hb⟩ := T.exists_fderiv_discCoordE_eq j (hUr hpU) e⁻¹
    have hd : ∀ (A : ℂ →L[ℝ] ℝ) (x : E3),
        fderiv ℝ (fun y => A (W y)) (L j t) x = A (fderiv ℝ W (L j t) x) := fun A x =>
      congrArg (fun B : E3 →L[ℝ] ℝ => B x) (A.hasFDerivAt.comp _ hWd.hasFDerivAt).fderiv
    refine exists_chart_halfPlanes hUo hpU (hedge k _ hp) hp (α := fun x => Lf (W x))
      (β := fun x => Lh (W x)) (Lf.contDiff.comp_contDiffOn hWU) (Lh.contDiff.comp_contDiffOn hWU)
      (Set.ext fun x => and_congr_left fun hx => (key x hx).2)
      (Set.ext fun x => and_congr_left fun hx => (key x hx).1) ha ?_ (b := b) ?_ ?_
    · rw [hd, har]
      simp [Lf, hr, heim]
    · rw [hd, hb]
      simp [Lf, he0]
    · rw [hd, hb]
      simp [Lh, he0]
  have hsurfS : ∀ p ∈ S \ L.carrier, IsSurfaceAt S p := fun p hp =>
    isSurfaceAt_levelSet_of_isRegularValueOn hKc hψ hreg hp
  refine ⟨S, fun k => ?_⟩
  -- the chart at a common point off the edge
  have hcross : ∀ p ∈ (F k ∩ S) \ L.carrier, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
      p ∈ φ.source ∧ φ.source ⊆ L.carrierᶜ ∧
        φ '' (φ.source ∩ F k) = φ.target ∩ {y : E3 | y 0 = 0} ∧
        φ '' (φ.source ∩ S) = φ.target ∩ {y : E3 | y 1 = 0} := by
    rintro p ⟨⟨hpF, hpS⟩, hpL⟩
    have hpc : ψ p = (c : AddCircle (4 * Real.pi)) := hpS.resolve_left hpL
    obtain ⟨φ, hφ, hpφ, hFφ⟩ := hint k p ⟨hpF, hpL⟩
    obtain ⟨U₀, hU₀, hpU₀, f, hf, hfψ⟩ := hψ p hpL
    obtain ⟨w, hw, hwf⟩ := hregF k p ⟨hpF, hpL⟩ hpc U₀ f hU₀ hpU₀ hf hfψ
    have hw0 := (mem_tangentConeAt_iff_of_surfaceChart hφ hFφ hpφ hpF).1 hw
    set U : Set E3 := φ.source ∩ ((U₀ ∩ L.carrierᶜ) ∩ f ⁻¹' Metric.ball (f p) (4 * Real.pi))
      with hU
    have hUo : IsOpen U := φ.open_source.inter
      ((hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hU₀.inter hKc.isOpen_compl) Metric.isOpen_ball)
    have hpU : p ∈ U := ⟨hpφ, ⟨hpU₀, hpL⟩, Metric.mem_ball_self (by positivity)⟩
    have hφs : ContDiffOn ℝ ∞ φ φ.source := by
      have h := contMDiffOn_of_mem_maximalAtlas hφ
      rwa [contMDiffOn_iff_contDiffOn] at h
    set g₀ : E3 → ℝ := fun q => φ q 0 with hg₀
    set g₁ : E3 → ℝ := fun q => f q - f p with hg₁
    have hg₀d : ∀ x, fderiv ℝ g₀ p x = fderiv ℝ φ p x 0 := fun x => by
      have h0 : HasFDerivAt g₀ ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).comp
          (fderiv ℝ φ p)) p := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp p
        (differentiableAt_chart hφ hpφ).hasFDerivAt
      rw [h0.fderiv]
      rfl
    set v : E3 := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1) with hv
    have hv0 : fderiv ℝ g₀ p v ≠ 0 := by
      rw [hg₀d, hv, fderiv_chart_comp_symm hφ hpφ]
      simp
    have hw0' : fderiv ℝ g₀ p w = 0 := by rw [hg₀d, hw0]
    have hw1 : fderiv ℝ g₁ p w ≠ 0 := by
      rw [hg₁, fderiv_sub_const]
      exact hwf
    obtain ⟨χ, hχ, hpχ, hχU, hχc⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv (U := U) hUo
      (p := p) hpU
      (contMDiffOn_iff_contDiffOn.2 ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ
        ).contDiff.comp_contDiffOn (hφs.mono inter_subset_left)))
      (contMDiffOn_iff_contDiffOn.2 ((hf.mono fun q hq => hq.2.1.1).sub contDiffOn_const))
      (v := v) (w := w) (by rw [mfderiv_eq_fderiv]; exact hv0)
      (by rw [mfderiv_eq_fderiv]; exact hw0') (by rw [mfderiv_eq_fderiv]; exact hw1)
    refine ⟨χ, hχ, hpχ, fun q hq => (hχU hq).2.1.2, ?_, ?_⟩
    · refine Subset.antisymm ?_ fun y ⟨hy, hy0⟩ => ?_
      · rintro _ ⟨q, ⟨hq, hqF⟩, rfl⟩
        refine ⟨χ.map_source hq, ?_⟩
        rw [mem_ofPred_eq, (hχc q hq).1]
        exact (hFφ ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ F k from ⟨(hχU hq).1, hqF⟩) :
          φ q ∈ φ.target ∩ _).2
      · have hq := χ.map_target hy
        refine ⟨χ.symm y, ⟨hq, ?_⟩, χ.right_inv hy⟩
        rw [mem_ofPred_eq, ← χ.right_inv hy, (hχc _ hq).1] at hy0
        obtain ⟨q', ⟨hq', hqF'⟩, he⟩ : φ (χ.symm y) ∈ φ '' (φ.source ∩ F k) :=
          hFφ ▸ ⟨φ.map_source (hχU hq).1, hy0⟩
        rwa [← φ.injOn hq' (hχU hq).1 he]
    · have hiff : ∀ q ∈ χ.source, (q ∈ S ↔ χ q 1 = 0) := fun q hq => by
        obtain ⟨-, ⟨hq0, hqL⟩, hqb⟩ := hχU hq
        rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hqb
        rw [(hχc q hq).2, sub_eq_zero, hS, mem_union, or_iff_right hqL, mem_ofPred_eq, ← hpc,
          ← hfψ q hq0, ← hfψ p hpU₀]
        exact ⟨fun h => eq_of_coe_eq_of_abs_sub_lt h
          (by rwa [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]), fun h => by rw [h]⟩
      refine Subset.antisymm ?_ fun y ⟨hy, hy1⟩ => ?_
      · rintro _ ⟨q, ⟨hq, hqS⟩, rfl⟩
        exact ⟨χ.map_source hq, (hiff q hq).1 hqS⟩
      · have hq := χ.map_target hy
        exact ⟨χ.symm y, ⟨hq, (hiff _ hq).2 (by rwa [χ.right_inv hy])⟩, χ.right_inv hy⟩
  -- the circles
  set K : Set E3 := (F k ∩ S) \ L.carrier with hK
  have hnear : ∀ p ∈ L.carrier, ∃ N ∈ 𝓝 p, Disjoint K N := by
    intro p hp
    obtain ⟨φ, -, hpφ, hFφ, hSφ, hLφ⟩ := hedge' k p hp
    refine ⟨φ.source, φ.open_source.mem_nhds hpφ, disjoint_left.2 fun q hq hqφ => hq.2 ?_⟩
    have h1 : φ q ∈ φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} :=
      hFφ ▸ mem_image_of_mem φ ⟨hqφ, hq.1.1⟩
    have h2 : φ q ∈ φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} :=
      hSφ ▸ mem_image_of_mem φ ⟨hqφ, hq.1.2⟩
    obtain ⟨q', ⟨hq', hqL⟩, he⟩ : φ q ∈ φ '' (φ.source ∩ L.carrier) :=
      hLφ ▸ ⟨h1.1, h1.2.1, h2.2.1⟩
    rwa [← φ.injOn hq' hqφ he]
  have hKcl : IsClosed K := by
    refine isClosed_of_closure_subset fun q hq => ?_
    have hq' : q ∈ F k ∩ S :=
      closure_minimal sdiff_subset ((hcpt k).isClosed.inter hScl) hq
    refine ⟨hq', fun hqL => ?_⟩
    obtain ⟨N, hN, hdis⟩ := hnear q hqL
    obtain ⟨x, hxN, hxK⟩ := mem_closure_iff_nhds.1 hq N hN
    exact disjoint_left.1 hdis hxK hxN
  have hKcpt : IsCompact K := (hcpt k).of_isClosed_subset hKcl fun q hq => hq.1.1
  obtain ⟨m, C, hC⟩ := exists_link_of_lineCharts hKcpt fun p hp => by
    obtain ⟨φ, hφ, hpφ, hφL, hFφ, hSφ⟩ := hcross p hp
    refine ⟨φ, hφ, hpφ, fun q hq => ⟨fun hqK => ⟨?_, ?_⟩, fun h => ?_⟩⟩
    · exact (hFφ ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ F k from ⟨hq, hqK.1.1⟩) :
        φ q ∈ φ.target ∩ _).2
    · exact (hSφ ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ S from ⟨hq, hqK.1.2⟩) :
        φ q ∈ φ.target ∩ _).2
    · obtain ⟨q₁, ⟨hq₁, hq₁F⟩, he₁⟩ : φ q ∈ φ '' (φ.source ∩ F k) :=
        hFφ ▸ ⟨φ.map_source hq, h.1⟩
      obtain ⟨q₂, ⟨hq₂, hq₂S⟩, he₂⟩ : φ q ∈ φ '' (φ.source ∩ S) :=
        hSφ ▸ ⟨φ.map_source hq, h.2⟩
      exact ⟨⟨φ.injOn hq₁ hq he₁ ▸ hq₁F, φ.injOn hq₂ hq he₂ ▸ hq₂S⟩, hφL hq⟩
  have hLF : L.carrier ⊆ F k := fun p hp => by
    obtain ⟨φ, -, hpφ, hFφ, hLφ⟩ := hedge k p hp
    have h1 : φ p ∈ φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} :=
      hLφ ▸ mem_image_of_mem φ ⟨hpφ, hp⟩
    obtain ⟨q, ⟨hq, hqF⟩, he⟩ : φ p ∈ φ '' (φ.source ∩ F k) :=
      hFφ ▸ ⟨h1.1, h1.2.1, h1.2.2.ge⟩
    rwa [← φ.injOn hq hpφ he]
  refine ⟨m, C, hcpt k, hScpt, hint k, hsurfS, ?_, ?_, fun p hp => ?_, hedge' k⟩
  · rw [hC, hK, union_sdiff_cancel (subset_inter hLF hLS)]
  · rw [hC, hK]
    exact disjoint_sdiff_right
  · rw [hC] at hp
    obtain ⟨φ, hφ, hpφ, -, hFφ, hSφ⟩ := hcross p hp
    exact ⟨φ, hφ, hpφ, hFφ, hSφ⟩

end Knot.GordonLitherland
