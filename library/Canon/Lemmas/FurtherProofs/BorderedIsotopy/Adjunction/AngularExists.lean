/-
Births have angular fields.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.AngularField
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.CrossingField
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.SmoothReading
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Birth

/-!
# Angular fields of births

In the disc of a birth the upward field crosses the line of the α-curves and the graph of the
β-circles.  One of two fields with opposite sides along the β-circles leaves the line and the graph
to the same side, so it can be replaced by the upward field, or its negative, in the disc, and has
no zero there.

## Main results

* `BorderedFloer.Isotopy.exists_isAngularField`: the field.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField
  BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The α-curves lie in their union. -/
private theorem alphaCurve_mem {H : AnalyticBorderedDiagram Z}
    (i : Fin H.alphaCount ⊕ Fin (2 * k)) (s : Circle) : alphaCurve H i s ∈ H.alphaSet := by
  rcases i with i | i
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩))
  · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩)

namespace BirthDisc

variable {H : AnalyticBorderedDiagram Z} (D : BirthDisc H) {g : ℝ → ℝ} {V : H.Surface → ℂ}

/-- The side of the graphs parallel to that of `g` to which a field points. -/
def graphSide (g : ℝ → ℝ) (V : H.Surface → ℂ) (p : H.Surface) : ℝ :=
  (conj (1 + ((deriv g (D.chart p).re : ℝ) : ℂ) * Complex.I) * reading D.chart p (V p)).im

/-- Along a circle on the graph it is the side of the velocity. -/
theorem exists_graphSide (hg : Differentiable ℝ g) {γ : Circle → H.Surface} {s : Circle}
    (hγ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ s) (hs : γ s ∈ D.chart.source)
    (hA : ∀ t, γ t ∈ D.chart.source → (D.chart (γ t)).im = g (D.chart (γ t)).re) :
    ∃ r : ℝ, ∀ V : H.Surface → ℂ, CPT.planeDet (reading D.chart (γ s)) *
      (conj (velocity γ s) * V (γ s)).im = r * D.graphSide g V (γ s) := by
  set L := reading D.chart (γ s) (velocity γ s) with hL
  have h := hasDerivAt_reading_velocity D.chart_mem hγ hs
  have h0 : γ (s * Circle.exp 0) = γ s := by rw [Circle.exp_zero, mul_one]
  have hre : HasDerivAt (fun θ : ℝ => (D.chart (γ (s * Circle.exp θ))).re) L.re 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h)
  have him : HasDerivAt (fun θ : ℝ => (D.chart (γ (s * Circle.exp θ))).im) L.im 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h)
  have hct : ContinuousAt (fun θ : ℝ => γ (s * Circle.exp θ)) 0 :=
    ContinuousAt.comp (g := γ) (by rw [Circle.exp_zero, mul_one]; exact hγ.continuousAt)
      (by fun_prop)
  have hgr : HasDerivAt (fun θ : ℝ => (D.chart (γ (s * Circle.exp θ))).im)
      (deriv g (D.chart (γ s)).re * L.re) 0 := by
    refine (HasDerivAt.comp 0 (h₂ := g) (h := fun θ : ℝ => (D.chart (γ (s * Circle.exp θ))).re)
      (by rw [h0]; exact (hg _).hasDerivAt) hre).congr_of_eventuallyEq ?_
    filter_upwards [hct.preimage_mem_nhds (D.chart.open_source.mem_nhds (by rwa [h0]))] with θ hθ
    exact hA _ hθ
  have e : L = (L.re : ℂ) * (1 + ((deriv g (D.chart (γ s)).re : ℝ) : ℂ) * Complex.I) :=
    Complex.ext (by simp) (by rw [him.unique hgr]; simp [mul_comm])
  refine ⟨L.re, fun V => ?_⟩
  rw [← im_conj_mul_apply, ← hL, graphSide, e, map_mul, Complex.conj_ofReal, mul_assoc,
    Complex.im_ofReal_mul]
  simp

/-- The side is the same at all points of the graph. -/
theorem graphSide_mul_pos (hg : ContDiff ℝ ∞ g) (hV : IsContinuousField V)
    (h0 : ∀ p ∈ D.chart.source, (D.chart p).im = g (D.chart p).re → D.graphSide g V p ≠ 0)
    {p q : H.Surface} (hp : p ∈ D.chart.source) (hpg : (D.chart p).im = g (D.chart p).re)
    (hq : q ∈ D.chart.source) (hqg : (D.chart q).im = g (D.chart q).re) :
    0 < D.graphSide g V p * D.graphSide g V q := by
  have ht : ∀ z, z ∈ D.chart.target := fun z => D.target_eq ▸ mem_univ z
  set σ : ℝ → H.Surface := fun x => D.chart.symm (x + g x * Complex.I)
  have hσ : ∀ x, σ x ∈ D.chart.source ∧ D.chart (σ x) = x + g x * Complex.I := fun x =>
    ⟨D.chart.map_target (ht _), D.chart.right_inv (ht _)⟩
  have hσp : ∀ {p}, p ∈ D.chart.source → (D.chart p).im = g (D.chart p).re →
      σ (D.chart p).re = p := fun {p} hp hpg => by
    simp only [σ]
    rw [← hpg, Complex.re_add_im, D.chart.left_inv hp]
  have hσc : Continuous σ := (continuousOn_univ.1 (D.target_eq ▸ D.chart.continuousOn_symm)).comp
    (Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp hg.continuous).mul
      continuous_const))
  set F : ℝ → ℝ := fun x => D.graphSide g V (σ x)
  have hF : Continuous F := by
    have h1 : Continuous fun x => reading D.chart (σ x) (V (σ x)) :=
      (continuousOn_reading D.chart_mem hV).comp_continuous hσc fun x => (hσ x).1
    have h2 : F = fun x => (conj (1 + ((deriv g x : ℝ) : ℂ) * Complex.I) *
        reading D.chart (σ x) (V (σ x))).im := funext fun x => by
      simp only [F, graphSide, (hσ x).2]
      simp
    rw [h2]
    have h3 := hg.continuous_deriv (by simp)
    fun_prop
  have hF0 : ∀ x, F x ≠ 0 := fun x => h0 _ (hσ x).1 (by rw [(hσ x).2]; simp)
  rw [← hσp hp hpg, ← hσp hq hqg]
  by_contra hle
  have h1 : F (D.chart p).re * F (D.chart q).re < 0 :=
    lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero (hF0 _) (hF0 _))
  obtain ⟨x, hx⟩ : ∃ x, F x = 0 := by
    rcases mul_neg_iff.1 h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mem_range_of_exists_le_of_exists_ge hF ⟨_, hb.le⟩ ⟨_, ha.le⟩
    · exact mem_range_of_exists_le_of_exists_ge hF ⟨_, ha.le⟩ ⟨_, hb.le⟩
  exact hF0 x hx

/-- Along the α-curves it is the side of the line of height one. -/
theorem exists_side_alpha {i : Fin H.alphaCount ⊕ Fin (2 * k)} {s : Circle}
    (hs : alphaCurve H i s ∈ D.chart.source) :
    ∃ r : ℝ, ∀ V : H.Surface → ℂ, CPT.planeDet (reading D.chart (alphaCurve H i s)) *
      (conj (velocity (alphaCurve H i) s) * V (alphaCurve H i s)).im =
        r * D.graphSide (fun _ => 1) V (alphaCurve H i s) :=
  D.exists_graphSide (differentiable_const 1) ((alphaCurve_spec H i).2 s
    fun h => D.puncture_notMem (h ▸ hs)).1 hs fun t ht =>
      (D.mem_alphaSet_iff _ ht).1 (alphaCurve_mem i t)

/-- Along the β-circles it is the side of their graph. -/
theorem exists_side_beta {j : Fin H.genus} {s : Circle} (hs : H.beta j s ∈ D.chart.source) :
    ∃ r : ℝ, ∀ V : H.Surface → ℂ, CPT.planeDet (reading D.chart (H.beta j s)) *
      (conj (velocity (H.beta j) s) * V (H.beta j s)).im =
        r * D.graphSide D.profile V (H.beta j s) :=
  D.exists_graphSide (D.contDiff_profile.differentiable (by simp))
    ((H.circle_spec.1 j).1.contMDiff s) hs fun t ht => (D.mem_betaSet_iff _ ht).1
      (mem_iUnion.2 ⟨j, mem_range_self t⟩)

/-- The chart keeps the orientation. -/
theorem planeDet_reading_pos {a : H.Surface} (ha : a ∈ D.chart.source) :
    0 < CPT.planeDet (reading D.chart a) :=
  D.planeDet_pos a ha

/-- **The field of a disc** where a crossing field leaves both families to the same side. -/
theorem exists_isAngularField_of_side {f : ℂ → ℝ} (hf : IsEndProfile H f)
    (h : IsCrossingField H f V) {p q : H.Surface} (hp : p ∈ D.chart.source) (hpα : p ∈ H.alphaSet)
    (hq : q ∈ D.chart.source) (hqβ : q ∈ H.betaSet)
    (hpq : 0 < D.graphSide (fun _ => 1) V p * D.graphSide D.profile V q) :
    ∃ V', Strips.IsAngularField H V' ∧ ∀ a ∈ D.disc, V' a ≠ 0 := by
  set ε := D.graphSide (fun _ => 1) V p with hε
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul hpq.ne'
  -- the sides in the chart
  have hα : ∀ a ∈ D.chart.source, a ∈ H.alphaSet → 0 < ε * D.graphSide (fun _ => 1) V a := by
    intro a ha haα
    refine D.graphSide_mul_pos contDiff_const h.continuous (fun b hb hbg => ?_) hp
      ((D.mem_alphaSet_iff _ hp).1 hpα) ha ((D.mem_alphaSet_iff _ ha).1 haα)
    have hne : b ≠ H.puncture := fun e => D.puncture_notMem (e ▸ hb)
    obtain ⟨i, s, rfl⟩ := exists_alphaCurve H ((D.mem_alphaSet_iff _ hb).2 hbg) hne
    obtain ⟨r, hr⟩ := D.exists_side_alpha hb
    exact right_ne_zero_of_mul ((hr V).symm.trans_ne
      (mul_ne_zero (D.planeDet_reading_pos hb).ne' (h.cross_alpha i s hne)))
  have hβ : ∀ a ∈ D.chart.source, a ∈ H.betaSet → 0 < ε * D.graphSide D.profile V a := by
    intro a ha haβ
    have h1 := D.graphSide_mul_pos D.contDiff_profile h.continuous (fun b hb hbg => ?_) hq
      ((D.mem_betaSet_iff _ hq).1 hqβ) ha ((D.mem_betaSet_iff _ ha).1 haβ)
    · have h2 := mul_pos hpq h1
      rw [mul_assoc, ← mul_assoc (D.graphSide D.profile V q), mul_left_comm] at h2
      exact pos_of_mul_pos_right h2 (mul_self_nonneg _)
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 ((D.mem_betaSet_iff _ hb).2 hbg)
      obtain ⟨r, hr⟩ := D.exists_side_beta hb
      exact right_ne_zero_of_mul ((hr V).symm.trans_ne
        (mul_ne_zero (D.planeDet_reading_pos hb).ne' (h.cross_beta j s)))
  -- the field
  obtain ⟨χ, hχs, hχ1, hχI⟩ := exists_tsupport_one_of_isOpen_isClosed D.chart.open_source
    isClosed_closure.isCompact D.isClosed_disc D.disc_subset
  have hχ0 : ∀ a ∉ D.chart.source, χ a = 0 := fun a ha =>
    image_eq_zero_of_notMem_tsupport fun h => ha (hχs h)
  set W : H.Surface → ℂ := fun a => (χ a : ℂ) * constantReading D.chart (ε * Complex.I) a +
    ((1 - χ a : ℝ) : ℂ) * V a with hW
  have hW0 : ∀ a ∉ D.chart.source, W a = V a := fun a ha => by simp [hW, hχ0 a ha]
  have hread : ∀ a ∈ D.chart.source, reading D.chart a (W a) =
      (χ a : ℂ) * (ε * Complex.I) + ((1 - χ a : ℝ) : ℂ) * reading D.chart a (V a) := fun a ha => by
    simp only [hW, ← Complex.real_smul, map_add, map_smul]
    rw [reading_constantReading D.chart_mem _ ha]
  have hside : ∀ (g : ℝ → ℝ), ∀ a ∈ D.chart.source, 0 < ε * D.graphSide g V a →
      D.graphSide g W a ≠ 0 := fun g a ha hpos h0 => by
    have e : D.graphSide g W a = χ a * ε + (1 - χ a) * D.graphSide g V a := by
      rw [graphSide, hread a ha, graphSide]
      simp
      ring
    have h1 : ε * D.graphSide g W a = χ a * (ε * ε) + (1 - χ a) * (ε * D.graphSide g V a) := by
      rw [e]; ring
    rw [h0, mul_zero] at h1
    have h2 : 0 < ε * ε := mul_self_pos.2 hε0
    rcases (hχI a).1.eq_or_lt with h3 | h3
    · rw [← h3] at h1; linarith
    · have := mul_pos h3 h2
      have := mul_nonneg (sub_nonneg.2 (hχI a).2) hpos.le
      linarith
  have hWc : IsCrossingField H f W := by
    refine ⟨fun φ hφ => ?_, fun i s hs => ?_, fun j s => ?_, fun a ha hr => ?_⟩
    · have h1 := isContinuousField_constantReading D.chart_mem χ.continuous hχs (ε * Complex.I) φ hφ
      have h2 : ContinuousOn (fun a => ((1 - χ a : ℝ) : ℂ) * component V φ a) φ.source :=
        (Complex.continuous_ofReal.comp (continuous_const.sub χ.continuous)).continuousOn.mul
          (h.continuous φ hφ)
      refine (h1.add h2).congr fun a _ => ?_
      show _ = component _ φ a + _
      simp only [component, hW]
      ring
    · by_cases hc : alphaCurve H i s ∈ D.chart.source
      · obtain ⟨r, hr⟩ := D.exists_side_alpha hc
        have hd := (D.planeDet_reading_pos hc).ne'
        have hr0 : r ≠ 0 := left_ne_zero_of_mul ((hr V).symm.trans_ne
          (mul_ne_zero hd (h.cross_alpha i s hs)))
        exact right_ne_zero_of_mul ((hr W).trans_ne (mul_ne_zero hr0
          (hside _ _ hc (hα _ hc (alphaCurve_mem i s)))))
      · rw [hW0 _ hc]
        exact h.cross_alpha i s hs
    · by_cases hc : H.beta j s ∈ D.chart.source
      · obtain ⟨r, hr⟩ := D.exists_side_beta hc
        have hd := (D.planeDet_reading_pos hc).ne'
        have hr0 : r ≠ 0 := left_ne_zero_of_mul ((hr V).symm.trans_ne
          (mul_ne_zero hd (h.cross_beta j s)))
        exact right_ne_zero_of_mul ((hr W).trans_ne (mul_ne_zero hr0 (hside _ _ hc (hβ _ hc
          (mem_iUnion.2 ⟨j, mem_range_self s⟩)))))
      · rw [hW0 _ hc]
        exact h.cross_beta j s
    · rw [component, hW0 a fun h' => disjoint_left.1 D.disjoint_source h' ha]
      exact h.near_puncture a ha hr
  refine hWc.exists_isAngularField hf D.isClosed_disc fun a ha h0 => ?_
  have h1 := hread a (D.disc_subset ha)
  rw [h0, map_zero, hχ1 ha] at h1
  simp [hε0] at h1

end BirthDisc

/-- **Births have angular fields.** -/
theorem exists_isAngularField {H : TwistedDiagram Z} (hH : H.IsBirth) :
    ∃ V, IsAngularField H V := by
  obtain ⟨H, D, rfl⟩ := hH
  obtain ⟨f, V, W, hf, hV, hW, hα, hβ⟩ := exists_opposite_fields H
  have ht : ∀ z, z ∈ D.chart.target := fun z => D.target_eq ▸ mem_univ z
  have hgraph : ∀ y : ℝ, D.chart.symm (y * Complex.I) ∈ D.chart.source ∧
      D.chart (D.chart.symm (y * Complex.I)) = y * Complex.I := fun y =>
    ⟨D.chart.map_target (ht _), D.chart.right_inv (ht _)⟩
  obtain ⟨p, hp, hpα⟩ : ∃ p ∈ D.chart.source, p ∈ H.alphaSet :=
    ⟨_, (hgraph 1).1, (D.mem_alphaSet_iff _ (hgraph 1).1).2 (by rw [(hgraph 1).2]; simp)⟩
  obtain ⟨q, hq, hqβ⟩ : ∃ q ∈ D.chart.source, q ∈ H.betaSet :=
    ⟨_, (hgraph (D.profile 0)).1, (D.mem_betaSet_iff _ (hgraph _).1).2
      (by rw [(hgraph _).2]; simp)⟩
  have key : ∀ {d r a b x y : ℝ}, d * x = r * a → d * y = r * b →
      a * b * (r * r) = x * y * (d * d) :=
    fun {d r a b x y} h h' => by linear_combination (-(r * b)) * h - d * x * h'
  have hαs : 0 < D.graphSide (fun _ => 1) V p * D.graphSide (fun _ => 1) W p := by
    have hne : p ≠ H.puncture := fun e => D.puncture_notMem (e ▸ hp)
    obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hpα hne
    obtain ⟨r, hr⟩ := D.exists_side_alpha hp
    have h := mul_pos (hα i s hne) (mul_self_pos.2 (D.planeDet_reading_pos hp).ne')
    rw [← key (hr V) (hr W)] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg r)
  have hβs : D.graphSide D.profile V q * D.graphSide D.profile W q < 0 := by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hqβ
    obtain ⟨r, hr⟩ := D.exists_side_beta hq
    have h := mul_neg_of_neg_of_pos (hβ j s) (mul_self_pos.2 (D.planeDet_reading_pos hq).ne')
    rw [← key (hr V) (hr W)] at h
    exact neg_of_mul_neg_left h (mul_self_nonneg r)
  have hs := mul_neg_of_pos_of_neg hαs hβs
  rw [mul_mul_mul_comm] at hs
  obtain ⟨V', hV', h0⟩ : ∃ V', Strips.IsAngularField H V' ∧ ∀ a ∈ D.disc, V' a ≠ 0 := by
    rcases mul_neg_iff.1 hs with h | h
    · exact D.exists_isAngularField_of_side hf hV hp hpα hq hqβ h.1
    · exact D.exists_isAngularField_of_side hf hW hp hpα hq hqβ h.2
  exact ⟨V', hV', h0⟩

end BorderedFloer.Isotopy
