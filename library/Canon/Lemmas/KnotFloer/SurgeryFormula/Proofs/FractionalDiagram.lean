/-
The triple of a fractional slope and the diagram of the surgery.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleDiagrams
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalFamily
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere

/-!
# The diagram of a fractional surgery

On a tube frame the lower circles, the family of a curve of band strands and the cores form a
triple diagram about any basepoint off them.  Its pair of the lower circles and the family is a
diagram of every surgery whose coefficient is the slope `N / q`, so an admissible one when
`N ≠ 0` and the knot lies in a simply connected manifold.

## Main definitions

* `KnotFloer.SurgeryFormula.IsFractionalSystem`: the curve with what is used of it.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.triple`: the triple.

## Main results

* `KnotFloer.SurgeryFormula.exists_isFractionalSystem`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_upperDisc`: its circles bound discs.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_complexDiagram`: with any waves.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.isDiagramOf_triple`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.isAdmissible_triple`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- *A fractional system*: band strands `L` of slope `N / q` with slots inside a family gap,
steep where they cross the lower circles and with middle levels off them, and their curve `γ`,
whose family does not disconnect the surface. -/
structure IsFractionalSystem (T : Knot.Tube K) (φ : Fin t → E3 → Y) (ι : S → Y)
    (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (N : ℤ) (ε b η : ℝ)
    (L : ℤ → ℝ → ℝ) (γ : Circle → S) : Prop where
  curve : IsFractionalCurve T ι a₀ δ₀ σ q N L γ
  strands : IsBandStrands q N ε b L
  frame : IsTubeFrame T φ ι F a₀ δ₀ σ
  injective : Injective ι
  gap : IsFamilyGap T φ ι F σ η
  slots : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η
  steep : ∀ j θ i, |θ| < 3 / 4 → L j θ ∈ F.level F.μ i → deriv (L j) θ ≠ 0
  free : ∀ l i, L l 0 ∉ F.level F.μ i
  preconnected : IsPreconnected (circleSet (fractionalFamily F γ))ᶜ

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)

include D

omit [RiemannSurface S] in
/-- No point lies on all three families. -/
theorem notMem_three {i j l : Fin (t + 1)} {u v s : Circle}
    (he : fractionalFamily F γ i u = F.core j v) : F.lower l s ≠ F.core j v := by
  intro hl
  obtain ⟨rfl, x, r, rfl, h⟩ :=
    D.curve.family_core_cases D.strands D.frame D.injective D.gap D.slots he
  rw [F.core_exp] at hl
  have hr : r ∈ F.level i l :=
    ((F.isRadial i).mem_iff l (r, 0) (by simp)).1 (hl ▸ mem_range_self s)
  rcases h with ⟨hi, -, hs, k, hk⟩ | ⟨rfl, -, m, rfl⟩
  · rw [translateHeight, div_eq_zero_iff, Real.sin_eq_zero_iff] at hs
    obtain ⟨n, hn⟩ := hs.resolve_right (by norm_num)
    refine F.zero_notMem i l (n - 2 * k) hi ?_
    convert hr using 1
    push_cast
    linarith
  · exact D.free m l hr

omit [RiemannSurface S] in
/-- A point of the band of the meridian at a height `|x| ≤ 1 / 4` on the radius of the longitude is
off the family when the strands are off it. -/
theorem segment_notMem {x : ℝ} (hx : |x| ≤ 1 / 4) (hfree : ∀ j, F.s₀ ≠ L j x) :
    F.band F.μ (F.s₀, x) ∉ circleSet (fractionalFamily F γ) := by
  intro h
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [fractionalFamily_self] at hu
    obtain ⟨m, hm⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective
      (s := F.s₀) (hx.trans (by norm_num))).1 ⟨u, hu⟩
    exact hfree m hm
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [fractionalFamily_exp γ hj] at hu
    exact hj (F.band_disjoint j F.μ _ _
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) (hx.trans_lt (by norm_num)) hu)

omit [RiemannSurface S] in
/-- A point of the band of the meridian at a height `0 < |x| ≤ 1 / 4` on the radius of the
longitude is off the three families when the strands are off it. -/
theorem point_notMem {x : ℝ} (hx : |x| ≤ 1 / 4) (h0 : x ≠ 0) (hfree : ∀ j, F.s₀ ≠ L j x) :
    F.band F.μ (F.s₀, x) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪
      circleSet F.core := by
  have hx1 : |x| < 1 := hx.trans_lt (by norm_num)
  rintro ((h | h) | h)
  · exact F.notMem_lower hx1 h
  · exact D.segment_notMem hx hfree h
  · exact F.notMem_core hx1 h0 h

/-- The triple diagram about a basepoint off the three families. -/
def triple [Nonempty S] (p : S)
    (hp : p ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core) :
    MultiDiagram 3 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := F.isOfType
  curve := ![F.lower, fractionalFamily F γ, F.core]
  w := fun _ => p
  curve_isSmoothEmbedding := by
    intro i
    fin_cases i
    exacts [F.lower_isSmoothEmbedding, D.curve.isSmoothEmbedding_family,
      F.isSmoothEmbedding_core]
  curve_disjoint := by
    intro i
    fin_cases i
    exacts [F.lower_disjoint,
      (D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots).disjoint,
      F.isCurveFamily_core.disjoint]
  transverse := by
    have hflip : ∀ {x y : ℂ}, ((starRingEnd ℂ) x * y).im ≠ 0 → ((starRingEnd ℂ) y * x).im ≠ 0 :=
      fun h => by
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        exact fun h' => h (by linarith)
    have h01 := D.curve.crosses_lower_family D.strands D.frame D.injective D.gap D.slots D.steep
    have h12 := D.curve.crosses_family_core D.strands D.frame D.injective D.gap D.slots
    intro i j hij m m' s u he
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01 m m' s u he,
      F.crosses_lower_core m m' s u he, hflip (h01 m' m u s he.symm),
      absurd rfl hij, h12 m m' s u he,
      hflip (F.crosses_lower_core m' m u s he.symm),
      hflip (h12 m' m u s he.symm), absurd rfl hij]
  no_triple_point := by
    intro i j l hij hjl hil m m' m''
    have key : ∀ m m' m'' x, x ∈ range (F.lower m) → x ∈ range (fractionalFamily F γ m') →
        x ∉ range (F.core m'') := by
      rintro m m' m'' x ⟨s, rfl⟩ ⟨u, hu⟩ ⟨v, hv⟩
      exact D.notMem_three (hu.trans hv.symm) hv.symm
    refine eq_empty_of_forall_notMem fun x hx => ?_
    fin_cases i <;> fin_cases j <;> fin_cases l
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact key _ _ _ x hx.1.1 hx.1.2 hx.2
      | exact key _ _ _ x hx.1.1 hx.2 hx.1.2
      | exact key _ _ _ x hx.1.2 hx.1.1 hx.2
      | exact key _ _ _ x hx.1.2 hx.2 hx.1.1
      | exact key _ _ _ x hx.2 hx.1.1 hx.1.2
      | exact key _ _ _ x hx.2 hx.1.2 hx.1.1
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ i => by
    fin_cases i
    exacts [fun h => hp (Or.inl (Or.inl h)), fun h => hp (Or.inl (Or.inr h)),
      fun h => hp (Or.inr h)]
  component := by
    intro i x hx
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hw : ∀ C : Set S, IsPreconnected Cᶜ → x ∉ C → p ∉ C →
        p ∈ connectedComponentIn Cᶜ x := fun C hC hx hp =>
      hC.subset_connectedComponentIn hx subset_rfl hp
    fin_cases i
    exacts [hw _ F.lower_isPreconnected hx fun h => hp (Or.inl (Or.inl h)),
      hw _ D.preconnected hx fun h => hp (Or.inl (Or.inr h)),
      hw _ F.core_isPreconnected hx fun h => hp (Or.inr h)]

end IsFractionalSystem

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- **Band strands have a fractional system** on a tube frame. -/
theorem exists_isFractionalSystem (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (hgap : IsFamilyGap T φ (level C ∘ Φ) F σ η) (hL : IsBandStrands q N ε b L)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    (hd : ∀ j θ i, |θ| < 3 / 4 → L j θ ∈ F.level F.μ i → deriv (L j) θ ≠ 0)
    (hfree : ∀ l i, L l 0 ∉ F.level F.μ i) :
    ∃ γ, IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ := by
  obtain ⟨γ, hγ, hfeet⟩ := exists_isFractionalCurve h hφ W hL hgap.toIsSlotGap hb
  exact ⟨γ, hγ, hL, W, fun x y e => Φ.injective (congrArg Prod.fst (h.injective e)), hgap, hb, hd,
    hfree, hγ.isPreconnected_family h hφ W hL hgap hb hfeet⟩

variable [Nonempty S] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

omit [T2Space X] [CompactSpace X] [Nonempty S] in
/-- **Graphs over the cores and the curve bound discs** of the upper piece of every filling of
slope `N / q`. -/
theorem IsFractionalSystem.exists_upperDisc
    (D : IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ) {r s : ℤ}
    (Fl : Filling oY T N q r s M oM) {wave : ℝ → ℝ} (hwave : Continuous wave)
    (hper : Periodic wave (2 * π)) (k : Fin (t + 1)) :
    ∃ E : C(closedBall (0 : ℂ) 1, M), range E ⊆ Fl.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        E z = (Fl.extend ∘ (level C ∘ Φ))
          (update (fun j => graphCircle (F.band j) wave) F.μ γ k u) := by
  obtain ⟨hιc, hιA⟩ := h.continuous_extend (Φ := Φ) Fl hφ
  have hS := (D.strands.isAngleStrands D.frame D.injective).isSlopeLevel
    (a₀ := a₀) D.frame.pos D.frame.le_one
  rcases eq_or_ne k F.μ with rfl | hk
  · obtain ⟨E, hE, hEu⟩ := hS.exists_disc Fl φ
    refine ⟨E, hE, fun z w hz => (hEu z w hz).trans ?_⟩
    rw [update_self]
    exact congrArg Fl.extend (D.curve.apply_eq w).symm
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (D.frame.index_eq ▸ hk)
    obtain ⟨E, hE, hEA, -, hEu⟩ := Fl.exists_sideDisc hφ i (c := 0) (by simp)
    have hinc : Topology.IsEmbedding fun u : Circle =>
        (⟨(u : ℂ), MOV.circle_mem_closedBall u⟩ : closedBall (0 : ℂ) 1) :=
      Topology.IsEmbedding.subtypeVal.codRestrict _ fun u => MOV.circle_mem_closedBall u
    have hf' : Topology.IsEmbedding fun u => Fl.extend (φ i (sidePoint 0 u)) := by
      convert hE.comp hinc using 1
      funext u
      exact (hEu _ u rfl).symm
    simp only [update_of_ne hk]
    refine exists_disc_graphCircle hιc hιA (F.isBand _) hwave hper
      (exists_upperDisc_of_range hf' (hιc.comp
        ((F.isBand _).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
          fun _ => by simp).contMDiff.continuous) ?_ ⟨E, hE, hEA, hEu⟩)
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx⟩ : (level C ∘ Φ) (graphCircle (F.band i.castSucc) 0 w) ∈
        range fun w => φ i (sidePoint 0 w) := by
      have := D.frame.level_core i.castSucc ▸
        mem_image_of_mem (level C ∘ Φ) (mem_range_self (f := graphCircle (F.band i.castSucc) 0) w)
      simpa [upperCircle] using this
    exact ⟨x, congrArg Fl.extend hx⟩

/-- **Diagrams of the surgery with any waves.**  The lower circles with the curve of the system
and graphs over the other cores of any height that is continuous and periodic are a complex
diagram of the surgery with coefficient `N / q`, if these upper circles are embedded, disjoint, do
not disconnect and cross the lower circles. -/
theorem IsFractionalSystem.exists_complexDiagram
    (D : IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ)
    (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM)
    {wave : ℝ → ℝ} (hwave : Continuous wave) (hper : Periodic wave (2 * π))
    (hs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (update (fun j => graphCircle (F.band j) wave) F.μ γ j))
    (hd : CurveFamily.IsCurveFamily (update (fun j => graphCircle (F.band j) wave) F.μ γ))
    (hc : IsPreconnected (circleSet (update (fun j => graphCircle (F.band j) wave) F.μ γ))ᶜ)
    (hcr : CurveFamily.Crosses F.lower (update (fun j => graphCircle (F.band j) wave) F.μ γ))
    {p : S} (hp : p ∉ circleSet F.lower ∪
      circleSet (update (fun j => graphCircle (F.band j) wave) F.μ γ)) :
    ∃ (H₁ H₂ : Set M) (j : S → M), IsComplexHeegaardDiagram oM (t + 1) 1 H₁ H₂
      (fun i => j ∘ F.lower i)
      (fun i => j ∘ update (fun j => graphCircle (F.band j) wave) F.μ γ i)
      (j ∘ fun _ : Fin 1 => p) j := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  obtain ⟨u, v, huv⟩ := D.strands.coprime
  obtain ⟨Fl⟩ := Filling.nonempty_of_isOrientedDehnSurgery hM (r := -u) (s := v)
    (show v * N - (q : ℤ) * (-u) = 1 by linarith)
  exact h.exists_complexDiagram Fl hφ hH hoS hΦ F.lower_isSmoothEmbedding hs F.lower_disjoint
    hd.disjoint F.lower_isPreconnected hc
    (fun k => by rw [← range_comp]; simpa only [range_comp] using D.frame.lower_disc k)
    (D.exists_upperDisc h hφ Fl hwave hper) hcr (w := p) hp

omit [RiemannSurface S] [Nonempty S] in
/-- The translates with a curve in place of the meridian are graphs of one wave. -/
theorem fractionalFamily_eq_update (F : WindingFrame S (t + 1)) (γ : Circle → S) :
    fractionalFamily F γ = update (fun j => graphCircle (F.band j) translateHeight) F.μ γ :=
  update_idem ..

/-- **The diagram of the surgery with coefficient `N / q`.** -/
theorem IsFractionalSystem.isDiagramOf_triple
    (D : IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ)
    (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM) {p : S}
    (hp : p ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core) :
    ((D.triple p hp).pair 0 1 (by decide)).IsDiagramOf oM := by
  have e := fractionalFamily_eq_update F γ
  obtain ⟨H₁, H₂, j, hd⟩ := D.exists_complexDiagram h hφ hH hoS hΦ hM
    translateHeight_spec.1.continuous translateHeight_spec.2.1
    (fun k => e ▸ D.curve.isSmoothEmbedding_family k)
    (e ▸ D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots) (e ▸ D.preconnected)
    (e ▸ D.curve.crosses_lower_family D.strands D.frame D.injective D.gap D.slots D.steep)
    (p := p) (e ▸ fun hm => hp (Or.inl hm))
  rw [← e] at hd
  exact ⟨H₁, H₂, j, hd⟩

/-- For `N ≠ 0` and a simply connected ambient manifold the diagram is admissible. -/
theorem IsFractionalSystem.isAdmissible_triple [CompactSpace Y] [SimplyConnectedSpace Y]
    (D : IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hN : N ≠ 0)
    (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM) (hz : T.IsZeroFramed)
    {p : S}
    (hp : p ∉ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core) :
    ((D.triple p hp).pair 0 1 (by decide)).IsAdmissible :=
  (D.isDiagramOf_triple h hφ hH hoS hΦ hM hp).isAdmissible_of_isRationalHomologySphere rfl
    (hM.isRationalHomologySphere hz hN)

end KnotFloer.SurgeryFormula

end
