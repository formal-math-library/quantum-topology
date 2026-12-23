/-
A field vertical on the dual bands, and the complements of their middles.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Frame
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.IND.FiniteZeros
import Canon.Lemmas.FloerAnalysis.ISO.BandField
import Canon.Lemmas.FloerAnalysis.SURG.RadialBands
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceTurn

/-!
# The field of a winding

The Euler measures of the diagrams of a winding are read off one field on the surface, which on
the closed dual bands is the unit vector of the height and whose finitely many zeros are off the
dual bands, the lower circles and thin strips about the upper circles.  The surface without the
windings of any of the dual bands is connected.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_windingField`: the field.
* `FloerTheory.TorsionNonvanishing.WindFrame.isPreconnected_compl_windings`: the complement.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.TransverseField FloerAnalysis.SpinClass
open PoleDegree
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandDeriv bandField)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The zeros of a field are moved off a closed set with dense complement, keeping the field on a
closed set without zeros. -/
theorem exists_zeros_off {V : S → ℂ} (hV : IsContinuousField V) (hfin : {p | V p = 0}.Finite)
    {F C : Set S} (hF : IsClosed F) (hVF : ∀ p ∈ F, V p ≠ 0) (hC : Dense Cᶜ) :
    ∃ W, IsContinuousField W ∧ {p | W p = 0}.Finite ∧ (∀ p ∈ F, W p = V p) ∧
      ∀ p, W p = 0 → p ∉ C := by
  classical
  suffices key : ∀ s : Finset S, ∃ W, IsContinuousField W ∧ {p | W p = 0}.Finite ∧
      (∀ p ∈ F, W p = V p) ∧ ∀ p, W p = 0 → p ∈ C → V p = 0 ∧ p ∉ s by
    obtain ⟨W, hW, hWfin, hWF, hWC⟩ := key hfin.toFinset
    exact ⟨W, hW, hWfin, hWF, fun p hp hpC =>
      (hWC p hp hpC).2 (hfin.mem_toFinset.2 (hWC p hp hpC).1)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨V, hV, hfin, fun _ _ => rfl, fun p hp _ => ⟨hp, Finset.notMem_empty p⟩⟩
  | insert x s _ ih =>
    obtain ⟨W, hW, hWfin, hWF, hWC⟩ := ih
    by_cases hx : W x = 0 ∧ x ∈ C
    swap
    · exact ⟨W, hW, hWfin, hWF, fun p hp hpC => ⟨(hWC p hp hpC).1, fun hps =>
        (Finset.mem_insert.1 hps).elim (fun e => hx (e ▸ ⟨hp, hpC⟩)) (hWC p hp hpC).2⟩⟩
    set φ := chartAt ℂ x
    have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    have hxs := mem_chart_source ℂ x
    set K := F ∪ ({p | W p = 0} \ {x})
    have hK : IsClosed K := hF.union (hWfin.subset sdiff_subset).isClosed
    have hxK : x ∉ K := by
      rintro (h | h)
      · exact hVF x h ((hWF x h).symm.trans hx.1)
      · exact h.2 rfl
    obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
      ((φ.symm.isOpen_inter_preimage hK.isOpen_compl).mem_nhds
        ⟨φ.map_source hxs, by simpa [φ.left_inv hxs] using hxK⟩)
    obtain ⟨p, hp, hpC⟩ := dense_iff_inter_open.1 hC _
      (φ.isOpen_inter_preimage (isOpen_ball : IsOpen (ball (φ x) (R / 4))))
      ⟨x, hxs, mem_ball_self (by linarith)⟩
    have hd : dist (φ p) (φ x) < R / 4 := hp.2
    have hsub : closedBall (φ p) (R / 2) ⊆ φ.target ∩ φ.symm ⁻¹' Kᶜ :=
      (closedBall_subset_closedBall' (by linarith)).trans hball
    have honly : ∀ y ∈ φ.symm '' closedBall (φ p) (R / 2), W y = 0 → y = x := by
      rintro _ ⟨u, hu, rfl⟩ hy
      by_contra hne
      exact (hsub hu).2 (Or.inr ⟨hy, hne⟩)
    obtain ⟨W', hW', hW'o, hW'z⟩ := exists_cone hW hat (c := φ p) (r := R / 2) (half_pos hR)
      (hsub.trans inter_subset_left) fun y hy hy0 => by
        obtain ⟨u, hu, rfl⟩ := hy
        have e := congrArg φ (honly _ ⟨u, sphere_subset_closedBall hu, rfl⟩ hy0)
        rw [φ.right_inv (hsub (sphere_subset_closedBall hu)).1] at e
        rw [mem_sphere, e, dist_comm] at hu
        linarith
    have hzero : ∀ y, W' y = 0 → y = p ∨ (W y = 0 ∧ y ≠ x) := fun y hy => by
      by_cases hyD : y ∈ φ.symm '' closedBall (φ p) (R / 2)
      · exact Or.inl ((hW'z y hyD hy).trans (φ.left_inv hp.1))
      · refine Or.inr ⟨(hW'o y hyD).symm.trans hy, fun e => hyD ⟨φ x, ?_, ?_⟩⟩
        · rw [mem_closedBall, dist_comm]
          linarith
        · rw [φ.left_inv hxs, e]
    refine ⟨W', hW', ((hWfin.insert p).subset fun y hy => (hzero y hy).imp_right And.left),
      fun y hy => (hW'o y ?_).trans (hWF y hy), fun y hy hyC => ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hsub hu).2 (Or.inl hy)
    · rcases hzero y hy with rfl | ⟨hWy, hne⟩
      · exact absurd hyC hpC
      · exact ⟨(hWC y hWy hyC).1, fun h => (Finset.mem_insert.1 h).elim hne (hWC y hWy hyC).2⟩

/-- A zero among finitely many has an index: the turns round all small circles. -/
theorem exists_index_of_finite {V : S → ℂ} (hV : IsContinuousField V)
    (hfin : {p | V p = 0}.Finite) (q : S) :
    ∃ j : ℤ, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component V (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) j := by
  set φ := chartAt ℂ q
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  set K := {p | V p = 0} \ {q}
  have hK : IsClosed K := (hfin.subset sdiff_subset).isClosed
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((φ.symm.isOpen_inter_preimage hK.isOpen_compl).mem_nhds
      ⟨φ.map_source (mem_chart_source ℂ q), by
        simp [K, φ, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]⟩)
  set G : ℝ → ℝ → ℂ := fun r θ => component V φ (φ.symm (φ q + r * rim θ))
  have hmem : ∀ r ∈ Ioc 0 R, ∀ θ, φ q + r * rim θ ∈ closedBall (φ q) R := fun r hr θ => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul_rim hr.1.le]
    exact hr.2
  have hne : ∀ r ∈ Ioc 0 R, ∀ θ, G r θ ≠ 0 := fun r hr θ e => by
    obtain ⟨ht, hoff⟩ := hball (hmem r hr θ)
    refine hoff ⟨(component_eq_zero_iff hat V (φ.map_target ht)).1 e, fun he => ?_⟩
    have h2 := congrArg φ (show φ.symm (φ q + r * rim θ) = q from he)
    rw [φ.right_inv ht, add_eq_left] at h2
    have := congrArg (‖·‖) h2
    simp only [norm_mul_rim hr.1.le, norm_zero] at this
    linarith [hr.1]
  set η : ℝ × ℝ → ℂ := fun w => φ q + w.1 * rim w.2
  have hη : Continuous η := continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_rim.comp continuous_snd))
  have hcont : ContinuousOn (fun w : ℝ × ℝ => G w.1 w.2) (Ioc 0 R ×ˢ univ) :=
    ContinuousOn.comp (f := η) (t := closedBall (φ q) R)
      ((continuousOn_component_symm hV hat).mono fun u hu => (hball hu).1)
      hη.continuousOn fun w hw => hmem w.1 hw.1 w.2
  have hper : ∀ r, Periodic (G r) (2 * π) := fun r θ => by simp only [G, periodic_rim θ]
  have hmaps : Continuous (G R) :=
    hcont.comp_continuous (f := fun θ : ℝ => (R, θ)) (continuous_const.prodMk continuous_id)
      fun θ => ⟨⟨hR, le_rfl⟩, trivial⟩
  obtain ⟨j, hj⟩ := exists_winds hmaps (hne R ⟨hR, le_rfl⟩) (hper R)
  refine ⟨j, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  set ρ : ℝ → ℝ := fun t => R + t * (r - R)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ∈ Ioc 0 R := fun t ht => by
    simp only [ρ]
    exact ⟨by nlinarith [hr.1, hr.2, ht.1, ht.2], by nlinarith [hr.2, ht.1]⟩
  have hρ : Continuous fun w : ℝ × ℝ => (ρ w.1, w.2) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).prodMk continuous_snd
  set H : ℝ → ℝ → ℂ := fun t θ => G (ρ t) θ
  have hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ univ) := by
    have h : ContinuousOn ((fun w : ℝ × ℝ => G w.1 w.2) ∘ fun w : ℝ × ℝ => (ρ w.1, w.2))
        (Icc 0 1 ×ˢ univ) := hcont.comp hρ.continuousOn fun w hw => ⟨hseg _ hw.1, trivial⟩
    exact h
  have hH0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, H t θ ≠ 0 := fun t ht θ => hne _ (hseg t ht) θ
  have hHp : ∀ t ∈ Icc (0 : ℝ) 1, Periodic (H t) (2 * π) := fun t _ => hper _
  have h := winds_of_homotopy (G := H) (n := j) hH hH0 hHp (by
    show Winds (G (ρ 0)) j
    rw [show ρ 0 = R by simp [ρ]]
    exact hj)
  have e : ρ 1 = r := by simp [ρ]
  simp only [H, e] at h
  exact h

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- A closed middle of a dual band is closed. -/
theorem isClosed_dual_middle [T2Space X] (i : Fin k) (c : ℝ) :
    IsClosed (F.dual i '' {p | |p.2| ≤ c}) := by
  rw [show {p : ℝ × ℝ | |p.2| ≤ c} = univ ×ˢ Icc (-c) c by ext; simp [abs_le]]
  exact (F.isBand_dual i).isClosed_image_middle

/-- **A field vertical on the dual bands**, with finitely many zeros, all off the closed dual
bands, the lower circles and thin strips about the upper circles. -/
theorem exists_windingField [RiemannSurface X] :
    ∃ (Y : X → ℂ) (Z : Finset X) (j : X → ℤ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ IsContinuousField Y ∧
      (∀ p ∉ Z, Y p ≠ 0) ∧
      (∀ q ∈ Z, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ q)
        ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q)) ∧
      (∀ i (p : ℝ × ℝ), |p.2| ≤ 39 / 40 → Y (F.dual i p) = bandDeriv (F.dual i) p (0, 1)) ∧
      ∀ q ∈ Z, q ∉ circleSet F.lower ∧ (∀ i (p : ℝ × ℝ), |p.2| ≤ 39 / 40 → F.dual i p ≠ q) ∧
        ∀ l (p : ℝ × ℝ), |p.2| ≤ δ → F.band l p ≠ q := by
  have := F.isOfType.compactSpace
  have hfam : IsBandFamily (∅ : Set X) F.dual :=
    ⟨F.isBand_dual, F.dual_disjoint, fun _ _ _ => notMem_empty _⟩
  -- the difference of two cut-off fields is the unit field below the smaller height
  set V₁ := bandField F.dual (197 / 200)
  set V₂ := bandField F.dual (199 / 200)
  set V : X → ℂ := fun p => (100 : ℝ) • (V₂ p - V₁ p)
  have hV : IsContinuousField V := fun φ hφ => by
    have h : ContinuousOn (fun p => (100 : ℝ) • (component V₂ φ p - component V₁ φ p)) φ.source :=
      ((hfam.isContinuousField_bandField (by norm_num) φ hφ).sub
        (hfam.isContinuousField_bandField (by norm_num) φ hφ)).const_smul (100 : ℝ)
    exact h.congr fun p _ => by
      simp only [V, component, ← mul_sub, mul_smul_comm]
  have hVd : ∀ i (p : ℝ × ℝ), |p.2| ≤ 197 / 200 → V (F.dual i p) = bandDeriv (F.dual i) p (0, 1) :=
    fun i p hp => by
      simp only [V, V₁, V₂, hfam.bandField_apply _ i (hp.trans_lt (by norm_num))]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), ← sub_smul, smul_smul]
      norm_num
  set O := ⋃ i, F.dual i '' {p | |p.2| < 197 / 200}
  have hO : IsOpen O := isOpen_iUnion fun i =>
    (Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i _
      (isOpen_lt (continuous_snd.abs) continuous_const) fun p hp =>
        ⟨trivial, abs_lt.1 (lt_trans (show |p.2| < 197 / 200 from hp) (by norm_num))⟩
  set B := ⋃ i, F.dual i '' {p | |p.2| ≤ 39 / 40}
  have hB : IsClosed B := isClosed_iUnion_of_finite fun i => F.isClosed_dual_middle i _
  have hV0 : ∀ p ∈ O, V p ≠ 0 := by
    intro p hp h0
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    rw [hVd i q (le_of_lt hq)] at h0
    simpa using congrArg Prod.snd ((F.isBand_dual i).bandDeriv_injective
      (hq.trans (by norm_num)) (h0.trans (map_zero _).symm))
  have hBO : B ⊆ O := iUnion_mono fun i => image_mono fun p hp =>
    lt_of_le_of_lt (show |p.2| ≤ 39 / 40 from hp) (by norm_num)
  obtain ⟨W₀, hW₀, hW₀fin, hW₀B⟩ := exists_finite_zeros hV hB hO hBO
    (finite_empty.subset fun p hp => hV0 p hp.1 hp.2)
  have hB₀ : ∀ p ∈ B, W₀ p = V p := fun p hp => hW₀B.self_of_nhdsSet p hp
  -- move the zeros off the circles
  have hcore : CurveFamily.IsCurveFamily F.core := TorusChart.isCurveFamily
    (fun l => (F.isBand_band l).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
      fun _ => by simp)
    fun l m hlm => disjoint_left.2 <| by
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (F.isBand_band l) u
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (F.isBand_band m) v
      rw [core, core, hs, hr] at hv
      exact hlm (F.band_disjoint m l _ _ (by simp) (by simp) hv).symm
  have hlow : CurveFamily.IsCurveFamily F.lower :=
    TorusChart.isCurveFamily F.lower_isSmoothEmbedding F.lower_disjoint
  have hdense : Dense (circleSet F.lower ∪ circleSet F.core)ᶜ := by
    rw [compl_union]
    exact (dense_compl_iUnion_range hlow).inter_of_isOpen_left (dense_compl_iUnion_range hcore)
      (isClosed_iUnion_of_finite fun a =>
        (isCompact_range (hlow.continuous a)).isClosed).isOpen_compl
  obtain ⟨Y, hY, hYfin, hYB, hYC⟩ := exists_zeros_off hW₀ hW₀fin hB
    (fun p hp e => hV0 p (hBO hp) ((hB₀ p hp).symm.trans e)) hdense
  have hYd : ∀ i (p : ℝ × ℝ), |p.2| ≤ 39 / 40 →
      Y (F.dual i p) = bandDeriv (F.dual i) p (0, 1) := fun i p hp => by
    have hm : F.dual i p ∈ B := mem_iUnion.2 ⟨i, p, hp, rfl⟩
    rw [hYB _ hm, hB₀ _ hm, hVd i p (hp.trans (by norm_num))]
  obtain ⟨w, hw, hw1, hwK⟩ := exists_strips_notMem F.isBand_band hYfin.isClosed one_pos
    fun l s hs => hYC _ hs (Or.inr (mem_iUnion.2 ⟨l, Circle.exp s,
      graphCircle_zero_exp (F.isBand_band l) s⟩))
  choose j hj using exists_index_of_finite hY hYfin
  refine ⟨Y, hYfin.toFinset, j, w, hw, hw1.trans_lt (by norm_num), hY,
    fun p hp e => hp (hYfin.mem_toFinset.2 e), fun q _ => hj q, hYd, fun q hq => ?_⟩
  replace hq : Y q = 0 := hYfin.mem_toFinset.1 hq
  refine ⟨fun h => hYC q hq (Or.inl h), fun i p hp e => ?_, fun l p hp e => ?_⟩
  · have hm : F.dual i p ∈ B := mem_iUnion.2 ⟨i, p, hp, rfl⟩
    rw [← e, hYB _ hm, hB₀ _ hm] at hq
    exact hV0 _ (hBO hm) hq
  · refine hwK l (p.1, p.2 / w) ?_ ?_
    · rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact hp
    · rw [show w * (p.2 / w) = p.2 by field_simp, show ((p.1, p.2) : ℝ × ℝ) = p from rfl, e]
      exact hq

/-- An open middle of a dual band is preconnected. -/
theorem isPreconnected_dual_middle (i : Fin k) (c : ℝ) :
    IsPreconnected (F.dual i '' {p | |p.2| < c}) := by
  rw [show {p : ℝ × ℝ | |p.2| < c} = univ ×ˢ Ioo (-c) c by ext; simp [abs_lt]]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
    (F.isBand_dual i).contMDiff.continuous.continuousOn

/-- The windings of a set of dual bands form a closed set. -/
theorem isOpen_compl_windings [T2Space X] (A : Set (Fin k)) :
    IsOpen (⋃ i ∈ A, F.dual i '' {p | |p.2| ≤ 19 / 20})ᶜ :=
  ((toFinite A).isClosed_biUnion fun i _ => F.isClosed_dual_middle i _).isOpen_compl

/-- The edge of a dual band on one side of the windings is joined to the base point outside the
windings. -/
theorem dual_mem_component [RiemannSurface X] (A : Set (Fin k)) {i : Fin k} {p : ℝ × ℝ}
    (hp : |p.2| < 1) (hp' : 19 / 20 < |p.2|) :
    F.dual i p ∈ connectedComponentIn (⋃ i ∈ A, F.dual i '' {p | |p.2| ≤ 19 / 20})ᶜ F.z := by
  set U := (⋃ i ∈ A, F.dual i '' {p | |p.2| ≤ 19 / 20})ᶜ
  have hedge : ∀ {q : ℝ × ℝ}, |q.2| < 1 → 19 / 20 < |q.2| → F.dual i q ∈ U := fun {q} h h' hm => by
    obtain ⟨l, -, r, hr, e⟩ := mem_iUnion₂.1 hm
    obtain rfl := F.dual_disjoint l i r q ((show |r.2| ≤ 19 / 20 from hr).trans_lt (by norm_num))
      h e
    have hrq := ((F.isBand_dual l).injective r q
      ((show |r.2| ≤ 19 / 20 from hr).trans_lt (by norm_num)) h e).1
    rw [← hrq] at h'
    exact not_lt.2 hr h'
  obtain ⟨C, hC, hz, hi, -, -, hCd⟩ := F.tip_joined i
  have hCU : C ⊆ U := fun x hx hm => by
    obtain ⟨l, -, r, hr, e⟩ := mem_iUnion₂.1 hm
    exact hCd l r ((show |r.2| ≤ 19 / 20 from hr).trans_lt (by norm_num)) (e ▸ hx)
  have hside : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → (b ≤ -19 / 20 ∨ 19 / 20 ≤ a) →
      F.dual i '' (univ ×ˢ Ioo a b) ⊆ U := by
    rintro a b ha hb hab _ ⟨q, ⟨-, hq₁, hq₂⟩, rfl⟩
    refine hedge (abs_lt.2 ⟨by linarith, by linarith⟩) (lt_abs.2 ?_)
    rcases hab with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hconn : ∀ a b : ℝ, IsPreconnected (F.dual i '' (univ ×ˢ Ioo a b)) := fun a b =>
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (F.isBand_dual i).contMDiff.continuous.continuousOn
  -- the core outside the band joins the two edges
  set J := (fun θ => F.core (F.idx i) (Circle.exp θ)) '' Ioo (19 / 20) (2 * π - 19 / 20)
  have hJ : IsPreconnected J := isPreconnected_Ioo.image _
    (((F.isRadius i).isSmoothEmbedding.isEmbedding.continuous.comp
      Circle.exp.continuous)).continuousOn
  have hJU : J ⊆ U := by
    rintro _ ⟨θ, ⟨hθ₁, hθ₂⟩, rfl⟩ hm
    obtain ⟨l, -, r, hr, e⟩ := mem_iUnion₂.1 hm
    have hr1 : |r.2| < 1 := (show |r.2| ≤ 19 / 20 from hr).trans_lt (by norm_num)
    obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (F.isBand_band (F.idx i)) (Circle.exp θ)
    obtain rfl := F.idx.injective
      (F.band_dual l (F.idx i) (s, 0) r (by simp) hr1 (hs.symm.trans e.symm)).1
    obtain ⟨τ, hτ, hτe⟩ := (F.isRadius i).eq_exp (Circle.exp θ) r hr1 e.symm
    have h2 := ((F.isBand_dual i).injective r (0, τ) hr1 hτ
      (e.trans ((congrArg _ hτe).trans ((F.isRadius i).apply_exp τ hτ)))).1
    have hτ' : |τ| ≤ 19 / 20 := (show r.2 = τ from h2) ▸ hr
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hτe
    have h3 := abs_le.1 hτ'
    have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith) Real.two_pi_pos.le
    have hm1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have h4 : (0 : ℤ) < m := by exact_mod_cast hm0
    have h5 : m < 1 := by exact_mod_cast hm1
    omega
  have hzU : F.z ∈ U := hCU hz
  have hlow : F.dual i '' (univ ×ˢ Ioo (-1) (-19 / 20)) ⊆ connectedComponentIn U F.z := by
    have hmem : F.dual i (F.tip i, -39 / 40) ∈ F.dual i '' (univ ×ˢ Ioo (-1) (-19 / 20)) :=
      ⟨(F.tip i, -39 / 40), ⟨trivial, by norm_num⟩, rfl⟩
    exact subset_union_right.trans ((hC.union _ hi hmem (hconn _ _)).subset_connectedComponentIn
      (Or.inl hz) (union_subset hCU (hside _ _ le_rfl (by norm_num) (Or.inl le_rfl))))
  have hJm : J ⊆ connectedComponentIn U F.z := by
    have hmem : F.dual i (0, -39 / 40) ∈ J := by
      refine ⟨2 * π - 39 / 40, ⟨by linarith [Real.pi_gt_three], by linarith⟩, ?_⟩
      rw [← (F.isRadius i).apply_exp (-39 / 40) (by norm_num)]
      exact congrArg _ (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
    have hl := hlow ⟨(0, -39 / 40), ⟨trivial, by norm_num⟩, rfl⟩
    rw [connectedComponentIn_eq hl]
    exact hJ.subset_connectedComponentIn hmem hJU
  have hhigh : F.dual i '' (univ ×ˢ Ioo (19 / 20) 1) ⊆ connectedComponentIn U F.z := by
    have hl : F.dual i (0, 39 / 40) ∈ connectedComponentIn U F.z := hJm
      ⟨39 / 40, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
        (F.isRadius i).apply_exp (39 / 40) (by norm_num)⟩
    rw [connectedComponentIn_eq hl]
    exact (hconn _ _).subset_connectedComponentIn ⟨(0, 39 / 40), ⟨trivial, by norm_num⟩, rfl⟩
      (hside _ _ (by norm_num) le_rfl (Or.inr le_rfl))
  rcases lt_abs.1 hp' with h | h
  · exact hhigh ⟨p, ⟨trivial, h, (abs_lt.1 hp).2⟩, rfl⟩
  · exact hlow ⟨p, ⟨trivial, (abs_lt.1 hp).1, by linarith⟩, rfl⟩

/-- **The surface without the windings of some dual bands is preconnected.** -/
theorem isPreconnected_compl_windings [RiemannSurface X] (A : Set (Fin k)) :
    IsPreconnected (⋃ i ∈ A, F.dual i '' {p | |p.2| ≤ 19 / 20})ᶜ := by
  have := F.isOfType.connectedSpace
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set U := (⋃ i ∈ A, F.dual i '' {p | |p.2| ≤ 19 / 20})ᶜ with hUdef
  have hU : IsOpen U := F.isOpen_compl_windings A
  suffices h : U ⊆ connectedComponentIn U F.z by
    rw [(connectedComponentIn_subset U F.z).antisymm h |>.symm]
    exact isPreconnected_connectedComponentIn
  intro x hx
  have hxK : x ∈ connectedComponentIn U x := mem_connectedComponentIn hx
  by_contra hne
  have hclosed : IsClosed (connectedComponentIn U x) := by
    refine closure_subset_iff_isClosed.1 fun y hy => ?_
    by_cases hyU : y ∈ U
    · obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff.1 hy _ hU.connectedComponentIn
        (mem_connectedComponentIn hyU)
      rw [connectedComponentIn_eq hw₂, ← connectedComponentIn_eq hw₁]
      exact mem_connectedComponentIn hyU
    · obtain ⟨i, hiA, q, hq, rfl⟩ := mem_iUnion₂.1 (notMem_compl_iff.1 hyU)
      have hq1 : |q.2| < 1 := (show |q.2| ≤ 19 / 20 from hq).trans_lt (by norm_num)
      obtain ⟨w, ⟨r, hr, rfl⟩, hw₂⟩ := mem_closure_iff.1 hy (F.dual i '' {p | |p.2| < 1})
        ((Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i _
          (isOpen_lt continuous_snd.abs continuous_const) fun p hp => ⟨trivial, abs_lt.1 hp⟩)
        ⟨q, hq1, rfl⟩
      have hrU := connectedComponentIn_subset U x hw₂
      have hr' : 19 / 20 < |r.2| := by
        by_contra hle
        exact hrU (mem_iUnion₂.2 ⟨i, hiA, r, not_lt.1 hle, rfl⟩)
      exact absurd (by
        rw [connectedComponentIn_eq (F.dual_mem_component A (i := i) hr hr'),
          ← connectedComponentIn_eq hw₂]
        exact hxK) hne
  have huniv : connectedComponentIn U x = univ :=
    (IsClopen.eq_univ ⟨hclosed, hU.connectedComponentIn⟩ ⟨x, hxK⟩)
  have hz : F.z ∈ connectedComponentIn U x := huniv ▸ trivial
  exact hne (connectedComponentIn_eq hz ▸ hxK)

end WindFrame

end FloerTheory.TorsionNonvanishing
