/-
One handleslide with prescribed winding functionals.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.CirclesSpan
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ExchangeModel
import Canon.Lemmas.Manifold3.PantsDegree
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CutPlane
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# A slide of one attaching circle over another, in homology

In the plane of a surface cut along a system let the round circle of radius `3` enclose one side
of `b m` and one side of `b o` and nothing else, not the basepoint either.  It is the result of a
handleslide of `b m` over `b o`, and its winding functional is the sum of those of the two sides.
As the two sides of `b o` run round their punctures in opposite senses, either relative sign can
be had.  More generally the circle stays off a closed set that misses the two circles and does not
separate the cut surface, such as a circle that crosses a third circle of the system once.

## Main results

* `FloerTheory.TorsionNonvanishing.CutPlane.degree_comp_end`: the winding functional of a small
  loop about a puncture.
* `FloerTheory.TorsionNonvanishing.exists_slide`: the slide with either sign.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis HeegaardFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g N : ℕ}

/-- A parametrisation of the image of an injective loop has up to one sign its winding
functional. -/
theorem exists_sign_degree_comp {γ δ : C(Circle, S)} (hγ : Injective γ) (hδ : Injective δ)
    (h : range δ = range γ) : ∃ s : ℤ, s * s = 1 ∧ ∀ u : C(S, Circle),
      Circle.degree (u.comp δ) = s * Circle.degree (u.comp γ) := by
  have hk : ∀ z, ∃ w, γ w = δ z := fun z => h.subset (mem_range_self z)
  choose k hk using hk
  have hkc : Continuous k := by
    rw [(γ.continuous.isClosedEmbedding hγ).isInducing.continuous_iff,
      show γ ∘ k = δ from funext hk]
    exact δ.continuous
  have hki : Injective k := fun a b e => hδ (by rw [← hk a, ← hk b, e])
  let K : C(Circle, Circle) := ⟨k, hkc⟩
  refine ⟨Circle.degree K, ?_, fun u => ?_⟩
  · rcases Circle.degree_eq_one_or_neg_one_of_injective K hki with h | h <;> simp [h]
  · rw [show u.comp δ = (u.comp γ).comp K from ContinuousMap.ext fun z => congrArg u (hk z).symm,
      Circle.degree_comp, mul_comm]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A periodic continuous family of curves descends to a continuous family of loops. -/
theorem continuous_descent_family {A : Type*} [TopologicalSpace A] {e : A × ℝ → S}
    (he : Continuous e) (hper : ∀ a, Periodic (fun θ => e (a, θ)) (2 * π)) :
    Continuous fun p : A × Circle => e (p.1, Complex.arg p.2) := by
  have hq : IsOpenQuotientMap (Prod.map (id : A → A) (Circle.exp : ℝ → Circle)) :=
    IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  refine hq.isQuotientMap.continuous_iff.2 (he.congr fun p => ?_)
  exact (Manifold.circleDescent_exp (hper p.1) p.2).symm

/-- The core of a band as a loop. -/
def CutPlane.core {γ : Fin g → Circle → S} {E : Fin g × Bool ≃ Option (Fin N)}
    (M : CutPlane γ E) (i : Fin g) : C(Circle, S) :=
  ⟨fun u => M.band i (Complex.arg u, 0), (continuous_descent_family (A := Unit)
    (e := fun p => M.band i (p.2, 0))
    ((M.continuous_band i).comp (continuous_snd.prodMk continuous_const))
    (fun _ => M.periodic_band i 0)).comp
      (Continuous.prodMk (continuous_const (y := ())) continuous_id)⟩

namespace CutPlane

variable {γ : Fin g → Circle → S} {E : Fin g × Bool ≃ Option (Fin N)} (M : CutPlane γ E)

omit [RiemannSurface S] in
/-- The core runs once along its circle. -/
theorem injective_core_loop (i : Fin g) : Injective (M.core i) := by
  intro u v h
  obtain ⟨m, hm⟩ := M.injective_core i _ _ h
  rw [← Circle.exp_arg u, ← Circle.exp_arg v, hm, Circle.exp_add, Circle.exp_int_mul_two_pi,
    mul_one]

omit [RiemannSurface S] in
/-- The core is its circle. -/
theorem range_core_loop (i : Fin g) : range (M.core i) = range (γ i) := by
  rw [← M.range_core i]
  exact Manifold.range_circleDescent (M.periodic_band i 0)

omit [RiemannSurface S] in
/-- A small loop about a puncture has the winding functional of the core of its side, with the
sign of the side. -/
theorem degree_comp_end {k : Fin g × Bool} {l : Fin N} (hk : E k = some l) {r : ℝ} (hr : 0 < r)
    (hr' : r < M.radius) {A : C(Circle, S)}
    (hA : ∀ z : Circle, A z = M.toFun (((l : ℕ) : ℂ) + r * (z : ℂ))) (u : C(S, Circle)) :
    Circle.degree (u.comp A) = (M.sign k : ℤ) * Circle.degree (u.comp (M.core k.1)) := by
  set sg : ℤ := (M.sign k : ℤ)
  let W : C(Circle, Circle) := ⟨fun z => z ^ sg, continuous_zpow sg⟩
  have hH : Continuous fun p : unitInterval × Circle =>
      u (M.band k.1 (Complex.arg p.2, (p.1 : ℝ) * (sideSign k.2 * r))) :=
    u.continuous.comp (continuous_descent_family
      (e := fun p : unitInterval × ℝ => M.band k.1 (p.2, (p.1 : ℝ) * (sideSign k.2 * r)))
      ((M.continuous_band _).comp (continuous_snd.prodMk
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
      fun a θ => M.periodic_band k.1 ((a : ℝ) * (sideSign k.2 * r)) θ)
  have hcomp : (u.comp A).comp W = ⟨fun z => u (M.band k.1 (Complex.arg z, sideSign k.2 * r)),
      by simpa [comp_def] using
      hH.comp (Continuous.prodMk (continuous_const (y := (1 : unitInterval))) continuous_id)⟩ := by
    refine ContinuousMap.ext fun z => congrArg u ?_
    change A (z ^ sg) = _
    rw [hA]
    conv_lhs => rw [← Circle.exp_arg z, ← Circle.exp_intCast_mul, Circle.coe_exp]
    exact M.toFun_end k l hk (Complex.arg z) r hr hr'
  have hhom : ContinuousMap.Homotopic (u.comp (M.core k.1)) ((u.comp A).comp W) := by
    rw [hcomp]
    exact ⟨⟨⟨_, hH⟩, fun z => by simp [core], fun z => by simp⟩⟩
  have h := Circle.degree_eq_of_homotopic hhom
  rw [Circle.degree_comp, Circle.degree_zpow] at h
  rcases Int.units_eq_one_or (M.sign k) with hs | hs <;>
    simp only [sg, hs, Units.val_one, Units.val_neg] at h ⊢ <;> linarith

omit [RiemannSurface S] in
/-- Near a puncture the plane is near the circle of its side. -/
theorem eventually_mem {k : Fin g × Bool} {l : Fin N} (hk : E k = some l) {V : Set S}
    (hV : IsOpen V) (hkV : range (γ k.1) ⊆ V) : ∀ᶠ w in 𝓝[≠] ((l : ℕ) : ℂ), M.toFun w ∈ V := by
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      M.band k.1 (θ, sideSign k.2 * r) ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    refine ((M.continuous_band k.1).comp (continuous_snd.prodMk
      (continuous_const.mul continuous_fst))).continuousAt.preimage_mem_nhds (hV.mem_nhds ?_)
    simpa using hkV (M.range_core k.1 ▸ mem_range_self θ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _
    (lt_min hε M.radius_pos))] with w hw hwb
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hwb
  have hr : 0 < ‖w - ((l : ℕ) : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have h := M.toFun_end k l hk (((M.sign k : ℤ) : ℝ) * Complex.arg (w - ((l : ℕ) : ℂ))) _ hr hwb.2
  have hs : (((M.sign k : ℤ) : ℝ)) * ((M.sign k : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (M.sign k) with h | h <;> simp [h]
  rw [← mul_assoc, hs, one_mul, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel] at h
  obtain ⟨θ, hθ, e⟩ := (M.periodic_band k.1 (sideSign k.2 * ‖w - ((l : ℕ) : ℂ)‖)).exists_mem_Ico₀
    Real.two_pi_pos (((M.sign k : ℤ) : ℝ) * Complex.arg (w - ((l : ℕ) : ℂ)))
  rw [h]
  exact (congrArg (· ∈ V) e).mpr (hball (by simpa using hwb.1) θ (Ico_subset_Icc_self hθ))

end CutPlane

/-- The two sides of the slid circle and one of the circle it slides over are put at `0`,
infinity and `1`, and the other side of the latter at a further puncture. -/
theorem exists_arrangement {m o : Fin g} (hmo : m ≠ o) :
    ∃ (E : Fin g × Bool ≃ Option (Fin (2 * g - 1))) (l₀ : Fin (2 * g - 1))
      (l : Bool → Fin (2 * g - 1)),
      E (m, true) = some l₀ ∧ E (m, false) = none ∧ ∀ b, E (o, b) = some (l b) := by
  have hg : 0 < g := m.pos
  obtain ⟨E₀⟩ : Nonempty (Fin g × Bool ≃ Option (Fin (2 * g - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  let E := E₀.trans (Equiv.swap (E₀ (m, false)) none)
  have hnone : E (m, false) = none := by simp [E]
  have hne : ∀ k, k ≠ (m, false) → ∃ l, E k = some l := fun k hk =>
    Option.ne_none_iff_exists'.1 fun h => hk (E.injective (h.trans hnone.symm))
  obtain ⟨l₀, hl₀⟩ := hne (m, true) (by simp)
  choose l hl using fun b => hne (o, b) (by simp [hmo.symm])
  exact ⟨E, l₀, l, hl₀, hnone, hl⟩

/-- A motion of the plane carries, by translations, two points of a connected open set `O` to `0`
and `1`, so that the disc of radius `3` comes from `O`, and is a scaling far away. -/
theorem exists_planeMotion {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {p₀ p₁ : ℂ}
    (hne : p₀ ≠ p₁) (h₀ : p₀ ∈ O) (h₁ : p₁ ∈ O) :
    ∃ (Φ Ψ : ℂ → ℂ) (ρ R η : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ Ψ ∧ (∀ w, Injective (fderiv ℝ Ψ w)) ∧
      (∀ w, Φ (Ψ w) = w) ∧ (∀ w, Ψ (Φ w) = w) ∧ 0 < η ∧
      (∀ v, ‖v‖ < η → Ψ v = p₀ + v ∧ Ψ (1 + v) = p₁ + v) ∧ (∀ w, ‖w‖ ≤ 3 → Ψ w ∈ O) ∧
      ∀ w, R < ‖w‖ → Ψ w = p₀ + ρ • w := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO p₀ h₀
  set ρ : ℝ := r / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hin : ∀ w : ℂ, ‖w‖ ≤ 3 → p₀ + ρ • w ∈ O := fun w hw => hrO <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith
  have htd : ∀ p : ℂ, ContDiff ℝ ∞ (fun v : ℂ => p + ρ • v) ∧
      0 < (fderiv ℝ (fun v : ℂ => p + ρ • v) (0 : ℂ)).det := fun p => by
    refine ⟨contDiff_const.add (contDiff_id.const_smul ρ), ?_⟩
    have hd : HasFDerivAt (fun v : ℂ => p + ρ • v) (ρ • ContinuousLinearMap.id ℝ ℂ) 0 :=
      ((hasFDerivAt_id (0 : ℂ)).const_smul ρ).const_add p
    rw [hd.fderiv]
    change 0 < LinearMap.det (ρ • LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hρ1 : ρ • (1 : ℂ) ≠ 0 := smul_ne_zero hρ.ne' one_ne_zero
  obtain ⟨T, hT, hTe⟩ := MOV.exists_supportedFamily_translationGerms hO hc
    (ψ := fun b v => p₀ + ρ • (bif b then 1 else 0) + ρ • v) (a := fun b => bif b then p₁ else p₀)
    (fun b => Eventually.of_forall fun v => (htd _).1.contDiffAt) (fun b => (htd _).2)
    (by rintro (_ | _) (_ | _) h <;> simp_all) (by rintro (_ | _) (_ | _) h <;> simp_all)
    (by rintro (_ | _)
        · simpa using h₀
        · simpa using hin 1 (by simp))
    (by rintro (_ | _) <;> simpa)
  obtain ⟨hTd, -, ⟨T', hT'd, hTi⟩, K, hK, -, hTK⟩ := id hT
  have hd1 : ∀ {F : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry F) → ContDiff ℝ ∞ (F 1) := fun hF =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  set Φ : ℂ → ℂ := fun w => ρ⁻¹ • (T' 1 w - p₀) with hΦ
  set Ψ : ℂ → ℂ := fun w => T 1 (p₀ + ρ • w) with hΨ
  have hΨd : ContDiff ℝ ∞ Ψ := (hd1 hTd).comp (htd p₀).1
  have hΦd : ContDiff ℝ ∞ Φ := ((hd1 hT'd).sub contDiff_const).const_smul ρ⁻¹
  have hΦΨ : ∀ w, Φ (Ψ w) = w := fun w => by simp [Φ, Ψ, (hTi 1 _).1, hρ.ne']
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hTe false).and (hTe true))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p₀
  refine ⟨Φ, Ψ, ρ, R / ρ, η, hρ, hΨd, fun w => ?_, hΦΨ, fun w => ?_, hη, fun v hv => ?_,
    fun w hw => (hT.mem_iff 1 _).2 (hin w hw), fun w hw => hTK 1 _ fun h => ?_⟩
  · have h' := congrArg (fderiv ℝ · w) (funext hΦΨ : Φ ∘ Ψ = id)
    simp only [fderiv_id] at h'
    rw [fderiv_comp w (hΦd.differentiable (by simp) _) (hΨd.differentiable (by simp) _)] at h'
    intro u v huv
    exact (DFunLike.congr_fun h' u).symm.trans
      ((congrArg (fderiv ℝ Φ (Ψ w)) huv).trans (DFunLike.congr_fun h' v))
  · simp [Φ, Ψ, hρ.ne', (hTi 1 w).2]
  · obtain ⟨e₀, e₁⟩ := hball (y := v) (by simpa using hv)
    exact ⟨by simpa [Ψ] using e₀, by simpa [Ψ, mul_add, add_assoc] using e₁⟩
  · have h1 := hR h
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hρ.le] at h1
    have h2 := (div_lt_iff₀' hρ).1 hw
    linarith

/-- **A circle about the puncture of one side of `b m` and that of one side of `b o`**, off a closed
set `T` which misses these two circles and does not separate the plane. -/
theorem exists_slideCircle [CompactSpace S] {b : Fin g → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) {m o : Fin g} (hmo : m ≠ o)
    {E : Fin g × Bool ≃ Option (Fin N)} (M : CutPlane b E) {k : Bool} {l₀ l₁ : Fin N}
    (hl₀ : E (m, true) = some l₀) (hinf : E (m, false) = none) (hl₁ : E (o, k) = some l₁)
    {T : Set S} (hT : IsClosed T) (hzT : z ∈ T) (hmT : Disjoint (range (b m)) T)
    (hoT : Disjoint (range (b o)) T) (hTc : IsPreconnected ((⋃ i, range (b i)) ∪ T)ᶜ) :
    ∃ (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      IsAttachingFamily (update b m c) z ∧ Disjoint (range c) T ∧
      (∀ (n : ℕ) (e : Fin n ↪ Fin g), m ∈ range e → o ∈ range e →
        IsSmoothHandleslide T (b ∘ e) (update b m c ∘ e)) ∧
      ∀ u : C(S, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
        (M.sign (m, true) : ℤ) * Circle.degree (u.comp (M.core m)) +
          (M.sign (o, k) : ℤ) * Circle.degree (u.comp (M.core o)) := by
  classical
  set P : Set ℂ := range fun l : Fin N => ((l : ℕ) : ℂ) with hPdef
  have hPf : P.Finite := finite_range _
  have hPo : IsOpen Pᶜ := hPf.isClosed.isOpen_compl
  have hl : ((l₀ : ℕ) : ℂ) ≠ ((l₁ : ℕ) : ℂ) := fun h => by
    have h' : l₀ = l₁ := Fin.ext (Nat.cast_injective (R := ℂ) h)
    exact hmo (congrArg Prod.fst (E.injective (hl₀.trans ((congrArg some h').trans hl₁.symm))))
  -- the part of the plane off `T` with the two punctures
  set W : Set ℂ := Pᶜ ∩ M.toFun ⁻¹' Tᶜ with hWdef
  have hWo : IsOpen W := M.contMDiffOn.continuousOn.isOpen_inter_preimage hPo hT.isOpen_compl
  have hWc : IsPreconnected W := by
    have hopen : IsOpenMap (M.toFun ∘ ((↑) : ↥Pᶜ → ℂ)) := fun A hA => by
      rw [image_comp]
      exact INV.isOpen_image_of_injective_mfderiv hPo M.contMDiffOn M.injective_mfderiv
        (hPo.isOpenMap_subtype_val A hA) (Subtype.coe_image_subset _ _)
    have h := hTc.preimage_of_isOpenMap (fun x y h => Subtype.ext (M.injOn x.2 y.2 h)) hopen
      fun x hx => by
        obtain ⟨w, hw, e⟩ := M.image_compl.symm.subset fun h => hx (Or.inl h)
        exact ⟨⟨w, hw⟩, e⟩
    convert h.image _ continuous_subtype_val.continuousOn using 1
    ext w
    refine ⟨fun h => ⟨⟨w, h.1⟩, ?_, rfl⟩, ?_⟩
    · rintro (h' | h')
      · exact M.image_compl.subset ⟨w, h.1, rfl⟩ h'
      · exact h.2 h'
    · rintro ⟨⟨w, hw⟩, h, rfl⟩
      exact ⟨hw, fun h' => h (Or.inr h')⟩
  have hnear : ∀ (l : Fin N) (k' : Fin g × Bool), E k' = some l → Disjoint (range (b k'.1)) T →
      ∀ᶠ w in 𝓝[≠] ((l : ℕ) : ℂ), w ∈ W := fun l k' hk' hd => by
    filter_upwards [M.eventually_mem hk' hT.isOpen_compl (disjoint_left.1 hd),
      nhdsWithin_le_nhds ((hPf.sdiff (t := {((l : ℕ) : ℂ)})).isClosed.isOpen_compl.mem_nhds
        (by simp)), self_mem_nhdsWithin] with w h1 h2 h3
    exact ⟨fun h => h2 ⟨h, h3⟩, h1⟩
  have hn₀ := hnear l₀ _ hl₀ hmT
  have hn₁ := hnear l₁ _ hl₁ hoT
  set O : Set ℂ := insert ((l₀ : ℕ) : ℂ) (insert ((l₁ : ℕ) : ℂ) W) with hOdef
  have hWO : W ⊆ O := (subset_insert _ _).trans (subset_insert _ _)
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx => by
    have hins : ∀ {y : ℂ}, y ∈ O → (∀ᶠ w in 𝓝[≠] y, w ∈ W) → O ∈ 𝓝 y := fun {y} hy h => by
      filter_upwards [eventually_nhdsWithin_iff.1 h] with w hw
      by_cases e : w = y
      exacts [e ▸ hy, hWO (hw e)]
    rcases hx with rfl | rfl | h
    exacts [hins (by simp [O]) hn₀, hins (by simp [O]) hn₁, mem_of_superset (hWo.mem_nhds h) hWO]
  have hOc : IsPreconnected O := hWc.subset_closure hWO <| by
    have hcl : ∀ {y : ℂ}, (∀ᶠ w in 𝓝[≠] y, w ∈ W) → y ∈ closure W := fun h =>
      mem_closure_iff_frequently.2 (h.frequently.filter_mono nhdsWithin_le_nhds)
    exact insert_subset (hcl hn₀) (insert_subset (hcl hn₁) subset_closure)
  have hOT : ∀ x ∈ O, x ∈ Pᶜ → M.toFun x ∉ T := fun x hx hxP => by
    rcases hx with rfl | rfl | h
    exacts [absurd ⟨l₀, rfl⟩ hxP, absurd ⟨l₁, rfl⟩ hxP, h.2]
  obtain ⟨Φ, Ψ, ρ, R, η, hρ, hΨd, hΨi, hΦΨ, hΨΦ, hη, hgerm, hin, hfix⟩ :=
    exists_planeMotion hO hOc hl (by simp [O]) (by simp [O])
  set f' : ℂ → S := M.toFun ∘ Ψ with hf'def
  set V : Set ℂ := Ψ ⁻¹' Pᶜ with hVdef
  have hV : IsOpen V := hPo.preimage hΨd.continuous
  have hPat : ∀ w, Ψ w ∈ P → w = 0 ∨ w = 1 ∨ 3 < ‖w‖ := fun w hwP => by
    obtain ⟨e₀, e₁⟩ := hgerm 0 (by simpa using hη)
    rw [add_zero] at e₀
    rw [add_zero, add_zero] at e₁
    by_contra! h
    rcases hin w h.2.2 with h' | h' | h'
    · exact h.1 (by rw [← hΦΨ w, h', ← e₀, hΦΨ])
    · exact h.2.1 (by rw [← hΦΨ w, h', ← e₁, hΦΨ])
    · exact h'.1 hwP
  have hroundV : roundPants 0 0 ⊆ V := fun x hx hxP => by
    rcases hPat x hxP with h | h | h
    · rw [h] at hx; simp [roundPants] at hx
    · rw [h] at hx; simp [roundPants] at hx
    · linarith [hx.1]
  have hsph : ∀ x : ℂ, ‖x‖ = 3 → x ∈ roundPants 0 0 := fun x hx =>
    ⟨hx.le, by rw [hx]; norm_num, by
      have := norm_sub_norm_le x 1
      rw [hx, norm_one] at this
      linarith⟩
  have hf'd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f' V :=
    M.contMDiffOn.comp hΨd.contMDiff.contMDiffOn fun _ h => h
  have hf'i : ∀ x ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' x) := fun x hx =>
    injective_mfderiv_comp_plane hΨd.contDiffAt (hΨi x)
      (M.contMDiffOn.contMDiffAt (hPf.isClosed.isOpen_compl.mem_nhds hx))
      (M.injective_mfderiv _ hx)
  have hf'inj : InjOn f' V := fun x hx y hy h => by
    rw [← hΦΨ x, ← hΦΨ y, M.injOn hx hy h]
  have himg : f' '' V = (⋃ i, range (b i))ᶜ := by
    rw [← M.image_compl, hf'def, image_comp]
    exact congrArg (M.toFun '' ·) (image_preimage_eq _ fun w => ⟨Φ w, hΨΦ w⟩)
  have hfT : ∀ x ∈ V, ‖x‖ ≤ 3 → f' x ∉ T := fun x hx h3 => hOT _ (hin x h3) hx
  -- the ends
  have hends : ∀ (w : ℂ) (l : Fin N) (k' : Fin g × Bool), E k' = some l →
      (∀ v, ‖v‖ < η → Ψ (w + v) = ((l : ℕ) : ℂ) + v) →
      ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) f' w 0 A ε ∧ A '' sphere 0 1 = range (b k'.1) := by
    intro w l k' hk' hw
    obtain ⟨A, hA, hAr⟩ := M.exists_isSmoothEnd k' l hk'
    have hsub : unitAnnulus (min M.radius η) ⊆ unitAnnulus M.radius := fun ζ hζ =>
      lt_of_lt_of_le (show |‖ζ‖ - 1| < _ from hζ) (min_le_left _ _)
    refine ⟨A, min M.radius η, ⟨lt_min hA.pos hη, (min_le_left _ _).trans hA.le_one,
      hA.contMDiffOn.mono hsub, fun ζ hζ => hA.injective_mfderiv ζ (hsub hζ), hA.injOn,
      fun ζ hζ h1 => ?_⟩, hAr⟩
    rw [hA.eq ζ (hsub hζ) h1, hf'def, comp_apply, hw]
    rw [radialMap, norm_smul, Real.norm_of_nonneg (by positivity), add_zero,
      div_mul_cancel₀ _ (by linarith : ‖ζ‖ ≠ 0)]
    exact lt_of_lt_of_le ((le_abs_self _).trans_lt (show |‖ζ‖ - 1| < _ from hζ)) (min_le_right _ _)
  obtain ⟨A₀, ε₀, hA₀, hA₀r⟩ := hends 0 l₀ (m, true) hl₀ fun v hv => by
    rw [zero_add]; exact (hgerm v hv).1
  obtain ⟨A₁, ε₁, hA₁, hA₁r⟩ := hends 1 l₁ (o, k) hl₁ fun v hv => (hgerm v hv).2
  have hoff : ∀ i, Disjoint (range (b i)) (f' '' roundPants 0 0) := fun i =>
    disjoint_left.2 fun x hx hx' =>
      himg.subset (image_mono hroundV hx') (mem_iUnion.2 ⟨i, hx⟩)
  have hdisj : Pairwise fun i l => Disjoint (range (b i)) (range (b l)) := hb.2.1
  obtain ⟨U, Q, hU, hKU, hQi, hQc, hQ', h3, h0, h1, hQr⟩ := exists_planePants hV le_rfl
    (by norm_num) le_rfl (by norm_num) hroundV hf'd hf'i (hf'inj.mono hroundV) hA₀ hA₁
    (by rw [hA₀r]; exact hoff m) (by rw [hA₁r]; exact hoff o)
    (by rw [hA₀r, hA₁r]; exact hdisj hmo)
  -- the circle
  set c : Circle → S := fun u => f' ((3 : ℝ) * (u : ℂ)) with hcdef
  have hnorm3 : ∀ u : Circle, ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3 := fun u => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]; norm_num
  have hcV : ∀ u : Circle, ((3 : ℝ) : ℂ) * (u : ℂ) ∈ V := fun u => hroundV (hsph _ (hnorm3 u))
  have hrange : range c = f' '' sphere 0 3 := range_comp_mul_circle f' (by norm_num)
  have hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
    INV.isSmoothEmbedding_comp_circle hV hf'd hf'i (by norm_num)
      (fun x hx => hroundV (hsph x (mem_sphere_zero_iff_norm.1 hx)))
      (hf'inj.mono fun x hx => hroundV (hsph x (mem_sphere_zero_iff_norm.1 hx)))
  have hcoff : ∀ i, Disjoint (range (b i)) (range c) := fun i => by
    rw [hrange]
    exact (hoff i).mono_right (image_mono fun x hx => hsph x (mem_sphere_zero_iff_norm.1 hx))
  have hcT : Disjoint (range c) T := by
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩
    exact hfT _ (hcV u) (hnorm3 u).le
  -- the complement of the new circles is connected
  set P' : Set ℂ := Ψ ⁻¹' P with hP'def
  have hP'f : P'.Finite := hPf.preimage (LeftInverse.injective hΦΨ).injOn
  have hinner : IsPreconnected (f' '' (ball 0 3 \ P')) :=
    (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
        Complex.finrank_real_complex.symm)) isOpen_ball (convex_ball _ _).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint) hP'f).image _
      (hf'd.continuousOn.mono fun x hx => hx.2)
  have houter : IsPreconnected (f' '' ((closedBall 0 3)ᶜ \ P')) :=
    (MOV.isPreconnected_compl_closedBall_diff (by norm_num) hP'f).image _
      (hf'd.continuousOn.mono fun x hx => hx.2)
  have hclos : range (b m) ⊆ closure (f' '' (ball 0 3 \ P')) ∧
      range (b m) ⊆ closure (f' '' ((closedBall 0 3)ᶜ \ P')) := by
    have hP0 : ∀ v : ℂ, ‖v‖ < η → v ≠ 0 → ‖v‖ < 1 → v ∉ P' := fun v hv h0 h1' hvP => by
      rcases hPat v hvP with h | h | h
      · exact h0 h
      · rw [h, norm_one] at h1'; exact lt_irrefl _ h1'
      · linarith
    constructor <;> intro x hx <;> rw [← M.range_core m] at hx <;> obtain ⟨θ, rfl⟩ := hx
    · have ht : Tendsto (fun r : ℝ => M.band m (θ, sideSign true * r)) (𝓝[>] 0)
          (𝓝 (M.band m (θ, 0))) := by
        have := ((M.continuous_band m).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id)) :
            Continuous fun r : ℝ => M.band m (θ, sideSign true * r)).tendsto 0
        simpa [comp_def] using this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (min M.radius η) 1 from
        lt_min (lt_min M.radius_pos hη) one_pos)] with r hr
      obtain ⟨hr0, hr1⟩ := hr
      set v : ℂ := r * Complex.exp ((((M.sign (m, true) : ℤ) : ℝ) * θ : ℝ) * Complex.I)
      have hv : ‖v‖ = r := by
        simp only [v]
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hr0.le]
      have hvη : ‖v‖ < η := by
        rw [hv]; exact hr1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hv1 : ‖v‖ < 1 := by rw [hv]; exact hr1.trans_le (min_le_right _ _)
      refine ⟨v, ⟨mem_ball_zero_iff.2 (by linarith), hP0 v hvη
        (norm_pos_iff.1 (hv.symm ▸ hr0)) hv1⟩, ?_⟩
      rw [hf'def, comp_apply, (hgerm v hvη).1]
      exact M.toFun_end (m, true) l₀ hl₀ θ r hr0
        (hr1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · have ht : Tendsto (fun r : ℝ => M.band m (θ, sideSign false * r)) (𝓝[>] 0)
          (𝓝 (M.band m (θ, 0))) := by
        have := ((M.continuous_band m).comp
          (continuous_const.prodMk (continuous_const.mul continuous_id)) :
            Continuous fun r : ℝ => M.band m (θ, sideSign false * r)).tendsto 0
        simpa [comp_def] using this.mono_left nhdsWithin_le_nhds
      obtain ⟨R', hR'⟩ : ∃ R', ∀ x ∈ P', ‖x‖ ≤ R' := by
        obtain ⟨R', hR'⟩ := hP'f.isCompact.isBounded.subset_closedBall (0 : ℂ)
        exact ⟨R', fun x hx => mem_closedBall_zero_iff.1 (hR' hx)⟩
      set B' : ℝ := max (max R R') 3
      set B : ℝ := ρ * B' + ‖((l₀ : ℕ) : ℂ)‖ + 1 with hBdef
      have hB : 0 < B := by
        have : (3 : ℝ) ≤ B' := le_max_right _ _
        positivity
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min M.radius B⁻¹ from
        lt_min M.radius_pos (inv_pos.2 hB))] with r hr
      obtain ⟨hr0, hr1⟩ := hr
      obtain ⟨y, hy, hfy⟩ := M.exists_toFun_infty (m, false) hinf θ r hr0
        (hr1.trans_le (min_le_left _ _))
      have hyB : B < ‖y‖ := by
        rw [hy, lt_inv_comm₀ hB hr0]; exact hr1.trans_le (min_le_right _ _)
      set x : ℂ := ρ⁻¹ • (y - ((l₀ : ℕ) : ℂ)) with hx
      have h3' : B' < ‖x‖ := by
        rw [hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), lt_inv_mul_iff₀ hρ]
        linarith [norm_sub_norm_le y ((l₀ : ℕ) : ℂ)]
      refine ⟨x, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
      · have := mem_closedBall_zero_iff.1 h
        linarith [le_max_right (max R R') 3]
      · linarith [hR' x h, le_max_left (max R R') 3, le_max_right R R']
      · rw [hf'def, comp_apply, hfix x (((le_max_left R R').trans (le_max_left _ _)).trans_lt h3'),
          hx, smul_inv_smul₀ hρ.ne', add_sub_cancel, hfy]
  have hconn : IsPreconnected (Manifold3.circleSet (update b m c))ᶜ := by
    have hin := hinner.subset_closure subset_union_left
      (union_subset subset_closure hclos.1)
    have hout := houter.subset_closure subset_union_left
      (union_subset subset_closure hclos.2)
    obtain ⟨x, hx⟩ : (range (b m)).Nonempty := range_nonempty _
    have hu := hin.union x (Or.inr hx) (Or.inr hx) hout
    convert hu using 1
    ext x
    simp only [Manifold3.circleSet, mem_compl_iff, mem_iUnion, mem_union]
    constructor
    · intro hx
      by_cases hxb : x ∈ ⋃ i, range (b i)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hxb
        obtain rfl : i = m := by_contra fun hne => hx ⟨i, by rw [update_of_ne hne]; exact hi⟩
        exact Or.inl (Or.inr hi)
      · obtain ⟨w, hw, rfl⟩ := himg.symm.subset hxb
        rcases lt_trichotomy ‖w‖ 3 with h | h | h
        · exact Or.inl (Or.inl ⟨w, ⟨mem_ball_zero_iff.2 h, hw⟩, rfl⟩)
        · refine absurd ⟨m, ?_⟩ hx
          rw [update_self, hrange]
          exact ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
        · exact Or.inr (Or.inl ⟨w, ⟨fun h' => by
            linarith [mem_closedBall_zero_iff.1 h'], hw⟩, rfl⟩)
    · rintro hx ⟨i, hi⟩
      rcases eq_or_ne i m with rfl | hne
      · rw [update_self] at hi
        rcases hx with (hx | hx) | (hx | hx)
        · obtain ⟨w, hw, rfl⟩ := hx
          rw [hrange] at hi
          obtain ⟨v, hv, hvw⟩ := hi
          have := hf'inj (hroundV (hsph v (mem_sphere_zero_iff_norm.1 hv))) hw.2 hvw
          rw [this] at hv
          exact (mem_ball_zero_iff.1 hw.1).ne (mem_sphere_zero_iff_norm.1 hv)
        · exact disjoint_left.1 (hcoff i) hx hi
        · obtain ⟨w, hw, rfl⟩ := hx
          rw [hrange] at hi
          obtain ⟨v, hv, hvw⟩ := hi
          have := hf'inj (hroundV (hsph v (mem_sphere_zero_iff_norm.1 hv))) hw.2 hvw
          rw [this] at hv
          exact hw.1 (mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hv).le)
        · exact disjoint_left.1 (hcoff i) hx hi
      · rw [update_of_ne hne] at hi
        rcases hx with (hx | hx) | (hx | hx)
        · exact himg.subset (image_mono (fun w hw => hw.2) hx) (mem_iUnion.2 ⟨i, hi⟩)
        · exact disjoint_left.1 (hdisj hne) hi hx
        · exact himg.subset (image_mono (fun w hw => hw.2) hx) (mem_iUnion.2 ⟨i, hi⟩)
        · exact disjoint_left.1 (hdisj hne) hi hx
  have hpair : Pairwise fun i l => Disjoint (range (update b m c i)) (range (update b m c l)) := by
    intro i l hil
    rcases eq_or_ne i m with rfl | hi
    · rw [update_self, update_of_ne hil.symm]; exact (hcoff l).symm
    · rcases eq_or_ne l m with rfl | hl'
      · rw [update_self, update_of_ne hi]; exact hcoff i
      · rw [update_of_ne hi, update_of_ne hl']; exact hdisj hil
  have hsm : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (update b m c i) := fun i => by
    rcases eq_or_ne i m with rfl | hi
    · rw [update_self]; exact hc
    · rw [update_of_ne hi]; exact hb.1 i
  have hznew : z ∉ Manifold3.circleSet (update b m c) := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases eq_or_ne i m with rfl | hne
    · rw [update_self] at hi; exact disjoint_left.1 hcT hi hzT
    · rw [update_of_ne hne] at hi; exact hb.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨c, hc, ⟨hsm, hpair, hconn, hznew⟩, hcT, fun n e hm ho => ?_, fun u => ?_⟩
  · obtain ⟨m', hm'⟩ := hm
    obtain ⟨o', ho'⟩ := ho
    have hne : ∀ {l}, l ≠ m' → e l ≠ m := fun hl' h => hl' (e.injective (h.trans hm'.symm))
    refine ⟨Equiv.refl _, o', m', fun h => hmo.symm (ho'.symm.trans (h ▸ hm')), fun l hl' => ?_, U,
      Q, hU, hKU, hQi, hQc, hQ', ?_, ?_, ?_⟩
    · rw [Equiv.refl_apply, comp_apply, comp_apply, update_of_ne (hne hl')]
    · refine disjoint_left.2 fun x hx hxT => ?_
      rcases hQr hx with (⟨w, hw, rfl⟩ | hx) | hx
      · exact hfT w (hroundV hw) hw.1 hxT
      · rw [hA₀r] at hx; exact disjoint_left.1 hmT hx hxT
      · rw [hA₁r] at hx; exact disjoint_left.1 hoT hx hxT
    · intro l hlo hlm
      refine disjoint_left.2 fun x hx hxl => ?_
      rcases hQr hx with (hx | hx) | hx
      · exact disjoint_left.1 (hoff (e l)) hxl hx
      · rw [hA₀r] at hx; exact disjoint_left.1 (hdisj (hne hlm)) hxl hx
      · rw [hA₁r] at hx
        exact disjoint_left.1 (hdisj fun h => hlo (e.injective (h.trans ho'.symm))) hxl hx
    · rw [h3, h0, h1, hA₀r, hA₁r, Equiv.refl_apply, comp_apply, comp_apply, comp_apply, hm', ho',
        update_self, hrange]
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
  · -- the pants
    have hdV : ∀ x : Manifold3.discWithHoles 2, (x : ℂ) ∈ V := fun x => hroundV (by
      obtain ⟨a, b', c'⟩ := mem_discWithHoles_two.1 x.2
      exact ⟨a, by linarith, by linarith⟩)
    let F : C(Manifold3.discWithHoles 2, Circle) := ⟨fun x => u (f' x),
      u.continuous.comp (hf'd.continuousOn.comp_continuous continuous_subtype_val hdV)⟩
    have hout : u.comp ⟨c, hc.isEmbedding.continuous⟩ = F.comp Manifold3.pantsOuter := rfl
    rw [hout, Manifold3.degree_comp_pantsOuter]
    obtain ⟨r, hr0, hr1⟩ := exists_between (show (0 : ℝ) < min (min M.radius η) (1 / 4) from
      lt_min (lt_min M.radius_pos hη) (by norm_num))
    have hrη : r < η := hr1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hrR : r < M.radius := hr1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hr4 : r < 1 / 4 := hr1.trans_le (min_le_right _ _)
    have key : ∀ (w : ℂ) (i : C(Circle, Manifold3.discWithHoles 2)) (l : Fin N)
        (k' : Fin g × Bool), (w = 0 ∨ w = 1) →
        (∀ z : Circle, (i z : ℂ) = w + ((1 / 4 : ℝ) : ℂ) * (z : ℂ)) → E k' = some l →
        (∀ v, ‖v‖ < η → Ψ (w + v) = ((l : ℕ) : ℂ) + v) →
        Circle.degree (F.comp i) =
          (M.sign k' : ℤ) * Circle.degree (u.comp (M.core k'.1)) := by
      intro w i l k' hw hi hk' hgw
      let ρ : unitInterval → ℝ := fun t => (1 - (t : ℝ)) / 4 + (t : ℝ) * r
      have hmem : ∀ p : unitInterval × Circle, w + ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ) ∈ V := fun p => by
        have hρ : 0 < ρ p.1 ∧ ρ p.1 ≤ 1 / 4 := by
          have h0 := p.1.2.1
          have h1 := p.1.2.2
          constructor <;> simp only [ρ] <;> nlinarith
        have hn : ‖((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ρ p.1 := by
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.1.le]
        refine hroundV ⟨?_, ?_, ?_⟩ <;> rcases hw with rfl | rfl
        · rw [zero_add, hn]; linarith
        · linarith [norm_add_le (1 : ℂ) (((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)), norm_one (α := ℂ)]
        · rw [zero_add, hn]; exact hρ.1
        · have := norm_sub_norm_le (1 : ℂ) (-(((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)))
          rw [sub_neg_eq_add, norm_neg, norm_one] at this
          linarith
        · rw [zero_add]
          have := norm_sub_norm_le (1 : ℂ) (((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ))
          rw [norm_one, norm_sub_rev] at this
          linarith
        · rw [add_sub_cancel_left, hn]; exact hρ.1
      have hcont : Continuous fun p : unitInterval × Circle =>
          f' (w + ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)) :=
        hf'd.continuousOn.comp_continuous (by fun_prop) hmem
      let A : C(Circle, S) := ⟨fun v => f' (w + ((r : ℝ) : ℂ) * (v : ℂ)), by
        simpa [ρ, comp_def] using
          hcont.comp (Continuous.prodMk (continuous_const (y := (1 : unitInterval))) continuous_id)⟩
      have hhom : ContinuousMap.Homotopic (F.comp i) (u.comp A) :=
        ⟨⟨⟨fun p => u (f' (w + ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ))), u.continuous.comp hcont⟩,
          fun v => by simp [F, hi, ρ], fun v => by simp [A, ρ]⟩⟩
      rw [Circle.degree_eq_of_homotopic hhom]
      refine M.degree_comp_end hk' hr0 hrR (fun v => ?_) u
      simp only [A, ContinuousMap.coe_mk, hf'def, comp_apply]
      rw [hgw _ (by simpa [norm_mul, abs_of_pos hr0, Circle.norm_coe] using hrη)]
    rw [key 0 Manifold3.pantsInner₀ l₀ (m, true) (Or.inl rfl) (fun v => (zero_add _).symm) hl₀
        (fun v hv => by rw [zero_add]; exact (hgerm v hv).1),
      key 1 Manifold3.pantsInner₁ l₁ (o, k) (Or.inr rfl) (fun v => rfl) hl₁
        (fun v hv => (hgerm v hv).2)]

/-- **A slide with either sign**, off a closed set that misses the two circles and does not separate
the cut surface. -/
theorem exists_slide [CompactSpace S] (hS : _root_.Surface.IsOfType S g 0 0)
    {b : Fin g → Circle → S} {z : S} (hb : IsAttachingFamily b z) {m o : Fin g} (hmo : m ≠ o)
    {s : ℤ} (hs : s * s = 1) {T : Set S} (hT : IsClosed T) (hzT : z ∈ T)
    (hmT : Disjoint (range (b m)) T) (hoT : Disjoint (range (b o)) T)
    (hTc : IsPreconnected ((⋃ i, range (b i)) ∪ T)ᶜ) :
    ∃ (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (t : ℤ),
      t * t = 1 ∧ IsAttachingFamily (update b m c) z ∧ Disjoint (range c) T ∧
      (∀ (n : ℕ) (e : Fin n ↪ Fin g), m ∈ range e → o ∈ range e →
        IsSmoothHandleslide T (b ∘ e) (update b m c ∘ e)) ∧
      ∀ u : C(S, Circle), Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) =
        t * (Circle.degree (u.comp ⟨b m, (hb.1 m).isEmbedding.continuous⟩) +
          s * Circle.degree (u.comp ⟨b o, (hb.1 o).isEmbedding.continuous⟩)) := by
  obtain ⟨E, l₀, l, hl₀, hinf, hl⟩ := exists_arrangement hmo
  have hsys : MOV.IsSystem {z} b := ⟨hb.1, hb.2.1, fun i => disjoint_singleton_right.2 fun hi =>
    hb.2.2.2 (mem_iUnion.2 ⟨i, hi⟩), hb.2.2.1⟩
  obtain ⟨M⟩ := exists_cutPlane hS hsys E
  have hτ : ∀ i, ∃ τ : ℤ, τ * τ = 1 ∧ ∀ u : C(S, Circle), Circle.degree (u.comp (M.core i)) =
      τ * Circle.degree (u.comp ⟨b i, (hb.1 i).isEmbedding.continuous⟩) := fun i =>
    exists_sign_degree_comp (hb.1 i).isEmbedding.injective (M.injective_core_loop i)
      (M.range_core_loop i)
  choose τ hτ₁ hτ using hτ
  set t : ℤ := (M.sign (m, true) : ℤ) * τ m with htdef
  have hu1 : ∀ x : ℤˣ, (x : ℤ) * (x : ℤ) = 1 := fun x => by
    rcases Int.units_eq_one_or x with h | h <;> simp [h]
  have ht : t * t = 1 := by
    calc t * t = ((M.sign (m, true) : ℤ) * (M.sign (m, true) : ℤ)) * (τ m * τ m) := by ring
      _ = 1 := by rw [hu1, hτ₁, mul_one]
  obtain ⟨k, hk⟩ : ∃ k, (M.sign (o, k) : ℤ) * τ o = t * s := by
    have hflip : (M.sign (o, false) : ℤ) = -(M.sign (o, true) : ℤ) := by
      rw [M.sign_false o _ _ (hl true) (hl false), Units.val_neg]
    have hX : ((M.sign (o, true) : ℤ) * τ o) * ((M.sign (o, true) : ℤ) * τ o) =
        (t * s) * (t * s) := by
      calc _ = ((M.sign (o, true) : ℤ) * (M.sign (o, true) : ℤ)) * (τ o * τ o) := by ring
        _ = (t * t) * (s * s) := by rw [hu1, hτ₁, ht, hs]
        _ = _ := by ring
    rcases mul_self_eq_mul_self_iff.1 hX with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, by rw [hflip, neg_mul, h, neg_neg]⟩
  obtain ⟨c, hc, hatt, hcT, hstep, hdeg⟩ :=
    exists_slideCircle hb hmo M hl₀ hinf (hl k) hT hzT hmT hoT hTc
  refine ⟨c, hc, t, ht, hatt, hcT, hstep, fun u => ?_⟩
  rw [hdeg, hτ, hτ, ← mul_assoc, ← mul_assoc, hk, htdef]
  ring

end FloerTheory.TorsionNonvanishing
