import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Frames
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Moving a compact submanifold into transverse position

Let `Φ` be a smooth family of maps of a vector space, with finitely many parameters and the
identity at the parameter zero, whose velocities in the parameters fill a space of dimension `2d`
that contains the tangent spaces of a `d`-dimensional submanifold `L₀`.  For almost all small
parameters the image of another compact `d`-dimensional submanifold is transverse to `L₀`.

## Main results

* `SeidelSmith.exists_transverse_parameter`.
-/

open Set Function Module MeasureTheory EmbeddedKahler HigherBord FurtherTheory.SymplecticKhovanov
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {d : ℕ}

/-- A linear map whose kernel lies in `T`, where `T` has dimension `2d` and the kernel dimension
`d`, becomes onto `ℝᵈ` on `T` after a linear map. -/
theorem exists_comp_onto {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {A : V →ₗ[ℝ] W} {T : Submodule ℝ V}
    (hT : finrank ℝ T = 2 * d) (hA : LinearMap.ker A ≤ T) (hd : finrank ℝ (LinearMap.ker A) = d) :
    ∃ l : W →ₗ[ℝ] Fin d → ℝ, ∀ w, ∃ v ∈ T, l (A v) = w := by
  have h1 := (A.domRestrict T).finrank_range_add_finrank_ker
  have h2 : finrank ℝ (LinearMap.ker (A.domRestrict T)) = d := by
    rw [← hd]
    have : LinearMap.ker (A.domRestrict T) = (LinearMap.ker A).comap T.subtype := rfl
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe hA).finrank_eq
  have h3 : finrank ℝ (LinearMap.range (A.domRestrict T)) = finrank ℝ (Fin d → ℝ) := by
    rw [finrank_fin_fun]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ h3
  obtain ⟨l, hl⟩ := e.toLinearMap.exists_extend
  refine ⟨l, fun w => ?_⟩
  obtain ⟨v, hv⟩ := (e.symm w).2
  refine ⟨v, v.2, ?_⟩
  have h4 : A v = ((e.symm w : LinearMap.range (A.domRestrict T)) : W) := hv
  rw [h4]
  have h5 := LinearMap.congr_fun hl (e.symm w)
  simpa using h5

/-- The dimension of the tangent space of a submanifold, from a local equation. -/
theorem finrank_ker_of_localEquation {c : ℕ} {x : E} {F : E → Fin c → ℝ}
    (hc : c + d = finrank ℝ E) (hF : Surjective (fderiv ℝ F x)) :
    finrank ℝ (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)) = d := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h1 := (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hF, finrank_top, finrank_fin_fun] at h1
  omega

/-- Near a common point of `L₀` and `L₁` almost all parameters give transverse position. -/
theorem exists_nhds_null_not_transverse [MeasurableSpace P] [BorelSpace P] (m : Measure P)
    [m.IsAddHaarMeasure] {Φ : P × E → E} (hΦ : ContDiff ℝ ∞ Φ) (h0 : ∀ x, Φ (0, x) = x)
    {L₀ L₁ : Set E} (h₀ : IsSubmanifold d L₀) (h₁ : IsSubmanifold d L₁) {x₀ : E}
    (hx₀ : x₀ ∈ L₀ ∩ L₁) {T : Submodule ℝ E} (hT : finrank ℝ T = 2 * d)
    (hLT : tangent L₀ x₀ ≤ T) (hv : ∀ v ∈ T, ∃ b, fderiv ℝ Φ (0, x₀) (b, 0) = v) :
    ∃ N : Set (P × E), IsOpen N ∧ (0, x₀) ∈ N ∧ m (Prod.fst '' {z ∈ N | z.2 ∈ L₁ ∧ Φ z ∈ L₀ ∧
      ∃ v ∈ tangent L₁ z.2, fderiv ℝ Φ z (0, v) ∈ tangent L₀ (Φ z) ∧ v ≠ 0}) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  obtain ⟨c₀, g₀, hc₀, hg₀, hg₀s, U₀, hU₀, hxU₀, hLU₀⟩ := h₀ x₀ hx₀.1
  obtain ⟨c₁, g₁, hc₁, hg₁, hg₁s, U₁, hU₁, hxU₁, hLU₁⟩ := h₁ x₀ hx₀.2
  have htan₀ := tangent_eq_ker hx₀.1 ⟨hg₀, hg₀s, U₀, hU₀, hxU₀, hLU₀⟩
  obtain ⟨l, hl⟩ := exists_comp_onto hT (htan₀ ▸ hLT) (finrank_ker_of_localEquation hc₀ hg₀s)
  let l' : (Fin c₀ → ℝ) →L[ℝ] Fin d → ℝ := LinearMap.toContinuousLinearMap l
  let F : P × E → (Fin c₁ → ℝ) × (Fin d → ℝ) := fun z => (g₁ z.2, l' (g₀ (Φ z)))
  have hF : ContDiff ℝ ∞ F := (hg₁.comp contDiff_snd).prodMk (l'.contDiff.comp (hg₀.comp hΦ))
  have hg₁d : ∀ x, HasFDerivAt g₁ (fderiv ℝ g₁ x) x := fun x =>
    (hg₁.differentiable (by simp) x).hasFDerivAt
  have hg₀d : ∀ x, HasFDerivAt g₀ (fderiv ℝ g₀ x) x := fun x =>
    (hg₀.differentiable (by simp) x).hasFDerivAt
  have hΦd : ∀ z, HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z =>
    (hΦ.differentiable (by simp) z).hasFDerivAt
  have hFd : ∀ z w, fderiv ℝ F z w =
      (fderiv ℝ g₁ z.2 w.2, l' (fderiv ℝ g₀ (Φ z) (fderiv ℝ Φ z w))) := fun z w => by
    have h := ((hg₁d z.2).comp z hasFDerivAt_snd).prodMk
      (l'.hasFDerivAt.comp z ((hg₀d (Φ z)).comp z (hΦd z)))
    exact congrArg (fun A : P × E →L[ℝ] (Fin c₁ → ℝ) × (Fin d → ℝ) => A w) h.fderiv
  have hid : ∀ v, fderiv ℝ Φ (0, x₀) (0, v) = v := fun v => by
    have h := (hΦd (0, x₀)).comp x₀ (hasFDerivAt_prodMk_right (0 : P) x₀)
    have h' : HasFDerivAt (fun x : E => Φ (0, x)) (ContinuousLinearMap.id ℝ E) x₀ := by
      simp only [h0]
      exact hasFDerivAt_id x₀
    exact congrArg (fun A : E →L[ℝ] E => A v) (h.unique h')
  let U : Set (P × E) := {z | (z.2 ∈ U₁ ∧ Surjective (fderiv ℝ g₁ z.2)) ∧
    Φ z ∈ U₀ ∧ Surjective (fderiv ℝ g₀ (Φ z))}
  have hU : IsOpen U :=
    ((hU₁.preimage continuous_snd).inter (FloerAnalysis.MorseSard.isOpen_setOf_surjective.preimage
      ((hg₁.continuous_fderiv (by simp)).comp continuous_snd))).inter
    ((hU₀.preimage hΦ.continuous).inter (FloerAnalysis.MorseSard.isOpen_setOf_surjective.preimage
      ((hg₀.continuous_fderiv (by simp)).comp hΦ.continuous)))
  have hsurj : Surjective (fderiv ℝ F (0, x₀)) := by
    rintro ⟨u, w⟩
    obtain ⟨v, hv₁⟩ := hg₁s u
    obtain ⟨v', hv', hw⟩ := hl (w - l' (fderiv ℝ g₀ x₀ v))
    obtain ⟨b, hb⟩ := hv v' hv'
    refine ⟨(b, v), ?_⟩
    have e : fderiv ℝ Φ (0, x₀) (b, v) = v' + v := by
      rw [← hb, ← hid v, ← map_add]
      simp [hid]
    rw [hFd, e]
    refine Prod.ext hv₁ ?_
    have hw' : l' (fderiv ℝ g₀ x₀ v') = w - l' (fderiv ℝ g₀ x₀ v) := hw
    simp only [h0, map_add, hw', sub_add_cancel]
  obtain ⟨N, hN, hxN, hNU, hnull⟩ := FloerAnalysis.exists_nhds_null_singular_parameters m hU
    hF.contDiffOn (z₀ := (0, x₀)) ⟨⟨hxU₁, hg₁s⟩, by rwa [h0], by rwa [h0]⟩ hsurj
  refine ⟨N, hN, hxN, measure_mono_null ?_ hnull⟩
  rintro _ ⟨z, ⟨hz, hz₁, hz₀, v, hv₁, hv₀, hne⟩, rfl⟩
  obtain ⟨⟨hzU₁, hzs₁⟩, hzU₀, hzs₀⟩ := hNU hz
  have t₁ := tangent_eq_ker hz₁ ⟨hg₁, hzs₁, U₁, hU₁, hzU₁, hLU₁⟩
  have t₀ := tangent_eq_ker hz₀ ⟨hg₀, hzs₀, U₀, hU₀, hzU₀, hLU₀⟩
  have e₁ : g₁ z.2 = 0 := (hLU₁.subset ⟨hz₁, hzU₁⟩).1
  have e₀ : g₀ (Φ z) = 0 := (hLU₀.subset ⟨hz₀, hzU₀⟩).1
  refine ⟨z, ⟨hz, by simp [F, e₁, e₀], fun hs => hne ?_⟩, rfl⟩
  have hinj : Injective ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P E)) := by
    have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (((fderiv ℝ F z).comp
      (ContinuousLinearMap.inr ℝ P E) : E →L[ℝ] (Fin c₁ → ℝ) × (Fin d → ℝ)) :
        E →ₗ[ℝ] (Fin c₁ → ℝ) × (Fin d → ℝ)))
      (by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, hc₁])
    exact h.2 hs
  refine hinj ?_
  rw [map_zero]
  show fderiv ℝ F z (0, v) = 0
  rw [t₁] at hv₁
  rw [t₀] at hv₀
  have a₁ : fderiv ℝ g₁ z.2 v = 0 := hv₁
  have a₀ : fderiv ℝ g₀ (Φ z) (fderiv ℝ Φ z (0, v)) = 0 := hv₀
  rw [hFd, a₀, a₁, map_zero]
  rfl

/-- **Transverse position.** A family of maps that starts at the identity and whose velocities
fill a space of dimension `2d` around `L₀` carries the compact submanifold `L₁` into transverse
position to the compact submanifold `L₀`, for arbitrarily small parameters. -/
theorem exists_transverse_parameter {Φ : P × E → E} (hΦ : ContDiff ℝ ∞ Φ) (h0 : ∀ x, Φ (0, x) = x)
    {L₀ L₁ : Set E} (h₀ : IsSubmanifold d L₀) (h₁ : IsSubmanifold d L₁) (hc₀ : IsCompact L₀)
    (hc₁ : IsCompact L₁) (hT : ∀ x ∈ L₀ ∩ L₁, ∃ T : Submodule ℝ E, finrank ℝ T = 2 * d ∧
      tangent L₀ x ≤ T ∧ ∀ v ∈ T, ∃ b, fderiv ℝ Φ (0, x) (b, 0) = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : P, ‖a‖ < ε ∧ ∀ x ∈ L₁, Φ (a, x) ∈ L₀ → ∀ v ∈ tangent L₁ x,
      fderiv ℝ Φ (a, x) (0, v) ∈ tangent L₀ (Φ (a, x)) → v = 0 := by
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let m : Measure P := Measure.addHaar
  have key : ∀ x ∈ L₀ ∩ L₁, ∃ N : Set (P × E), IsOpen N ∧ (0, x) ∈ N ∧
      m (Prod.fst '' {z ∈ N | z.2 ∈ L₁ ∧ Φ z ∈ L₀ ∧
        ∃ v ∈ tangent L₁ z.2, fderiv ℝ Φ z (0, v) ∈ tangent L₀ (Φ z) ∧ v ≠ 0}) = 0 := by
    intro x hx
    obtain ⟨T, hT₁, hT₂, hT₃⟩ := hT x hx
    exact exists_nhds_null_not_transverse m hΦ h0 h₀ h₁ hx hT₁ hT₂ hT₃
  choose! N hN hxN hnull using key
  let C : Set (P × E) := {z | z.2 ∈ L₁ ∧ Φ z ∈ L₀}
  have hCc : IsCompact (C ∩ (Metric.closedBall 0 1 ×ˢ L₁)) :=
    ((isCompact_closedBall (0 : P) 1).prod hc₁).inter_left
      ((hc₁.isClosed.preimage continuous_snd).inter (hc₀.isClosed.preimage hΦ.continuous))
  obtain ⟨t, ht⟩ := (hc₀.inter hc₁).elim_nhds_subcover'
    (fun x _ => {y | ((0 : P), y) ∈ N x}) fun x hx =>
      ((hN x hx).preimage (by fun_prop)).mem_nhds (hxN x hx)
  let V : Set (P × E) := ⋃ x ∈ t, N x
  have hV : IsOpen V := isOpen_biUnion fun x _ => hN x x.2
  obtain ⟨r, hr, hrV⟩ : ∃ r > 0, ∀ z ∈ C, ‖z.1‖ < r → z ∈ V := by
    rcases ((C ∩ (Metric.closedBall 0 1 ×ˢ L₁)) \ V).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z hz hz1 => ?_⟩
      by_contra hzV
      have : z ∈ (C ∩ (Metric.closedBall 0 1 ×ˢ L₁)) \ V :=
        ⟨⟨hz, by simpa using hz1.le, hz.1⟩, hzV⟩
      rw [he] at this
      exact this
    · obtain ⟨z₀, hz₀, hmin⟩ := (hCc.diff hV).exists_isMinOn hne
        (f := fun z : P × E => ‖z.1‖) (by fun_prop)
      have hpos : 0 < ‖z₀.1‖ := by
        refine norm_pos_iff.2 fun h => hz₀.2 ?_
        have e : z₀ = (0, z₀.2) := Prod.ext h rfl
        have h3 : z₀.2 ∈ L₀ := by
          have := hz₀.1.1.2
          rwa [e, h0] at this
        obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht ⟨h3, hz₀.1.1.1⟩)
        rw [e]
        exact mem_iUnion₂.2 ⟨x, hx, hy⟩
      refine ⟨min 1 ‖z₀.1‖, lt_min one_pos hpos, fun z hz hz1 => ?_⟩
      by_contra hzV
      have h4 := hmin (show z ∈ (C ∩ (Metric.closedBall 0 1 ×ˢ L₁)) \ V from
        ⟨⟨hz, by simpa using (hz1.trans_le (min_le_left _ _)).le, hz.1⟩, hzV⟩)
      exact absurd (hz1.trans_le (min_le_right _ _)) (not_lt.2 h4)
  let S : Set P := ⋃ x ∈ t, Prod.fst '' {z ∈ N x | z.2 ∈ L₁ ∧ Φ z ∈ L₀ ∧
      ∃ v ∈ tangent L₁ z.2, fderiv ℝ Φ z (0, v) ∈ tangent L₀ (Φ z) ∧ v ≠ 0}
  have hS : m S = 0 := (measure_biUnion_null_iff t.countable_toSet).2 fun x _ => hnull x x.2
  obtain ⟨a, ha, haS⟩ : ∃ a ∈ Metric.ball (0 : P) (min r ε), a ∉ S := by
    by_contra! hcon
    exact (Metric.measure_ball_pos m (0 : P) (lt_min hr hε)).ne'
      (measure_mono_null (fun a ha => hcon a ha) hS)
  have ha' : ‖a‖ < min r ε := by simpa using ha
  refine ⟨a, ha'.trans_le (min_le_right _ _), fun x hx hx₀ v hv hv₀ => ?_⟩
  by_contra hne
  obtain ⟨y, hy, hyN⟩ := mem_iUnion₂.1 (hrV (a, x) ⟨hx, hx₀⟩ (ha'.trans_le (min_le_left _ _)))
  exact haS (mem_iUnion₂.2 ⟨y, hy, (a, x), ⟨hyN, hx, hx₀, v, hv, hv₀, hne⟩, rfl⟩)

end SeidelSmith
