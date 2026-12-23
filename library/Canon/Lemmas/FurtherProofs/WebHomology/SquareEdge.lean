/-
Conical charts of bifolds across two axes.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.GaugeAnalysis.WebAtlas.EdgeLift
import Canon.Lemmas.FurtherProofs.ConicalBifolds.PlaneSquare

/-!
# Conical charts along an edge

A chart of a bifold in normal coordinates at a point of an edge is, in smooth coordinates, the
square of a complex coordinate.

## Main result

* `FurtherProofs.WebHomology.exists_eq_sq`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter InstantonWeb Complex GaugeAnalysis.WebAtlas

noncomputable section

namespace FurtherProofs.WebHomology

variable {J : Finset (Fin 3)} {q φ : Coord 3 → Coord 3}

/-- Two axes are the last two in another order of the axes. -/
theorem exists_perm :
    ∀ J : Finset (Fin 3), J.card = 2 → ∃ σ : Equiv.Perm (Fin 3), J = {σ 1, σ 2} := by
  decide

/-- The local group of a point on an edge has at most one element besides the identity. -/
private theorem exists_forall_eq (hJ : J.card = 2) : ∃ t, ∀ s ∈ signGroup J, s = 1 ∨ s = t := by
  obtain ⟨σ, rfl⟩ := exists_perm J hJ
  refine ⟨fun k => if k = σ 0 then 1 else -1, fun s hs => ?_⟩
  have h0 : s (σ 0) = 1 := hs.1 _ (by simp)
  have h12 : s (σ 1) * s (σ 2) = 1 := by
    have := hs.2
    rwa [← Equiv.prod_comp σ, Fin.prod_univ_three, h0, one_mul] at this
  rcases Int.units_eq_one_or (s (σ 1)) with e | e <;> rw [e] at h12
  · refine Or.inl (funext fun k => ?_)
    obtain ⟨k, rfl⟩ := σ.surjective k
    fin_cases k
    exacts [h0, e, by simpa using h12]
  · refine Or.inr (funext fun k => ?_)
    obtain ⟨k, rfl⟩ := σ.surjective k
    fin_cases k
    exacts [by simpa using h0, by simpa using e, by simpa [neg_eq_iff_eq_neg] using h12]

/-- The map in coordinates along the edge and across it. -/
private theorem exists_coord (hq : IsSquareAcross J q) (hJ : J.card = 2) :
    ∃ (T : Coord 3 ≃L[ℝ] ℝ × ℂ) (Q : ℝ × ℂ → ℂ), ContDiff ℝ ∞ Q ∧
      (∀ v, T (q v) = ((T v).1, Q (T v))) ∧
      (∀ (x : ℝ) (r : ℝ), 0 ≤ r → ∀ w, Q (x, r • w) = r ^ 2 • Q (x, w)) ∧
      ∀ x w, ‖Q (x, w)‖ = ‖w‖ ^ 2 := by
  obtain ⟨σ, rfl⟩ := exists_perm J hJ
  obtain ⟨h1, h2, h3, h4, -⟩ := hq
  let T : Coord 3 ≃L[ℝ] ℝ × ℂ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv.trans split
  have hT (v : Coord 3) : T v = (v (σ 0), ⟨v (σ 1), v (σ 2)⟩) := rfl
  have hs (r : ℝ) (v : Coord 3) : T (stretch {σ 1, σ 2} r v) = ((T v).1, r • (T v).2) := by
    simp [hT, stretch, Complex.ext_iff]
  have hn (v : Coord 3) : ‖v - stretch {σ 1, σ 2} 0 v‖ = ‖(T v).2‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, ← Equiv.sum_comp σ,
      Fin.sum_univ_three]
    simp [hT, stretch]
  have hfst (v : Coord 3) : (T (q v)).1 = (T v).1 := by
    have := congrArg (fun y => (T y).1) (h1 v)
    simpa only [hs] using this
  refine ⟨T, fun p => (T (q (T.symm p))).2,
    (T.contDiff.comp ((h4 hJ).comp T.symm.contDiff)).snd, fun v => ?_, fun x r hr w => ?_,
    fun x w => ?_⟩
  · beta_reduce
    rw [T.symm_apply_apply, ← hfst]
  · have e : T.symm (x, r • w) = stretch {σ 1, σ 2} r (T.symm (x, w)) :=
      T.injective (by rw [hs]; simp)
    beta_reduce
    rw [e, h2 r hr, hs]
  · have := h3 (T.symm (x, w))
    rwa [← h1, hn, h1, hn, T.apply_symm_apply] at this

/-- The map is not `|w|²` across the edge, as its fibres near the point are orbits. -/
private theorem false_of_eq_normSq (hJ : J.card = 2)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ 0)
    (h : ∃ U ∈ 𝓝 (0 : Coord 3), ∀ v ∈ U, ∀ v' ∈ U,
      q v = q v' ↔ ∃ s ∈ signGroup J, φ v' = signAct s (φ v))
    {T : Coord 3 ≃L[ℝ] ℝ × ℂ} {Q : ℝ × ℂ → ℂ} (hT : ∀ v, T (q v) = ((T v).1, Q (T v)))
    (hQ : ∀ w, Q (0, w) = Q (0, 1) * (w * conj w)) : False := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨Φ, h0, hΦ⟩ := hφ
  obtain ⟨t, ht⟩ := exists_forall_eq hJ
  have hinj : InjOn φ Φ.source := Φ.injOn.congr hΦ.symm
  have hV : U ∩ Φ.source ∈ 𝓝 (0 : Coord 3) := inter_mem hU (Φ.open_source.mem_nhds h0)
  have hlim (u : ℂ) : ∀ᶠ r : ℝ in 𝓝[≠] 0, T.symm (0, r • u) ∈ U ∩ Φ.source := by
    have hc : Continuous fun r : ℝ => T.symm (0, r • u) := by fun_prop
    have := hc.tendsto 0
    rw [zero_smul, Prod.mk_zero_zero, map_zero] at this
    exact (this.eventually hV).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, hr⟩ :=
    ((((hlim 1).and (hlim I)).and (hlim (-1))).and self_mem_nhdsWithin).exists
  have hP {u v : ℂ} (e : T.symm (0, r • u) = T.symm (0, r • v)) : u = v :=
    smul_right_injective ℂ hr (Prod.ext_iff.1 (T.symm.injective e)).2
  have key {u : ℂ} (hu : u * conj u = 1) (hu1 : u ≠ 1) (hm : T.symm (0, r • u) ∈ U ∩ Φ.source) :
      φ (T.symm (0, r • u)) = signAct t (φ (T.symm (0, r • 1))) := by
    obtain ⟨s, hs, e⟩ := (h _ h1.1 _ hm.1).1 (T.injective (by
      rw [hT, hT, T.apply_symm_apply, T.apply_symm_apply, hQ, hQ (r • u)]
      simp [mul_mul_mul_comm _ u, hu]))
    rcases ht s hs with rfl | rfl
    · rw [FlatModel.signAct_one] at e
      exact absurd (hP (hinj hm.2 h1.2 e)) hu1
    · exact e
  have e := hP (hinj h2.2 h3.2 ((key (by simp) (by simp [Complex.ext_iff]) h2).trans
    (key (by simp) (by norm_num [Complex.ext_iff]) h3).symm))
  simp [Complex.ext_iff] at e

/-- **Two axes**: in smooth coordinates the map is the square of a complex coordinate. -/
theorem exists_eq_sq (hq : IsSquareAcross J q) (hJ : J.card = 2)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ 0)
    (h : ∃ U ∈ 𝓝 (0 : Coord 3), ∀ v ∈ U, ∀ v' ∈ U,
      q v = q v' ↔ ∃ s ∈ signGroup J, φ v' = signAct s (φ v)) :
    ∃ f b : Coord 3 → Coord 3, f 0 = 0 ∧ b 0 = 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ f 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ b 0 ∧
      ∀ᶠ v in 𝓝 0, q (f v) = b (GaugeAnalysis.WebAtlas.sq v) := by
  obtain ⟨T, Q, hQ, hTq, hr, hn⟩ := exists_coord hq hJ
  have hQw (w : ℂ) : ContDiff ℝ ∞ fun x => Q (x, w) := hQ.comp (contDiff_id.prodMk contDiff_const)
  have h1 (x : ℝ) : Q (x, 1) * conj (Q (x, 1)) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  obtain h0 | ⟨κ, hκ⟩ := ConicalBifolds.exists_eventually_eq_sq (Q := fun x w => Q (x, w)) (x := 0)
    (fun w => (hQw w).continuous.continuousAt)
    (fun x => (hQ.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast)) hr hn
  · exact (false_of_eq_normSq hJ hφ h hTq h0).elim
  let β : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
    { toFun := fun p => (p.1, Q (p.1, 1) * p.2)
      invFun := fun p => (p.1, conj (Q (p.1, 1)) * p.2)
      left_inv := fun p => Prod.ext rfl (by linear_combination p.2 * h1 p.1)
      right_inv := fun p => Prod.ext rfl (by linear_combination p.2 * h1 p.1)
      contMDiff_toFun :=
        (contDiff_fst.prodMk (((hQw 1).comp contDiff_fst).mul contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk
        ((conjCLE.contDiff.comp ((hQw 1).comp contDiff_fst)).mul contDiff_snd)).contMDiff }
  have hβ (p : ℝ × ℂ) : β p = (p.1, Q (p.1, 1) * p.2) := rfl
  let f := (split.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr κ.symm)).trans T.symm
  refine ⟨f, (split.toDiffeomorph.trans β).trans T.symm.toDiffeomorph, map_zero f,
    by simp [hβ, Prod.ext_iff], f.toDiffeomorph.isLocalDiffeomorph 0,
    Diffeomorph.isLocalDiffeomorph _ 0, ?_⟩
  have hlim : Tendsto (fun v => (split v).1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp split.continuous).tendsto' 0 0 (by simp)
  filter_upwards [hlim.eventually hκ] with v hv
  have h2 := hv (κ.symm (split v).2)
  rw [κ.apply_symm_apply] at h2
  refine T.injective ?_
  rw [hTq]
  simp [f, hβ, GaugeAnalysis.WebAtlas.sq, h2]

end FurtherProofs.WebHomology
