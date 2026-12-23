/-
The necks at the ends of the product of pants and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.DoubleNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TurnedCopies
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndLabels

/-!
# The necks over a double torus

A double torus with the labels of one of the ends of the pants is the surface of a neck.  The fibre
of its left label over `-1` is a curve in the lower torus, on which the right label has degree one.

## Main results

* `FurtherProofs.PropertyP.IsTorusLabel.exists_isAnnularBand`: the bands around the fibres.
* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_isCopy`: the necks.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Canon (IsAnnularBand)

noncomputable section

namespace FurtherProofs.PropertyP

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R} {α : Fin 2 → R → Circle}

/-- The fibre over `-1` of a map of the lower torus to the circle is the core of a band, on which
the other map has degree one. -/
theorem IsTorusLabel.exists_isAnnularBand (hα : IsTorusLabel I up low α)
    (h : IsDoubleTorus I up low) (i : Fin 2) : ∃ e : ℝ × ℝ → R, IsAnnularBand I e ∧
      (∀ t, α (1 - i) (e (t, 0)) = Circle.exp (2 * Real.pi * turns t)) ∧
      ∀ x, α i x = -1 ↔ ∃ t, e (t, 0) = x := by
  have hl := h.isHoledTorus_low
  -- the coordinates along and across the fibre
  obtain ⟨L, hL0, hL1⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ,
      (∀ p, ![(L p).re, (L p).im] (1 - i) = p.1) ∧ ∀ p, ![(L p).re, (L p).im] i = p.2 := by
    fin_cases i
    · exact ⟨(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm,
        fun _ => rfl, fun _ => rfl⟩
    · exact ⟨Complex.equivRealProdCLM.symm, fun _ => rfl, fun _ => rfl⟩
  have hz {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (1 / 8 : ℝ) (7 / 8)) : L p ∈ holedPlane := fun m n => by
    have h1 := lt_abs_sub_intCast (hL1 p ▸ hp)
    fin_cases i
    exacts [Or.inl (h1 m), Or.inr (h1 n)]
  have hL (z : ℂ) (p : ℝ × ℝ) : (∃ m n : ℤ, L p = z + ⟨m, n⟩) ↔
      ∃ m n : ℤ, p = (![z.re, z.im] (1 - i) + m, ![z.re, z.im] i + n) := by
    have h1 (w : ℂ) : L p = w ↔ p = (![w.re, w.im] (1 - i), ![w.re, w.im] i) := by
      refine ⟨fun h => h ▸ Prod.ext (hL0 p).symm (hL1 p).symm, fun h => ?_⟩
      have h2 := (hL0 p).trans (congrArg Prod.fst h)
      have h3 := (hL1 p).trans (congrArg Prod.snd h)
      fin_cases i
      exacts [Complex.ext h3 h2, Complex.ext h2 h3]
    simp only [h1]
    fin_cases i
    exacts [exists_comm, Iff.rfl]
  -- a coordinate across the fibre without bounds
  obtain ⟨g, hg, hgd, hg', hgi, hg0⟩ : ∃ g : ℝ → ℝ, (∀ s, g s ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      ContDiff ℝ ∞ g ∧ (∀ s, ∃ c ≠ 0, HasDerivAt g c s) ∧ Injective g ∧ g 0 = 1 / 2 := by
    refine ⟨fun s => Real.sigmoid s / 2 + 1 / 4, fun s => ⟨?_, ?_⟩,
      ((contDiff_sigmoid.of_le le_top).div_const _).add contDiff_const, fun s => ⟨_, ?_,
        ((Real.hasDerivAt_sigmoid s).div_const 2).add_const _⟩, fun s t h => ?_, ?_⟩
    · linarith [Real.sigmoid_pos s]
    · linarith [Real.sigmoid_lt_one s]
    · exact (half_pos (mul_pos (Real.sigmoid_pos s) (sub_pos.2 (Real.sigmoid_lt_one s)))).ne'
    · exact Real.sigmoid_injective (by linarith)
    · norm_num [Real.sigmoid_zero]
  have hg1 (p : ℝ × ℝ) : L (p.1, g p.2) ∈ holedPlane :=
    hz ⟨by linarith [(hg p.2).1], by linarith [(hg p.2).2]⟩
  have he : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => low (L (p.1, g p.2)) := fun p => by
    obtain ⟨c, hc, hc'⟩ := hg' p.2
    have h1 : Bijective fun a : ℝ => a • c := ⟨fun a b hab => mul_right_cancel₀ hc hab,
      fun a => ⟨a / c, div_mul_cancel₀ a hc⟩⟩
    exact IsLocalDiffeomorphAt.comp I R (isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun q => (L.contDiff.comp (contDiff_fst.prodMk
        (hgd.comp contDiff_snd))).contDiffAt) (L.hasFDerivAt.comp p ((hasFDerivAt_id _).prodMap p
          hc'.hasFDerivAt)) (L.bijective.comp (bijective_id.prodMap h1)))
            (hl.isLocalDiffeomorphAt _ (hg1 p))
  have he' (p q : ℝ × ℝ) : low (L (p.1, g p.2)) = low (L (q.1, g q.2)) ↔
      p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
    rw [hl.eq_iff _ _ (hg1 p) (hg1 q), hL, hL0, hL1]
    refine ⟨fun ⟨m, n, h⟩ => ?_, fun ⟨h, m, hm⟩ => ⟨m, 0, by simp [h, hm]⟩⟩
    have h2 : g q.2 = g p.2 + n := congrArg Prod.snd h
    have h3 : -1 < n := by exact_mod_cast (by linarith [(hg p.2).2, (hg q.2).1] : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith [(hg p.2).1, (hg q.2).2] : (n : ℝ) < 1)
    obtain rfl : n = 0 := by omega
    exact ⟨hgi (by simpa using h2.symm), m, congrArg Prod.fst h⟩
  refine ⟨fun p => low (L (p.1, g p.2)), ⟨he.contMDiff, fun x s => ?_, fun p q => (he' p q).1,
    fun q => ((he q).mfderivToContinuousLinearEquiv (by simp)).bijective⟩, fun t => ?_, fun x => ?_⟩
  · exact (he' _ _).2 ⟨rfl, -1, by simp⟩
  · refine (hα.apply_low _ _ (hg1 _)).trans ?_
    rw [hL0]
  · refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := h.exists_eq_or x
      · rw [hα.apply_up i z hz] at hx
        exact absurd (congrArg Subtype.val hx) (by norm_num)
      · rw [hα.apply_low i z hz] at hx
        obtain ⟨n, hn⟩ := exp_turns_eq_neg_one_iff.1 hx
        refine ⟨![z.re, z.im] (1 - i), ((hl.eq_iff _ _ hz (hg1 _)).2 ((hL z _).2 ⟨0, -n, ?_⟩)).symm⟩
        simp [hg0, hn]
    · rintro ⟨t, rfl⟩
      refine (hα.apply_low _ _ (hg1 _)).trans (exp_turns_eq_neg_one_iff.2 ⟨0, ?_⟩)
      rw [hL1, hg0, Int.cast_zero, add_zero]

end Band

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  [T2Space R] [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}

/-- **The neck at the end `l`** over a double torus. -/
theorem IsFramedDoubleTorus.exists_isCopy (o : Manifold.Orientation 𝓘(ℝ, ℂ) R)
    (hR : Surface.IsOfType R 2 0 0) (h : IsFramedDoubleTorus up low α n u) (l : Fin 3) :
    ∃ (K : SurfaceNeck) (d : R → K), K.IsCopy (endLabels α l) n u d ∧ K.complexity = 2 ∧
      HasOddFibre K.left K.right := by
  have := Fact.mk Complex.finrank_real_complex
  obtain ⟨S, _, _, _, oS, Ψ, -⟩ := o.exists_overEuclidean Complex.finrank_real_complex
  have := hR.pathConnectedSpace
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have : ConnectedSpace S := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  have h1 := h.isDoubleTorus.comp_diffeomorph Ψ
  have hα : IsTorusLabel (𝓡 2) (Ψ ∘ up) (Ψ ∘ low) fun i s => α i (Ψ.symm s) := by
    refine ⟨fun i => (h.isTorusLabel.contMDiff i).comp Ψ.symm.contMDiff, fun i z hz => ?_,
      fun i z hz => ?_⟩
    · exact (congrArg (α i) (Ψ.symm_apply_apply _)).trans (h.isTorusLabel.apply_up i z hz)
    · exact (congrArg (α i) (Ψ.symm_apply_apply _)).trans (h.isTorusLabel.apply_low i z hz)
  have hc (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (α i (Ψ.symm s) : ℂ) :=
    contMDiff_coe_sphere.comp (hα.contMDiff i)
  have hc1 (i : Fin 2) (s : S) : ‖(α i (Ψ.symm s) : ℂ)‖ = 1 := Circle.norm_coe _
  have hβ (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (endLabels α l i (Ψ.symm s) : ℂ) := by
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (α 0 (Ψ.symm s) : ℂ) * α 1 (Ψ.symm s) :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff ((hc 0).prodMk_space (hc 1))
    fin_cases l <;> fin_cases i
    exacts [hc 1, hc 0, hc 0, hc 1, h2, hc 1]
  let K : SurfaceNeck :=
    { carrier := S
      normal := fun i s => n i (Ψ.symm s)
      tangent := fun i => VectorField.mpullback (𝓡 2) 𝓘(ℝ, ℂ) Ψ.symm (u i)
      isStableFrame := h.isStableFrame.mpullback Ψ.symm
      left := fun s => endLabels α l 1 (Ψ.symm s)
      right := fun s => endLabels α l 0 (Ψ.symm s)
      contMDiff_left := hβ 1
      contMDiff_right := hβ 0
      norm_left := fun s => Circle.norm_coe _
      norm_right := fun s => Circle.norm_coe _
      exists_odd := by
        obtain ⟨m, hm, hm'⟩ := (hα.isCrossedPair h1).exists_odd_circlePairing_eq oS
        fin_cases l
        · exact ⟨oS, _, m, hc 0, hc1 0, hm, hm'⟩
        · refine ⟨oS, _, -m, hc 1, hc1 1, hm.neg, ?_⟩
          exact (circlePairing_swap oS (hc 0) (hc1 0) (hc 1) (hc1 1)).trans
            (by rw [hm', Int.cast_neg])
        · refine ⟨oS, _, m, hc 0, hc1 0, hm, ?_⟩
          have h2 := circlePairing_swap oS (hc 0) (hc1 0) (hc 0) (hc1 0)
          exact (circlePairing_mul_right oS (hc 0) (hc1 0) (hc 1) (hc1 1) (hc 0) (hc1 0)).trans
            (by linarith) }
  refine ⟨K, Ψ, ⟨Ψ.isLocalDiffeomorph, Ψ.bijective, fun r => ?_, fun r => ?_, fun i r => ?_,
    fun i r => ?_⟩, ?_, ?_⟩
  · exact congrArg (fun x => (endLabels α l 0 x : ℂ)) (Ψ.symm_apply_apply r)
  · exact congrArg (fun x => (endLabels α l 1 x : ℂ)) (Ψ.symm_apply_apply r)
  · exact congrArg (n i) (Ψ.symm_apply_apply r)
  · refine ((Ψ.symm.isLocalDiffeomorph (Ψ r)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine Eq.trans ?_ ((congrArg (fun x => (u i x : ℂ)) (Ψ.symm_apply_apply r)).symm.trans
      (mfderiv_mpullback Ψ.symm.isLocalDiffeomorph (u i) (Ψ r)).symm)
    refine (mfderiv_comp_apply r (Ψ.symm.contMDiff.mdifferentiableAt (by simp))
      (Ψ.contMDiff.mdifferentiableAt (by simp)) (u i r)).symm.trans ?_
    rw [show Ψ.symm ∘ Ψ = id from funext Ψ.symm_apply_apply]
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A (u i r)) mfderiv_id
  · have h1 := (hR.of_homeomorph Ψ.toHomeomorph).eulerCharacteristic_eq_of_compact.2
    show -AlgebraicTopology.eulerCharacteristic S = 2
    omega
  · have h2 (i : Fin 2) {b : S → Circle} {y : ℝ} (hb : ∀ s, α i (Ψ.symm s) = -1 →
        b s = Circle.exp (2 * Real.pi * y) * α (1 - i) (Ψ.symm s)) :
        HasOddFibre (fun s => (α i (Ψ.symm s) : ℂ)) fun s => (b s : ℂ) := by
      obtain ⟨e, he, he1, hei⟩ := hα.exists_isAnnularBand h1 i
      refine ⟨e, 1, he, odd_one, ⟨fun t => y + turns t, continuous_const.add
        contDiff_turns.continuous, fun t => ?_, fun t => ?_⟩, fun s hs => (hei s).1 (Circle.ext hs)⟩
      · exact (congrArg (y + ·) (turns_add_int t 1 ▸ by simp)).trans (add_assoc _ _ _).symm
      · have h3 : b (e (t, 0)) = Circle.exp (2 * Real.pi * (y + turns t)) := by
          rw [hb _ ((hei _).2 ⟨t, rfl⟩), he1, mul_add, Circle.exp_add]
        refine (congrArg Subtype.val h3).trans ((Circle.coe_exp _).trans ?_)
        push_cast
        rfl
    fin_cases l
    · exact h2 0 (b := fun s => α 1 (Ψ.symm s)) (y := 0) fun s _ => by simp
    · exact h2 1 (b := fun s => α 0 (Ψ.symm s)) (y := 0) fun s _ => by simp
    · exact h2 1 (b := fun s => α 0 (Ψ.symm s) * α 1 (Ψ.symm s)) (y := turns (1 / 2)) fun s hs => by
        rw [hs, exp_turns_eq_neg_one_iff.2 ⟨0, by simp⟩, mul_comm, Fin.sub_self]

end FurtherProofs.PropertyP
