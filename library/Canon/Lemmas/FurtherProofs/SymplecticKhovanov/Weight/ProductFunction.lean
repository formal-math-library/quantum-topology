/-
Morse functions on products of spheres.
-/
import Canon.Lemmas.Geometry.RoundCircle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HandleFunction
import Canon.SymplecticKhovanov.Invariant.SpherePower

/-!
# Products of Morse functions

## Main results

* `SymplecticKhovanov.IsMorseOn.prod`, `SymplecticKhovanov.IsEvenMorseOn.prod`: sums on products.
* `SymplecticKhovanov.exists_isMorseOn_sphere`: the height on the sphere.
* `SymplecticKhovanov.IsSpherePower.exists_isEvenMorseOn`: products of spheres.
-/

open Set Filter Function Module Topology EuclideanSurface
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V P : Set E} {f : E → ℝ} {i : E → ℕ} {W Q : Set F} {g : F → ℝ} {j : F → ℕ}

/-- The tangent spaces of a product. -/
theorem span_tangentConeAt_prod {z : E × F} (hz : z ∈ V ×ˢ W) :
    Submodule.span ℝ (tangentConeAt ℝ (V ×ˢ W) z) = (Submodule.span ℝ (tangentConeAt ℝ V z.1)).prod
      (Submodule.span ℝ (tangentConeAt ℝ W z.2)) := by
  refine le_antisymm (Submodule.span_le.2 fun v hv => ⟨?_, ?_⟩) ?_
  · exact Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 fun y hy => hy.1)
      ((hasFDerivAt_fst.hasFDerivWithinAt (s := V ×ˢ W)).mapsTo_tangent_cone hv))
  · exact Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 fun y hy => hy.2)
      ((hasFDerivAt_snd.hasFDerivWithinAt (s := V ×ˢ W)).mapsTo_tangent_cone hv))
  · rw [← LinearMap.span_inl_union_inr]
    exact Submodule.span_mono (union_subset
      (subset_tangentConeAt_prod_left (subset_closure hz.2))
      (subset_tangentConeAt_prod_right (subset_closure hz.1)))

/-- **Products of Morse functions.** -/
theorem IsMorseOn.prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hf : IsMorseOn V f P i)
    (hg : IsMorseOn W g Q j) :
    IsMorseOn (V ×ˢ W) (fun z => f z.1 + g z.2) (P ×ˢ Q) fun z => i z.1 + j z.2 := by
  have hd : fderiv ℝ (fun z : E × F => f z.1 + g z.2) = fun z =>
      (fderiv ℝ f z.1).comp (.fst ℝ E F) + (fderiv ℝ g z.2).comp (.snd ℝ E F) := funext fun z =>
    (((hf.contDiff.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst).add
      ((hg.contDiff.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd)).fderiv
  refine ⟨(hf.contDiff.comp contDiff_fst).add (hg.contDiff.comp contDiff_snd),
    hf.finite.prod hg.finite, prod_mono hf.subset hg.subset, fun z hz h => ⟨?_, ?_⟩, fun z hz => ?_,
    fun z hz => ?_⟩
  · refine hf.mem_of_forall _ hz.1 fun v hv => ?_
    have h1 := h _ (subset_tangentConeAt_prod_left (subset_closure hz.2) (mem_image_of_mem _ hv))
    rw [hd] at h1
    simpa using h1
  · refine hg.mem_of_forall _ hz.2 fun v hv => ?_
    have h1 := h _ (subset_tangentConeAt_prod_right (subset_closure hz.1) (mem_image_of_mem _ hv))
    rw [hd] at h1
    simpa using h1
  · rw [hd]
    simp [hf.fderiv_eq_zero _ hz.1, hg.fderiv_eq_zero _ hz.2]
  · have h1 : ∀ v : E × F, fderiv ℝ (fderiv ℝ fun z : E × F => f z.1 + g z.2) z v v =
        fderiv ℝ (fderiv ℝ f) z.1 v.1 v.1 + fderiv ℝ (fderiv ℝ g) z.2 v.2 v.2 := fun v => by
      have h2 : HasFDerivAt (fun z : E × F => fderiv ℝ f z.1)
          ((fderiv ℝ (fderiv ℝ f) z.1).comp (.fst ℝ E F)) z :=
        ((hf.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          z.1).hasFDerivAt.comp z hasFDerivAt_fst
      have h3 : HasFDerivAt (fun z : E × F => fderiv ℝ g z.2)
          ((fderiv ℝ (fderiv ℝ g) z.2).comp (.snd ℝ E F)) z :=
        ((hg.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          z.2).hasFDerivAt.comp z hasFDerivAt_snd
      have h4 := ((h2.clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst ℝ E F) z)).add
        (h3.clm_comp (hasFDerivAt_const (ContinuousLinearMap.snd ℝ E F) z))).fderiv
      rw [hd]
      refine (DFunLike.congr_fun (DFunLike.congr_fun h4 v) v).trans ?_
      simp
    have h2 := (hf.hasIndex _ hz.1).map_prod (hg.hasIndex _ hz.2) (by simp) (by simp)
      (τ := LinearMap.id) injective_id (C := fun v => fderiv ℝ (fderiv ℝ fun z : E × F =>
        f z.1 + g z.2) z v v) fun v _ w _ => h1 (v, w)
    rwa [Submodule.map_id, ← span_tangentConeAt_prod ⟨hf.subset hz.1, hg.subset hz.2⟩] at h2

/-- **The height on the sphere.** -/
theorem exists_isMorseOn_sphere {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    ∃ f i, IsMorseOn (Metric.sphere 0 1) f {e, -e} i ∧ i e = 0 ∧ i (-e) = 2 := by
  have he0 : -e ≠ e := fun h => by
    have h1 : (2 : ℝ) • e = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel e
    simp [(smul_eq_zero.1 h1).resolve_left two_ne_zero] at he
  have hs : ∀ {v : EuclideanSpace ℝ (Fin 3)}, v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      ‖v‖ = 1 := mem_sphere_zero_iff_norm.1
  have hloc : ∀ σ : ℝ, σ ^ 2 = 1 → ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g ∧
      (∀ᶠ y in 𝓝 (σ • e), y ∈ Metric.sphere 0 1 → g y = -⟪e, y⟫_ℝ) ∧ fderiv ℝ g (σ • e) = 0 ∧
        HasIndex (fun v => fderiv ℝ (fderiv ℝ g) (σ • e) v v)
          (Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere 0 1) (σ • e)))
          (if 0 < σ then 0 else 2) := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    have hσe : ‖σ • e‖ = 1 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs,
        hσ, one_pow]
    let α : ℝ → ℝ := fun r => σ * (r / 2 - 1)
    have hα : ContDiff ℝ ∞ α := by fun_prop
    have hα' : deriv α 0 = σ / 2 := by
      refine ((((hasDerivAt_id (0 : ℝ)).div_const 2).sub_const 1).const_mul σ).deriv.trans ?_
      ring
    obtain ⟨h1, h2⟩ := fderiv_fderiv_comp_norm_sq hα (q := fun y => y - σ • e)
      (contDiff_id.sub contDiff_const) (x := σ • e) (sub_self _)
    refine ⟨fun y => α (‖y - σ • e‖ ^ 2), hα.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ),
      .of_forall fun y hy => ?_, h1, ?_⟩
    · rw [inner_eq_of_norm_eq_one he (hs hy) hσ]
      change σ * (‖y - σ • e‖ ^ 2 / 2 - 1) = _
      ring
    · have h3 (v) :
          fderiv ℝ (fderiv ℝ fun y => α (‖y - σ • e‖ ^ 2)) (σ • e) v v = σ * ‖v‖ ^ 2 := by
        rw [h2, hα', fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.id_apply,
          real_inner_self_eq_norm_sq]
        ring
      split_ifs with h4
      · refine hasIndex_zero fun v _ hv => ?_
        rw [h3]
        positivity
      · have h5 := hasIndex_finrank (B := fun v => fderiv ℝ (fderiv ℝ fun y => α (‖y - σ • e‖ ^ 2))
          (σ • e) v v) (T := Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere 0 1) (σ • e)))
          fun v _ hv => by
            rw [h3]
            exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 h4) hσ0) (by positivity)
        rwa [finrank_span_tangentConeAt_sphere hσe] at h5
  let i : EuclideanSpace ℝ (Fin 3) → ℕ := fun v => if v = e then 0 else 2
  have hreg : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ v ∈ tangentConeAt ℝ (Metric.sphere 0 1) y, fderiv ℝ (fun y => -⟪e, y⟫_ℝ) y v = 0) →
        y ∈ ({e, -e} : Set (EuclideanSpace ℝ (Fin 3))) := fun y hy h => by
    have hy1 := hs hy
    have h1 : ∀ w, ⟪y, w⟫_ℝ = 0 → ⟪e, w⟫_ℝ = 0 := fun w hw => by
      have h2 := Submodule.span_le
        (p := LinearMap.ker (fderiv ℝ (fun y => -⟪e, y⟫_ℝ) y).toLinearMap).2 h
        ((mem_span_tangentConeAt_sphere_iff hy1).2 hw)
      have h3 : HasFDerivAt (fun y => -⟪e, y⟫_ℝ) (-innerSL ℝ e) y := (innerSL ℝ e).hasFDerivAt.neg
      rw [h3.fderiv] at h2
      simpa using h2
    have h2 := h1 (e - ⟪y, e⟫_ℝ • y) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy1]
      ring)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm] at h2
    have h3 : (⟪e, y⟫_ℝ - 1) * (⟪e, y⟫_ℝ + 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact .inl ((inner_eq_one_iff_of_norm_eq_one he hy1).1 (sub_eq_zero.1 h4)).symm
    · refine .inr (neg_eq_iff_eq_neg.1 ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) he
        (by rwa [norm_neg])).1 ?_).symm)
      rw [inner_neg_right]
      linarith
  obtain ⟨f, hf, -⟩ := exists_isMorseOn (i := i) (contDiff_const.inner ℝ contDiff_id).neg
    (toFinite _) (by rintro _ (rfl | rfl) <;> simp [he]) hreg (by
      rintro p (rfl | rfl)
      · have h1 := hloc 1 (one_pow 2)
        rw [one_smul, if_pos one_pos] at h1
        simpa [i] using h1
      · have h1 := hloc (-1) (by norm_num)
        rw [neg_one_smul, if_neg (by norm_num)] at h1
        simpa [i, he0] using h1)
  exact ⟨f, i, hf, if_pos rfl, if_neg he0⟩

theorem IsEvenMorseOn.prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : IsEvenMorseOn V f P i) (hg : IsEvenMorseOn W g Q j) :
    IsEvenMorseOn (V ×ˢ W) (fun z => f z.1 + g z.2) (P ×ˢ Q) fun z => i z.1 + j z.2 := by
  obtain ⟨p, ⟨hp, hp0⟩, hp'⟩ := hf.existsUnique
  obtain ⟨q, ⟨hq, hq0⟩, hq'⟩ := hg.existsUnique
  refine ⟨hf.toIsMorseOn.prod hg.toIsMorseOn, fun z hz => (hf.even _ hz.1).add (hg.even _ hz.2),
    (p, q), ⟨⟨hp, hq⟩, by simp [hp0, hq0]⟩, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 hz.2
  exact Prod.ext (hp' _ ⟨hz.1.1, h1⟩) (hq' _ ⟨hz.1.2, h2⟩)

/-- A product of spheres has an even function. -/
theorem exists_isEvenMorseOn_pi_sphere (n : ℕ) : ∃ f P i, IsEvenMorseOn
    (univ.pi fun _ : Fin n => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) f P i := by
  induction n with
  | zero =>
    refine ⟨0, univ, 0, ⟨⟨contDiff_const, toFinite _, fun x _ => by simp, fun _ _ _ => mem_univ _,
      fun _ _ => ?_, fun p _ => ?_⟩, fun _ _ => Even.zero, 0, ⟨mem_univ _, rfl⟩,
        fun _ _ => Subsingleton.elim _ _⟩⟩
    · exact Subsingleton.elim _ _
    · exact hasIndex_zero fun v _ hv => absurd (Subsingleton.elim _ _) hv
  | succ n ih =>
    obtain ⟨f, P, i, hf⟩ := ih
    obtain ⟨g, j, hg, h0, h2⟩ := exists_isMorseOn_sphere
      (e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
    have hg' : IsEvenMorseOn _ g _ j := ⟨hg, by rintro _ (rfl | rfl) <;> simp [h0, h2], _,
      ⟨mem_insert _ _, h0⟩, by rintro _ ⟨rfl | rfl, h⟩; exacts [rfl, by rw [h2] at h; cases h]⟩
    have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) × (Fin n → EuclideanSpace ℝ (Fin 3)) =>
        (Fin.cons z.1 z.2 : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :=
      contDiff_pi.2 fun k => by
        refine Fin.cases ?_ (fun l => ?_) k
        · exact contDiff_fst
        · exact (contDiff_apply ℝ _ l).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) => (x 0, Fin.tail x) :=
      (contDiff_apply ℝ _ 0).prodMk (contDiff_pi.2 fun l => contDiff_apply ℝ _ l.succ)
    have h4 := (hg'.prod hf).image h1 h3 fun z _ => by simp
    have h5 : (fun z : EuclideanSpace ℝ (Fin 3) × (Fin n → EuclideanSpace ℝ (Fin 3)) =>
        (Fin.cons z.1 z.2 : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))) ''
          Metric.sphere 0 1 ×ˢ (univ.pi fun _ => Metric.sphere 0 1) =
            univ.pi fun _ => Metric.sphere 0 1 := by
      ext x
      refine ⟨?_, fun hx => ⟨(x 0, Fin.tail x), ⟨hx 0 trivial, fun l _ => hx l.succ trivial⟩,
        Fin.cons_self_tail x⟩⟩
      rintro ⟨z, hz, rfl⟩ k -
      refine Fin.cases hz.1 (fun l => ?_) k
      exact hz.2 l trivial
    exact ⟨_, _, _, h5 ▸ h4⟩

/-- A submanifold that is diffeomorphic to a product of spheres has an even function. -/
theorem IsSpherePower.exists_isEvenMorseOn {n : ℕ} {L : Set E} (h : IsSpherePower n L) :
    ∃ f P i, IsEvenMorseOn L f P i := by
  obtain ⟨φ, φ', hφ, hφ', hb, hi⟩ := h
  obtain ⟨f, P, i, hf⟩ := exists_isEvenMorseOn_pi_sphere n
  exact ⟨_, _, _, hb.image_eq ▸ hf.image hφ hφ' hi.1⟩

end SymplecticKhovanov
