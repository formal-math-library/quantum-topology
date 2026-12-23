/-
Mirror images of contexts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context

/-!
# Mirror images

A diffeomorphism followed by the reflection of the circle carries contexts to contexts, with copies
of the same pieces.

## Main results

* `FurtherProofs.PropertyP.HasDualCurves.of_homeomorph`
* `FurtherProofs.PropertyP.IsContext.mirror`
* `FurtherProofs.PropertyP.HasCopiesOf.mirror`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- Dual curves are carried along a homeomorphism. -/
theorem HasDualCurves.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {m : ℕ} (hS : HasDualCurves S m) (e : S ≃ₜ T) : HasDualCurves T m := by
  classical
  obtain ⟨u, c, h1, h2⟩ := hS
  have h3 : ∀ i j t, (if h : (e ⟨c j t, (h1 j).2.2.mem t⟩ : Y) ∈ T then
      u i (e.symm ⟨e ⟨c j t, (h1 j).2.2.mem t⟩, h⟩) else 1) = u i (c j t) := fun i j t => by
    rw [dif_pos (e ⟨c j t, (h1 j).2.2.mem t⟩).2, Subtype.coe_eta, e.symm_apply_apply]
  refine ⟨fun i y => if h : y ∈ T then u i (e.symm ⟨y, h⟩) else 1,
    fun i t => e ⟨c i t, (h1 i).2.2.mem t⟩, fun i => ⟨?_, fun y hy => ?_, ?_⟩, fun i j => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((h1 i).1.domRestrict.comp e.symm.continuous).congr fun y => ?_
    simp only [domRestrict_apply, dif_pos y.2, comp_apply]
  · simp only [dif_pos hy]
    exact (h1 i).2.1 _ (e.symm ⟨y, hy⟩).2
  · have h4 := (h1 i).2.2
    exact ⟨continuous_subtype_val.comp (e.continuous.comp (h4.continuous.subtype_mk _)),
      fun t => congrArg (fun x => (e x : Y)) (Subtype.ext (h4.periodic t)), fun t => (e _).2⟩
  · obtain ⟨θ, hθ, hθ1, hθ2⟩ := h2 i j
    exact ⟨θ, hθ, hθ1, fun t => (h3 i j t).trans (hθ2 t)⟩

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] {h : N → ℝ} {a b E : N → ℂ}

/-- Rates and turn rates on the mirror image. -/
private theorem exists_rates (Ψ : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (x : N') :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ v,
        rateAlong (fun _ => v) (u ∘ Ψ) x = rateAlong (fun _ => D v) u (Ψ x)) ∧
      ∀ E : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E → ∀ v,
        turnRate (fun _ => v) (fun y => conj (E (Ψ y))) x = -turnRate (fun _ => D v) E (Ψ x) := by
  obtain ⟨D, hr⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ v,
        rateAlong (fun _ => v) (u ∘ Ψ) x = rateAlong (fun _ => D v) u (Ψ x) :=
    ⟨Ψ.mfderivToContinuousLinearEquiv (by simp) x, fun u hu v => DFunLike.congr_fun (mfderiv_comp x
      (hu.mdifferentiableAt (by simp)) (Ψ.contMDiff.mdifferentiableAt (by simp))) v⟩
  refine ⟨D, hr, fun E hE v => ?_⟩
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).re := reCLM.contDiff.contMDiff.comp hE
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im := imCLM.contDiff.contMDiff.comp hE
  have h1 : rateAlong (fun _ => v) (fun y => (conj (E (Ψ y))).im) x =
      -rateAlong (fun _ => v) ((fun y => (E y).im) ∘ Ψ) x := by
    rw [rateAlong, show (fun y => (conj (E (Ψ y))).im) = -((fun y => (E y).im) ∘ Ψ) from
      funext fun y => conj_im _, mfderiv_neg]
    rfl
  have h2 : rateAlong (fun _ => v) (fun y => (E (Ψ y)).re) x = _ := hr _ hre v
  rw [hr _ him] at h1
  rw [turnRate, turnRate, h1, show (fun y => (conj (E (Ψ y))).re) = fun y => (E (Ψ y)).re from
    funext fun y => conj_re _, h2, conj_re, conj_im]
  ring

/-- A map that turns outside a side does so on the mirror image. -/
theorem TurnsOutside.mirror (hE : TurnsOutside h E) (Ψ : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    TurnsOutside (h ∘ Ψ) fun x => conj (E (Ψ x)) := by
  have hh := hE.isCompactSide
  refine ⟨⟨hh.contMDiff.comp Ψ.contMDiff, fun x hx h0 => hh.regular _ hx ?_,
      Ψ.toHomeomorph.isCompact_preimage.2 hh.isCompact⟩,
    conjCLE.contDiff.contMDiff.comp (hE.contMDiff.comp Ψ.contMDiff),
    fun x => by rw [norm_conj, hE.norm_eq_one], fun x hx => by rw [conj_re]; exact hE.re_neg _ hx,
    fun x hx => ?_⟩ <;> obtain ⟨D, hD, hD'⟩ := exists_rates Ψ x
  · refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := D.surjective v
    exact (hD h hh.contMDiff w).symm.trans (DFunLike.congr_fun h0 w)
  · obtain ⟨v, hv, hvh⟩ := hE.exists_turn (Ψ x) hx
    have h1 : ∀ u : N → ℝ, rateAlong (fun _ => -v) u (Ψ x) = -rateAlong (fun _ => v) u (Ψ x) :=
      fun u => map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (Ψ x)) _
    refine ⟨D.symm (-v), ?_, fun h0 => ?_⟩
    · rw [hD' E hE.contMDiff, D.apply_symm_apply, turnRate, h1, h1]
      rw [turnRate] at hv
      linarith
    · rw [hD h hh.contMDiff, D.apply_symm_apply, h1, hvh h0, conj_im]

/-- The derivative on the mirror image. -/
private theorem exists_mfderiv_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (Ψ : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (L : V ≃L[ℝ] V) (x : N') :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ v,
      mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => L (f (Ψ y))) x v =
        L (mfderiv (𝓡 3) 𝓘(ℝ, V) f (Ψ x) (D v)) :=
  ⟨Ψ.mfderivToContinuousLinearEquiv (by simp) x, fun v => DFunLike.congr_fun
    ((L.hasFDerivAt (x := f (Ψ x))).hasMFDerivAt.comp x ((hf.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x (Ψ.contMDiff.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt)).mfderiv v⟩

/-- Regular points on the mirror image. -/
private theorem surjective_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (Ψ : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (L : V ≃L[ℝ] V) {x : N'}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f (Ψ x))) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => L (f (Ψ y))) x) := by
  obtain ⟨D, hD⟩ := exists_mfderiv_comp hf Ψ L x
  exact fun y => (L.surjective.comp (h.comp D.surjective) y).imp fun v hv => (hD v).trans hv

/-- **The mirror image of a context is a context.** -/
theorem IsContext.mirror (H : IsContext h a b E) (Ψ : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsContext (h ∘ Ψ) (a ∘ Ψ) (b ∘ Ψ) fun x => conj (E (Ψ x)) := by
  have ha := H.toIsOddFibre.contMDiff_left
  have hb := H.toIsOddFibre.contMDiff_right
  have hE := H.toTurnsOutside.contMDiff
  have him : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (f y).im := fun hf => imCLM.contDiff.contMDiff.comp hf
  have h1 : ∀ z : ℂ, conj z = 1 ↔ z = 1 := fun z => (starRingEnd ℂ).injective.eq_iff' (map_one _)
  have h2 : ∀ z : ℂ, conj z = -1 ↔ z = -1 :=
    fun z => (starRingEnd ℂ).injective.eq_iff' (by rw [map_neg, map_one])
  have h3 : {x | conj (E (Ψ x)) = 1} = Ψ ⁻¹' {x | E x = 1} := ext fun x => h1 _
  have h4 : {x | (h ∘ Ψ) x < 0 ∧ conj (E (Ψ x)) = -1} = Ψ ⁻¹' {x | h x < 0 ∧ E x = -1} :=
    ext fun x => and_congr_right' (h2 _)
  have h5 : {x | conj (E (Ψ x)) = 1 ∧ (a ∘ Ψ) x = -1 ∧ (b ∘ Ψ) x = -1} =
      Ψ ⁻¹' {x | E x = 1 ∧ a x = -1 ∧ b x = -1} := ext fun x => and_congr_left' (h1 _)
  obtain ⟨c, β, hc, hc1, hc2, hc3, hβ, hβi, hβr, hβd⟩ := H.exists_dual
  have h6 : {x | conj (E (Ψ x)) = -1 ∧ (c ∘ Ψ) x = -1} = Ψ ⁻¹' {x | E x = -1 ∧ c x = -1} :=
    ext fun x => and_congr_left' (h2 _)
  exact { H.toTurnsOutside.mirror Ψ with
    contMDiff_left := ha.comp Ψ.contMDiff
    contMDiff_right := hb.comp Ψ.contMDiff
    norm_left := fun x => H.norm_left _
    norm_right := fun x => H.norm_right _
    mfderiv_ne_zero := fun x hx h0 => by
      obtain ⟨D, hD⟩ := exists_mfderiv_comp hE Ψ conjCLE x
      refine H.toIsOddFibre.mfderiv_ne_zero (Ψ x) ((h1 _).1 hx) (ContinuousLinearMap.ext
        (D.surjective.forall.2 fun v => ?_))
      exact conjCLE.injective ((hD v).symm.trans
        ((DFunLike.congr_fun h0 v).trans (map_zero _).symm))
    isConnected := by
      rw [h3]
      exact Ψ.toHomeomorph.isConnected_preimage.2 H.isConnected
    hasDualCurves := by
      rw [h3]
      exact H.hasDualCurves.of_homeomorph ((Ψ.symm.toHomeomorph.image _).trans
        (Homeomorph.setCongr (Ψ.toEquiv.image_symm_eq_preimage _)))
    surjective_mfderiv := fun x hx hax hbx => surjective_comp
      ((him ha).prodMk_space ((him hb).prodMk_space (him hE))) Ψ
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)))
      (H.surjective_mfderiv _ ((h1 _).1 hx) hax hbx)
    odd_ncard := by
      rw [h5, ncard_preimage_of_injective_subset_range (f := Ψ) Ψ.injective
        fun x _ => Ψ.surjective x]
      exact H.odd_ncard
    isPreconnected_level := by
      rw [h4]
      exact Ψ.toHomeomorph.isPreconnected_preimage.2 H.isPreconnected_level
    eventually_eq_one := fun x hx =>
      Ψ.continuous.continuousAt.eventually (H.eventually_eq_one (Ψ x) hx)
    surjective_turn := fun x hax hbx p => by
      obtain ⟨D, hD, hD'⟩ := exists_rates Ψ x
      obtain ⟨w, hw⟩ := H.surjective_turn (Ψ x) hax hbx (p.1, p.2.1, -p.2.2)
      obtain ⟨v, rfl⟩ := D.surjective w
      obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 hw
      obtain ⟨hw2, hw3⟩ := Prod.ext_iff.1 hw2
      exact ⟨v, Prod.ext ((hD _ (him ha) v).trans hw1) (Prod.ext ((hD _ (him hb) v).trans hw2)
        ((hD' E hE v).trans (neg_eq_iff_eq_neg.2 hw3)))⟩
    exists_dual := ⟨c ∘ Ψ, Ψ.symm ∘ β, hc.comp Ψ.contMDiff, fun x => hc1 _,
      fun x hx => Ψ.continuous.continuousAt.eventually (hc2 (Ψ x) hx), fun x hx hcx =>
        surjective_comp ((him hE).prodMk_space (him hc)) Ψ
          ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
          (hc3 _ ((h2 _).1 hx) hcx),
      ⟨Ψ.symm.continuous.comp hβ.continuous, fun t => congrArg Ψ.symm (hβ.periodic t), fun t => by
        rw [h6]
        simpa using hβ.mem t⟩, Ψ.symm.injective.comp_injOn hβi, by
        rw [h6, range_comp, hβr]
        exact Ψ.toEquiv.image_symm_eq_preimage _, by
        obtain ⟨θ, hθ, hθ1, hθ2⟩ := hβd
        exact ⟨θ, hθ, hθ1, fun t => by simpa using hθ2 t⟩⟩ }

/-- The sides of the mirror image are copies of the same pieces. -/
theorem HasCopiesOf.mirror {S : Set PlacedPiece} (H : HasCopiesOf S h E)
    (Ψ : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : HasCopiesOf S (h ∘ Ψ) fun x => conj (E (Ψ x)) := fun y hy => by
  obtain ⟨P, hP, W, j, a, hj, x, hx⟩ := H (Ψ y) hy
  have h1 : ∀ x, Ψ ((Ψ.symm ∘ j) x) = j x := fun x => Ψ.apply_symm_apply _
  refine ⟨P, hP, W, Ψ.symm ∘ j, -a, ⟨hj.side_subset, fun x =>
    (hj.isLocalDiffeomorph x).comp (𝓡 3) N' (Ψ.symm.isLocalDiffeomorph (j x)),
    Ψ.symm.injective.comp hj.injective, by rw [neg_sq, hj.sq_eq_one], fun x => by
      rw [comp_apply, h1]
      exact hj.nonneg_iff x, fun x hx => ?_⟩, x, by rw [comp_apply, hx, Ψ.symm_apply_apply]⟩
  rw [h1, conj_im, neg_mul_neg, neg_eq_zero]
  exact hj.sign_iff x hx

end FurtherProofs.PropertyP

end
