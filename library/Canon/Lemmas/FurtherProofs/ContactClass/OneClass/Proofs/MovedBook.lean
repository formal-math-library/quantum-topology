/-
Explicit pages of open books moved by diffeomorphisms that keep the pages.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.NormalContact
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix

/-!
# Moved explicit pages

The tubes of an explicit page of an open book may be made thinner, and a diffeomorphism that keeps
the binding and all pages carries an explicit page to another, with the same coordinates.

## Main results

* `ContactClass.IsBookPage.scale`: thinner tubes.
* `ContactClass.exists_tube_comp_diffeomorph`: moved tubes.
* `ContactClass.IsBookPage.exists_comp_diffeomorph`: the moved page.
-/

open Set Function Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- **Thinner tubes** about the binding belong to the same explicit page. -/
theorem IsBookPage.scale (h : IsBookPage o π T H j B lam φ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsBookPage o π (T.scale r hr.ne') H j B lam φ := by
  refine { h with
    preservesOrientation := Knot.Tube.scale_preservesOrientation' h.preservesOrientation hr
    angle_tube := fun i t w hw => ?_
    turn_tube := fun i p hp t => ?_
    apply_pos := fun i t s hs0 hs1 p hp a ha => ?_ }
  · have hr0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [Knot.Tube.scale_apply, h.angle_tube i t _ (mul_ne_zero hr0 hw), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul, mul_div_mul_left _ _ hr0]
  · refine (h.turn_tube i (p.1, (r : ℂ) * p.2) ?_ t).trans (congrArg (fun w => T i (p.1, w)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_one₀ hr1 (norm_nonneg _) hp
    · ring
  · have h1 : (r : ℂ) * -(s : ℂ) = -((r * s : ℝ) : ℂ) := by
      push_cast
      ring
    refine h.apply_pos i t (r * s) (mul_nonneg hr.le hs0) (mul_le_one₀ hr1 hs0 hs1) p
      (hp.trans (congrArg (fun w => T i (t, w)) h1)) a (ha.trans ?_)
    refine (mfderiv_scale_self T hr.ne' i (t, -(s : ℂ)) ((1 : ℝ), (0 : ℂ))).trans ?_
    rw [mul_zero]
    exact congrArg (fun w : ℂ => (show Space3 from
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ)))) h1

/-- **Moved tubes.**  A diffeomorphism that fixes a link carries each tube of the link to a tube. -/
theorem exists_tube_comp_diffeomorph (hT : T.PreservesOrientation o) {ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : o.Preserves o ψ) (hψL : ∀ i t, ψ (L i t) = L i t) :
    ∃ T' : Knot.Tube L, T'.PreservesOrientation o ∧ ∀ i p, T' i p = ψ (T i p) := by
  let T' : Knot.Tube L :=
    { toFun := fun i => ψ ∘ T i
      contMDiff' := fun i => ψ.contMDiff.comp (T.contMDiff i)
      periodic' := fun i t w => congrArg ψ (T.periodic i t w)
      mfderiv_injective' := fun i p => by
        rw [mfderiv_comp p (ψ.mdifferentiable (by simp) _) ((T.contMDiff i).mdifferentiable
          (by simp) p)]
        exact ((ψ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (T.mfderiv_injective i p)
      injective' := fun i j s t w w' e => T.injective (ψ.injective e)
      core' := fun i t => (congrArg ψ (T.core i t)).trans (hψL i t) }
  exact ⟨T', fun i p => (hψ _).comp (hT i p) (ψ.mdifferentiable (by simp) _)
    ((T.contMDiff_self i).mdifferentiable (by simp) p), fun i p => rfl⟩

/-- **Moved pages.**  A diffeomorphism that keeps the binding and the pages carries an explicit page
to another, with the same coordinates. -/
theorem IsBookPage.exists_comp_diffeomorph [T2Space M] (h : IsBookPage o π T H j B lam φ)
    {ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hψ : o.Preserves o ψ) (hψL : ∀ x ∈ ⋃ i, range (L i), ψ x = x)
    (hψπ : ∀ x ∉ ⋃ i, range (L i), π (ψ x) = π x) :
    ∃ T' : Knot.Tube L, (∀ i p, T' i p = ψ (T i p)) ∧
      IsBookPage o π T' (fun t x => ψ (H t (ψ.symm x))) (ψ ∘ j) B lam φ := by
  obtain ⟨T', hT', hTT'⟩ := exists_tube_comp_diffeomorph h.preservesOrientation hψ
    fun i t => hψL _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨T', hTT', ?_⟩
  have hL : ∀ {x}, ψ x ∈ ⋃ i, range (L i) ↔ x ∈ ⋃ i, range (L i) := fun {x} =>
    ⟨fun hx => ψ.injective (hψL _ hx) ▸ hx, fun hx => (hψL x hx).symm ▸ hx⟩
  have hL' : ∀ {x}, ψ.symm x ∈ ⋃ i, range (L i) ↔ x ∈ ⋃ i, range (L i) := fun {x} => by
    rw [← hL, ψ.apply_symm_apply]
  have hsL : ∀ x ∈ ⋃ i, range (L i), ψ.symm x = x := fun x hx =>
    ψ.injective ((ψ.apply_symm_apply x).trans (hψL x hx).symm)
  have hsπ : ∀ x ∉ ⋃ i, range (L i), π (ψ.symm x) = π x := fun x hx => by
    rw [← hψπ _ (mt hL'.1 hx), ψ.apply_symm_apply]
  -- the differentials
  have hd : ∀ p (a : TangentSpace (𝓡∂ 2) p), mfderiv (𝓡∂ 2) (𝓡 3) (ψ ∘ j) p a =
      mfderiv (𝓡 3) (𝓡 3) ψ (j p) (mfderiv (𝓡∂ 2) (𝓡 3) j p a) := fun p a =>
    mfderiv_comp_apply p (ψ.mdifferentiable (by simp) _)
      (h.contMDiff_page.mdifferentiableAt (by simp)) a
  have hdi : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) ψ x) := fun x =>
    ((ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hdπ : ∀ x ∉ ⋃ i, range (L i), ∀ v : TangentSpace (𝓡 3) x,
      dC π (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v) = dC π x v := fun x hx v => by
    have h1 := mfderiv_comp_apply x ((h.isOpenBook.1 _ (mt hL.1 hx)).1.mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) x) v
    have h2 : π ∘ ψ =ᶠ[𝓝 x] π := by
      filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
      exact hψπ y hy
    rw [h2.mfderiv_eq] at h1
    exact h1.symm
  exact { h with
    preservesOrientation := hT'
    angle_tube := fun i t w hw => by
      rw [hTT', hψπ _ (notMem_iUnion_range_of_ne_zero T i t hw), h.angle_tube i t w hw]
    contMDiff_turn := ψ.contMDiff.comp (h.contMDiff_turn.comp
      (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp contMDiff_snd)))
    turn_zero := fun x => by rw [h.turn_zero, ψ.apply_symm_apply]
    turn_add := fun s t x => by rw [h.turn_add, ψ.symm_apply_apply]
    turn_binding := fun t x hx => by rw [hsL x hx, h.turn_binding t x hx, hψL x hx]
    angle_turn := fun t x hx => by
      rw [hψπ _ (h.turn_notMem t (mt hL'.1 hx)), h.angle_turn t _ (mt hL'.1 hx), hsπ x hx]
    turn_tube := fun i p hp t => by
      rw [hTT', hTT', ψ.symm_apply_apply, h.turn_tube i p hp t]
    contMDiff_page := ψ.contMDiff.comp h.contMDiff_page
    injective_page := ψ.injective.comp h.injective_page
    injective_mfderiv_page := fun p a b hab => h.injective_mfderiv_page p (hdi _ (by
      rwa [hd, hd] at hab))
    range_page := by
      rw [range_comp, h.range_page]
      refine Subset.antisymm ?_ fun x hx => ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hx' : x ∈ ⋃ i, range (L i)
        exacts [Or.inl (hL.2 hx'), Or.inr ((hψπ x hx').trans (hx.resolve_left hx'))]
      · by_cases hx' : x ∈ ⋃ i, range (L i)
        exacts [Or.inl (hL'.2 hx'), Or.inr ((hsπ x hx').trans (hx.resolve_left hx'))]
    lift_page := fun {_ _ _ _ _ _ _ _ _ g s} hg => h.lift_page
      ((ψ.symm.contMDiff.comp_contMDiffOn hg).congr fun x _ => (ψ.symm_apply_apply _).symm)
    height_eq_zero_iff := fun p => (h.height_eq_zero_iff p).trans hL.symm
    extDeriv_pos := fun p hp a b c hc h0 h1 h2 => by
      obtain ⟨A, hA, hAo⟩ := hψ (j p)
      have hA' : ∀ v, A.symm (mfderiv (𝓡 3) (𝓡 3) ψ (j p) v) = v := fun v => by
        rw [← hA, A.symm_apply_apply]
      have ho : (c.map A.symm).orientation = o.toFun (j p) := by
        refine (_root_.Orientation.map (Fin (finrank ℝ Space3)) A).injective ?_
        rw [← Basis.orientation_map, show (c.map A.symm).map A = c by ext; simp, hc]
        refine hAo.symm.trans ?_
        generalize _root_.Orientation.map (Fin (finrank ℝ Space3)) A (o.toFun (j p)) = w
        induction w using Module.Ray.ind with | _ u hu => ?_
        rfl
      have hf : ∀ k, frame (c.map A.symm) k = A.symm (frame c k) := fun k => rfl
      have hp' := mt hL.2 hp
      refine h.extDeriv_pos p hp' a b (c.map A.symm) ho ?_ ?_ ?_
      · rw [hf, h0, hd, hA']
      · rw [hf, h1, hd, hA']
      · rw [hf, ← hdπ _ hp', ← hA, A.apply_symm_apply, ← hψπ _ hp']
        exact h2
    apply_pos := fun i t s hs0 hs1 p hp a ha => by
      have hp' : j p = T i (t, -(s : ℂ)) := ψ.injective (hp.trans (hTT' _ _))
      refine h.apply_pos i t s hs0 hs1 p hp' a (hdi (j p) ?_)
      rw [← hd, ha, show T' i = ψ ∘ T i from funext (hTT' i)]
      refine (mfderiv_comp_apply _ (ψ.mdifferentiable (by simp) _)
        ((T.contMDiff_self i).mdifferentiable (by simp) _) _).trans ?_
      exact congrArg (fun x => (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) ψ x) _) hp'.symm }

end ContactClass
