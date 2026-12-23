/-
The directions of the lifts of an oriented closure.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.TubeFamily
import Canon.Lemmas.Knot.TangleClosure.Existence

/-!
# Directions of lifted closures

A link that runs along the image of a tangle in the solid torus has lifts that run along the
tangle itself, up to whole heights.  By continuity this holds up to the ends of the arcs, where the
arcs are transverse to the end discs; so the lifts are transverse to the whole heights.

## Main results

* `FurtherTheory.TangleClosure.sameRay_lift`: directions in the solid torus and in `D × ℝ`.
* `FurtherTheory.TangleClosure.sameRay_of_runsAlong`: directions up to the ends of an arc.
* `FurtherTheory.TangleClosure.deriv_height_ne_zero`: the lifts are transverse to whole heights.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi.Seam

variable {n c m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The differential of the gluing map has a left inverse over the open disc. -/
theorem exists_leftInverse_fderiv {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ, ∀ v, D (fderiv ℝ closureMap p v) = v := by
  have h1 := (contDiffAt_closureChart (a := p.2) (chartX_closureMap_pos hp (by simp)))
    |>.differentiableAt (by simp)
  have h2 := h1.hasFDerivAt.comp p (contDiff_closureMap.differentiable (by simp) p).hasFDerivAt
  have h3 := h2.congr_of_eventuallyEq ((eventually_closureChart_closureMap hp).mono
    fun q hq => hq.symm)
  exact ⟨_, fun v => congrArg (fun F : ℂ × ℝ →L[ℝ] ℂ × ℝ => F v) (h3.unique (hasFDerivAt_id p))⟩

/-- The differential of the gluing map has period one in the height. -/
theorem fderiv_closureMap_add_int (p : ℂ × ℝ) (k : ℤ) :
    fderiv ℝ closureMap (p.1, p.2 + k) = fderiv ℝ closureMap p := by
  have h : (fun q : ℂ × ℝ => closureMap (q + (0, (k : ℝ)))) = closureMap := funext fun q => by
    rw [← closureMap_add_int q k]
    congr 1
    exact Prod.ext (add_zero _) rfl
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := closureMap) (x := p) (0, (k : ℝ))
  rw [h] at h2
  rw [h2]
  congr 1
  exact Prod.ext (add_zero _).symm rfl

/-- **Curves whose images in the solid torus have the same direction have the same direction in
`D × ℝ`.** -/
theorem sameRay_lift {a b : ℝ → ℂ × ℝ} {s t : ℝ} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b t) (hlt : ‖(b t).1‖ < 1) {k : ℤ}
    (h : a s = ((b t).1, (b t).2 + k))
    (hray : SameRay ℝ (deriv (fun x => closureMap (a x)) s) (deriv (fun x => closureMap (b x)) t)) :
    SameRay ℝ (deriv a s) (deriv b t) := by
  have hC := contDiff_closureMap.differentiable (by simp)
  have h1 := ((hC (a s)).hasFDerivAt.comp_hasDerivAt s ha.hasDerivAt).deriv
  have h2 := ((hC (b t)).hasFDerivAt.comp_hasDerivAt t hb.hasDerivAt).deriv
  obtain ⟨D, hD⟩ := exists_leftInverse_fderiv hlt
  rw [h, fderiv_closureMap_add_int] at h1
  have h3 := SameRay.map (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℝ)
    (show SameRay ℝ (deriv (closureMap ∘ a) s) (deriv (closureMap ∘ b) t) from hray)
  rw [h1, h2] at h3
  simpa only [ContinuousLinearMap.coe_coe, hD] using h3

/-- **A link that runs along the inside of a curve on it runs along the curve up to its ends.** -/
theorem sameRay_of_runsAlong {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hsub : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ L.carrier)
    (hrun : BalancedTangle.RunsAlong L γ (Ioo 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : Fin m}
    {s : ℝ} (hks : L k s = γ t) : SameRay ℝ (deriv (L k) s) (deriv γ t) := by
  set C := ⋃ k' : Fin m, Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∩
    {q | L k' q.2 = γ q.1 ∧ SameRay ℝ (deriv (L k') q.2) (deriv γ q.1)}) with hC
  have hC' : IsClosed C := by
    refine isClosed_iUnion_of_finite fun k' => (IsCompact.image
      ((isCompact_Icc.prod isCompact_Icc).inter_right ?_) continuous_fst).isClosed
    simp only [sameRay_iff_norm_smul_eq]
    have hd := ((L.contDiff k').continuous_deriv (by simp)).comp (continuous_snd (X := ℝ))
    have hd' := (hγ.continuous_deriv (by simp)).comp (continuous_fst (Y := ℝ))
    exact (isClosed_eq ((L.contDiff k').continuous.comp continuous_snd)
      (hγ.continuous.comp continuous_fst)).inter
      (isClosed_eq (hd.norm.smul hd') (hd'.norm.smul hd))
  have hin : Ioo (0 : ℝ) 1 ⊆ C := fun t ht => by
    obtain ⟨k', s', hs'⟩ := Link.mem_carrier.1 (hsub t ht)
    obtain ⟨s'', hs'', he⟩ := (L.periodic k').exists_mem_Ico₀ Real.two_pi_pos s'
    have he' : L k' s'' = γ t := he.symm.trans hs'
    exact mem_iUnion.2 ⟨k', (t, s''), ⟨⟨Ioo_subset_Icc_self ht, Ico_subset_Icc_self hs''⟩, he',
      hrun t ht k' s'' he'⟩, rfl⟩
  have htC : t ∈ C := closure_minimal hin hC' (by rwa [closure_Ioo zero_ne_one])
  obtain ⟨k', ⟨t', s'⟩, ⟨-, he, hsr⟩, rfl⟩ := mem_iUnion.1 htC
  obtain ⟨rfl, l, hl⟩ := L.injective (he.trans hks.symm)
  rwa [show s' = s + (l : ℤ) * (2 * Real.pi) by linarith,
    (Link.deriv_periodic_of_periodic (L.periodic k')).int_mul l s] at hsr

/-- A point of a tangle over the open disc at a height between the ends. -/
theorem carrier_spec (T : BalancedTangle n c) {p : ℂ × ℝ} (hp : p ∈ T.carrier) :
    ‖p.1‖ < 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      ((∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, T.arc i t = p) ∨ (∃ j t, T.circle j t = p) ∨
        ∃ i, ∃ t ∈ ({0, 1} : Set ℝ), T.arc i t = p ∧ p.2 ∈ ({0, 1} : Set ℝ)) := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    by_cases h01 : t ∈ ({0, 1} : Set ℝ)
    · have hend : T.arc i t ∈ endDiscs := by
        rcases h01 with rfl | rfl
        exacts [T.arc_zero_mem i, T.arc_one_mem i]
      exact ⟨T.norm_arc_lt i ht, (endDiscs_subset_cylinder hend).2,
        Or.inr (Or.inr ⟨i, t, h01, rfl, hend.2⟩)⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h01
      have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h01.1), lt_of_le_of_ne ht.2 h01.2⟩
      exact ⟨T.norm_arc_lt i ht, Ioo_subset_Icc_self (T.arc_mem_openCylinder i t ht').2,
        Or.inl ⟨i, t, ht', rfl⟩⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    have h := T.circle_mem_openCylinder j t
    exact ⟨mem_ball_zero_iff.1 h.1, Ioo_subset_Icc_self h.2, Or.inr (Or.inl ⟨j, t, rfl⟩)⟩

/-- **The lifts of an oriented closure are transverse to the whole heights.** -/
theorem deriv_height_ne_zero {T : BalancedTangle n c} (hcar : L.carrier = closureMap '' T.carrier)
    (hrun : ∀ i, BalancedTangle.RunsAlong L (closureMap ∘ T.arc i) (Ioo 0 1))
    {e : Fin m → ℝ → ℂ × ℝ} (he : IsTubeLift L e) (j : Fin m) (t : ℝ) (k : ℤ)
    (hk : (e j t).2 = k) : deriv (fun s => (e j s).2) t ≠ 0 := by
  obtain ⟨p, hp, hpe⟩ : L j t ∈ closureMap '' T.carrier := hcar ▸ L.apply_mem_carrier j t
  obtain ⟨hp1, hp2, hcase⟩ := carrier_spec T hp
  rw [he.apply_eq] at hpe
  obtain ⟨hz, l, hl⟩ := (closureMap_eq_iff hp1 (he.norm_lt j t)).1 hpe
  have hint : p.2 = ((k + l : ℤ) : ℝ) := by rw [hl, hk]; push_cast; ring
  have hopen : p ∉ openCylinder := fun ho => by
    have h1 := ho.2.1
    have h2 := ho.2.2
    rw [hint] at h1 h2
    have a : 0 < k + l := by exact_mod_cast h1
    have b : k + l < 1 := by exact_mod_cast h2
    omega
  obtain ⟨i, r, hr, rfl, -⟩ : ∃ i, ∃ r ∈ ({0, 1} : Set ℝ), T.arc i r = p ∧
      p.2 ∈ ({0, 1} : Set ℝ) := by
    rcases hcase with ⟨i, r, hr, rfl⟩ | ⟨j', r, rfl⟩ | h
    exacts [absurd (T.arc_mem_openCylinder i r hr) hopen,
      absurd (T.circle_mem_openCylinder j' r) hopen, h]
  have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> simp
  have htr : (deriv (T.arc i) r).2 ≠ 0 := by
    rcases hr with rfl | rfl
    exacts [T.arc_zero_transverse i, T.arc_one_transverse i]
  have hray := sameRay_of_runsAlong (contDiff_closureMap.comp (T.arc_contDiff i))
    (fun t ht => hcar ▸ mem_image_of_mem _
      (Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩))) (hrun i) hrI
    (k := j) (s := t) (by rw [he.apply_eq]; exact hpe.symm)
  have hed : DifferentiableAt ℝ (e j) t := (he.contDiff j).differentiable (by simp) t
  have hlift := sameRay_lift hed ((T.arc_contDiff i).differentiable (by simp) r) hp1
    (k := -l) (Prod.ext hz.symm (by rw [hl]; push_cast; ring))
    (by rw [show (fun x => closureMap (e j x)) = L j from funext fun x => (he.apply_eq j x).symm]
        exact hray)
  obtain ⟨a, ha, hae⟩ := hlift.exists_pos_left (he.deriv_ne_zero j t)
    (fun h0 => htr (by rw [h0]; rfl))
  have hsnd : HasDerivAt (fun s => (e j s).2) (deriv (e j) t).2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hed.hasDerivAt
  rw [hsnd.deriv]
  intro h0
  refine htr ?_
  rw [← hae, Prod.smul_snd, h0, smul_zero]

end TangleClosure

end FurtherTheory

end
