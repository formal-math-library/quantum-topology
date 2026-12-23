/-
Slices for the symmetries from coordinates given by values.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Slices from coordinates

Near a disc whose family has coordinates given by values, the affine maps of the half plane and the
scalings move the disc in its family.  A space of coordinates that is transverse to these motions is
a smooth family that crosses the symmetries and meets the classes of all discs near the given one.

## Main results

* `KnotContact.Gluing.HasCoordinates.exists_slice`: such a family.
* `KnotContact.Gluing.HasCoordinates.exists_arc`: an arc, if there is one coordinate more than there
  are symmetries.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff MatrixGroups

noncomputable section

namespace KnotContact

/-- The map `u` moved by the affine map `z ↦ exp a * z + b` and the scaling by `exp c`, where `q` is
`(a, b, c)`. -/
def HalfMap.affine (q : ℝ × ℝ × ℝ) (u : HalfMap) : HalfMap :=
  HalfMap.move (toSL2R ⟨⟨q.2.1, Real.exp q.1⟩, Real.exp_pos _⟩) (Real.exp q.2.2) u

theorem HalfMap.affine_apply (q : ℝ × ℝ × ℝ) (u : HalfMap) (z : ℍ) :
    u.affine q z = ((u.toComplex (Real.exp q.1 * z + q.2.1)).1,
      Real.exp q.2.2 • (u.toComplex (Real.exp q.1 * z + q.2.1)).2) := by
  have h := coe_toSL2R_smul ⟨⟨q.2.1, Real.exp q.1⟩, Real.exp_pos _⟩ z
  rw [toComplex, show (Real.exp q.1 * z + q.2.1 : ℂ) = _ from h.symm, ofComplex_apply]
  rfl

theorem HalfMap.affine_zero (u : HalfMap) : u.affine 0 = u := by
  ext z : 1
  simp [affine_apply, toComplex, ofComplex_apply]

namespace Gluing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → HalfMap} {V : Set F}

/-- The moved maps of a smooth family depend continuously on the motion and the parameter. -/
theorem continuousAt_affine (hV : V ∈ 𝓝 0)
    (hg : ContDiffOn ℝ 1 (fun q : F × ℂ => (g q.1).toComplex q.2) (V ×ˢ {w | 0 < w.im})) :
    ContinuousAt (fun p : (ℝ × ℝ × ℝ) × F => (g p.2).affine p.1) 0 := by
  have h : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × F => (g p.2).affine p.1) (univ ×ˢ V) := by
    refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
    have h1 : ContinuousOn (fun p : ((ℝ × ℝ × ℝ) × F) × ℍ =>
        (g p.1.2).toComplex (Real.exp p.1.1.1 * p.2 + p.1.1.2.1)) ((univ ×ˢ V) ×ˢ univ) := by
      refine hg.continuousOn.comp (f := fun p : ((ℝ × ℝ × ℝ) × F) × ℍ =>
        (p.1.2, (Real.exp p.1.1.1 * p.2 + p.1.1.2.1 : ℂ))) ?_ fun p hp => ⟨hp.1.2, ?_⟩
      · exact Continuous.continuousOn (by fun_prop)
      · change 0 < (Real.exp p.1.1.1 * p.2 + p.1.1.2.1 : ℂ).im
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
        exact mul_pos (Real.exp_pos _) p.2.im_pos
    have h2 : ContinuousOn (fun p : ((ℝ × ℝ × ℝ) × F) × ℍ => Real.exp p.1.1.2.2)
        ((univ ×ˢ V) ×ˢ univ) := Continuous.continuousOn (by fun_prop)
    refine (h1.fst.prodMk (h2.smul h1.snd)).congr fun p _ => ?_
    exact HalfMap.affine_apply _ _ _
  exact h.continuousAt (prod_mem_nhds univ_mem hV)

/-- The values of the moved maps of a smooth family are differentiable, and the derivative in the
direction of the motions is the velocity of the symmetries. -/
theorem exists_hasStrictFDerivAt_affine (hV : V ∈ 𝓝 0)
    (hg : ContDiffOn ℝ 1 (fun q : F × ℂ => (g q.1).toComplex q.2) (V ×ˢ {w | 0 < w.im})) (z : ℍ) :
    ∃ K : (ℝ × ℝ × ℝ) × F →L[ℝ] Phase,
      HasStrictFDerivAt (fun p : (ℝ × ℝ × ℝ) × F => (g p.2).affine p.1 z) K 0 ∧
        ∀ q, K (q, 0) = (g 0).symmetryField q.1 q.2.1 q.2.2 z := by
  have h0 : ContDiffAt ℝ 1 (fun q : F × ℂ => (g q.1).toComplex q.2) (0, z) :=
    hg.contDiffAt (prod_mem_nhds hV (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
  have h1 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × F =>
      (g p.2).toComplex (Real.exp p.1.1 * z + p.1.2.1)) 0 := by
    refine ContDiffAt.comp (g := fun q : F × ℂ => (g q.1).toComplex q.2)
      (f := fun p : (ℝ × ℝ × ℝ) × F => (p.2, (Real.exp p.1.1 * z + p.1.2.1 : ℂ))) 0 ?_ ?_
    · simpa using h0
    · have h2 := Complex.ofRealCLM.contDiff (n := 1)
      refine contDiffAt_snd.prodMk (ContDiffAt.add (ContDiffAt.mul ?_ contDiffAt_const) ?_)
      · exact (h2.comp (contDiff_fst.fst.exp)).contDiffAt
      · exact (h2.comp contDiff_fst.snd.fst).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × F => (g p.2).affine p.1 z) 0 := by
    simp only [HalfMap.affine_apply]
    exact h1.fst.prodMk (contDiff_fst.snd.snd.exp.contDiffAt.smul h1.snd)
  refine ⟨_, h2.hasStrictFDerivAt one_ne_zero, fun q => ?_⟩
  have h3 : HasDerivAt (fun t : ℝ => (Real.exp (t * q.1) * z + (t * q.2.1 : ℝ) : ℂ))
      (q.1 * z + q.2.1) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => Real.exp (t * q.1)) q.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q.1).exp
    have h5 : HasDerivAt (fun t : ℝ => t * q.2.1) q.2.1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const q.2.1
    exact (h4.ofReal_comp.mul_const _).add h5.ofReal_comp
  have h6 : HasFDerivAt (g 0).toComplex (fderiv ℝ (g 0).toComplex z) z :=
    (h0.comp (z : ℂ) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
      |>.hasFDerivAt
  have h7 := h6.comp_hasDerivAt_of_eq 0 h3 (by simp)
  have h8 : HasDerivAt (fun t : ℝ => Real.exp (t * q.2.2)) q.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q.2.2).exp
  have h9 : HasDerivAt (fun t : ℝ => (g 0).affine (t • q) z)
      ((g 0).symmetryField q.1 q.2.1 q.2.2 z) 0 := by
    simp only [HalfMap.affine_apply]
    refine (HasDerivAt.prodMk h7.hasFDerivAt.fst.hasDerivAt
      (h8.smul h7.hasFDerivAt.snd.hasDerivAt)).congr_deriv ?_
    ext1 <;> simp [HalfMap.symmetryField, HalfMap.toComplex, ofComplex_apply]
  have h10 : HasDerivAt (fun t : ℝ => (t • q, (0 : F))) (q, 0) 0 :=
    HasDerivAt.prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const q) (hasDerivAt_const 0 0)
  exact ((h2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 h10
    (by simp [Prod.zero_eq_mk])).unique h9

/-- The motions with a scaling in `S` form a space of dimension two or three. -/
theorem exists_motions {S : Subgroup ℝˣ} {m n : ℕ}
    (hn : S = ⊥ ∧ n = m + 2 ∨ S = Units.posSubgroup ℝ ∧ n = m + 3) :
    ∃ E : Submodule ℝ (ℝ × ℝ × ℝ), Module.finrank ℝ E + m = n ∧
      (∀ q, q ∈ E ↔ (S = ⊥ → q.2.2 = 0)) ∧ ∀ q ∈ E, Units.mk0 _ (Real.exp_pos q.2.2).ne' ∈ S := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let l : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h1 := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun c => ⟨(0, 0, c), rfl⟩, finrank_top] at h1
    simp only [Module.finrank_self, Module.finrank_prod] at h1
    refine ⟨l.ker, by omega, fun q => by simp [l], fun q hq => ?_⟩
    have h2 : q.2.2 = 0 := hq
    simp [h2]
  · have h1 : Units.posSubgroup ℝ ≠ ⊥ := fun h1 => by
      have h2 : Units.mk0 (2 : ℝ) two_ne_zero ∈ Units.posSubgroup ℝ := by simp
      simp [h1, Units.ext_iff] at h2
    exact ⟨⊤, by simp; omega, fun q => by simp [h1], fun q _ => by simp [Real.exp_pos]⟩

/-- If the map `u` has as many coordinates as the symmetries that fix infinity and the space `W`
have dimensions together, a family in `A` over `W` crosses the symmetries and meets the classes of
all maps of `A` near `u`. -/
theorem HasCoordinates.exists_slice {S : Subgroup ℝˣ} {A : Set HalfMap} {u : HalfMap} {n : ℕ}
    (h : HasCoordinates A u n) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hn : S = ⊥ ∧ n = Module.finrank ℝ W + 2 ∨
      S = Units.posSubgroup ℝ ∧ n = Module.finrank ℝ W + 3)
    (hmove : ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → g 1 0 = 0 → ∀ v ∈ A, HalfMap.move g c v ∈ A)
    (hfree : ∀ a b c : ℝ, (S = ⊥ → c = 0) → u.symmetryField a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∃ γ : W → HalfMap, γ 0 = u ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧
      (∃ U ∈ 𝓝 0, ContDiffOn ℝ 1 (fun q : W × ℂ => (γ q.1).toComplex q.2) (U ×ˢ {w | 0 < w.im})) ∧
      (∀ a b c d, (S = ⊥ → c = 0) →
        (∀ z, u.symmetryField a b c z + fderiv ℝ (fun t => γ t z) 0 d = 0) →
          a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
      ∀ U ∈ 𝓝 0, ∀ᶠ v in 𝓝[A] u, ∃ t ∈ U, HalfMap.IsMoved S (γ t) v := by
  obtain ⟨E, hn, hE, hS⟩ := exists_motions hn
  obtain ⟨g, p, z, f, rfl, hgA, ⟨V, hV, hg⟩, hf, hfg, hA⟩ := h
  choose K hK hK0 using exists_hasStrictFDerivAt_affine hV hg
  obtain ⟨D, hD⟩ : ∃ D, HasStrictFDerivAt f D fun i => g 0 (z i) :=
    ⟨_, hf.hasStrictFDerivAt one_ne_zero⟩
  -- the coordinates of the moved maps and their derivative `P`
  let Φ : (ℝ × ℝ × ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p => f fun i => (g p.2).affine p.1 (z i)
  let P : (ℝ × ℝ × ℝ) × (Fin n → ℝ) →L[ℝ] Fin n → ℝ := D.comp (.pi fun i => K (z i))
  have hΦ : HasStrictFDerivAt Φ P 0 := by
    refine HasStrictFDerivAt.comp (g := f) 0 ?_ (hasStrictFDerivAt_pi.2 fun i => hK (z i))
    simpa [HalfMap.affine_zero] using hD
  have hΦ0 : Φ 0 = 0 := by simpa [Φ, HalfMap.affine_zero] using hfg.self_of_nhds
  have hP : ∀ y, P (0, y) = y := by
    have h1 : HasFDerivAt (fun y => Φ (0, y)) (P.comp (.inr ℝ _ _)) 0 :=
      HasFDerivAt.comp (g := Φ) 0 hΦ.hasFDerivAt (hasFDerivAt_prodMk_right 0 0)
    have h2 : HasFDerivAt (fun y => Φ (0, y)) (.id ℝ (Fin n → ℝ)) 0 :=
      (hasFDerivAt_id 0).congr_of_eventuallyEq (hfg.mono fun y hy => by
        simpa [Φ, HalfMap.affine_zero] using hy)
    exact fun y => congr($(h1.unique h2) y)
  -- small motions of maps in the family are in the family
  have hmem : ∀ᶠ p in 𝓝 (0 : E × (Fin n → ℝ)), (g p.2).affine p.1 = g (Φ (p.1, p.2)) := by
    have h1 : Tendsto (fun p : E × (Fin n → ℝ) => (g p.2).affine p.1) (𝓝 0) (𝓝[A] (g 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := (continuousAt_affine hV hg).comp_of_eq (f := fun p : E × (Fin n → ℝ) =>
          ((p.1 : ℝ × ℝ × ℝ), p.2)) (x := 0) (by fun_prop) rfl
        simpa [ContinuousAt, HalfMap.affine_zero, Function.comp_def] using h2
      · filter_upwards [continuous_snd.tendsto' (0 : E × (Fin n → ℝ)) 0 rfl hgA] with p hp
        exact hmove _ _ (hS _ p.1.2) rfl _ hp
    exact h1 hA
  -- the derivative of the coordinates determines the velocity of a motion
  let J : E →L[ℝ] (ℝ × ℝ × ℝ) × (Fin n → ℝ) := (ContinuousLinearMap.inl ℝ _ _).comp E.subtypeL
  have hJ : J 0 = 0 := map_zero J
  have hKJ : ∀ x w, K w (J x) = K w (0, P (J x)) := by
    intro x w
    have h1 : HasFDerivAt (fun x : E => (g 0).affine x w) ((K w).comp J) 0 :=
      HasFDerivAt.comp (g := fun p : (ℝ × ℝ × ℝ) × (Fin n → ℝ) => (g p.2).affine p.1 w) (f := J) 0
        (hJ ▸ (hK w).hasFDerivAt) J.hasFDerivAt
    have h2 : HasFDerivAt (fun x => Φ (J x)) (P.comp J) 0 :=
      HasFDerivAt.comp (g := Φ) (f := J) 0 (hJ ▸ hΦ.hasFDerivAt) J.hasFDerivAt
    have h3 : HasFDerivAt (fun y => (g y).affine 0 w) ((K w).comp (.inr ℝ _ _)) (Φ (J 0)) := by
      rw [hJ, hΦ0]
      exact HasFDerivAt.comp (g := fun p : (ℝ × ℝ × ℝ) × (Fin n → ℝ) => (g p.2).affine p.1 w) 0
        (hK w).hasFDerivAt (hasFDerivAt_prodMk_right 0 0)
    have h4 : ∀ᶠ x : E in 𝓝 0, (g 0).affine x w = (g (Φ (J x))).affine 0 w := by
      have h5 : Tendsto (fun x : E => (x, (0 : Fin n → ℝ))) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      filter_upwards [h5 hmem] with x hx
      rw [HalfMap.affine_zero]
      exact congr($hx w)
    exact congr($(h1.unique ((h3.comp (f := fun x => Φ (J x)) 0 h2).congr_of_eventuallyEq h4)) x)
  -- a space transverse to the motions
  have hPJ : ∀ x, P (J x) = 0 → x = 0 := by
    intro x hx
    obtain ⟨h2, h3, h4⟩ := hfree x.1.1 x.1.2.1 x.1.2.2 ((hE x).1 x.2) (funext fun w => by
      rw [← hK0]
      exact (hKJ x w).trans (by rw [hx]; exact map_zero (K w)))
    exact Subtype.ext (Prod.ext h2 (Prod.ext h3 h4))
  obtain ⟨e, he, hec⟩ : ∃ e : W →L[ℝ] Fin n → ℝ,
      Function.Injective e ∧ Disjoint (P.comp J).range e.range := by
    obtain ⟨q, hq⟩ := (P.comp J).range.exists_isCompl
    have h1 := LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero (P.comp J)).2 hPJ)
    have h2 := Submodule.finrank_add_eq_of_isCompl hq
    rw [Module.finrank_fin_fun] at h2
    obtain ⟨i⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := ℝ) (M := W) (M' := q)
      (by omega)
    refine ⟨(q.subtype.comp i.toLinearMap).toContinuousLinearMap,
      q.injective_subtype.comp i.injective, hq.disjoint.mono_right ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (i t).2
  -- the motions and the space together
  let Q : E × W →L[ℝ] (ℝ × ℝ × ℝ) × (Fin n → ℝ) :=
    (E.subtypeL.comp (.fst ℝ _ _)).prod (e.comp (.snd ℝ _ _))
  have hPQ : ∀ x t, P (Q (x, t)) = P (J x) + e t := by
    intro x t
    rw [← hP (e t), ← map_add]
    congr 1
    simp [Q, J]
  have hQ : ∀ p, P (Q p) = 0 → p = 0 := by
    rintro ⟨x, t⟩ hx
    rw [hPQ] at hx
    have h1 : P (J x) = 0 := Submodule.disjoint_def.1 hec _ ⟨x, rfl⟩
      (eq_neg_of_add_eq_zero_left hx ▸ neg_mem ⟨t, rfl⟩)
    rw [h1, zero_add] at hx
    exact Prod.ext (hPJ x h1) ((injective_iff_map_eq_zero e).1 he t hx)
  have hQs : (P.comp Q).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      ((injective_iff_map_eq_zero _).2 hQ))
    simp [hn]
  have hte : Tendsto e (𝓝 0) (𝓝 0) := e.continuous.tendsto' _ _ (map_zero e)
  refine ⟨fun t => g (e t), by simp, hte hgA, ⟨_, hte hV, ?_⟩, ?_, fun U hU => ?_⟩
  · exact hg.comp (f := fun q : W × ℂ => (e q.1, q.2)) (ContDiff.contDiffOn (by fun_prop))
      fun q hq => hq
  · intro a b c d hc h0
    have h1 : ∀ w, fderiv ℝ (fun t => g (e t) w) 0 d = K w (0, e d) := by
      intro w
      let i : W →L[ℝ] (ℝ × ℝ × ℝ) × (Fin n → ℝ) := (ContinuousLinearMap.inr ℝ _ _).comp e
      have h2 : HasFDerivAt (fun t => (g (e t)).affine 0 w) ((K w).comp i) 0 :=
        HasFDerivAt.comp (g := fun p : (ℝ × ℝ × ℝ) × (Fin n → ℝ) => (g p.2).affine p.1 w) (f := i) 0
          ((map_zero i).symm ▸ (hK w).hasFDerivAt) i.hasFDerivAt
      simp only [HalfMap.affine_zero] at h2
      exact congr($h2.fderiv d)
    have h2 := hQ (⟨(a, b, c), (hE _).2 hc⟩, d) ?_
    · simp only [Prod.ext_iff, Subtype.ext_iff] at h2
      exact ⟨h2.1.1, h2.1.2.1, h2.1.2.2, h2.2⟩
    · refine (congrArg D (funext fun i => ?_)).trans (map_zero D)
      have h3 := h0 (z i)
      rw [h1, ← hK0 (z i) (a, b, c), ← map_add] at h3
      simpa [Q] using h3
  · have h1 : map (fun p => Φ (Q p)) (𝓝 0) = 𝓝 0 := by
      have h2 : HasStrictFDerivAt (fun p => Φ (Q p)) (P.comp Q) 0 :=
        HasStrictFDerivAt.comp (g := Φ) (f := Q) 0 (by simpa using hΦ) Q.hasStrictFDerivAt
      simpa [hΦ0] using h2.map_nhds_eq_of_surj hQs
    have h3 : ∀ᶠ p in 𝓝 (0 : E × W), p.2 ∈ U ∧ (g (e p.2)).affine p.1 = g (Φ (Q p)) := by
      refine Filter.Eventually.and (continuous_snd.tendsto' (0 : E × W) 0 rfl hU) ?_
      have h4 : Tendsto (fun p : E × W => (p.1, e p.2)) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact h4 hmem
    have h5 : Tendsto (fun v : HalfMap => f fun i => v (z i)) (𝓝[A] (g 0)) (𝓝 0) := by
      have h6 : Tendsto (fun v : HalfMap => fun i => v (z i)) (𝓝 (g 0)) (𝓝 fun i => g 0 (z i)) :=
        Continuous.tendsto (by fun_prop) _
      have h7 := hfg.self_of_nhds ▸ hf.continuousAt.tendsto.comp h6
      exact h7.mono_left nhdsWithin_le_nhds
    filter_upwards [h5 (h1 ▸ image_mem_map h3), hA] with v ⟨p, ⟨hp, hp1⟩, hp2⟩ hv
    exact ⟨p.2, hp, _, _, hS _ p.1.2, hp1.trans ((congrArg g hp2).trans hv.symm)⟩

/-- Near a map with one coordinate more than there are symmetries that fix infinity, an arc in `A`
crosses the symmetries and meets the classes of all maps of `A`. -/
theorem HasCoordinates.exists_arc {S : Subgroup ℝˣ} {A : Set HalfMap} {u : HalfMap} {n : ℕ}
    (h : HasCoordinates A u n) (hn : S = ⊥ ∧ n = 3 ∨ S = Units.posSubgroup ℝ ∧ n = 4)
    (hmove : ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → g 1 0 = 0 → ∀ v ∈ A, HalfMap.move g c v ∈ A)
    (hfree : ∀ a b c : ℝ, (S = ⊥ → c = 0) → u.symmetryField a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∃ γ : ℝ → HalfMap, γ 0 = u ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧ IsSmoothArcAt γ 0 ∧
      IsCrossing S u (arcVelocity γ 0) ∧
        ∀ ε > 0, ∀ᶠ v in 𝓝[A] u, ∃ t, |t| < ε ∧ HalfMap.IsMoved S (γ t) v := by
  obtain ⟨γ, h0, hγ, hs, hc, hU⟩ := h.exists_slice ℝ (by simpa using hn) hmove hfree
  refine ⟨γ, h0, hγ, hs, fun a b c d hc' h1 => hc a b c d hc' fun z => ?_, fun ε hε => ?_⟩
  · rw [fderiv_eq_smul_deriv]
    exact congr_fun h1 z
  · filter_upwards [hU _ (Metric.ball_mem_nhds 0 hε)] with v ⟨t, ht, hv⟩
    exact ⟨t, by simpa using ht, hv⟩

end Gluing

end KnotContact

end
