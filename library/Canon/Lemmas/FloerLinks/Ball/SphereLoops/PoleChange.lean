/-
Loops of links of space seen from the point opposite to infinity.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.IsotopySegment
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SphereInvariant

/-!
# Inverted loops

If the values of isotopies do not see the point at infinity and no time of a loop of links meets
the origin, the loop has the value one when the inverted loop has: the pole runs to the opposite
point along a great half circle that misses the link.

## Main definitions and results

* `FloerLinks.SphereLoops.antipode`: the inversion `x ↦ -x / ‖x‖²`.
* `FloerLinks.SphereLoops.exists_inverted`: the inverted loop.
-/

open scoped Manifold ContDiff Real
open Knot Set CategoryTheory Metric

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}
  {L : Link (𝓡 3) E₃ n}

/-- The inversion in the unit sphere followed by the point reflection. -/
def antipode (x : E₃) : E₃ := -((‖x‖ ^ 2)⁻¹ • x)

theorem norm_antipode (x : E₃) : ‖antipode x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [antipode]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [antipode, norm_neg, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- The inversion is the turn of the sphere that carries the point opposite to the pole there. -/
theorem stereoInv_antipode {x : E₃} (hx : x ≠ 0) :
    (stereoInv (antipode x) : E₄) = -(stereoInv x : E₄) := by
  have h : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hp : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [stereoInv_apply, stereoInv_apply, norm_antipode, inv_pow]
  ext i
  fin_cases i <;> simp [antipode] <;> field_simp <;> ring

/-- Some ray from the origin misses a link off the origin. -/
theorem exists_ray_off (hL : ∀ i t, L i t ≠ 0) :
    ∃ d : E₃, ‖d‖ = 1 ∧ ∀ r : ℝ, 0 ≤ r → ∀ i t, L i t ≠ r • d := by
  obtain ⟨d, hd, -, hoff⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i t => ‖L i t‖⁻¹ • L i t)
    (fun i => by
      have hc : ContDiff ℝ 1 (L i) := (L.contMDiff i).contDiff.of_le (by simp)
      exact ((hc.norm ℝ (hL i)).inv fun t => norm_ne_zero_iff.2 (hL i t)).smul hc)
    (by simp) (x := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp) one_pos
  refine ⟨d, hd, fun r hr i t e => hoff i ⟨t, ?_⟩⟩
  have h0 : r ≠ 0 := by rintro rfl; exact hL i t (by simpa using e)
  simp [e, norm_smul, hd, abs_of_nonneg hr, smul_smul, inv_mul_cancel₀ h0]

/-- The pole is carried to the opposite point by a path of poles off a link that misses the
origin. -/
theorem exists_antipode_path (hL : ∀ i t, L i t ≠ 0) :
    ∃ v : ℝ → sphere (0 : E₄) 1, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ v ∧ v 0 = Lasagna.Pole.pole ∧
      (∀ x : E₃, x ≠ 0 → Manifold.sphereEquiv (Lasagna.Pole.turn (v 1)) (stereoInv x) =
        stereoInv (antipode x)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t, stereoInv (L i t) ≠ v s := by
  obtain ⟨d, hd, hray⟩ := exists_ray_off hL
  -- the pole runs down the great half circle over the ray
  let great : ℝ → E₄ := fun s => !₂[Real.sin (π * s) * d 0, Real.sin (π * s) * d 1,
    Real.sin (π * s) * d 2, Real.cos (π * s)]
  have hd3 : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by rw [← norm_sq_eq_sum_three, hd, one_pow]
  have hgreat : ∀ s, ‖great s‖ = 1 := fun s => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_four]
    simp [great]
    linear_combination Real.sin (π * s) ^ 2 * hd3 + Real.sin_sq_add_cos_sq (π * s)
  let v : ℝ → sphere (0 : E₄) 1 := fun s => ⟨great s, mem_sphere_zero_iff_norm.2 (hgreat s)⟩
  have hgreat' : ContDiff ℝ ∞ great := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [great] <;> fun_prop
  have hv1 : ∀ x : E₃, x ≠ 0 →
      Manifold.sphereEquiv (Lasagna.Pole.turn (v 1)) (stereoInv x) = stereoInv (antipode x) :=
    fun x hx => Subtype.ext (by
      rw [Manifold.coe_sphereEquiv, stereoInv_antipode hx, Lasagna.Pole.turn_apply]
      ext i
      fin_cases i <;> simp [v, great, Lasagna.Pole.mulConj])
  -- the two loops and the two paths of views
  have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ v := hgreat'.contMDiff.codRestrict_sphere fun s => (v s).2
  have hhit : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ i t, stereoInv (L i t) ≠ v s := by
    intro s hs i t e
    have e3 : ∀ j, (stereoInv (L i t) : E₄) j = great s j := fun j =>
      congrArg (fun p : sphere (0 : E₄) 1 => (p : E₄) j) e
    have hne : (stereoInv (L i t) : E₄) ≠ EuclideanSpace.single 3 1 := stereoInv_ne_pole _
    have hcos : Real.cos (π * s) ≠ 1 := fun hc => stereoInv_apply_three_ne_one (L i t) (by
      rw [e3 3]; simp [great, hc])
    have hrec : L i t = (Real.sin (π * s) / (1 - Real.cos (π * s))) • d := by
      rw [← stereoProj_stereoInv (L i t), e]
      ext j
      fin_cases j <;> simp [stereoProj, v, great] <;> ring
    refine hray _ (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
      ?_) (sub_nonneg.2 (Real.cos_le_one _))) i t hrec
    nlinarith [Real.pi_pos, hs.2]
  exact ⟨v, hv, Subtype.ext (by ext i; fin_cases i <;> simp [v, great, Lasagna.Pole.pole]), hv1,
    hhit⟩

/-- **A loop off the origin has the value one when the inverted loop has**, if the values do not
see the point at infinity. -/
theorem exists_inverted (hS : Lasagna.SphereBlind Ψ) (f : Link.Isotopy L L) (hf : f.toFun 1 = L)
    (h0 : ∀ t i θ, f.toFun t i θ ≠ 0) :
    ∃ (L' : Link (𝓡 3) E₃ n) (g : Link.Isotopy L' L'), g.toFun 1 = L' ∧
      (∀ i θ, L' i θ = antipode (L i θ)) ∧
      (∀ t i θ, g.toFun t i θ = antipode (f.toFun t i θ)) ∧
      (Ψ.map g = 𝟙 _ → Ψ.map f = 𝟙 _) := by
  obtain ⟨ε, hε, hs⟩ := f.start'
  obtain ⟨δ, hδ, he⟩ := f.finish'
  have hf0 : f.toFun 0 = L := hs 0 hε
  have hfam : Link.IsLinkFamily fun t => (f.toFun t).toSphere :=
    Lasagna.isLinkFamily_toSphere (Ball.isLinkFamily_toFun f)
  have hL : ∀ i t, L i t ≠ 0 := fun i t => hf0 ▸ h0 0 i t
  obtain ⟨v, hv, hvp, hv1, hhit⟩ := exists_antipode_path hL
  have hU : Link.IsLinkFamily fun z : ℝ × ℝ =>
      (f.toFun z.2).toSphere.rotate (Lasagna.Pole.turn (v z.1)) := by
    intro i
    have h₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun z : (ℝ × ℝ) × ℝ => v z.1.1 :=
      hv.comp (contDiff_fst.contMDiff.comp contMDiff_fst)
    have h₂ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        fun z : (ℝ × ℝ) × ℝ => (f.toFun z.1.2).toSphere i z.2 :=
      (hfam.comp contDiff_snd) i
    exact (Lasagna.Pole.contMDiff_sphereTurn.comp (h₁.prodMk h₂)).congr fun z => rfl
  have htarget : ∀ t i θ,
      Manifold.sphereEquiv (Lasagna.Pole.turn (v 1)) (stereoInv (f.toFun t i θ)) ≠ spherePole :=
    fun t i θ => by rw [hv1 _ (h0 t i θ)]; exact stereoInv_ne_spherePole _
  let σ : ℝ → ℝ := fun s => Real.smoothTransition s
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  obtain ⟨A, hA, eA⟩ := Lasagna.exists_family_toSphere_eq
    (Link.IsLinkFamily.comp hU (φ := fun s => (σ s, (0 : ℝ))) (hσ.prodMk contDiff_const))
    fun s i θ => by
      rw [show spherePole = Lasagna.Pole.pole from Lasagna.spherePole_eq_pole]
      show Lasagna.Pole.sphereTurn (v (σ s)) ((f.toFun 0).toSphere i θ) ≠ _
      rw [ne_eq, Lasagna.Pole.sphereTurn_eq_pole_iff, hf0, Link.toSphere_apply]
      exact hhit _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ i θ
  obtain ⟨B, hB, eB⟩ := Lasagna.exists_family_toSphere_eq
    (Link.IsLinkFamily.comp hU (φ := fun t => ((1 : ℝ), t)) (contDiff_const.prodMk contDiff_id))
    fun t i θ => htarget t i θ
  have hBv : ∀ t i θ, B t i θ = antipode (f.toFun t i θ) := fun t i θ => stereoInv_injective (by
    have := congrArg (fun M : Link (𝓡 3) (sphere (0 : E₄) 1) n => M i θ) (eB t)
    exact this.trans (hv1 _ (h0 t i θ)))
  have hBrest : ∀ t s : ℝ, f.toFun t = f.toFun s → B t = B s := fun t s h =>
    Link.ext fun i θ => by rw [hBv, hBv, h]
  obtain ⟨g, hgB⟩ : ∃ g : Link.Isotopy (B 0) (B 0), g.toFun = B := ⟨
    { toFun := B
      contMDiff' := hB
      start' := ⟨ε, hε, fun t ht => hBrest t 0 ((hs t ht).trans hf0.symm)⟩
      finish' := ⟨δ, hδ, fun t ht => hBrest t 1 (he t ht)⟩
      isReparametrization' := by
        rw [hBrest 1 0 (hf.trans hf0.symm)]
        exact (Link.Isotopy.refl (B 0)).isReparametrization' }, rfl⟩
  have g1 : g.toFun 1 = B 0 := by rw [hgB, hBrest 1 0 (hf.trans hf0.symm)]
  refine ⟨B 0, g, g1, ?_, ?_, fun hg => ?_⟩
  · intro i θ; rw [hBv, hf0]
  · intro t i θ; rw [hgB, hBv]
  have hv0 : Lasagna.Pole.turn (v 0) = LinearIsometryEquiv.refl ℝ _ := by
    rw [hvp, Lasagna.Pole.turn_pole]
  have ef : ∀ t, (f.toFun t).toSphere =
      (f.toFun t).toSphere.rotate (Lasagna.Pole.turn (v 0)) := fun t => by
    rw [hv0]; exact Link.ext fun i θ => Subtype.ext rfl
  have σ0 : σ 0 = 0 := Real.smoothTransition.zero
  have σ1 : σ 1 = 1 := Real.smoothTransition.one
  have a0 : A 0 = L := Lasagna.toSphere_injective (by rw [eA 0, σ0, ← ef, hf0])
  have a1 : A 1 = B 0 := Lasagna.toSphere_injective (by rw [eA 1, eB 0, σ1])
  have key := hS.segTo_comp_eq hU (Ball.isLinkFamily_toFun f) hA hA hB
    (w₁ := fun t => ((0 : ℝ), t)) (w₂ := fun s => (σ s, (1 : ℝ)))
    (w₃ := fun s => (σ s, (0 : ℝ))) (w₄ := fun t => ((1 : ℝ), t))
    (contDiff_const.prodMk contDiff_id) (hσ.prodMk contDiff_const) (hσ.prodMk contDiff_const)
    (contDiff_const.prodMk contDiff_id) (fun t _ => ef t)
    (fun s _ => by rw [eA s]; show _ = (f.toFun 1).toSphere.rotate _; rw [hf, hf0])
    (fun s _ => eA s) (fun t _ => eB t)
    (by simp [σ0]) (by simp [σ1]) (by simp [σ0]) (by simp [σ1])
    hf0 hf a0 a1 a0 a1 rfl (hBrest 1 0 (hf.trans hf0.symm))
  rw [← Ball.map_eq_segTo f hf0 hf,
    show Ψ.segTo hB 0 1 rfl _ = Ψ.map g from (Ψ.segTo_congr hB (Ball.isLinkFamily_toFun g)
      (fun s => by rw [hgB]) _ _ (by rw [hgB]) g1).trans (Ball.map_eq_segTo g _ g1).symm,
    hg, Category.comp_id] at key
  have hrev : Ψ.segTo hA 0 1 a0 a1 ≫ Ψ.segTo hA 1 0 a1 a0 = 𝟙 _ := by
    rw [Ψ.segTo_comp, Ψ.segTo_self]
  simpa [Category.assoc, hrev] using congrArg (· ≫ Ψ.segTo hA 1 0 a1 a0) key

end FloerLinks.SphereLoops

end
