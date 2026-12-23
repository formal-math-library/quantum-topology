import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.ConstantDegree
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Degrees of pairs of planes that are isotropic for a potential

Two transverse planes that are isotropic for the two-form of a strictly plurisubharmonic potential
have angles, as Lagrangian planes have, in a basis that is orthonormal for another metric.  So they
have a degree, which is constant when two graded submanifolds move through submanifolds that are
exact for potentials.

## Main results

* `SeidelSmith.exists_hasAngleDegree`
* `SeidelSmith.IsGradedPotentialPath.degree_eq`
-/

open Set Function Module EmbeddedKahler FurtherTheory.SymplecticKhovanov SeidelSmith.Transport
open scoped ContDiff InnerProductSpace unitInterval

noncomputable section

namespace SeidelSmith

/-- Two transverse planes that are isotropic for the imaginary part of the Hermitian form of a real
bilinear form have a common basis: the first is its real span, and the second is spanned by its
vectors turned by angles. -/
theorem exists_angles_of_form {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {d : ℕ} (hV : finrank ℂ V = d) (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, D v w = D w v)
    (hp : ∀ v, v ≠ 0 → 0 < D v v + D (Complex.I • v) (Complex.I • v)) {Λ₀ Λ₁ : Submodule ℝ V}
    (hd₀ : finrank ℝ Λ₀ = d) (hd₁ : finrank ℝ Λ₁ = d)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, D v (Complex.I • w) = D w (Complex.I • v))
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, D v (Complex.I • w) = D w (Complex.I • v)) (h : Λ₀ ⊓ Λ₁ = ⊥) :
    ∃ (e : Fin d → V) (α : Fin d → ℝ), LinearIndependent ℂ e ∧ (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧
      Submodule.span ℝ (range e) = Λ₀ ∧
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) = Λ₁ := by
  have hI : ∀ v : V, Complex.I • Complex.I • v = -v := fun v => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hr : ∀ (r : ℂ) (v : V), r • v = r.re • v + r.im • Complex.I • v := fun r v => by
    conv_lhs => rw [← Complex.re_add_im r, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hIr : ∀ (r : ℝ) (v : V), Complex.I • r • v = r • Complex.I • v := fun r v => smul_comm _ _ _
  let c : InnerProductSpace.Core ℂ V :=
    { inner v w := ⟨D v w + D (Complex.I • v) (Complex.I • w),
        D (Complex.I • v) w - D v (Complex.I • w)⟩
      conj_inner_symm v w := Complex.ext (by simp [hs w, hs (Complex.I • w)])
        (by simp [hs w, hs (Complex.I • w)])
      re_inner_nonneg v := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (hp v hv).le
      add_left u v w := Complex.ext (by simp; ring) (by simp; ring)
      smul_left v w r := by
        rw [hr r v]
        refine Complex.ext ?_ ?_ <;> simp [hI, hIr] <;> ring
      definite v hv := by
        by_contra h0
        exact (hp v h0).ne' (congrArg Complex.re hv) }
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have him : ∀ {Λ : Submodule ℝ V},
      (∀ v ∈ Λ, ∀ w ∈ Λ, D v (Complex.I • w) = D w (Complex.I • v)) →
        ∀ v ∈ Λ, ∀ w ∈ Λ, (⟪v, w⟫_ℂ).im = 0 := fun hω v hv w hw =>
    sub_eq_zero.2 ((hs _ _).trans (hω v hv w hw).symm)
  obtain ⟨e, α, he, -, hα, h0, h1⟩ := exists_angles (E := V) (T := ⊤) (by rw [finrank_top, hV])
    (Λ₀ := Λ₀) (Λ₁ := Λ₁) le_top le_top hd₀ hd₁ (him hω₀) (him hω₁) h
  exact ⟨e, α, he.linearIndependent, hα, h0, h1⟩

section Planes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- **Degrees for potentials.**  Two transverse planes, isotropic for the two-form of a strictly
plurisubharmonic potential, with lifts of their squared phases have a degree. -/
theorem exists_hasAngleDegree {Y : Set E} {y : E} {T : Submodule ℂ E} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) (hY : T.restrictScalars ℝ = tangent Y y) {Φ : E → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ v ∈ T, v ≠ 0 → 0 < levi Φ y v) {Λ₀ Λ₁ : Submodule ℝ E}
    (hΛ₀ : Λ₀ ≤ tangent Y y) (hΛ₁ : Λ₁ ≤ tangent Y y)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, fderiv ℝ (fderiv ℝ Φ) y v (Complex.I • w) =
      fderiv ℝ (fderiv ℝ Φ) y w (Complex.I • v))
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, fderiv ℝ (fderiv ℝ Φ) y v (Complex.I • w) =
      fderiv ℝ (fderiv ℝ Φ) y w (Complex.I • v)) (h : Λ₀ ⊓ Λ₁ = ⊥)
    {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {a₀ a₁ : ℝ}
    (h₀ : HasSquaredPhase η Λ₀ (Circle.exp (2 * Real.pi * a₀)))
    (h₁ : HasSquaredPhase η Λ₁ (Circle.exp (2 * Real.pi * a₁))) :
    ∃ k : ℤ, HasAngleDegree Y y Λ₀ a₀ Λ₁ a₁ k := by
  let ι : T →ₗ[ℝ] E := T.subtype.restrictScalars ℝ
  have hι : Injective ι := Subtype.val_injective
  have hd : ∀ {Λ : Submodule ℝ E} {z : Circle}, HasSquaredPhase η Λ z → finrank ℝ Λ = d :=
    fun ⟨b, _⟩ => by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hm : ∀ {Λ : Submodule ℝ E}, Λ ≤ tangent Y y → (Λ.comap ι).map ι = Λ := fun hΛ =>
    Submodule.map_comap_eq_of_le fun v hv => ⟨⟨v, hY.ge (hΛ hv)⟩, rfl⟩
  have hf : ∀ {Λ : Submodule ℝ E}, Λ ≤ tangent Y y → finrank ℝ (Λ.comap ι) = finrank ℝ Λ :=
    fun {Λ} hΛ => by
      rw [((Λ.comap ι).equivMapOfInjective ι hι).finrank_eq, hm hΛ]
  let D : T →ₗ[ℝ] T →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w : T => fderiv ℝ (fderiv ℝ Φ) y v w)
    (by simp) (by simp) (by simp) (by simp)
  have hs : ∀ v w, D v w = D w v := fun v w =>
    (contDiff_infty.1 hΦ 2).contDiffAt.isSymmSndFDerivAt (by simp) v w
  have hp : ∀ v, v ≠ 0 → 0 < D v v + D (Complex.I • v) (Complex.I • v) := fun v hv =>
    hpos v v.2 (by simpa using hv)
  have h' : Λ₀.comap ι ⊓ Λ₁.comap ι = ⊥ := by
    rw [← Submodule.comap_inf, h]; exact LinearMap.ker_eq_bot.2 hι
  obtain ⟨e, α, he, hα, h2, h3⟩ := exists_angles_of_form hT D hs hp ((hf hΛ₀).trans (hd h₀))
    ((hf hΛ₁).trans (hd h₁)) (fun v hv w hw => hω₀ v hv w hw) (fun v hv w hw => hω₁ v hv w hw) h'
  have he' : LinearIndependent ℂ fun j => (e j : E) := he.map' T.subtype T.ker_subtype
  have hspan : ∀ f : Fin d → T, Submodule.span ℝ (range fun j => (f j : E)) =
      (Submodule.span ℝ (range f)).map ι := fun f => by
    rw [Submodule.map_span, ← range_comp]
    rfl
  have h4 := (hspan e).trans (h2 ▸ hm hΛ₀)
  have h5 := (hspan fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j).trans (h3 ▸ hm hΛ₁)
  rw [← h4] at h₀
  rw [← h5] at h₁
  obtain ⟨m, hm⟩ := phase_rotated he' h₀ h₁
  refine ⟨m + d, d, fun j => e j, α, he', ?_, hα, h4.symm, h5.symm, ?_⟩
  · rw [← hY]
    congr 1
    have h6 := he.span_eq_top_of_card_eq_finrank' (by rw [hT, Fintype.card_fin])
    have h7 := congrArg (Submodule.map T.subtype) h6
    rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top] at h7
    exact h7
  · push_cast
    linarith

/-- Planes with a degree are transverse. -/
theorem HasAngleDegree.inf_eq_bot {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasAngleDegree Y y Λ₀ a₀ Λ₁ a₁ k) : Λ₀ ⊓ Λ₁ = ⊥ := by
  obtain ⟨d, e, α, he, -, hα, rfl, rfl, -⟩ := h
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx.1
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx.2
  have h1 : ∀ j, (b j : ℂ) * Circle.exp (Real.pi * α j) - a j = 0 := by
    refine Fintype.linearIndependent_iff.1 he _ ?_
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Complex.coe_smul]
    rw [ha, hb, sub_self]
  have h2 : ∀ j, b j = 0 := fun j => by
    have h3 := congrArg Complex.im (h1 j)
    rw [Complex.sub_im, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, sub_zero, Complex.zero_im] at h3
    exact (mul_eq_zero.1 h3).resolve_right (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (hα j).1) (mul_lt_of_lt_one_right Real.pi_pos (hα j).2)).ne'
  simp [← hb, h2]

end Planes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {c : ℝ → B} {N : ℝ} {Φ : ℝ → E → ℝ} {f : ℝ → E → E} {K₀ K₁ : Set E}
  {θ₀ θ₁ : E → ℝ → ℝ}

/-- **The degree is constant** when two graded submanifolds move by the same maps through
submanifolds that are exact for potentials. -/
theorem IsGradedPotentialPath.degree_eq
    (h₀ : IsGradedPotentialPath η (fun r => level G (c r)) Φ K₀ f θ₀)
    (h₁ : IsGradedPotentialPath η (fun r => level G (c r)) Φ K₁ f θ₁) (hG : IsTameFamily G O)
    (hd : finrank ℂ E = d + finrank ℂ W) (hO : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ O)
    (hΦ : IsPotentialFamily G c (Icc 0 1) N Φ) {q : E} (hq₀ : q ∈ K₀) (hq₁ : q ∈ K₁)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (f r) q)) {k₀ k₁ : ℤ}
    (hk₀ : HasAngleDegree (level G (c 0)) q (tangent K₀ q) (θ₀ q 0) (tangent K₁ q) (θ₁ q 0) k₀)
    (hk₁ : HasAngleDegree (level G (c 1)) (f 1 q) (tangent (f 1 '' K₀) (f 1 q)) (θ₀ q 1)
      (tangent (f 1 '' K₁) (f 1 q)) (θ₁ q 1) k₁) : k₀ = k₁ := by
  have hfr : ∀ r, ContDiff ℝ ∞ (f r) := fun r => h₀.contDiff.comp (contDiff_prodMk_right r)
  have hfd : Continuous fun r : I => fderiv ℝ (f r) q :=
    (ContDiff.fderiv (f := f) (g := fun _ => q) (m := ∞) (n := 0) h₀.contDiff contDiff_const
      (by simp)).continuous.comp continuous_subtype_val
  -- the tangent spaces of one of the submanifolds
  have key : ∀ {K : Set E} {θ : E → ℝ → ℝ},
      IsGradedPotentialPath η (fun r => level G (c r)) Φ K f θ → q ∈ K →
        (∀ r ∈ Icc (0 : ℝ) 1,
          tangent (f r '' K) (f r q) = (tangent K q).map (fderiv ℝ (f r) q : E →ₗ[ℝ] E) ∧
          tangent (f r '' K) (f r q) ≤ tangent (level G (c r)) (f r q) ∧
          ∀ v ∈ tangent (f r '' K) (f r q), ∀ w ∈ tangent (f r '' K) (f r q),
            fderiv ℝ (fderiv ℝ (Φ r)) (f r q) v (Complex.I • w) =
              fderiv ℝ (fderiv ℝ (Φ r)) (f r q) w (Complex.I • v)) ∧
        ∃ v : I → Fin d → E, Continuous v ∧ (∀ r, LinearIndependent ℝ (v r)) ∧
          ∀ r : I, Submodule.span ℝ (range (v r)) = tangent (f r '' K) (f r q) := fun h hq => by
    obtain ⟨k, hk, he⟩ := h.exact
    have hT := fun r hr => (isSubmanifold_image h.isCompact h.isSubmanifold (hfr r)
      (h.injOn r hr) (h.injective_fderiv r hr)).2 q hq
    obtain ⟨v, -, hv⟩ := exists_frame_tangent h.isSubmanifold ⟨q, hq⟩
    obtain ⟨hvi, hvs⟩ := hv.self_of_nhds
    refine ⟨fun r hr => ⟨hT r hr, Submodule.span_mono (tangentConeAt_mono
      (h.mapsTo r hr).image_subset), fun v hv w hw => ?_⟩,
      fun r i => fderiv ℝ (f r) q (v ⟨q, hq⟩ i),
      continuous_pi fun i => hfd.clm_apply continuous_const, fun r =>
        hvi.map_injOn (fderiv ℝ (f r) q : E →ₗ[ℝ] E) (hi r r.2).injOn, fun r => ?_⟩
    · rw [hT r hr] at hv hw
      obtain ⟨v, hv, rfl⟩ := hv
      obtain ⟨w, hw, rfl⟩ := hw
      exact fderiv_fderiv_symm_of_exact h.isSubmanifold (hfr r)
        (hΦ.contDiff.comp (contDiff_prodMk_right r)) (hk.comp (contDiff_prodMk_right r)) (he r hr)
        hq hv hw
    · rw [hT r r.2, ← hvs, Submodule.map_span, ← range_comp]
      rfl
  obtain ⟨hK₀, v₀, hv₀, hi₀, hs₀⟩ := key h₀ hq₀
  obtain ⟨hK₁, v₁, hv₁, -, hs₁⟩ := key h₁ hq₁
  have hf0 : f 0 q = q ∧ f 0 '' K₀ = K₀ ∧ f 0 '' K₁ = K₁ := ⟨h₀.zero q hq₀,
    (image_congr h₀.zero).trans (image_id' _), (image_congr h₁.zero).trans (image_id' _)⟩
  -- there are degrees at all times
  have hκ : ∀ r : I, ∃ k, HasAngleDegree (level G (c r)) (f r q) (tangent (f r '' K₀) (f r q))
      (θ₀ q r) (tangent (f r '' K₁) (f r q)) (θ₁ q r) k ∧ (r = 0 → k = k₀) ∧ (r = 1 → k = k₁) := by
    intro r
    by_cases hr0 : r = 0
    · refine ⟨k₀, ?_, fun _ => rfl, fun h1 => (zero_ne_one (hr0.symm.trans h1)).elim⟩
      rwa [hr0, Icc.coe_zero, hf0.1, hf0.2.1, hf0.2.2]
    by_cases hr1 : r = 1
    · exact ⟨k₁, hr1 ▸ hk₁, fun h => (hr0 h).elim, fun _ => rfl⟩
    have hY := hG.isRegularFibre (hO r r.2)
    have hy : f r q ∈ level G (c r) := h₀.mapsTo r r.2 hq₀
    obtain ⟨k, hk⟩ := exists_hasAngleDegree (hY.finrank_ker hd hy) (SetLike.ext fun v =>
      (hY.mem_tangent_iff hy).symm) (hΦ.contDiff.comp (contDiff_prodMk_right (r : ℝ)))
      (fun v hv => hΦ.levi_pos r r.2 _ hy v hv) (hK₀ r r.2).2.1 (hK₁ r r.2).2.1 (hK₀ r r.2).2.2
      (hK₁ r r.2).2.2 (by
        rw [(hK₀ r r.2).1, (hK₁ r r.2).1, ← Submodule.map_inf _ (hi r r.2), hk₀.inf_eq_bot,
          Submodule.map_bot]) (h₀.hasSquaredPhase q hq₀ r r.2) (h₁.hasSquaredPhase q hq₁ r r.2)
    exact ⟨k, hk, fun h => (hr0 h).elim, fun h => (hr1 h).elim⟩
  choose κ hκ hκ0 hκ1 using hκ
  rw [← hκ0 0 rfl, ← hκ1 1 rfl]
  exact eq_of_angles (fun r => by
    obtain ⟨d, e, α, he, -, h⟩ := hκ r
    exact ⟨d, e, α, he, h⟩)
    (h₀.continuousOn.comp_continuous (f := fun r : I => (q, (r : ℝ))) (by fun_prop)
      fun r => ⟨hq₀, r.2⟩)
    (h₁.continuousOn.comp_continuous (f := fun r : I => (q, (r : ℝ))) (by fun_prop)
      fun r => ⟨hq₁, r.2⟩) hv₀ hv₁ hi₀ hs₀ hs₁ 0 1

end SeidelSmith
