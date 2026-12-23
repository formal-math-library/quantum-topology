/-
Families of exact maps between regular fibres, and the isotopy of transports.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Rescaled
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath

/-!
# Isotopies of transports

A smooth family of exact diffeomorphisms from one regular fibre to another is, up to its start, a
Hamiltonian flow of the target.  Rescaled transports along homotopic paths form such families.

## Main results

* `SeidelSmith.Transport.exists_isotopy_between`.
* `SeidelSmith.Transport.IsTameFamily.exists_isotopy_transport`.
-/

open EmbeddedKahler Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Families of exact diffeomorphisms are Hamiltonian.**  The maps `f r` are diffeomorphisms with
the inverses `g r`, they carry the regular fibre `Y` to the regular fibre `Y'`, and pull its
Liouville form back to that of `Y` plus the differential of `K r`. -/
theorem exists_isotopy_between {G G' : E → W} {Y Y' : Set E} (h : IsRegularFibre G Y)
    (h' : IsRegularFibre G' Y') {f g : ℝ → E → E} {K : ℝ → E → ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (hg : ContDiff ℝ ∞ (uncurry g)) (hK : ContDiff ℝ ∞ (uncurry K))
    (hgf : ∀ r y, g r (f r y) = y) (hfg : ∀ r y, f r (g r y) = y)
    (hfY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) Y Y') (hgY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (g r) Y' Y)
    (hθ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, ∀ v, fderiv ℂ G y v = 0 →
      liouvilleForm (f r y) (fderiv ℝ (f r) y v) - liouvilleForm y v = fderiv ℝ (K r) y v) :
    ∃ H, IsExactHamiltonianIsotopy Y' H fun r y => f r (g 0 y) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hfr : ∀ r, Differentiable ℝ (f r) := fun r =>
    (hf.comp (contDiff_prodMk_right r)).differentiable (by simp)
  have hKr : ∀ r, Differentiable ℝ (K r) := fun r =>
    (hK.comp (contDiff_prodMk_right r)).differentiable (by simp)
  have hg0 : ContDiff ℝ ∞ (g 0) := hg.comp (contDiff_prodMk_right 0)
  have hgd := hg0.differentiable (by simp)
  have h1 := h'.exists_isExactHamiltonianIsotopy (f := fun r y => f r (g 0 y))
    (g := fun r y => f 0 (g r y)) (K := fun r y => K r (g 0 y) - K 0 (g 0 y))
    (hf.comp (contDiff_fst.prodMk (hg0.comp contDiff_snd))).contDiffOn
    (hf.comp (contDiff_const.prodMk hg)).contDiffOn
    ((hK.comp (contDiff_fst.prodMk (hg0.comp contDiff_snd))).sub
      (hK.comp (contDiff_const.prodMk (hg0.comp contDiff_snd)))).contDiffOn
    (fun r hr => (hfY r hr).comp (hgY 0 h0)) (fun r hr => (hfY 0 h0).comp (hgY r hr))
    (fun r _ => ⟨fun y _ => by simp only [hgf, hfg], fun y _ => by simp only [hgf, hfg]⟩)
    fun r hr y hy v hv => ?_
  · simpa only [hfg] using h1
  have hx := hgY 0 h0 hy
  have hv' := (h'.mem_tangent_iff hy).1 hv
  rw [h'.fderivWithin_apply (F := fun y => f r (g 0 y)) ((hfr r _).comp y (hgd y))
      (Eventually.of_forall fun _ => rfl) hy hv',
    h'.fderivWithin_apply (F := fun y => K r (g 0 y) - K 0 (g 0 y))
      (((hKr r _).comp y (hgd y)).sub ((hKr 0 _).comp y (hgd y)))
      (Eventually.of_forall fun _ => rfl) hy hv']
  -- the vector that is moved to `v`
  have hw : fderiv ℂ G (g 0 y) (fderiv ℝ (g 0) y v) = 0 :=
    h'.fderiv_map_eq_zero h (hgd y) (eventually_nhdsWithin_of_forall (hgY 0 h0)) hy hv'
  have h3 : fderiv ℝ (f 0) (g 0 y) (fderiv ℝ (g 0) y v) = v := by
    have h2 := fderiv_fun_comp y (hfr 0 (g 0 y)) (hgd y)
    simp only [hfg] at h2
    simpa using (DFunLike.congr_fun h2 v).symm
  have h4 := hθ r hr _ hx _ hw
  have h5 := hθ 0 h0 _ hx _ hw
  rw [h3, hfg] at h5
  have h6 : HasFDerivAt (fun y => K r (g 0 y) - K 0 (g 0 y)) _ y :=
    ((hKr r _).hasFDerivAt.comp y (hgd y).hasFDerivAt).sub
      ((hKr 0 _).hasFDerivAt.comp y (hgd y).hasFDerivAt)
  rw [fderiv_fun_comp y (hfr r _) (hgd y), h6.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  linarith

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {G : B × E → W} {O : Set B}

/-- **Transports along homotopic paths are isotopic.**  The evolution along the path `b (r, ·)` with
the rescaling `σ r`, followed by the Liouville flow of the last fibre, changes with `r` by a
Hamiltonian flow. -/
theorem IsTameFamily.exists_isotopy_evolution (h : IsTameFamily G O) {b : ℝ × ℝ → B}
    {b₀ b₁ : B} (hb₀O : b₀ ∈ O) (hb₁O : b₁ ∈ O) (hb₀ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) = b₀)
    (hb₁ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 1) = b₁) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {φ l : ℝ → ℝ → ℝ → E → E} (hφ : IsEvolution G b σ (Icc 0 1) (Icc 0 1) φ)
    (hl : IsEvolution G (fun _ : ℝ × ℝ => b₁) (fun _ => -1) univ univ l) :
    ∃ H, IsExactHamiltonianIsotopy (level G b₁) H fun r y =>
      l r 1 (1 + σ r) (φ r 0 1 (φ 0 1 0 (l 0 (1 + σ 0) 1 y))) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨κ, hκ, hκφ⟩ := hφ.exists_primitive hσ ordConnected_Icc
  obtain ⟨k, hk, hkl⟩ := hl.exists_primitive contDiff_const ordConnected_univ
  have hφ1 : ContDiff ℝ ∞ fun p : ℝ × E => φ p.1 0 1 p.2 :=
    hφ.contDiff.comp (f := fun p : ℝ × E => (p.1, 0, 1, p.2)) (by fun_prop)
  have hl1 : ContDiff ℝ ∞ fun p : ℝ × E => l p.1 1 (1 + σ p.1) p.2 :=
    hl.contDiff.comp (f := fun p : ℝ × E => (p.1, 1, 1 + σ p.1, p.2)) (by fun_prop)
  have hk1 : ContDiff ℝ ∞ fun p : ℝ × E => k p.1 1 (1 + σ p.1) p.2 :=
    hk.comp (f := fun p : ℝ × E => (p.1, 1, 1 + σ p.1, p.2)) (by fun_prop)
  refine exists_isotopy_between (h.isRegularFibre hb₀O) (h.isRegularFibre hb₁O)
    (f := fun r y => l r 1 (1 + σ r) (φ r 0 1 y)) (g := fun r y => φ r 1 0 (l r (1 + σ r) 1 y))
    (K := fun r y => κ r 0 1 y + Real.exp (σ r) * k r 1 (1 + σ r) (φ r 0 1 y))
    (hl1.comp (contDiff_fst.prodMk hφ1)) ?_ ?_ (fun r y => ?_) (fun r y => ?_)
    (fun r hr y hy => ?_) (fun r hr y hy => ?_) fun r hr y hy v hv => ?_
  · exact hφ.contDiff.comp (f := fun p : ℝ × E => (p.1, 1, 0, l p.1 (1 + σ p.1) 1 p.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (hl.contDiff.comp (f := fun p : ℝ × E => (p.1, 1 + σ p.1, 1, p.2)) (by fun_prop)))))
  · exact (hκ.comp (f := fun p : ℝ × E => (p.1, 0, 1, p.2)) (by fun_prop)).add
      ((hσ.comp contDiff_fst).exp.mul (hk1.comp (contDiff_fst.prodMk hφ1)))
  · simp only [hl.comp, hl.self, hφ.comp, hφ.self]
  · simp only [hl.comp, hl.self, hφ.comp, hφ.self]
  · exact hl.mem r (mem_univ _) 1 (mem_univ _) _ (mem_univ _) _
      (hb₁ r hr ▸ hφ.mem r hr 0 h0 1 h1 y ((hb₀ r hr).symm ▸ hy))
  · have h2 := hφ.mem r hr 1 h1 0 h0 (l r (1 + σ r) 1 y)
    rw [hb₀ r hr, hb₁ r hr] at h2
    exact h2 (hl.mem r (mem_univ _) _ (mem_univ _) 1 (mem_univ _) _ hy)
  · have hφd : HasFDerivAt (φ r 0 1) (fderiv ℝ (φ r 0 1) y) y :=
      ((hφ1.comp (contDiff_prodMk_right r)).differentiable (by simp) y).hasFDerivAt
    have hld : HasFDerivAt (l r 1 (1 + σ r)) (fderiv ℝ (l r 1 (1 + σ r)) (φ r 0 1 y)) (φ r 0 1 y) :=
      ((hl1.comp (contDiff_prodMk_right r)).differentiable (by simp) _).hasFDerivAt
    have hkd : HasFDerivAt (k r 1 (1 + σ r)) (fderiv ℝ (k r 1 (1 + σ r)) (φ r 0 1 y)) (φ r 0 1 y) :=
      ((hk1.comp (contDiff_prodMk_right r)).differentiable (by simp) _).hasFDerivAt
    have hκd : HasFDerivAt (κ r 0 1) (fderiv ℝ (κ r 0 1) y) y :=
      ((hκ.comp (f := fun y : E => (r, 0, 1, y)) (by fun_prop)).differentiable (by simp)
        y).hasFDerivAt
    have hm := hφ.mem r hr 0 h0 1 h1 y ((hb₀ r hr).symm ▸ hy)
    have h2 := hκφ r hr 0 h0 1 h1 y ((hb₀ r hr).symm ▸ hy) v ((hb₀ r hr).symm ▸ hv)
    have h3 := hφ.slope_fderiv r hr 0 h0 1 h1 y ((hb₀ r hr).symm ▸ hy) v
    rw [hb₀ r hr, hb₁ r hr] at h3
    have h4 := hkl r (mem_univ _) 1 (mem_univ _) (1 + σ r) (mem_univ _) (φ r 0 1 y) (hb₁ r hr ▸ hm)
      (fderiv ℝ (φ r 0 1) y v) (h3.trans hv)
    have h5 : HasFDerivAt (fun y => l r 1 (1 + σ r) (φ r 0 1 y)) _ y := hld.comp y hφd
    have h6 : HasFDerivAt (fun y => κ r 0 1 y + Real.exp (σ r) * k r 1 (1 + σ r) (φ r 0 1 y)) _ y :=
      hκd.add ((hkd.comp y hφd).const_mul (Real.exp (σ r)))
    rw [h5.fderiv, h6.fderiv]
    simp only [liouvilleForm, symplecticForm, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, ← h4, ← h2]
    have h7 : Real.exp (σ r) * Real.exp (-1 * (1 + σ r - 1)) = 1 := by
      rw [← Real.exp_add, show σ r + -1 * (1 + σ r - 1) = 0 by ring, Real.exp_zero]
    rw [sub_zero, mul_one]
    linear_combination -((⟪l r 1 (1 + σ r) (φ r 0 1 y), fderiv ℝ (l r 1 (1 + σ r)) (φ r 0 1 y)
      (fderiv ℝ (φ r 0 1) y v)⟫_ℂ).im / 2) * h7

/-- **Rescaled transports along homotopic paths are isotopic**, on the points where both are
defined. -/
theorem IsTameFamily.exists_isotopy_transport [FiniteDimensional ℝ B]
    (h : IsTameFamily G O) {b : ℝ × ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hbO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) {b₀ b₁ : B}
    (hb₀ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) = b₀) (hb₁ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 1) = b₁)
    {c c' σ σ' : ℝ} {U U' : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (b (0, s))) c σ U)
    (hU' : IsRescaledTransport (fun s => level G (b (1, s))) c' σ' U') :
    ∃ H Ψ, IsExactHamiltonianIsotopy (level G b₁) H Ψ ∧ ∀ y ∈ level G b₀,
      ‖y‖ ^ 2 / 4 ≤ c → ‖y‖ ^ 2 / 4 ≤ c' → Ψ 1 (U y (1 + σ)) = U' y (1 + σ') := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb₀O : b₀ ∈ O := hb₀ 0 h0 ▸ hbO 0 h0 0 h0
  have hb₁O : b₁ ∈ O := hb₁ 0 h0 ▸ hbO 0 h0 1 h1
  have hK : IsCompact (b '' (Icc 0 1 ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hb.continuous
  have hKO : b '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ O := image_subset_iff.2 fun p hp => hbO _ hp.1 _ hp.2
  have hσ : ContDiff ℝ ∞ fun r => σ + r * (σ' - σ) := by fun_prop
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution hK hKO hb hσ (ordConnected_Icc (a := (0 : ℝ)) (b := 1))
    (S := Icc 0 1) fun q hq s hs => mem_image_of_mem b (mk_mem_prod hq hs)
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := b₁))
    (singleton_subset_iff.2 hb₁O) (b := fun _ : ℝ × ℝ => b₁) contDiff_const (σ := fun _ => -1)
    contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  obtain ⟨H, hH⟩ := h.exists_isotopy_evolution hb₀O hb₁O hb₀ hb₁ hσ hφ hl
  refine ⟨H, _, hH, fun y hy hyc hyc' => ?_⟩
  have h2 := h.eq_of_isRescaledTransport hφ hl h0 (hbO 0 h0) (hb₁ 0 h0) (c := c) (U := U)
    (by simpa using hU) ((hb₀ 0 h0).symm ▸ hy) hyc
  have h3 := h.eq_of_isRescaledTransport hφ hl h1 (hbO 1 h1) (hb₁ 1 h1) (c := c') (U := U')
    (by simpa using hU') ((hb₀ 1 h1).symm ▸ hy) hyc'
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h2 h3 ⊢
  simp only [h2, h3, hl.comp, hl.self, hφ.comp, hφ.self]

end SeidelSmith.Transport
