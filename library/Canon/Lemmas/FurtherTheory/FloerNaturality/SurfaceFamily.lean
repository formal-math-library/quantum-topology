/-
Smooth families of complex structures on one surface.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.AdaptedChart
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Family
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Smooth families of complex structures

Let `R b` be Riemann surfaces with orientation preserving diffeomorphisms `h b` of one surface `S`
onto them.  They form a smooth family when in every chart of `S` the tangent vector that is `i`
times the first basis vector for the structure of `R b` depends smoothly on `b` and the point
together.  For a real parameter such a family has isothermal charts that depend smoothly on the
parameter, and on a closed surface finitely many of them cover it near every parameter.

## Main definitions

* `FurtherTheory.FloerNaturality.IsSurfaceFamily`: smooth families of complex structures.

## Main results

* `FurtherTheory.FloerNaturality.IsSurfaceFamily.comp`: changes of the parameter.
* `FurtherTheory.FloerNaturality.IsSurfaceFamily.exists_isComplexFamily`: the finite family of
  isothermal charts near a parameter.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter FloerAnalysis FloerAnalysis.Beltrami

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- A real differentiable map of Riemann surfaces is complex differentiable where its derivative
has no conjugate linear part. -/
theorem mdifferentiableAt_of_dbarMap {A B : Type*} [TopologicalSpace A] [ChartedSpace ℂ A]
    [TopologicalSpace B] [ChartedSpace ℂ B] {f : A → B} {p : A}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p)
    (h : dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) = 0) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p := by
  rw [mdifferentiableAt_iff]
  refine ⟨hf.continuousAt, DifferentiableAt.differentiableWithinAt ?_⟩
  have hr := ((mdifferentiableAt_iff f p).1 hf).2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, differentiableWithinAt_univ] at hr ⊢
  refine differentiableAt_complex_of_dbarMap hr ?_
  rw [hf.mfderiv] at h
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, fderivWithin_univ] at h
  exact h

/-- A real-linear map of positive determinant for which `α` goes to `i` times the image of `1`
satisfies the Beltrami equation with the coefficient `(i - α) / (conj α - i)`. -/
theorem dbarMap_eq_of_map_eq {L : ℂ →L[ℝ] ℂ} {α : ℂ} (hL : 0 < L.det)
    (hα : L α = Complex.I * L 1) :
    conj α - Complex.I ≠ 0 ∧
      dbarMap L = (Complex.I - α) / (conj α - Complex.I) * dzMap L := by
  have hlt := norm_dbarMap_lt hL
  rw [map_eq_dz_add_dbar L α, map_eq_dz_add_dbar L 1, map_one, mul_one, mul_one] at hα
  have hne : conj α - Complex.I ≠ 0 := fun h0 => by
    have h1 : α = -Complex.I := by
      rw [← Complex.conj_conj α, sub_eq_zero.1 h0, Complex.conj_I]
    have h2 : dzMap L * Complex.I = 0 := by
      rw [sub_eq_zero.1 h0, h1] at hα
      linear_combination (-1 / 2) * hα
    have h3 : dzMap L = 0 := (mul_eq_zero.1 h2).resolve_right Complex.I_ne_zero
    rw [h3, norm_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  refine ⟨hne, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linear_combination hα

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : P → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]

/-- The Riemann surfaces `R b`, for `b` in `B`, form a *smooth family* of complex structures on
`S` by the diffeomorphisms `h b`: these preserve orientation, and in every chart of `S` the vector
that `h b` carries to `i` times the image of `1` depends smoothly on `b` and the point. -/
structure IsSurfaceFamily (B : Set P) (h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b) : Prop where
  det_pos : ∀ b ∈ B, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p : ℂ →L[ℝ] ℂ).det
  exists_structure : ∀ p₀ : S, ∃ α : P × ℂ → ℂ,
    ContDiffOn ℝ ∞ α (B ×ˢ (chartAt ℂ p₀).target) ∧
      ∀ b ∈ B, ∀ z ∈ (chartAt ℂ p₀).target,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z (α (b, z))) =
          Complex.I *
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z (1 : ℂ))

namespace IsSurfaceFamily

variable {B : Set P} {h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

/-- A smooth change of the parameter gives a smooth family. -/
theorem comp (hh : IsSurfaceFamily B h) {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {B' : Set P'} {c : P' → P} (hc : ContDiffOn ℝ ∞ c B') (hcB : MapsTo c B' B) :
    IsSurfaceFamily (R := fun b => R (c b)) B' fun b => h (c b) where
  det_pos b hb := hh.det_pos (c b) (hcB hb)
  exists_structure p₀ := by
    obtain ⟨α, hα, hj⟩ := hh.exists_structure p₀
    refine ⟨fun x => α (c x.1, x.2), ?_, fun b hb z hz => hj (c b) (hcB hb) z hz⟩
    exact hα.comp ((hc.comp contDiffOn_fst fun x hx => hx.1).prodMk contDiffOn_snd)
      fun x hx => ⟨hcB hx.1, hx.2⟩

variable [RiemannSurface S]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A diffeomorphism read in a chart has a derivative of positive determinant where it preserves
orientation. -/
theorem det_mfderiv_comp_symm_pos {b : P} (hdet : ∀ p,
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p : ℂ →L[ℝ] ℂ).det) (p₀ : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ p₀).target) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z : ℂ →L[ℝ] ℂ).det := by
  set φ := chartAt ℂ p₀
  set p := φ.symm z with hp
  have hps : p ∈ φ.source := φ.map_target hz
  obtain ⟨hmd, c, hc0, hc⟩ := mfderiv_chartAt_apply (p₀ := p₀) hps
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p₀)).contMDiffAt
      (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p :=
    ((h b).contMDiff p).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ φ.symm) z := hh.comp z hsymm
  refine ⟨hψ, ?_⟩
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p
  set N : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ φ.symm) z
  have hN : ∀ v : ℂ, N v = c⁻¹ * v := fun v => by
    have hev : (φ ∘ φ.symm : ℂ → ℂ) =ᶠ[𝓝 z] id := by
      filter_upwards [φ.open_target.mem_nhds hz] with w hw using φ.right_inv hw
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ φ.symm) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z) :=
      mfderiv_comp z hmd hsymm
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    have h2 : v = c * N v := (ContinuousLinearMap.ext_iff.1 h1 v).trans (hc _)
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    exact h2.symm
  have hM : ∀ v : ℂ, M v = L (c⁻¹ * v) := fun v => by
    rw [← hN]
    exact ContinuousLinearMap.ext_iff.1 (mfderiv_comp z hh hsymm) v
  obtain ⟨h1, h2⟩ := dz_dbar_of_comp_right hM
  have hM' : M.det = L.det * ‖c⁻¹‖ ^ 2 := by
    rw [det_eq, det_eq, h1, h2, norm_mul, norm_mul, Complex.norm_conj, mul_pow, mul_pow, sub_mul]
  exact (mul_pos (hdet p) (pow_pos (norm_pos_iff.2 (inv_ne_zero hc0)) 2)).trans_eq hM'.symm

/-- The Beltrami coefficients of a smooth family are smooth in the parameter and the point. -/
theorem exists_coefficient (hh : IsSurfaceFamily B h) (p₀ : S) :
    ∃ μ : P × ℂ → ℂ, ContDiffOn ℝ ∞ μ (B ×ˢ (chartAt ℂ p₀).target) ∧
      ∀ b ∈ B, ∀ z ∈ (chartAt ℂ p₀).target,
        MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z ∧ ‖μ (b, z)‖ < 1 ∧
        dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z) ≠ 0 ∧
        dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z) =
          μ (b, z) * dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z) := by
  obtain ⟨α, hα, hj⟩ := hh.exists_structure p₀
  have key : ∀ x ∈ B ×ˢ (chartAt ℂ p₀).target,
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h x.1 ∘ (chartAt ℂ p₀).symm) x.2 ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h x.1 ∘ (chartAt ℂ p₀).symm) x.2 : ℂ →L[ℝ] ℂ).det ∧
      conj (α x) - Complex.I ≠ 0 ∧
      dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h x.1 ∘ (chartAt ℂ p₀).symm) x.2) =
        (Complex.I - α x) / (conj (α x) - Complex.I) *
          dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h x.1 ∘ (chartAt ℂ p₀).symm) x.2) := fun x hx => by
    obtain ⟨h1, h2⟩ := det_mfderiv_comp_symm_pos (hh.det_pos x.1 hx.1) p₀ hx.2
    exact ⟨h1, h2, dbarMap_eq_of_map_eq h2 (hj x.1 hx.1 x.2 hx.2)⟩
  refine ⟨fun x => (Complex.I - α x) / (conj (α x) - Complex.I), ?_, fun b hb z hz => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (contDiffOn_const.sub hα).mul (((Complex.conjCLE.contDiff.comp_contDiffOn hα).sub
      contDiffOn_const).inv fun x hx => (key x hx).2.2.1)
  · obtain ⟨h1, h2, h3, h4⟩ := key (b, z) ⟨hb, hz⟩
    have hlt := norm_dbarMap_lt h2
    have hne := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
    refine ⟨h1, ?_, hne, h4⟩
    rw [h4, norm_mul] at hlt
    exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hne)).1 hlt

end IsSurfaceFamily

namespace IsSurfaceFamily

variable [RiemannSurface S] {R : ℝ → Type*} [∀ t, TopologicalSpace (R t)]
  [∀ t, ChartedSpace ℂ (R t)] {B : Set ℝ} {h : ∀ t, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R t}

/-- Near every point a smooth family of complex structures with a real parameter has a chart with
the parameter that is holomorphic for all the structures. -/
theorem exists_isFamilyChart (hh : IsSurfaceFamily B h) (hB : IsOpen B) {t₀ : ℝ} (ht₀ : t₀ ∈ B)
    (p₀ : S) :
    ∃ (J : Set ℝ) (V : Set S) (φ : ℝ → S → ℂ), t₀ ∈ J ∧ J ⊆ B ∧ p₀ ∈ V ∧
      SymFamily.IsFamilyChart J V φ ∧ ∀ t ∈ J, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
        (fun q : R t => φ t ((h t).symm q)) ((h t).symm ⁻¹' V) := by
  set φ₀ := chartAt ℂ p₀ with hφ₀
  have hp₀ : p₀ ∈ φ₀.source := mem_chart_source ℂ p₀
  obtain ⟨μ, hμ, hbel⟩ := hh.exists_coefficient p₀
  obtain ⟨e, he₀, hesub, hes, -, he⟩ := exists_isothermal (hB.prod φ₀.open_target) hμ
    (p₀ := (t₀, φ₀ p₀)) ⟨ht₀, φ₀.map_source hp₀⟩ (hbel t₀ ht₀ _ (φ₀.map_source hp₀)).2.1
  obtain ⟨J, V, hJ, hV, ht, hp, hsub⟩ := isOpen_prod_iff.1
    (((OpenPartialHomeomorph.refl ℝ).prod φ₀) ≫ₕ e).open_source t₀ p₀ ⟨⟨trivial, hp₀⟩, he₀⟩
  have hmem : ∀ t ∈ J, ∀ p ∈ V, p ∈ φ₀.source ∧ (t, φ₀ p) ∈ e.source := fun t ht p hp =>
    ⟨(hsub (mk_mem_prod ht hp)).1.2, (hsub (mk_mem_prod ht hp)).2⟩
  set f : ℝ → ℂ → ℂ := fun t z => (e (t, z)).2 with hf
  have hfd : ∀ t z, (t, z) ∈ e.source → DifferentiableAt ℝ (f t) z ∧
      dzMap (fderiv ℝ (f t) z) ≠ 0 ∧
      dbarMap (fderiv ℝ (f t) z) = μ (t, z) * dzMap (fderiv ℝ (f t) z) := fun t z hz => by
    have hd : DifferentiableAt ℝ (fun q => (e q).2) (t, z) :=
      ((hes.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hz)).snd
    have hD : HasFDerivAt (f t) ((fderiv ℝ (fun q => (e q).2) (t, z)).comp
        ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
      hd.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    obtain ⟨h1, h2⟩ := dz_dbar_of_eq (L := fderiv ℝ (f t) z) fun ζ => by
      rw [hD.fderiv]
      exact fderiv_zero_apply _ _ ζ
    obtain ⟨-, -, h3, h4⟩ := he _ hz
    exact ⟨hD.differentiableAt, h1 ▸ h3, by rw [h1, h2, h4]⟩
  refine ⟨J ∩ B, V, fun t p => f t (φ₀ p), ⟨ht, ht₀⟩, inter_subset_right, hp,
    ⟨hJ.inter hB, hV, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht p hp q hq hpq
    have h1 : e (t, φ₀ p) = e (t, φ₀ q) := Prod.ext
      ((he _ (hmem t ht.1 p hp).2).1.trans (he _ (hmem t ht.1 q hq).2).1.symm) hpq
    exact φ₀.injOn (hmem t ht.1 p hp).1 (hmem t ht.1 q hq).1 (congrArg Prod.snd
      (e.injOn (hmem t ht.1 p hp).2 (hmem t ht.1 q hq).2 h1))
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun x : ℝ × S => (x.1, φ₀ x.2)) ((J ∩ B) ×ˢ V) :=
      contMDiff_fst.contMDiffOn.prodMk_space ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
        contMDiff_snd.contMDiffOn fun x hx => (hmem x.1 hx.1.1 x.2 hx.2).1)
    exact contDiff_snd.contMDiff.comp_contMDiffOn (hes.contMDiffOn.comp h1
      fun x hx => (hmem x.1 hx.1.1 x.2 hx.2).2)
  · intro t ht p hp
    obtain ⟨hps, hpe⟩ := hmem t ht.1 p hp
    obtain ⟨hd, hz, hb⟩ := hfd t _ hpe
    obtain ⟨-, c, hc0, hc⟩ := mfderiv_chartAt_apply (p₀ := p₀) hps
    have hlt : ‖dbarMap (fderiv ℝ (f t) (φ₀ p))‖ < ‖dzMap (fderiv ℝ (f t) (φ₀ p))‖ := by
      rw [hb, norm_mul]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hz)
        (hbel t ht.2 _ (φ₀.map_source hps)).2.1
    have hv : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => f t (φ₀ p)) p v =
        fderiv ℝ (f t) (φ₀ p) (c * v) := fun v => by
      rw [← hc]
      exact mfderiv_eq_fderiv_comp_symm (p₀ := p₀) hps hd (Eventually.of_forall fun _ => rfl) v
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
    exact (mul_eq_zero.1 (eq_zero_of_add_conj_eq_zero hlt
      ((map_eq_dz_add_dbar _ _).symm.trans ((hv v).symm.trans hv0)))).resolve_left hc0
  · intro t ht q hq
    obtain ⟨p, rfl⟩ : ∃ p, h t p = q := (h t).surjective q
    have hinv : (h t).symm (h t p) = p := (h t).symm_apply_apply p
    have hpV : p ∈ V := hinv ▸ hq
    obtain ⟨hps, hpe⟩ := hmem t ht.1 p hpV
    obtain ⟨hd, hz, hb⟩ := hfd t _ hpe
    obtain ⟨hψ, hν, hLz, hL⟩ := hbel t ht.2 _ (φ₀.map_source hps)
    set ψ : ℂ → R t := h t ∘ φ₀.symm with hψdef
    have hψp : ψ (φ₀ p) = h t p := congrArg (h t) (φ₀.left_inv hps)
    set F : R t → ℂ := fun q => f t (φ₀ ((h t).symm q)) with hF
    have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (h t p) := by
      refine MDifferentiableAt.comp (g := fun p => f t (φ₀ p)) (f := (h t).symm) (h t p) ?_
        (((h t).symm.contMDiff _).mdifferentiableAt (by simp))
      rw [hinv]
      exact MDifferentiableAt.comp (g := f t) (f := φ₀) p hd.mdifferentiableAt
        (mfderiv_chartAt_apply (p₀ := p₀) hps).1
    refine (mdifferentiableAt_of_dbarMap hFd ?_).mdifferentiableWithinAt
    refine dbarMap_eq_zero_of_comp hν hL hb hLz fun ζ => ?_
    have hev : F ∘ ψ =ᶠ[𝓝 (φ₀ p)] f t := by
      filter_upwards [φ₀.open_target.mem_nhds (φ₀.map_source hps)] with w hw
      simp only [hF, hψdef, comp_apply, Diffeomorph.symm_apply_apply, φ₀.right_inv hw]
    have h1 := mfderiv_comp (φ₀ p) (by rw [hψp]; exact hFd) hψ
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have key : ∀ (a : R t) (_ : a = h t p) (u : ℂ),
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F a u) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (h t p) u := by
      rintro a rfl u
      rfl
    exact (ContinuousLinearMap.ext_iff.1 h1 ζ).trans (key _ hψp _)

omit [RiemannSurface S] in
/-- A chart with a parameter that is holomorphic for the structure of `R t` has a derivative on
`R t` that is multiplication by a non-zero number. -/
theorem exists_mfderiv_eq_mul {I : Set ℝ} {U : Set S} {φ : ℝ → S → ℂ}
    (hφ : SymFamily.IsFamilyChart I U φ) {t : ℝ} (ht : t ∈ I)
    (H : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun q : R t => φ t ((h t).symm q)) ((h t).symm ⁻¹' U))
    {p : S} (hp : p ∈ U) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : R t => φ t ((h t).symm q)) (h t p) ∧
      dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : R t => φ t ((h t).symm q)) (h t p)) ≠ 0 ∧
      dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : R t => φ t ((h t).symm q)) (h t p)) = 0 := by
  have hinv : (h t).symm (h t p) = p := (h t).symm_apply_apply p
  have hC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun q : R t => φ t ((h t).symm q)) (h t p) :=
    H.mdifferentiableAt ((hφ.isOpen_domain.preimage (h t).symm.continuous).mem_nhds
      (mem_preimage.2 (hinv.symm ▸ hp)))
  have hφp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) p :=
    ((hφ.contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨ht, hy⟩).contMDiffAt (hφ.isOpen_domain.mem_nhds hp)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t).symm (h t p) :=
    ((h t).symm.contMDiff _).mdifferentiableAt (by simp)
  set L : ℂ →L[ℝ] ℂ :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : R t => φ t ((h t).symm q)) (h t p) with hL
  have hI : L Complex.I = Complex.I * L 1 :=
    (congrArg L (mul_one Complex.I).symm).trans
      (HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hC (1 : ℂ))
  have hb : dbarMap L = 0 := by
    rw [dbarMap, hI, ← mul_assoc, Complex.I_mul_I]
    ring
  refine ⟨(show MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) ((h t).symm (h t p)) by
    rwa [hinv]).comp _ hs, fun hz => ?_, hb⟩
  have hev : φ t = (fun q : R t => φ t ((h t).symm q)) ∘ h t :=
    funext fun y => congrArg (φ t) ((h t).symm_apply_apply y).symm
  have hφ0 : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) p v) = 0 := fun v => by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) p
      (g := fun q : R t => φ t ((h t).symm q)) (f := h t)
      ((show MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) ((h t).symm (h t p)) by
        rwa [hinv]).comp _ hs) (((h t).contMDiff p).mdifferentiableAt (by simp))
    rw [← hev] at h1
    have h2 : ∀ w : ℂ, L w = 0 := fun w => by
      rw [map_eq_dz_add_dbar, hz, hb, zero_mul, zero_mul, add_zero]
    exact (ContinuousLinearMap.ext_iff.1 h1 v).trans (h2 _)
  exact one_ne_zero (α := ℂ) (hφ.injective_mfderiv t ht p hp ((hφ0 1).trans (hφ0 0).symm))

variable [Nonempty S]

/-- Two charts with a parameter that are holomorphic for the structures of the family change
holomorphically. -/
theorem isHolomorphicTransition {I I' : Set ℝ} {U U' : Set S} {φ φ' : ℝ → S → ℂ}
    (hφ : SymFamily.IsFamilyChart I U φ) (hφ' : SymFamily.IsFamilyChart I' U' φ')
    (H : ∀ t ∈ I, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun q : R t => φ t ((h t).symm q)) ((h t).symm ⁻¹' U))
    (H' : ∀ t ∈ I', MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun q : R t => φ' t ((h t).symm q)) ((h t).symm ⁻¹' U')) :
    hφ.IsHolomorphicTransition I' U' φ' := by
  intro t z hz
  have hopen : {w : ℂ | (t, w) ∈ hφ.transitionDomain I' U'} ∈ 𝓝 z :=
    ((hφ.isOpen_transitionDomain hφ').preimage (Continuous.prodMk_right t)).mem_nhds hz
  have hTd : DifferentiableAt ℝ (fun w => φ' t (hφ.inv t w)) z :=
    DifferentiableAt.comp (g := fun y : ℝ × ℂ => φ' y.1 (hφ.inv y.1 y.2)) z
      (((hφ.contDiffOn_transition hφ').differentiableOn (by simp)).differentiableAt
        ((hφ.isOpen_transitionDomain hφ').mem_nhds hz))
      ((differentiableAt_const t).prodMk differentiableAt_id)
  refine (differentiableAt_complex_of_dbarMap hTd ?_).differentiableWithinAt
  obtain ⟨hzt, hzs⟩ : (t, z) ∈ hφ.transitionDomain I' U' := hz
  rw [mem_preimage, hφ.symm_toFibred hzt] at hzs
  have ht : t ∈ I := hφ.mem_times hzt
  have ht' : t ∈ I' := hzs.1
  obtain ⟨p, hp, hp', hpz⟩ : ∃ p ∈ U, p ∈ U' ∧ φ t p = z :=
    ⟨hφ.inv t z, hφ.inv_mem hzt, hzs.2, hφ.apply_inv hzt⟩
  obtain ⟨hL, hLz, hLb⟩ := exists_mfderiv_eq_mul hφ ht (H t ht) hp
  obtain ⟨-, -, hMb⟩ := exists_mfderiv_eq_mul hφ' ht' (H' t ht') hp'
  refine dbarMap_eq_zero_of_comp (ν := 0) (by simp) (hLb.trans (zero_mul _).symm)
    (hMb.trans (zero_mul _).symm) hLz fun ζ => ?_
  set F : R t → ℂ := fun q => φ t ((h t).symm q) with hF
  have hinv : (h t).symm (h t p) = p := (h t).symm_apply_apply p
  have hFp : F (h t p) = z := (congrArg (φ t) hinv).trans hpz
  have hev : (fun q : R t => φ' t ((h t).symm q)) =ᶠ[𝓝 (h t p)]
      (fun w => φ' t (hφ.inv t w)) ∘ F := by
    filter_upwards [(hφ.isOpen_domain.preimage (h t).symm.continuous).mem_nhds
      (mem_preimage.2 (hinv.symm ▸ hp))] with q hq
    simp only [hF, comp_apply, hφ.inv_apply ht hq]
  have h1 := mfderiv_comp (h t p) (g := fun w => φ' t (hφ.inv t w)) (f := F)
    (by rw [hFp]; exact hTd.mdifferentiableAt) hL
  rw [← hev.mfderiv_eq, mfderiv_eq_fderiv, hFp] at h1
  exact ContinuousLinearMap.ext_iff.1 h1 ζ

/-- **Isothermal charts of a smooth family.**  On a closed surface finitely many charts with the
parameter, holomorphic for the structures of the family, cover the surface near every
parameter. -/
theorem exists_isComplexFamily [CompactSpace S] (hh : IsSurfaceFamily B h) (hB : IsOpen B) {t₀ : ℝ}
    (ht₀ : t₀ ∈ B) :
    ∃ (s : Finset S) (T : Set ℝ) (U : ↥s → Set S) (φ : ↥s → ℝ → S → ℂ), t₀ ∈ T ∧ T ⊆ B ∧
      SymFamily.IsComplexFamily T U φ ∧ ∀ t ∈ T, ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
        (fun q : R t => φ i t ((h t).symm q)) ((h t).symm ⁻¹' U i) := by
  choose J V φ ht hJB hp hφ hol using hh.exists_isFamilyChart hB ht₀
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun p => (hφ p).isOpen_domain)
    fun p _ => mem_iUnion.2 ⟨p, hp p⟩
  set T := B ∩ ⋂ p ∈ s, J p with hT
  have hTo : IsOpen T := hB.inter (isOpen_biInter_finset fun p _ => (hφ p).isOpen_times)
  have hTJ : ∀ i : ↥s, T ⊆ J i := fun i =>
    inter_subset_right.trans (biInter_subset_of_mem i.2)
  have hφT : ∀ i : ↥s, SymFamily.IsFamilyChart T (V i) (φ i) := fun i =>
    (hφ i).mono hTo (hφ i).isOpen_domain (hTJ i) Subset.rfl
  refine ⟨s, T, fun i => V i, fun i => φ i, ⟨ht₀, mem_iInter₂.2 fun p _ => ht p⟩,
    inter_subset_left, ⟨hφT, fun p => ?_, fun i j => ?_⟩, fun t htT i => hol i t (hTJ i htT)⟩
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hs (mem_univ p))
    exact ⟨⟨q, hq⟩, hpq⟩
  · exact isHolomorphicTransition (hφT i) (hφT j) (fun t htT => hol i t (hTJ i htT))
      fun t htT => hol j t (hTJ j htT)

end IsSurfaceFamily

end FurtherTheory.FloerNaturality
