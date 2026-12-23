import Canon.Lemmas.Links3.Proofs.Manifold.CoordinateForms
import Canon.Lemmas.Manifold.HodgeDecomposition.Star
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerHodgeStar
import Canon.Models.ConeMetric

/-!
# The Hodge star of a Kähler form

The proof of the Hodge-Riemann relations has a star operator for the standard form of `ℂ^d` and for
every Kähler form in charts.  In each degree it is the official Hodge star of the metric
`w (u, i v)` of the form `w`, up to a sign that depends on the degree alone.

## Main definitions

* `Published3.Links.KahlerHodgeStar.complexOrientation`: the orientation of `ℂ^d`.

## Main results

* `Published3.Links.KahlerHodgeStar.alternating_stdStar`: the star of the standard form.
* `Published3.Links.KahlerHodgeStar.alternating_starField`: the star of a Kähler form.
-/

open Module HodgeRiemann HodgeRiemann.Form
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Published3.Links.KahlerHodgeStar

open CoordinateForms

variable {d e k l : ℕ}

/-- The vectors of the real basis of `ℂ^d`. -/
theorem coordBasis_apply (a : Coord d) : coordBasis d a = coordVec a := by
  rw [coordBasis, Basis.coe_ofEquivFun]
  simp [coordEquiv]

/-- The alternating forms of a pullback along a linear map are the pullbacks. -/
theorem alternating_pullback (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (f : Form e)
    (v : Fin k → Fin d → ℂ) : alternating k (pullback g f) v = alternating k f (g ∘ v) := by
  have key : ∀ (w : ExteriorAlgebra ℝ (Coord e → ℝ)) (k : ℕ) (v : Fin k → Fin d → ℂ),
      ExteriorAlgebra.toForms (covector d) (ExteriorAlgebra.map (dualMap g) w) k v =
        ExteriorAlgebra.toForms (covector e) w k (g ∘ v) := by
    intro w
    have hc : ∀ {d : ℕ} (x : Coord d → ℝ) v, covector d x v = ∑ a, x a * coordFun a v :=
      fun {d} x v => by
        conv_lhs => rw [← Finset.univ_sum_single x]
        simp only [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_one (x a), ← smul_eq_mul, Pi.single_smul, map_smul, LinearMap.smul_apply,
          covector_single, smul_eq_mul, smul_eq_mul, mul_one]
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      intro k v
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul]
      cases k with
      | zero => simp [ExteriorAlgebra.toForms_one_zero]
      | succ k => simp [ExteriorAlgebra.toForms_one_succ]
    | add a a' ha ha' =>
      intro k v
      simp [ha k v, ha' k v]
    | ι_mul a m ha =>
      intro k v
      rw [map_mul, ExteriorAlgebra.map_apply_ι]
      cases k with
      | zero => simp [ExteriorAlgebra.toForms_ι_mul_zero]
      | succ k =>
        rw [ExteriorAlgebra.toForms_ι_mul_apply, ExteriorAlgebra.toForms_ι_mul_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [ha k, hc, sum_dualMap_mul, ← hc]
          rfl
  obtain ⟨x, rfl⟩ := (exteriorAlgEquiv e).surjective f
  rw [pullback_exteriorAlgEquiv]
  change ExteriorAlgebra.toForms _ ((exteriorAlgEquiv d).symm _) k v =
    ExteriorAlgebra.toForms _ ((exteriorAlgEquiv e).symm _) k (g ∘ v)
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, key]

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The official Hodge star on the vectors of a positive orthonormal frame with ordered indices. -/
theorem hodgeStar_apply_frame
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (x : M) {J : Type*} [LinearOrder J] [Fintype J]
    (i : Fin (finrank ℝ E) ≃o J) (B : Basis J ℝ (TangentSpace I x))
    (hB : ∀ a b, g.inner x (B a) (B b) = if a = b then 1 else 0)
    (ho : (B.reindex i.symm.toEquiv).orientation = o.toFun x)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    {S : Finset J} (hS : S.card = k) (hSc : Sᶜ.card = l) :
    Manifold.hodgeStar g o l α x (B ∘ Sᶜ.orderEmbOfFin hSc) =
      ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * α x (B ∘ S.orderEmbOfFin hS) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have hB' : Orthonormal ℝ B := orthonormal_iff_ite.mpr hB
  have hn : k + l = finrank ℝ E := by
    rw [← hS, ← hSc, Finset.card_add_card_compl, ← Fintype.card_congr i.toEquiv, Fintype.card_fin]
  let φ : J ≃o Fin (k + l) := i.symm.trans (Fin.castOrderIso hn.symm)
  let b := (B.toOrthonormalBasis hB').reindex φ.toEquiv
  have hb : ∀ a, b (φ a) = B a := fun a => by simp [b]
  have hvol : (o.toFun x).volumeForm (b ∘ Fin.cast hn.symm) = 1 := by
    have h : ((B.toOrthonormalBasis hB').reindex i.symm.toEquiv).toBasis.orientation =
        o.toFun x := by
      rw [OrthonormalBasis.reindex_toBasis, Basis.toBasis_toOrthonormalBasis]
      exact ho
    rw [Orientation.volumeForm_robust (o.toFun x) _ h, OrthonormalBasis.reindex_toBasis,
      Basis.toBasis_toOrthonormalBasis]
    refine Eq.trans ?_ (Basis.det_self (B.reindex i.symm.toEquiv))
    congr 1
    funext j
    simp [b, φ]
  have hc : (S.map φ.toEquiv.toEmbedding)ᶜ = Sᶜ.map φ.toEquiv.toEmbedding := by
    ext j
    obtain ⟨a, rfl⟩ := φ.surjective j
    simp
  have he : ∀ {q : ℕ} (T : Finset J) (hT : T.card = q)
      (hT' : (T.map φ.toEquiv.toEmbedding).card = q),
      b ∘ (T.map φ.toEquiv.toEmbedding).orderEmbOfFin hT' = B ∘ T.orderEmbOfFin hT := by
    intro q T hT hT'
    have h : φ ∘ T.orderEmbOfFin hT = (T.map φ.toEquiv.toEmbedding).orderEmbOfFin hT' :=
      Finset.orderEmbOfFin_unique hT' (fun j => by simp)
        (φ.strictMono.comp (T.orderEmbOfFin hT).strictMono)
    rw [← h]
    funext j
    exact hb _
  have h := Orientation.hodgeStar_apply_orderEmbOfFin (o.toFun x) hn b hvol
    (S := S.map φ.toEquiv.toEmbedding) (by simpa using hS) (by rw [hc]; simpa using hSc) (α x)
  have he' : ∀ (T : Finset (Fin (k + l))) (hT : T.card = l), T = Sᶜ.map φ.toEquiv.toEmbedding →
      b ∘ T.orderEmbOfFin hT = B ∘ Sᶜ.orderEmbOfFin hSc := by
    rintro _ hT rfl
    exact he _ _ _
  rw [he' _ _ hc, he S hS] at h
  have hs : FormCoeff.starSign (S.map φ.toEquiv.toEmbedding) =
      ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) := by
    rw [FormCoeff.starSign, FormCoeff.shuffleSign, hc, Finset.prod_map, Int.cast_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [FormCoeff.posSign, Coord.placeSign, Coord.placeSign, Finset.filter_map, Finset.card_map]
    congr 4
    ext c
    simp
  rw [← hs]
  exact h

end Frame

/-- The real coordinates of `ℂ^d`, numbered in their order. -/
def coordIndex (d : ℕ) : Fin (finrank ℝ (Fin d → ℂ)) ≃o Coord d :=
  Fintype.orderIsoFinOfCardEq _ (finrank_eq_card_basis (coordBasis d)).symm

/-- The orientation of `ℂ^d` in which `dx₁ ∧ dy₁ ∧ dx₂ ∧ dy₂ ∧ …` is positive. -/
def complexOrientation (d : ℕ) : Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) :=
  .ofModel _ ((coordBasis d).reindex (coordIndex d).symm.toEquiv).orientation

/-- The alternating form of degree zero of the unit. -/
theorem alternating_one (v : Fin 0 → Fin d → ℂ) : alternating 0 (1 : Form d) v = 1 := by
  have h : (exteriorAlgEquiv d).symm 1 = 1 := map_one _
  change ExteriorAlgebra.toForms (covector d) ((exteriorAlgEquiv d).symm 1) 0 v = 1
  rw [h, ExteriorAlgebra.toForms_one_zero]
  rfl

/-- The alternating form of a coordinate covector is the coordinate. -/
theorem alternating_coordForm (a : Coord d) (v : Fin 1 → Fin d → ℂ) :
    alternating 1 (coordForm a) v = coordFun a (v 0) := by
  have h := alternating_coordForm_mul 0 a 1 v
  simpa [alternating_one] using h

/-- The values of the wedge product of two coordinates. -/
theorem alternating_coordForm_mul_coordForm (a b : Coord d) (u v : Fin d → ℂ) :
    alternating 2 (coordForm a * coordForm b) ![u, v] =
      coordFun a u * coordFun b v - coordFun a v * coordFun b u := by
  rw [alternating_coordForm_mul, Fin.sum_univ_two, alternating_coordForm, alternating_coordForm]
  simp [Fin.removeNth]
  ring

/-- The metric of the standard form is the real part of the standard Hermitian product. -/
theorem alternating_standardForm (u v : Fin d → ℂ) :
    alternating 2 (standardForm d) ![u, Complex.I • v] = ∑ a, coordFun a u * coordFun a v := by
  rw [standardForm, map_sum, ContinuousAlternatingMap.sum_apply,
    ← Equiv.sum_comp (toLex : Fin d × Fin 2 ≃ Coord d), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alternating_coordForm_mul_coordForm, Fin.sum_univ_two]
  simp [coordFun]
  ring

/-- A star operator that a positive orthonormal frame of a metric carries to the star of the
standard form is the official Hodge star of the metric, up to the sign of the degree. -/
theorem alternating_of_frame {st : Form d →ₗ[ℝ] Form d}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z)} {z : Fin d → ℂ}
    (G : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ)) (hG : 0 < LinearMap.det G.toLinearMap)
    (hg : ∀ a b, g.inner z (G (coordVec a)) (G (coordVec b)) = if a = b then 1 else 0)
    (hst : ∀ f, pullback G.toLinearMap (st f) = stdStar d (pullback G.toLinearMap f))
    (hkl : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) :
    alternating l (st (f z)) = hodgeSign k •
      Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z := by
  let B : Basis (Coord d) ℝ (Fin d → ℂ) := (coordBasis d).map G
  have hBv : ∀ {q : ℕ} (t : Fin q → Coord d), B ∘ t = G ∘ coordVec ∘ t := fun t =>
    funext fun i => by simp [B, coordBasis_apply]
  have hBa : ∀ a, B a = G (coordVec a) := fun a => by simp [B, coordBasis_apply]
  have hB : ∀ a b, g.inner z (B a) (B b) = if a = b then 1 else 0 := fun a b => by
    rw [hBa, hBa, hg]
  have ho : (B.reindex (coordIndex d).symm.toEquiv).orientation =
      (complexOrientation d).toFun z := by
    have h : B.reindex (coordIndex d).symm.toEquiv =
        ((coordBasis d).reindex (coordIndex d).symm.toEquiv).map G :=
      Basis.eq_of_apply_eq fun i => by simp [B]
    rw [h]
    exact (Basis.orientation_comp_linearEquiv_eq_iff_det_pos _ _).mpr hG
  refine ExteriorAlgebra.ext_increasing B fun t => ?_
  have ht : (t : Finset (Coord d)).card = l := t.2
  have hc : ((t : Finset (Coord d))ᶜ).card = k := by
    rw [card_compl_coord, ht]
    omega
  have hcc : (((t : Finset (Coord d))ᶜ)ᶜ).card = l := by
    rw [compl_compl, ht]
  have hs : ∀ (S : Finset (Coord d)) (hS : S.card = l), S = t →
      B ∘ S.orderEmbOfFin hS = B ∘ Set.powersetCard.ofFinEmbEquiv.symm t := by
    rintro _ hS rfl
    rfl
  have h1 : Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z
      (B ∘ Set.powersetCard.ofFinEmbEquiv.symm t) =
        ((∏ a ∈ (t : Finset (Coord d))ᶜ, Coord.placeSign a (t : Finset (Coord d))ᶜᶜ : ℤ) : ℝ) *
          alternating k (f z) (B ∘ ((t : Finset (Coord d))ᶜ).orderEmbOfFin hc) :=
    (congrArg _ (hs _ hcc (compl_compl _)).symm).trans
      (hodgeStar_apply_frame g (complexOrientation d) z (coordIndex d) B hB ho
        (fun z => alternating k (f z)) hc hcc)
  have h2 : ∀ {q : ℕ} (f : Form d) (v : Fin q → Coord d), alternating q f (B ∘ v) =
      alternating q (pullback G.toLinearMap f) (coordVec ∘ v) := fun f v => by
    rw [alternating_pullback, hBv]
    rfl
  have h3 := alternating_apply_coordVec (pullback G.toLinearMap (f z))
    ⟨(t : Finset (Coord d))ᶜ, hc⟩
  have h4 := hodgeSign_mul_prod_placeSign (t : Finset (Coord d))ᶜ
  rw [hc] at h4
  refine Eq.trans ?_ (congrArg (hodgeSign k * ·) h1).symm
  rw [h2, h2, hst, alternating_apply_coordVec, stdStar_apply]
  refine Eq.trans ?_ (congrArg (fun x => hodgeSign k * (_ * x)) h3).symm
  linear_combination (hodgeSign k *
    ((∏ a ∈ (t : Finset (Coord d))ᶜ, Coord.placeSign a (t : Finset (Coord d))ᶜᶜ : ℤ) : ℝ) *
      pullback G.toLinearMap (f z) (t : Finset (Coord d))ᶜ) *
        neg_one_pow_mul_self (R := ℝ) (slice 0 (t : Finset (Coord d))ᶜ).card -
    ((-1) ^ (slice 0 (t : Finset (Coord d))ᶜ).card *
      pullback G.toLinearMap (f z) (t : Finset (Coord d))ᶜ) * h4

/-- The star operator of a form `w` at a point is the official Hodge star of its metric, up to the
sign of the degree. -/
theorem alternating_of_isStarAt {w : Form d} {st : Form d →ₗ[ℝ] Form d} (h : IsStarAt w st)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z)} {z : Fin d → ℂ}
    (hg : ∀ u v : Fin d → ℂ, g.inner z u v = alternating 2 w ![u, Complex.I • v])
    (hkl : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) :
    alternating l (st (f z)) = hodgeSign k •
      Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z := by
  obtain ⟨G, hw, hst⟩ := h
  refine alternating_of_frame (G.restrictScalars ℝ) ?_ (fun a b => ?_) hst hkl f
  · refine lt_of_lt_of_eq ?_ (det_restrictScalars_complex G.toLinearMap).symm
    exact Complex.normSq_pos.mpr G.isUnit_det'.ne_zero
  · have h1 : ![G (coordVec a), Complex.I • G (coordVec b)] =
        G.toLinearMap.restrictScalars ℝ ∘ ![coordVec a, Complex.I • coordVec b] := by
      funext i
      fin_cases i <;> simp
    refine (hg _ _).trans ?_
    change alternating 2 w ![G (coordVec a), Complex.I • G (coordVec b)] = _
    rw [h1, ← alternating_pullback, hw, alternating_standardForm]
    simp [coordFun_coordVec, eq_comm]

/-- A smooth field of forms of degree two that complex frames carry to the standard form has a
metric. -/
theorem exists_metric {w : (Fin d → ℂ) → Form d} (hw : ContDiff ℝ ∞ w)
    (hG : ∀ z, ∃ G : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
      pullback (G.toLinearMap.restrictScalars ℝ) (w z) = standardForm d) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      ∀ (z u v : Fin d → ℂ), g.inner z u v = alternating 2 (w z) ![u, Complex.I • v] := by
  choose G hG using hG
  have h0 : ∀ z u v, alternating 2 (w z) ![u, Complex.I • v] =
      ∑ a, coordFun a ((G z).symm u) * coordFun a ((G z).symm v) := fun z u v => by
    have h1 : ![u, Complex.I • v] = (G z).toLinearMap.restrictScalars ℝ ∘
        ![(G z).symm u, Complex.I • (G z).symm v] := by
      funext i
      fin_cases i <;> simp
    rw [h1, ← alternating_pullback, hG, alternating_standardForm]
  let ℓ (z : Fin d → ℂ) (a : Coord d) : (Fin d → ℂ) →L[ℝ] ℝ :=
    (coordFun a ∘ₗ (G z).symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let B (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    ∑ a, (ℓ z a).smulRight (ℓ z a)
  have hB : ∀ z u v, B z u v = alternating 2 (w z) ![u, Complex.I • v] := fun z u v => by
    rw [h0]
    simp [B, ℓ]
  refine ⟨ConeMetric.ofCoercive B ?_ ?_ ?_, hB⟩
  · refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
    simp only [hB]
    let L : Form d →ₗ[ℝ] ℝ :=
      { toFun := fun f => alternating 2 f ![u, Complex.I • v]
        map_add' := fun f f' => by simp
        map_smul' := fun c f => by simp }
    exact L.toContinuousLinearMap.contDiff.comp hw
  · intro z u v
    rw [hB, hB, h0, h0]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · intro z
    let L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
      ((G z).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    refine ⟨(‖L‖ ^ 2 + 1)⁻¹, by positivity, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := (G z).surjective v
    have hx : ‖x‖ ^ 2 ≤ B z (G z x) (G z x) := by
      have hs : B z (G z x) (G z x) = ∑ j, ‖x j‖ ^ 2 := by
        rw [hB, h0, ← Equiv.sum_comp (toLex : Fin d × Fin 2 ≃ Coord d), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [coordFun]
      rw [hs, ← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _),
        pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      exact fun j => Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ j))
    have hL : ‖G z x‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
    refine le_trans ?_ hx
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖x‖]

/-- **The flat star operators agree**: in the degree `k`, the star of the standard form of `ℂ^d` is
the official Hodge star of the flat metric, times `(-1) ^ (k (k + 1) / 2)`. -/
theorem alternating_stdStar (d : ℕ) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      (∀ z u v : Fin d → ℂ, g.inner z u v = ∑ a, coordFun a u * coordFun a v) ∧
      ∀ {k l : ℕ} (_ : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (stdStar d (f z)) = hodgeSign k •
          Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z := by
  have h : IsStarAt (standardForm d) (stdStar d) :=
    ⟨.refl ℂ _, AlgHom.congr_fun pullback_id _, fun f =>
      (AlgHom.congr_fun pullback_id _).trans
        (congrArg (stdStar d) (AlgHom.congr_fun pullback_id f).symm)⟩
  obtain ⟨g, hg⟩ := exists_metric (w := fun _ => standardForm d) contDiff_const fun _ =>
    ⟨.refl ℂ _, AlgHom.congr_fun pullback_id _⟩
  exact ⟨g, fun z u v => (hg z u v).trans (alternating_standardForm u v), fun hkl f z =>
    alternating_of_isStarAt h (hg z) hkl f⟩

/-- **The star operators of a Kähler form agree**: in every chart and in the degree `k`, the star of
a Kähler form is the official Hodge star of its metric, times `(-1) ^ (k (k + 1) / 2)`. -/
theorem alternating_starField {ι : Type} [Fintype ι] {X : ChartAtlas ι d}
    {w : ι → (Fin d → ℂ) → Form d} (hw : X.IsKahler w) (σ : ι) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      (∀ z u v : Fin d → ℂ, g.inner z u v = alternating 2 (w σ z) ![u, Complex.I • v]) ∧
      ∀ {k l : ℕ} (_ : k + l = 2 * d) (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ),
        alternating l (hw.starField.star σ z (f z)) = hodgeSign k •
          Manifold.hodgeStar g (complexOrientation d) l (fun z => alternating k (f z)) z := by
  obtain ⟨g, hg⟩ := exists_metric (hw.isGlobal.1 σ) fun z =>
    (hw.isStarAt σ z).imp fun _ h => h.1
  exact ⟨g, hg, fun hkl f z => alternating_of_isStarAt (hw.isStarAt σ z) (hg z) hkl f⟩

end Published3.Links.KahlerHodgeStar
