/-
Along a link the coefficients are smooth up to a term that vanishes at the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.ModelledFields
import Canon.Lemmas.Gauge.NahmPole.SamePole
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugePole
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.ScaledSmooth

/-!
# Comparison with an iterated-edge operator with smooth coefficients

At fields with the Nahm pole condition modified along a link the linearised operator `y L` is
elliptic in the iterated-edge calculus, but its coefficient of order zero need not be differentiable
at the faces.  It is the sum of such an operator with smooth coefficients, namely `y L` at other
fields with the same condition, and of a term of order zero that vanishes at the boundary.

## Main result

* `KapustinWitten.exists_smooth_comparison_of_isKnotPole`: the comparison of the operators.
-/

open Set ComparisonTheorems.IteratedEdge FurtherTheorems.NahmPole FurtherNotions.NahmPole
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {t : Fin 3 → Matrix n n ℂ}

/-- A model knot solution, times `y`, is smooth on the blow-up along the axis. -/
theorem scaledExtends_of_isModelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {H : Matrix n n ℂ} {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ}
    (h : IsModelKnotSolution G t H A₀ Φ₀) :
    ScaledExtends knotBlowDown (knotBlowUp ψ) A₀ ∧
      ScaledExtends knotBlowDown (knotBlowUp ψ) Φ₀ := by
  obtain ⟨a, f, haf, h⟩ := exists_contDiffAt_scaled_modelKnotSolution hG h.1.1 h.1.2 h
  have hdir : ∀ q ∈ knotBlowUp ψ, 0 < knotBlowDown q 3 →
      (axisDist (knotBlowDown q))⁻¹ • Fin.tail (knotBlowDown q) = q.2.2 := fun q hq hy => by
    have hR : q.2.1 ≠ 0 := fun h => hy.ne' (by simp [knotBlowDown, h])
    have hd : axisDist (knotBlowDown q) = q.2.1 := by
      rw [axisDist, ← Real.sqrt_sq hq.1]
      congr 1
      have := hq.2.1
      rw [Fin.sum_univ_three] at this
      simp only [knotBlowDown, Matrix.cons_val]
      linear_combination q.2.1 ^ 2 * this
    rw [hd, KnotElliptic.tail_knotBlowDown, inv_smul_smul₀ hR]
  exact ⟨⟨fun q => a q.2.2, fun q hq => ((haf _ hq.2.1 hq.2.2.1).1.comp q
      contDiff_snd.snd.contDiffAt).contDiffWithinAt, fun q hq hy => by
        rw [(h _ hy).1, hdir q hq hy]⟩,
    ⟨fun q => f q.2.2, fun q hq => ((haf _ hq.2.1 hq.2.2.1).2.comp q
      contDiff_snd.snd.contDiffAt).contDiffWithinAt, fun q hq hy => by
        rw [(h _ hy).2, hdir q hq hy]⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} {j : P.ι}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W}

/-- Fields modelled on `(A₀, Φ₀)` differ by `O(y^(ε-1))` from the model moved to their gauge. -/
theorem exists_modelFields_of_isModelledBy (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ}
    {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ} (hF : IsModelledBy g o F ψ j e ε A₀ Φ₀)
    (hm : ∀ z : Coord, 0 < z 3 → ∀ μ, A₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Φ₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ A₁ Φ₁ : Coord → Fin 4 → Matrix n n ℂ,
      (∀ z ∈ domain ψ, 0 < z 3 → ∀ μ, A₁ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
        Φ₁ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : E → Coord} {S : Set E},
        ContDiff ℝ ∞ β → MapsTo β S (domain ψ) → ScaledExtends β S A₀ ∧ ScaledExtends β S Φ₀ →
          ScaledExtends β S A₁ ∧ ScaledExtends β S Φ₁) ∧
      ∀ S, IsCompact S → S ⊆ domain ψ → ∃ C : ℝ, ∀ z ∈ S, 0 < z 3 → ∀ μ,
        ‖A₁ z μ - F.connectionIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1) ∧
          ‖Φ₁ z μ - F.higgsIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1) := by
  obtain ⟨-, ⟨he, -⟩, u, v, C, ⟨hu, hv, huv⟩, hbound⟩ := hF
  refine ⟨modelConnection u v A₀, modelHiggs u v e Φ₀, fun z hz hy =>
    modelFields_mem hG hv huv e hm hz hy, fun hβ hβS h =>
      ScaledExtends.modelFields hβ hβS hu hv he h.1 h.2, fun S hS hSd => ?_⟩
  obtain ⟨Bu, hBu⟩ := hS.exists_bound_of_continuousOn (hu.continuousOn.mono hSd)
  obtain ⟨Bv, hBv⟩ := hS.exists_bound_of_continuousOn (hv.continuousOn.mono hSd)
  refine ⟨|Bu| * |C| * |Bv|, fun z hz hy μ => ?_⟩
  have h1 := (huv z (hSd hz)).2.2.1
  have key : ∀ {a a₁ r : Matrix n n ℂ}, ‖r‖ ≤ C * z 3 ^ (ε - 1) → a₁ - a = -(u z * r * v z) →
      ‖a₁ - a‖ ≤ |Bu| * |C| * |Bv| * z 3 ^ (ε - 1) := by
    intro a a₁ r hr h
    have h3 := Real.rpow_nonneg hy.le (ε - 1)
    rw [h, norm_neg]
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul ((hBu z hz).trans (le_abs_self _)) (hr.trans (mul_le_mul_of_nonneg_right
        (le_abs_self C) h3)) (norm_nonneg _) (abs_nonneg _)))
      ((hBv z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity)).trans
        (le_of_eq (by ring)))
  refine ⟨key (hbound z (hSd hz) hy μ).1 ?_, key (hbound z (hSd hz) hy μ).2 ?_⟩
  · have hd : u z * fderiv ℝ v z (Pi.single μ 1) + fderiv ℝ u z (Pi.single μ 1) * v z = 0 := by
      have hn := (isOpen_domain_inter_pos ψ).mem_nhds ⟨hSd hz, hy⟩
      have hd : domain ψ ∈ nhds z := Filter.mem_of_superset hn inter_subset_left
      have h2 : HasFDerivAt (u * v) (0 : Coord →L[ℝ] Matrix n n ℂ) z :=
        (hasFDerivAt_const (1 : Matrix n n ℂ) z).congr_of_eventuallyEq
          (Filter.eventually_of_mem hd fun x hx => (huv x hx).2.2.1)
      exact DFunLike.congr_fun ((((hu.contDiffAt hd).differentiableAt (by simp)).hasFDerivAt.mul'
        ((hv.contDiffAt hd).differentiableAt (by simp)).hasFDerivAt).unique h2) (Pi.single μ 1)
    rw [eq_neg_iff_add_eq_zero, show modelConnection u v A₀ z μ =
      u z * A₀ z μ * v z + u z * fderiv ℝ v z (Pi.single μ 1) from rfl]
    calc _ = (u z * v z) * F.connectionIn ψ j z μ * (u z * v z) - F.connectionIn ψ j z μ +
          ((u z * v z) * fderiv ℝ u z (Pi.single μ 1) * v z +
            u z * fderiv ℝ v z (Pi.single μ 1)) := by noncomm_ring
      _ = 0 := by rw [h1, one_mul, one_mul, mul_one, sub_self, zero_add, add_comm, hd]
  · rw [mul_sub, sub_mul, neg_sub, modelHiggs]
    refine congrArg (u z * _ * v z - ·) ?_
    rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

/-- **Along a link `y L` has smooth coefficients up to a term that vanishes at the boundary.**  For
fields `F` on a compact manifold with the Nahm pole condition modified along a link there are fields
`F₁` with the same condition at which `y L` is elliptic in the iterated-edge calculus with all
coefficients smooth up to the faces, such that `y L` at `F` is `y L` at `F₁` plus a term of order
zero that is continuous up to `y = 0` and vanishes there.  Both operators have the same indicial
roots and elliptic weights. -/
theorem exists_smooth_comparison_of_isKnotPole [CompactSpace W] [T2Space W]
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) {k : ℕ} {K : Fin k → Set W} (hK : IsBoundaryLink K)
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ}
    (hpole : IsKnotPole g o t K d H F) :
    ∃ F₁ : Fields P, IsKnotPole g o t K d H F₁ ∧
      IsEllipticIteratedEdge P o (⋃ j, K j) (scaledLinearization g F₁) ∞ ∧
      (∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        ∃ c : Coord → fieldValues G →L[ℝ] equationValues G, ContinuousOn c (domain φ) ∧
          (∀ z ∈ domain φ, z 3 = 0 → c z = 0) ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → scaledLinearization g F φ i u z =
            scaledLinearization g F₁ φ i u z + c z (u z)) ∧
      (∀ x lam, IsIndicialRoot P o (scaledLinearization g F) x lam ↔
        IsIndicialRoot P o (scaledLinearization g F₁) x lam) ∧
      ∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam ↔
        IsEllipticWeight P o (scaledLinearization g F₁) lam := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  have hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX Y hY =>
    Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed (hspan X hX) (hspan Y hY))
  have hKc : IsClosed (⋃ j, K j) := isClosed_iUnion_of_finite fun j => (hK.2 j).1
  obtain ⟨⟨ht, -⟩, ε, hε, hoff, hon⟩ := id hpole
  -- charts that straighten one component and miss the others straighten the link
  have hstr : ∀ {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {j},
      IsStraightAlong ψ (K j) → (∀ l, l ≠ j → Disjoint ψ.source (K l)) →
        IsStraightAlong ψ (⋃ j, K j) := fun hψ hdis y hy => by
    rw [← hψ y hy, mem_iUnion]
    exact ⟨fun ⟨l, hl⟩ => by_contra fun h => disjoint_left.1 (hdis l fun e => h (e ▸ hl)) hy hl,
      fun h => ⟨_, h⟩⟩
  obtain ⟨F₁, hclose, hext⟩ := exists_extendsNear (Inv := IsClose ε F) hspan hKc (IsClose.refl ε F)
    fun x hx => by
      obtain ⟨ψ, j, e, A₀, Φ₀, hxψ, hM, hm, hpos, hsm⟩ : ∃ ψ j e A₀ Φ₀, x ∈ ψ.source ∧
          IsModelledBy g o F ψ j e ε A₀ Φ₀ ∧
          (∀ z : Coord, 0 < z 3 → ∀ μ, A₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
            Φ₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
          (ScaledExtends id (domain ψ ∩ {z | 0 < z 3}) A₀ ∧
            ScaledExtends id (domain ψ ∩ {z | 0 < z 3}) Φ₀) ∧
          (x ∉ ⋃ j, K j ∧ ScaledExtends id (domain ψ) A₀ ∧ ScaledExtends id (domain ψ) Φ₀ ∨
            IsStraightAlong ψ (⋃ j, K j) ∧ ScaledExtends knotBlowDown (knotBlowUp ψ) A₀ ∧
              ScaledExtends knotBlowDown (knotBlowUp ψ) Φ₀) := by
        by_cases hxK : x ∈ ⋃ j, K j
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hxK
          obtain ⟨ψ, j, e, A₀, Φ₀, hxψ, hs, hdis, -, -, hmod, hM⟩ := hon l x hl
          have h3 := (contDiff_apply (n := ∞) ℝ ℝ (3 : Fin 4)).contDiffOn
            (s := domain ψ ∩ {z | 0 < z 3})
          exact ⟨ψ, j, e, A₀, Φ₀, hxψ, hM, fun z hz => (hmod.2.2.2.1 z hz).1,
            ⟨⟨_, h3.smul (hmod.2.1.mono inter_subset_right), fun _ _ _ => rfl⟩,
              _, h3.smul (hmod.2.2.1.mono inter_subset_right), fun _ _ _ => rfl⟩,
            .inr ⟨hstr hs hdis, scaledExtends_of_isModelKnotSolution hG hmod⟩⟩
        · obtain ⟨ψ, j, e, hxψ, hM⟩ := hoff x hx hxK
          exact ⟨ψ, j, e, _, _, hxψ, hM, fun z _ => pole_mem (fun a =>
            Submodule.subset_span (ht.1 a)) z, ScaledExtends.pole t _,
              .inl ⟨hxK, ScaledExtends.pole t _⟩⟩
      obtain ⟨A₁, Φ₁, hval, hmodel, hbound⟩ := exists_modelFields_of_isModelledBy hG hM hm
      exact ⟨ψ, j, A₁, Φ₁, ⟨hxψ, hM.1.1.1, hM.1.2.2⟩, hval,
        hmodel contDiff_id (fun z hz => hz.1) hpos,
        hsm.imp (fun h => ⟨h.1, hmodel contDiff_id (mapsTo_id _) h.2⟩) fun h => ⟨h.1,
          hmodel KnotElliptic.contDiff_knotBlowDown (fun q hq => hq.2.2.2) h.2⟩,
        fun F' F'' χ hχ hs hb hF' => hb.isClose hM.1.1.1 hM.1.2.2 hχ hs hbound hF'⟩
  refine ⟨F₁, isKnotPole_of_isClose hpole hclose hε, isEllipticIteratedEdge_of_extension le_rfl hlie
    hKc (fun x hx => ?_) (fun φ hφ i hi hdis => hasExtension_of_extendsNear (𝒮 := .plain W) hφ.1 hi
      fun p hp hb => (hext p hb).1 (disjoint_left.1 hdis hp)) fun φ hφ i hi hs =>
        hasExtension_of_extendsNear (𝒮 := .blowUp (⋃ j, K j)) ⟨hφ.1, hs⟩ hi fun p _ hb =>
          (hext p hb).2, scaledLinearization_comparison hlie hε hclose⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hx
  obtain ⟨ψ, j, e, A₀, Φ₀, hxψ, hs, hdis, -, -, -, hM⟩ := hon l x hl
  exact ⟨ψ, hM.1.1, hxψ, ⟨j, hM.1.2.2⟩, hstr hs hdis⟩

end KapustinWitten

end
