/-
Parameters of solutions whose perturbation has a relation with the curvature of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.HessianRange
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.MeagreParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SliceCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SliceLipschitz
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SliceRelations

/-!
# Solutions with a relation of gradients

An equation depends on parameters, and its linearisation is Fredholm for fixed parameters.  Each of
its solutions has a connection over a closed slice, on which the gradient of a perturbation is a
linear function of the parameters.  For most parameters this gradient has neither of the two
relations with the curvature and another gradient: each relation is a system of infinitely many
scalar equations.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_isMeagre_of_isSpanned_or_isTied`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

section LocallyLipschitz

variable {α Z : Type*} [PseudoEMetricSpace α] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Products of locally Lipschitz functions. -/
private theorem locallyLipschitz_mul {f g : α → ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) : LocallyLipschitz fun x => f x * g x := by
  have h : ContDiff ℝ 1 fun z : ℝ × ℝ => z.1 * z.2 := contDiff_fst.mul contDiff_snd
  exact LocallyLipschitz.comp (fun _ => h.contDiffAt.exists_lipschitzOnWith) (hf.prodMk hg)

/-- Inner products of locally Lipschitz functions. -/
private theorem locallyLipschitz_inner {f g : α → Z} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) : LocallyLipschitz fun x => ⟪f x, g x⟫ := by
  have h : ContDiff ℝ 1 fun z : Z × Z => ⟪z.1, z.2⟫ := contDiff_fst.inner ℝ contDiff_snd
  exact LocallyLipschitz.comp (fun _ => h.contDiffAt.exists_lipschitzOnWith) (hf.prodMk hg)

end LocallyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable (R : SliceTerm F)

/-- The gradient is Lipschitz in the connection. -/
private theorem locallyLipschitz_gradientPair :
    LocallyLipschitz fun b : {A : SmoothSection F.forms // F.IsConnection A} =>
      R.gradientPair b.2 :=
  (LipschitzWith.of_dist_le_mul (K := R.majorant.bound) fun A B => by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact R.norm_gradientPair_sub_le_mul B.2 A.2).locallyLipschitz

/-- The Hessian is locally Lipschitz in the connection and in a factor. -/
private theorem locallyLipschitz_hessian (u : SmoothSection F.imaginaryPairs) :
    LocallyLipschitz fun z : ℝ × {A : SmoothSection F.forms // F.IsConnection A} =>
      (z.1 • R).hessian z.2.2 u := by
  rintro ⟨p, b⟩
  obtain ⟨C, hC⟩ := R.exists_norm_smul_hessian_sub_le u (|p| + 1)
  have h1 {x : ℝ × {A : SmoothSection F.forms // F.IsConnection A}}
      (hx : x ∈ Metric.ball (p, b) 1) : |x.1| ≤ |p| + 1 := by
    have h2 := (le_max_left _ _).trans (Metric.mem_ball.1 hx).le
    rw [Real.dist_eq] at h2
    linarith [abs_sub_abs_le_abs_sub x.1 p]
  refine ⟨C.toNNReal * 2, Metric.ball (p, b) 1, Metric.ball_mem_nhds _ one_pos,
    LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_⟩
  rw [dist_eq_norm]
  refine (hC z.2.2 x.2.2 (h1 hz) (h1 hx)).trans ?_
  have h2 : |x.1 - z.1| + ‖x.2.1 - z.2.1‖ ≤ 2 * dist x z := by
    rw [two_mul]
    exact add_le_add (le_max_left (dist x.1 z.1) (dist x.2 z.2))
      ((dist_eq_norm _ _).symm.trans_le (le_max_right (dist x.1 z.1) (dist x.2 z.2)))
  push_cast
  rw [mul_assoc]
  exact mul_le_mul (Real.le_coe_toNNReal C) h2 (by positivity) (NNReal.coe_nonneg _)

/-- The equations of the second relation. -/
private theorem locallyLipschitz_tied (u : SmoothSection F.imaginaryPairs) :
    LocallyLipschitz fun x : (ℝ × ℝ × ℝ) × {A : SmoothSection F.forms // F.IsConnection A} =>
      (((-x.1.1) • R).hessian x.2.2 u, x.1.2.1 * ⟪R.gradientPair x.2.2, u⟫ +
        x.1.2.2 * ⟪R.gradientPair x.2.2, ((-x.1.1) • R).hessian x.2.2 u⟫) := by
  have h1 : LocallyLipschitz
      fun x : (ℝ × ℝ × ℝ) × {A : SmoothSection F.forms // F.IsConnection A} => (-x.1.1, x.2) :=
    ((LipschitzWith.prod_fst.comp LipschitzWith.prod_fst).neg.prodMk
      LipschitzWith.prod_snd).locallyLipschitz
  have h2 : LocallyLipschitz
      fun x : (ℝ × ℝ × ℝ) × {A : SmoothSection F.forms // F.IsConnection A} => x.1.2 :=
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_fst).locallyLipschitz
  have h3 := (R.locallyLipschitz_hessian u).comp h1
  have h4 := (R.locallyLipschitz_gradientPair.comp LipschitzWith.prod_snd.locallyLipschitz).comp h1
  exact h3.prodMk ((locallyLipschitz_mul (LipschitzWith.prod_fst.locallyLipschitz.comp h2)
    (locallyLipschitz_inner h4 (.const u))).add (locallyLipschitz_mul
      (LipschitzWith.prod_snd.locallyLipschitz.comp h2) (locallyLipschitz_inner h4 h3)))

variable [T2Space N]

/-- The curvature is locally Lipschitz in the connection, if it is tested with a smooth pair. -/
private theorem locallyLipschitz_inner_starCurvature (u : SmoothSection F.imaginaryPairs) :
    LocallyLipschitz fun b : {A : SmoothSection F.forms // F.IsConnection A} =>
      ⟪u, formPair (QuaternionBundle.isConnection_starCurvature b.2)⟫ := by
  obtain ⟨C, hC⟩ := F.exists_abs_integral_starCurvature_sub_le
    (.mk F.forms _ (isConnection_snd u).1)
  intro b
  refine ⟨C * (3 + 2 * ‖b.1‖₊), Metric.ball b 1, Metric.ball_mem_nhds _ one_pos,
    LipschitzOnWith.of_dist_le_mul fun B hB A hA => ?_⟩
  have h1 {A : {A : SmoothSection F.forms // F.IsConnection A}} (hA : A ∈ Metric.ball b 1) :
      ‖A.1‖ ≤ 1 + ‖b.1‖ := by
    have h2 := (Metric.mem_ball.1 hA).le
    rw [Subtype.dist_eq, dist_eq_norm] at h2
    linarith [norm_sub_norm_le A.1 b.1]
  have hA' := QuaternionBundle.isConnection_starCurvature A.2
  have hB' := QuaternionBundle.isConnection_starCurvature B.2
  have h2 : formPair (F := F) hB' - formPair hA' = formPair (hB'.sub hA') :=
    DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (sub_zero 0) rfl))
  have h3 : ⟪u, formPair (hB'.sub hA')⟫ =
      ∫ x, ⟪F.starCurvature B.1 x - F.starCurvature A.1 x, (u x).1.snd⟫ ∂T.volume := by
    rw [inner_formPair]
    exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  rw [Real.dist_eq, ← inner_sub_right, h2, h3, Subtype.dist_eq, dist_eq_norm]
  refine (hC A.1 B.1 A.2 B.2).trans ?_
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [h1 hA, h1 hB])
    (norm_nonneg _)) C.2

/-- The equations of the first relation. -/
private theorem locallyLipschitz_spanned (u : SmoothSection F.imaginaryPairs) :
    LocallyLipschitz fun x : (ℝ × ℝ) × {A : SmoothSection F.forms // F.IsConnection A} =>
      (u, x.1.1 * ⟪u, formPair (QuaternionBundle.isConnection_starCurvature x.2.2)⟫ +
        x.1.2 * ⟪u, R.gradientPair x.2.2⟫) := by
  have h1 : LocallyLipschitz
      fun x : (ℝ × ℝ) × {A : SmoothSection F.forms // F.IsConnection A} => x.1 :=
    LipschitzWith.prod_fst.locallyLipschitz
  have h2 : LocallyLipschitz
      fun x : (ℝ × ℝ) × {A : SmoothSection F.forms // F.IsConnection A} => x.2 :=
    LipschitzWith.prod_snd.locallyLipschitz
  exact (LocallyLipschitz.const u).prodMk ((locallyLipschitz_mul
    (LipschitzWith.prod_fst.locallyLipschitz.comp h1)
      ((locallyLipschitz_inner_starCurvature u).comp h2)).add (locallyLipschitz_mul
        (LipschitzWith.prod_snd.locallyLipschitz.comp h1)
          (locallyLipschitz_inner (.const u) (R.locallyLipschitz_gradientPair.comp h2))))

variable [ConnectedSpace N]

/-- **Solutions with a relation** between the gradient of the perturbation, the curvature and the
gradient of `R` have meagre parameters, if the equation depends little on finitely many independent
directions of the gradient. -/
theorem exists_isMeagre_of_isSpanned_or_isTied (K : ℝ) {Λ P W X Y : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : (Λ × P) × X → Y} {L : (Λ × P) × X →L[ℝ] Y} {z₀ : (Λ × P) × X}
    (hG : HasStrictFDerivAt G L z₀) (hL : (L ∘L .inr ℝ (Λ × P) X).IsFredholm) {C₁ C₂ : ℝ≥0}
    {V : {A : SmoothSection F.forms // F.IsConnection A} → W →L[ℝ] SmoothSection F.imaginaryPairs}
    (hV : LipschitzWith C₁ V) {e₀ : {A : SmoothSection F.forms // F.IsConnection A}}
    {S : X → Set {A : SmoothSection F.forms // F.IsConnection A}} (he₀ : e₀ ∈ S z₀.2)
    (hS : ∀ x x' b b', b ∈ S x → b' ∈ S x' → dist b b' ≤ C₂ * ‖x - x'‖)
    {y : Λ × P → W} {y' : Λ × P →L[ℝ] W} (hy : HasStrictFDerivAt y y' z₀.1)
    (h : ∀ (m : ℕ) (b : Fin m → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hb : ∀ i, F.IsConnection (b i)),
      (∀ (c : Fin m → ℝ) (ξ : N → ℍ[ℝ]), F.IsTest ξ → F.covForm e₀.1 ξ = ∑ i, c i • b i → c = 0) →
        ∀ δ > 0, ∃ q : Fin m → P,
          (∀ j k, ⟪V e₀ (y' (0, q k)), formPair (hb j)⟫ = if j = k then 1 else 0) ∧
            ∀ k, ‖L ((0, q k), 0)‖ ≤ δ) :
    ∃ O ∈ 𝓝 z₀, IsMeagre ((fun z => z.1.2) '' {z ∈ O | G z = 0 ∧ ∃ b ∈ S z.2,
      ∃ Q : SliceTerm F, V b (y z.1) = Q.gradientPair b.2 ∧
        (R.IsSpanned K b.1 (Q.toFun b.1) ∨ R.IsTied K b.2 (Q.isConnection b.2))}) := by
  -- the first relation
  obtain ⟨O₁, hO₁, h1⟩ := exists_isMeagre_of_inner_eq hG hL hV he₀ hS hy (A := ℝ × ℝ)
    (T := fun u _ _ => u) (Q := fun u a b =>
      a.1 * ⟪u, formPair (QuaternionBundle.isConnection_starCurvature b.2)⟫ +
        a.2 * ⟪u, R.gradientPair b.2⟫) R.locallyLipschitz_spanned
    (K := Icc (-K) K ×ˢ Icc (-K) K) (isCompact_Icc.prod isCompact_Icc) fun _ _ n => by
      obtain ⟨b, hb, -, -, hb'⟩ := R.exists_hessian_eq_formPair e₀.2 (n + 1)
      exact ⟨n + 1, n.lt_succ_self, fun j => formPair (hb j), h _ b hb hb'⟩
  -- the second relation
  obtain ⟨O₂, hO₂, h2⟩ := exists_isMeagre_of_inner_eq hG hL hV he₀ hS hy (A := ℝ × ℝ × ℝ)
    (T := fun u a b => ((-a.1) • R).hessian b.2 u) (Q := fun u a b =>
      a.2.1 * ⟪R.gradientPair b.2, u⟫ + a.2.2 * ⟪R.gradientPair b.2, ((-a.1) • R).hessian b.2 u⟫)
    R.locallyLipschitz_tied (K := Icc (-K) K ×ˢ Icc (-K) K ×ˢ Icc (-K) K)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) fun a _ n => by
      obtain ⟨b, hb, u, hu, hb'⟩ := ((-a.1) • R).exists_hessian_eq_formPair e₀.2 (n + 1)
      exact ⟨n + 1, n.lt_succ_self, u, by simpa only [hu] using h _ b hb hb'⟩
  refine ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, (h1.union h2).mono ?_⟩
  rintro _ ⟨z, ⟨⟨hz1, hz2⟩, hz, b, hb, Q, hQ, ⟨p, q, hp, hq, h3⟩ | ⟨p, q, r, hp, hq, hr, h3⟩⟩, rfl⟩
  · refine .inl ⟨z, ⟨hz1, hz, (p, q), ⟨abs_le.1 hp, abs_le.1 hq⟩, b, hb, fun u => ?_⟩, rfl⟩
    have h4 : Q.gradientPair b.2 =
        p • formPair (QuaternionBundle.isConnection_starCurvature b.2) + q • R.gradientPair b.2 :=
      DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
        (by show (0 : ℍ[ℝ]) = p • 0 + q • 0; rw [smul_zero, smul_zero, add_zero]) (congrFun h3 x)))
    rw [hQ, h4, real_inner_comm, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  · refine .inr ⟨z, ⟨hz2, hz, (p, q, r), ⟨abs_le.1 hp, abs_le.1 hq, abs_le.1 hr⟩, b, hb,
      fun u => ?_⟩, rfl⟩
    rw [hQ]
    exact h3 u

end SliceTerm

end FurtherProofs.Orbifold
