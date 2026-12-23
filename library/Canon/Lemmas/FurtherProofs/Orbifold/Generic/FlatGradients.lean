/-
Generic series of slice terms do not have closed gradients at flat connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.FlatCoordinates
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GradientMap
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.HessianRange
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.MeagreParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.FlatForms

/-!
# Gradients at flat connections

The series of slice terms over a closed orbifold of dimension three are given by summable sequences.
Let the sequence depend on parameters.  For generic parameters the gradient is not closed at any
flat connection, if the terms detect coclosed forms and no flat connection has parallel sections.
This holds for all values of finitely many further parameters at once.

The flat connections are determined by finitely many coordinates, up to gauge transformations, while
a closed gradient satisfies infinitely many independent equations: it is orthogonal to the values of
the extended Hessian.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_finset_isCritical`: all critical connections are near
  finitely many of them, up to gauge transformations.
* `FurtherProofs.Orbifold.SliceTerm.exists_isGδ_forall_covExtDeriv_ne_zero`: gradients at flat
  connections.
-/

open scoped Manifold Quaternion NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube (SumSpace)

/-- Linear maps between spaces of finite dimension are Fredholm operators. -/
private theorem isFredholm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (u : X →L[ℝ] Y) : u.IsFredholm :=
  .of_isQuasiInverse (v := 0) ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.2
    .of_isNoetherian_dom, LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.2
      .of_isNoetherian_dom⟩

/-- Vectors which are dual to independent functionals. -/
private theorem exists_dual {P Z : Type*} [AddCommGroup P] [Module ℝ P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (V : P →ₗ[ℝ] Z) {m : ℕ} (t : Fin m → Z)
    (h : ∀ c : Fin m → ℝ, (∀ q, ⟪V q, ∑ j, c j • t j⟫ = 0) → c = 0) :
    ∃ q : Fin m → P, ∀ j k, ⟪V (q k), t j⟫ = if j = k then 1 else 0 := by
  let Φ : P →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun j => (innerₗ Z (t j)) ∘ₗ V
  have hΦ (q : P) (j : Fin m) : Φ q j = ⟪V q, t j⟫ := real_inner_comm _ _
  have h1 : LinearMap.range Φ = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    refine fun v hv => WithLp.ofLp_injective 2 (h v fun q => ?_)
    have h2 := (Submodule.mem_orthogonal _ _).1 hv (Φ q) (LinearMap.mem_range_self Φ q)
    rw [inner_sum, ← h2, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [real_inner_smul_right, hΦ]
      rfl
  choose q hq using LinearMap.range_eq_top.1 h1
  refine ⟨fun k => q (EuclideanSpace.single k 1), fun j k => ?_⟩
  rw [← hΦ, hq, PiLp.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Closed gradients remain closed under gauge transformations. -/
private theorem covExtDeriv_toFun_gaugeTransform (Q : SliceTerm F) (hA : F.IsConnection A)
    (h : ∀ x i, F.covExtDeriv A (Q.toFun A) (i + 1) (i + 2) x = 0) {g : N → ℍ[ℝ]}
    (hg : g ∈ F.gaugeGroup) (x : N) (i : Fin 3) : F.covExtDeriv (F.gaugeTransform g A)
      (Q.toFun (F.gaugeTransform g A)) (i + 1) (i + 2) x = 0 := by
  have h1 : Q.toFun (F.gaugeTransform g A) =
      InstantonKnot.QuaternionBundle.conjForm g (Q.toFun A) :=
    funext fun x => PiLp.ext fun i => Q.toFun_gaugeTransform hA hg x i
  rw [h1, QuaternionBundle.covExtDeriv_gaugeTransform ((Q.isConnection hA).1.isDiffAt x)
    (hg.1.isSmoothAt x) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg x), h, mul_zero, zero_mul]

variable [CompactSpace N]

/-- The extended Hessian without a perturbation. -/
private theorem hessian_zero (hA : F.IsConnection A) (u : SmoothSection F.imaginaryPairs) :
    (0 : SliceTerm F).hessian hA u = F.hessian hA.1 u :=
  DFunLike.ext _ _ fun _ => Subtype.ext (add_zero _)

/-- The extended Hessian of a fixed pair is Lipschitz in the connection. -/
private theorem locallyLipschitz_hessian (u : SmoothSection F.imaginaryPairs) : LocallyLipschitz
    fun b : {A : SmoothSection F.forms // F.IsConnection A} => F.hessian b.2.1 u := by
  obtain ⟨C, hC⟩ := (0 : SliceTerm F).exists_norm_smul_hessian_sub_le u 0
  have h0 (b : {A : SmoothSection F.forms // F.IsConnection A}) :
      ((0 : ℝ) • (0 : SliceTerm F)).hessian b.2 u = F.hessian b.2.1 u := by
    have h : ((0 : ℝ) • (0 : SliceTerm F)).hessianTerm b.2 u = 0 := DFunLike.ext _ _ fun x =>
      Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero (0 : ℝ))))
    exact (congrArg (F.hessian b.2.1 u + ·) h).trans (add_zero _)
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun A B => ?_).locallyLipschitz
  have h1 := hC B.2 A.2 (p := 0) (q := 0) (by simp) (by simp)
  rw [h0, h0, sub_self, abs_zero, zero_add] at h1
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))

variable [T2Space N]

/-- Closed gradients are in the kernel of the extended Hessian. -/
private theorem hessian_gradientPair (Q : SliceTerm F) (hA : F.IsConnection A)
    (h : ∀ x i, F.covExtDeriv A (Q.toFun A) (i + 1) (i + 2) x = 0) :
    F.hessian hA.1 (Q.gradientPair hA) = 0 := by
  rw [← hessian_zero hA]
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_
    (PiLp.ext fun i => ?_)))
  · exact ((0 : SliceTerm F).hessian_formPair_fst hA (Q.isConnection hA) x).trans
      (Q.divergence_toFun hA x)
  · refine ((0 : SliceTerm F).hessian_formPair_snd hA (Q.isConnection hA) x i).trans ?_
    rw [h, zero_add]
    rfl

variable [ConnectedSpace N]

/-- **Finitely many critical connections** are near all others, up to gauge transformations. -/
theorem SliceTerm.exists_finset_isCritical (S : SliceTerm F) {ε : {C // S.IsCritical C} → ℝ}
    (hε : ∀ C, 0 < ε C) : ∃ t : Finset {C // S.IsCritical C}, ∀ A, S.IsCritical A →
      ∃ C ∈ t, ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g A x - C.1 x‖ ≤ ε C := by
  by_contra! h
  choose A hA h using h
  obtain ⟨X, hX, hlim⟩ := S.exists_isCritical (l := .of atTop) (fun t => (hA t).1)
    fun δ hδ => .of_forall fun t x => by
      rw [(S.isCritical_iff.1 (hA t)).2, norm_zero]
      exact hδ.le
  obtain ⟨t, ⟨g, hg, h1⟩, h2⟩ := ((hlim (ε ⟨X, hX⟩) (hε _)).and
    (Ultrafilter.of_le _ (eventually_ge_atTop {⟨X, hX⟩}))).exists
  obtain ⟨x, hx⟩ := h t _ (Finset.singleton_subset_iff.1 h2) g hg
  exact (h1 x).not_gt hx

variable {P : ℕ → SliceTerm F} (hP : SliceTerm.Detects (range P))
  (hirr : ∀ A, (0 : SliceTerm F).IsCritical A → ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) →
    F.covForm A f = 0 → f = 0)

include hP hirr

/-- **Independent tests** for the series of slice terms at a flat connection. -/
private theorem exists_tests (hA : (0 : SliceTerm F).IsCritical A) {Q : Type*} [AddCommGroup Q]
    [Module ℝ Q] (V : Q →ₗ[ℝ] SmoothSection F.imaginaryPairs)
    (hV : ∀ k, (P k).gradientPair hA.1 ∈ LinearMap.range V) (m : ℕ) :
    ∃ (u : Fin m → SmoothSection F.imaginaryPairs) (q : Fin m → Q),
      ∀ j k, ⟪V (q k), F.hessian hA.1.1 (u j)⟫ = if j = k then 1 else 0 := by
  obtain ⟨b, hb, u, hu, h⟩ := (0 : SliceTerm F).exists_hessian_eq_formPair hA.1 m
  refine ⟨u, exists_dual V _ fun c hc => ?_⟩
  set w := ∑ j, c j • u j
  have hw : F.hessian hA.1.1 w = ∑ j, c j • formPair (hb j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← hessian_zero hA.1, hu]
  have hξ := (QuaternionBundle.isSmooth_imaginaryPairs.1 w.isSmooth).1
  obtain ⟨d, hd, hd0, hdw⟩ := QuaternionBundle.exists_eq_covExtDeriv hA.1 (funext fun x =>
    PiLp.ext fun i => hA.curvature_eq_zero _ _ x) (isConnection_snd w)
  have h1 (x : N) : (F.hessian hA.1.1 w x).1.snd = d x - F.covForm A (fun y => (w y).1.fst) x :=
    PiLp.ext fun i => by
      rw [QuaternionBundle.hessian_snd, PiLp.sub_apply, hdw]
  have h2 : d = 0 := hP A hA.1 (fun f hf h => hirr A hA f hf.isSmooth hf.re_eq_zero h) d hd
    (congrFun hd0) <| by
      rintro _ ⟨k, rfl⟩
      obtain ⟨q, hq⟩ := hV k
      have h2 : ⟪V q, F.hessian hA.1.1 w⟫ = 0 := by
        refine Eq.trans (congrArg _ ?_) (hc q)
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      rw [hq, SliceTerm.inner_gradientPair] at h2
      simp only [h1, inner_sub_right] at h2
      rwa [integral_sub ((P k).integrable_inner hA.1 hd) ((P k).integrable_inner hA.1
        (hA.1.covForm hξ fun x => (w x).2.1)), (P k).integral_inner_covForm hA.1 hξ, sub_zero] at h2
  refine h c _ (QuaternionBundle.IsTest.smul ⟨hξ, .of_compactSpace _, fun x => (w x).2.1⟩ (-1))
    (funext fun x => ?_)
  have h3 := h1 x
  rw [h2, hw, SmoothSection.snd_sum, Pi.zero_apply, zero_sub] at h3
  rw [QuaternionBundle.covForm_smul _ hξ, Finset.sum_apply, Pi.smul_apply, neg_one_smul, ← h3]
  rfl

variable {Λ Q : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [SecondCountableTopology Q] {U : Set Λ}
  {p : Λ → SumSpace} {c : Λ → ℝ} (hp : ∀ l ∈ U, ContDiffAt ℝ 1 p l)
  (hc : ∀ l ∈ U, ContDiffAt ℝ 1 c l) (hc0 : ∀ l ∈ U, c l ≠ 0) {ι : Q →L[ℝ] SumSpace}

include hp hc hc0

/-- Generic parameters for the flat connections with given coordinates. -/
private theorem exists_isGδ_of_coordinates {D : ℝ≥0}
    {V : {A : SmoothSection F.forms // F.IsConnection A} →
      SumSpace →L[ℝ] SmoothSection F.imaginaryPairs} (hVD : LipschitzWith D V)
    (hV : ∀ A k, (P k).gradientPair A.2 ∈ LinearMap.range (V A ∘L ι).toLinearMap) {m : ℕ}
    {S : Set (SmoothSection F.forms)} {k : SmoothSection F.forms → ℝ × EuclideanSpace ℝ (Fin m)}
    {L : ℝ≥0} (hS : ∀ b ∈ S, (0 : SliceTerm F).IsCritical b)
    (hk : ∀ b ∈ S, ∀ b' ∈ S, ‖b - b'‖ ≤ L * ‖k b - k b'‖) :
    ∃ G : Set Q, IsGδ G ∧ Dense G ∧ ∀ q ∈ G, ∀ l ∈ U,
      ∀ b : {A : SmoothSection F.forms // F.IsConnection A}, b.1 ∈ S → ∃ u,
        ⟪V b (p l + c l • ι q), F.hessian b.2.1 u⟫ ≠ 0 := by
  let B : Set ((Λ × Q) × (ℝ × EuclideanSpace ℝ (Fin m))) :=
    {z | z.1.1 ∈ U ∧ ∃ b : {A : SmoothSection F.forms // F.IsConnection A}, b.1 ∈ S ∧ k b.1 = z.2 ∧
      ∀ u, ⟪V b (p z.1.1 + c z.1.1 • ι z.1.2), F.hessian b.2.1 u⟫ = 0}
  have key (z) (hz : z ∈ B) : ∃ M ∈ 𝓝 z, IsMeagre ((fun z => z.1.2) '' (M ∩ B)) := by
    obtain ⟨⟨l₀, q₀⟩, x₀⟩ := z
    obtain ⟨hl, e₀, he₀, rfl, -⟩ := hz
    have hp' := (hp l₀ hl).hasStrictFDerivAt one_ne_zero
    have hc' := (hc l₀ hl).hasStrictFDerivAt one_ne_zero
    have hy : HasStrictFDerivAt (fun z : Λ × Q => p z.1 + c z.1 • ι z.2) _ (l₀, q₀) :=
      (hp'.comp (l₀, q₀) hasStrictFDerivAt_fst).fun_add
        ((hc'.comp (l₀, q₀) hasStrictFDerivAt_fst).fun_smul
          (ι.hasStrictFDerivAt.comp (l₀, q₀) hasStrictFDerivAt_snd))
    obtain ⟨M, hM, h⟩ := exists_isMeagre_of_inner_eq (Y := ℝ) (A := ℝ)
      (z₀ := ((l₀, q₀), k e₀.1)) (hasStrictFDerivAt_const (0 : ℝ) _) (L := 0) (isFredholm _) hVD
      (S := fun x => {b | b.1 ∈ S ∧ k b.1 = x}) (e₀ := e₀) ⟨he₀, rfl⟩
      (by
        rintro _ _ b b' ⟨hb, rfl⟩ ⟨hb', rfl⟩
        exact (dist_eq_norm b.1 b'.1).trans_le (hk b.1 hb b'.1 hb')) hy
      (T := fun (u : SmoothSection F.imaginaryPairs) _ b => F.hessian b.2.1 u)
      (Q := fun _ _ _ => 0) (fun u => ((locallyLipschitz_hessian u).comp
        LipschitzWith.prod_snd.locallyLipschitz).prodMk (.const 0))
      (isCompact_singleton (x := (0 : ℝ)))
      (fun a _ n => by
        obtain ⟨u, q, hq⟩ := exists_tests hP hirr (hS e₀ he₀) (V e₀ ∘L ι).toLinearMap (hV e₀)
          (n + 1)
        refine ⟨n + 1, n.lt_succ_self, u, fun δ hδ => ⟨fun j => (c l₀)⁻¹ • q j, fun i j => ?_,
          fun _ => by simpa using hδ.le⟩⟩
        refine Eq.trans ?_ (hq i j)
        simp [smul_inv_smul₀ (hc0 l₀ hl)])
    refine ⟨M, hM, h.mono (image_mono ?_)⟩
    rintro z ⟨hz, -, b, hb, hbk, hzb⟩
    exact ⟨hz, rfl, 0, rfl, b, ⟨hb, hbk⟩, hzb⟩
  obtain ⟨G, h1, h2, h3⟩ := exists_isGδ_forall_notMem (C := fun _ : Unit => B) fun _ => key
  refine ⟨G, h1, h2, fun q hq l hl b hb => by_contra fun h => ?_⟩
  push Not at h
  exact h3 () ((l, q), k b.1) ⟨hl, b, hb, rfl, h⟩ hq

/-- **Generic gradients are not closed at the flat connections**: the slice terms `P k` detect
coclosed forms, and their series, with summable coefficients divided by the weights `w k`, are slice
terms.  The coefficients `p l + c l • ι q` depend on the generic parameter `q` and on finitely many
further parameters `l`. -/
theorem SliceTerm.exists_isGδ_forall_covExtDeriv_ne_zero
    (hι : ∀ k, lp.single 1 k (1 : ℝ) ∈ LinearMap.range ι.toLinearMap) {w : ℕ → ℝ≥0}
    (hw : ∀ k, 0 < w k) {D : ℝ≥0} (hsum : ∀ x : SumSpace, ‖x‖₊ ≤ 1 → ∃ S : SliceTerm F,
      S.majorant.bound ≤ D ∧ ∀ B, F.IsConnection B → ∀ y,
        HasSum (fun k => (x k / (w k : ℝ)) • (P k).toFun B y) (S.toFun B y)) :
    ∃ G : Set Q, IsGδ G ∧ Dense G ∧ ∀ q ∈ G, ∀ l ∈ U, ∀ S : SliceTerm F,
      (∀ B, F.IsConnection B → ∀ y,
        HasSum (fun k => ((p l + c l • ι q) k / (w k : ℝ)) • (P k).toFun B y) (S.toFun B y)) →
      ∀ A, F.IsConnection A → F.starCurvature A = 0 →
        ∃ x i, F.covExtDeriv A (S.toFun A) (i + 1) (i + 2) x ≠ 0 := by
  classical
  obtain ⟨V, hV, hVD⟩ := SliceTerm.exists_gradientMap hsum
  choose ε hε m S k L hS hk hSA using fun C : {C // (0 : SliceTerm F).IsCritical C} =>
    QuaternionBundle.exists_coordinates_flat C.2
  obtain ⟨t, ht⟩ := (0 : SliceTerm F).exists_finset_isCritical hε
  choose G hG hGd hGS using fun C => exists_isGδ_of_coordinates hP hirr hp hc hc0 (ι := ι) (V := V)
    (.of_dist_le_mul fun A B => by
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact hVD B A)
    (fun A k => by
      obtain ⟨q, hq : ι q = _⟩ := hι k
      refine ⟨(w k : ℝ) • q, hV A (ι ((w k : ℝ) • q)) _ fun y =>
        (hasSum_ite_eq k ((P k).toFun A.1 y)).congr_fun fun j => ?_⟩
      rw [map_smul, hq, lp.coeFn_smul, Pi.smul_apply]
      split_ifs with h
      · subst h
        simp [(hw j).ne']
      · simp [h]) (hS C) (hk C)
  obtain ⟨G', hG', h1, h2⟩ := mem_residual.1 ((biInter_finset_mem t).2 fun C _ =>
    residual_of_dense_Gδ (hG C) (hGd C))
  refine ⟨G', h1, h2, fun q hq l hl R hR A hA' h0 => by_contra fun h => ?_⟩
  push Not at h
  have hA : (0 : SliceTerm F).IsCritical A :=
    (SliceTerm.isCritical_iff _).2 ⟨hA', fun x => (add_zero _).trans (congrFun h0 x)⟩
  obtain ⟨C, hC, g, hg, hgA⟩ := ht A hA
  have hB := hA.gaugeTransform hg
  obtain ⟨u, hu, b, hb, hbA⟩ := hSA C _ hB hgA
  have h3 := covExtDeriv_toFun_gaugeTransform R hB.1
    (covExtDeriv_toFun_gaugeTransform R hA.1 h hg) hu
  rw [← hbA] at h3
  have hb' := (hS C b hb).1
  obtain ⟨v, hv⟩ := hGS C q (mem_iInter₂.1 (hG' hq) C hC) l hl ⟨b, hb'⟩ hb
  refine hv ?_
  rw [hV ⟨b, hb'⟩ _ R (hR b hb'), ← QuaternionBundle.isSymmetric_hessian,
    hessian_gradientPair R hb' h3, inner_zero_left]

end FurtherProofs.Orbifold
