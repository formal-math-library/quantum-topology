/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellValues
import Canon.Lemmas.FurtherProofs.PushForward.ThomLines

/-!
# The Thom class does not depend on the form

Two invariant forms on a representation are joined by a path of equivariant linear maps that starts
at the identity.  Spinors for the one form become spinors for the other, and the Thom class does not
change along the path.

## Main results

* `KTheory.exists_root`: the square root of a form.
* `KTheory.symbolClass_slice`: the class of a symbol does not depend on parameters.
* `KTheory.injective_map_scalarValues`: classes of scalar functions on the compactification.
* `KTheory.SpinorModule.exists_form`: spinors for another form with one Thom class.
-/

noncomputable section

open Filter Matrix Topology
open scoped InnerProductSpace OnePoint ZeroAtInfty

namespace KTheory

section root

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {T : E →ₗ[ℝ] F}

/-- **The square root of a form** commutes with the isometries that preserve the form. -/
theorem exists_root (hT : Function.Injective T) :
    ∃ A : E →ₗ[ℝ] E, (∀ v, ‖A v‖ = ‖T v‖) ∧ (∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v,
      δ * ‖v‖ ^ 2 ≤ ‖(1 - t) • v + t • A v‖ ^ 2) ∧
      ∀ L : E →ₗᵢ[ℝ] E, (∀ v, ‖T (L v)‖ = ‖T v‖) → ∀ v, A (L v) = L (A v) := by
  have hs := T.isSymmetric_adjoint_comp_self
  let b := hs.eigenvectorBasis rfl
  let μ := hs.eigenvalues rfl
  have hb (i) : (T.adjoint ∘ₗ T) (b i) = μ i • b i := hs.apply_eigenvectorBasis rfl i
  have hr (v i) : b.repr ((T.adjoint ∘ₗ T) v) i = μ i * b.repr v i :=
    hs.eigenvectorBasis_apply_self_apply rfl v i
  have hTT (v w : E) : ⟪(T.adjoint ∘ₗ T) v, w⟫_ℝ = ⟪T v, T w⟫_ℝ := T.adjoint_inner_left w (T v)
  have hμ (i) : 0 < μ i := by
    have h := hTT (b i) (b i)
    rw [hb, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one] at h
    exact lt_of_lt_of_eq (pow_pos (norm_pos_iff.2 fun h0 => b.toBasis.ne_zero i
      (by simpa using hT (h0.trans (map_zero T).symm))) 2) h.symm
  let A : E →ₗ[ℝ] E :=
    { toFun := fun v => b.repr.symm (WithLp.toLp 2 fun i => √(μ i) * b.repr v i)
      map_add' := fun v w => b.repr.injective (by ext i; simp [mul_add])
      map_smul' := fun r v => b.repr.injective (by ext i; simp [mul_left_comm]) }
  have hA (v : E) (i) : b.repr (A v) i = √(μ i) * b.repr v i := by simp [A]
  refine ⟨A, fun v => ?_, ?_, fun L hL v => ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq (T v), ← hTT, ← b.repr.norm_map, ← b.repr.inner_map_map,
      EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA, hr, mul_pow, Real.sq_sqrt (hμ i).le]
    simp
    ring
  · obtain ⟨δ, hδ, hδ', h⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ i, δ ≤ √(μ i) :=
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and (((eventually_le_nhds one_pos).and
        (eventually_all.2 fun i => eventually_le_nhds (Real.sqrt_pos.2 (hμ i)))).filter_mono
          nhdsWithin_le_nhds)).exists
    refine ⟨δ ^ 2, by positivity, fun t ht v => ?_⟩
    rw [← b.repr.norm_map, ← b.repr.norm_map ((1 - t) • v + t • A v),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : δ ≤ 1 - t + t * √(μ i) := by nlinarith [h i, ht.1, ht.2]
    have h2 : b.repr ((1 - t) • v + t • A v) i = (1 - t + t * √(μ i)) * b.repr v i := by
      simp [hA, add_mul, mul_assoc]
    rw [h2, mul_pow]
    gcongr
  · have hTL (v w : E) : ⟪T (L v), T (L w)⟫_ℝ = ⟪T v, T w⟫_ℝ := by
      simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        ← map_add, hL]
    have hc (v : E) : (T.adjoint ∘ₗ T) (L v) = L ((T.adjoint ∘ₗ T) v) := by
      refine ext_inner_right ℝ fun w => ?_
      obtain ⟨w, rfl⟩ := (L.toLinearIsometryEquiv rfl).surjective w
      exact (hTT _ _).trans ((hTL v w).trans ((hTT v w).symm.trans (L.inner_map_map _ _).symm))
    have hAb (j) : A (b j) = √(μ j) • b j := b.repr.injective <| by
      ext i
      rw [hA, map_smul, b.repr_self]
      by_cases h : i = j <;> simp [h]
    refine LinearMap.congr_fun (b.toBasis.ext (f₁ := A ∘ₗ L.toLinearMap)
      (f₂ := L.toLinearMap ∘ₗ A) fun j => b.repr.injective (PiLp.ext fun i => ?_)) v
    have h := hr (L (b j)) i
    rw [hc, hb, map_smul, map_smul] at h
    simp only [LinearMap.comp_apply, b.coe_toBasis, LinearIsometry.coe_toLinearMap, hA, hAb,
      map_smul]
    rcases eq_or_ne (b.repr (L (b j)) i) 0 with h0 | h0
    · simp [h0]
    · rw [← mul_right_cancel₀ h0 h]
      rfl

end root

section slice

variable {K V J : Type*} [Group K] [TopologicalSpace V] [MulAction K V] [T2Space V]
  [TopologicalSpace J] [MulAction K J] [T2Space J] (hJ : ∀ (k : K) (s : J), k • s = s)
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : K →* Matrix ι ι ℂ}
  {π : K →* Matrix κ κ ℂ} {c : V × J → Matrix κ ι ℂ} {q : V × J → ℝ}
  (hc : IsProperSymbol ρ π c q)

include hJ hc in
/-- A symbol at one parameter. -/
theorem isProperSymbol_slice (s : J) :
    IsProperSymbol ρ π (fun v => c (v, s)) fun v => q (v, s) where
  continuous_symbol := hc.continuous_symbol.comp (by fun_prop)
  continuous_norm := hc.continuous_norm.comp (by fun_prop)
  nonneg v := hc.nonneg _
  tendsto := by
    have h : IsClosedEmbedding fun v : V => (v, s) := ⟨isEmbedding_prodMkLeft s, by
      have h : Set.range (fun v : V => (v, s)) = Prod.snd ⁻¹' {s} := by
        ext ⟨v, t⟩
        simp [eq_comm]
      rw [h]
      exact isClosed_singleton.preimage continuous_snd⟩
    have h1 := hc.tendsto
    rw [coclosedCompact_eq_cocompact] at h1 ⊢
    exact h1.comp h.tendsto_cocompact
  conjTranspose_mul v := hc.conjTranspose_mul _
  mul_conjTranspose v := hc.mul_conjTranspose _
  equivariant g v := (hc.equivariant g (v, s)).trans (by rw [Prod.smul_mk, hJ])
  invariant g v := Eq.trans (by rw [Prod.smul_mk, hJ]) (hc.invariant g (v, s))

variable [TopologicalSpace K] [ContinuousConstSMul K V] [LocallyCompactSpace V] [CompactSpace J]
  [PreconnectedSpace J]

/-- **The class of a symbol does not depend on parameters.** -/
theorem symbolClass_slice (hρ : Continuous ρ) (hπ : Continuous π) (s t : J) :
    (isProperSymbol_slice hJ hc s).symbolClass hρ hπ =
      (isProperSymbol_slice hJ hc t).symbolClass hρ hπ := by
  refine congrArg (· - _) (idemClass_eq_of_continuous (continuous_blockRep hρ hπ)
    (E := fun s => (isProperSymbol_slice hJ hc s).graphProjection)
    (continuous_matrix fun a b => ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    (fun s => (isProperSymbol_slice hJ hc s).isIdempotentElem_graphProjection)
    (fun s => (isProperSymbol_slice hJ hc s).intertwines_graphProjection) s t)
  have h : Continuous fun p : J × OnePoint V =>
      hc.graphProjection a b (onePointCollapse V J (p.2, p.1)) :=
    (hc.graphProjection a b).continuous.comp ((onePointCollapse V J).continuous.comp
      (continuous_snd.prodMk (OnePoint.continuous_coe.comp continuous_fst)))
  refine h.congr fun p => ?_
  change _ = (isProperSymbol_slice hJ hc p.1).graphProjection a b p.2
  induction p.2 using OnePoint.rec <;> rfl

end slice

/-- Equal symbols have one class. -/
theorem symbolClass_congr {K V ι κ : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace V]
    [MulAction K V] [ContinuousConstSMul K V] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {ρ : K →* Matrix ι ι ℂ} {π : K →* Matrix κ κ ℂ} {c c' : V → Matrix κ ι ℂ}
    {q q' : V → ℝ} (hc : IsProperSymbol ρ π c q) (hc' : IsProperSymbol ρ π c' q') (h : c = c')
    (h' : q = q') (hρ : Continuous ρ) (hπ : Continuous π) :
    hc.symbolClass hρ hπ = hc'.symbolClass hρ hπ := by
  subst h h'
  rfl

section values

open CompactOperatorBundle

variable {G V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V] [T2Space V]
  [MulAction G V] [ContinuousSMul G V]

variable (G V) in
/-- The sections of no twisting with a unit adjoined are the functions on the compactification. -/
theorem bijective_scalarValues : Function.Bijective (scalarValues G V) := by
  have hcoe (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) (v : V) :
      scalarValues G V a (v : OnePoint V) =
        a.fst + (trivialTwisting G V ℂ).lineValue (Sections.mk a.snd.1 a.snd.2) v :=
    (valueAt_apply _ _ _).trans
      (congrArg (a.fst + ·) ((trivialTwisting G V ℂ).lineValue_proj _ (unitFrame G v)).symm)
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun F => ?_⟩
  · have h0 : a.fst = 0 := DFunLike.congr_fun ha ∞
    have h1 : Sections.mk a.snd.1 a.snd.2 = 0 :=
      (trivialTwisting G V ℂ).injective_lineFunctions (ZeroAtInftyContinuousMap.ext fun v => by
        have h := hcoe a v
        rw [ha, h0, zero_add] at h
        rw [map_zero]
        exact h.symm)
    exact Unitization.ext h0 (Subtype.ext (congrArg (fun s => s.1) h1))
  · let F₀ : C₀(V, ℂ) :=
      { toFun := fun v => F (v : OnePoint V) - F ∞
        continuous_toFun := (F.continuous.comp OnePoint.continuous_coe).sub continuous_const
        zero_at_infty' := by
          rw [← coclosedCompact_eq_cocompact]
          simpa using ((F.continuous.tendsto ∞).comp OnePoint.tendsto_coe_infty).sub_const (F ∞) }
    let s := (trivialTwisting G V ℂ).scalarSection F₀
    refine ⟨Unitization.inl (F ∞) + Unitization.inr ⟨s, s.isSection⟩, ContinuousMap.ext fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp [scalarValues_infty]
    | coe v =>
      rw [hcoe, Unitization.fst_add, Unitization.snd_add, Unitization.fst_inl, Unitization.snd_inl,
        Unitization.fst_inr, Unitization.snd_inr, add_zero, zero_add]
      have h := DFunLike.congr_fun ((trivialTwisting G V ℂ).lineFunctions_scalarSection F₀) v
      exact (congrArg (F ∞ + ·) h).trans (add_sub_cancel _ _)

/-- **Classes of scalar functions** are determined by those on the compactification. -/
theorem injective_map_scalarValues : Function.Injective
    (equivariantK0.map (scalarValues G V) scalarValues_action) := by
  let e := AlgEquiv.ofBijective (scalarValues G V) (bijective_scalarValues G V)
  have he (g : G) (F : C(OnePoint V, ℂ)) : e.symm.toAlgHom (onePointAction V
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
        (trivialTwisting G V ℂ).action g (e.symm.toAlgHom F) := e.injective <|
    (e.apply_symm_apply _).trans (((congrArg _ (e.apply_symm_apply F)).symm).trans
      (scalarValues_action g _).symm)
  exact Function.LeftInverse.injective (g := equivariantK0.map e.symm.toAlgHom he) fun x =>
    (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl)
      (fun a => e.symm_apply_apply a) x).trans (k0_map_id (fun _ _ => rfl) x)

end values

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [MulAction G V]
  {q : V → ℝ} (S : SpinorModule G V q)

/-- The spinors along an equivariant linear automorphism. -/
def alongAut (A : V ≃L[ℝ] V) (hA : ∀ (g : G) v, A (g • v) = g • A v) {q' : V → ℝ}
    (hq : ∀ v, q' v = q (A v)) : SpinorModule G V q' where
  m := S.m
  finiteDimensional := S.finiteDimensional
  finrank_eq := S.finrank_eq
  rep := S.rep
  continuous_rep := S.continuous_rep
  rep_mem_unitary := S.rep_mem_unitary
  even := S.even
  rep_even := S.rep_even
  clifford := S.clifford ∘ₗ A.toLinearMap
  continuous_clifford := S.continuous_clifford.comp A.continuous
  clifford_odd v := S.clifford_odd (A v)
  clifford_conjTranspose v := S.clifford_conjTranspose (A v)
  clifford_mul_self v := (S.clifford_mul_self (A v)).trans (by rw [hq])
  rep_clifford g v :=
    (S.rep_clifford g (A v)).trans (congrArg (S.clifford · * S.rep g) (hA g v).symm)
  continuous_form := (S.continuous_form.comp A.continuous).congr fun v => (hq v).symm
  tendsto_form := (S.tendsto_form.comp A.toHomeomorph.isClosedEmbedding.tendsto_cocompact).congr
    fun v => (hq v).symm
  form_pos v hv := (S.form_pos (A v) (by simpa using hv)).trans_eq (hq v).symm

variable [ContinuousSMul G V] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {T : V →ₗ[ℝ] F} {q' : V → ℝ}

/-- **The Thom class does not depend on the form.** -/
theorem exists_form (hT : Function.Injective T) (hTg : ∀ (g : G) v, ‖T (g • v)‖ = ‖T v‖)
    (hq' : ∀ v, q' v = ‖T v‖ ^ 2) :
    ∃ S' : SpinorModule G V q', S'.scalarThomClass = S.scalarThomClass ∧
      ∀ g, S.rep g = 1 → S'.rep g = 1 := by
  have := S.finiteDimensional
  let R := LinearEquiv.ofInjective S.rowCoord S.injective_rowCoord
  have hR (v : V) : ‖R v‖ ^ 2 = q v := S.norm_rowCoord_sq v
  have := R.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have hTR : Function.Injective (T ∘ₗ R.symm.toLinearMap) := hT.comp R.symm.injective
  obtain ⟨A, hA, ⟨δ, hδ, hle⟩, hL⟩ := exists_root hTR
  have hAi : Function.Injective A := (injective_iff_map_eq_zero A).2 fun x hx =>
    hTR ((norm_eq_zero.1 ((hA x).symm.trans (by rw [hx, norm_zero]))).trans (map_zero _).symm)
  have hAg (g : G) (x : LinearMap.range S.rowCoord) :
      R.symm (A (R (g • R.symm x))) = g • R.symm (A x) := by
    obtain ⟨f, hf⟩ := S.exists_linearMap_smul g
    have h := hL ⟨R.toLinearMap ∘ₗ f ∘ₗ R.symm.toLinearMap, fun x => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((hR _).trans ?_)
      rw [← R.apply_symm_apply x, hR]
      simp [hf, S.form_smul]⟩ (fun x => by simp [hf, hTg]) x
    simpa [hf] using congrArg R.symm h
  let B : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo (R.symm.toLinearMap ∘ₗ A ∘ₗ R.toLinearMap)
    (R.symm.injective.comp (hAi.comp R.injective))).toContinuousLinearEquiv
  have hB (v : V) : B v = R.symm (A (R v)) := rfl
  have hBg (g : G) (v : V) : B (g • v) = g • B v := by simpa [hB] using hAg g (R v)
  let J := WithTrivialAction G unitInterval
  have : CompactSpace J := inferInstanceAs (CompactSpace unitInterval)
  have : PreconnectedSpace J := inferInstanceAs (PreconnectedSpace unitInterval)
  let P (p : V × J) : V := (1 - (p.2.out : ℝ)) • p.1 + (p.2.out : ℝ) • B p.1
  have hs : Continuous fun p : V × J => (p.2.out : ℝ) := continuous_subtype_val.comp continuous_snd
  have hP : Continuous P :=
    ((continuous_const.sub hs).smul continuous_fst).add (hs.smul (B.continuous.comp continuous_fst))
  have hPg (g : G) (p : V × J) : P (g • p) = g • P p := by
    obtain ⟨f, hf⟩ := S.exists_linearMap_smul g
    change (1 - (p.2.out : ℝ)) • (g • p.1) + (p.2.out : ℝ) • B (g • p.1) = g • P p
    rw [hBg, ← hf, ← hf, ← hf, map_add, map_smul, map_smul]
  have hc : IsProperSymbol S.evenRep S.oddRep (fun p => S.halfClifford (P p)) fun p => q (P p) :=
    { continuous_symbol := S.isProperSymbol.continuous_symbol.comp hP
      continuous_norm := S.isProperSymbol.continuous_norm.comp hP
      nonneg := fun p => S.isProperSymbol.nonneg _
      tendsto := by
        refine tendsto_atTop_mono (fun p => ?_) (f := fun p => δ * q p.1) ?_
        · have h := hle _ p.2.out.2 (R p.1)
          rw [hR] at h
          refine h.trans_eq ?_
          rw [← hR]
          simp [P, hB]
        · have h := S.isProperSymbol.tendsto
          rw [coclosedCompact_eq_cocompact] at h ⊢
          rw [← coprod_cocompact, Filter.coprod, (cocompact_eq_bot : cocompact J = ⊥), comap_bot,
            sup_bot_eq]
          exact (h.const_mul_atTop hδ).comp tendsto_comap
      conjTranspose_mul := fun p => S.isProperSymbol.conjTranspose_mul _
      mul_conjTranspose := fun p => S.isProperSymbol.mul_conjTranspose _
      equivariant := fun g p => (S.isProperSymbol.equivariant g _).trans (by rw [hPg])
      invariant := fun g p => by rw [hPg, S.form_smul] }
  have h0 (v : V) : P (v, WithTrivialAction.mk 0) = v := by
    change (1 - (0 : ℝ)) • v + (0 : ℝ) • B v = v
    simp
  have h1 (v : V) : B v = P (v, WithTrivialAction.mk 1) := by
    change B v = (1 - (1 : ℝ)) • v + (1 : ℝ) • B v
    simp
  have hq (v : V) : q' v = q (B v) := by
    rw [hq', ← hR, hB, R.apply_symm_apply, hA]
    simp
  exact ⟨S.alongAut B hBg hq, (symbolClass_congr _ (isProperSymbol_slice (fun _ _ => rfl) hc _)
    (funext fun v => congrArg S.halfClifford (h1 v))
    (funext fun v => (hq v).trans (congrArg q (h1 v))) _ _).trans
      ((symbolClass_slice (fun _ _ => rfl) hc S.continuous_evenRep S.continuous_oddRep _ _).trans
        (symbolClass_congr _ _ (funext fun v => congrArg S.halfClifford (h0 v))
          (funext fun v => congrArg q (h0 v)) _ _)), fun g hg => hg⟩

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- The functions on the compactification determine the Thom class. -/
theorem thomClass_eq {S : SpinorModule G V q} {S' : SpinorModule G V q'}
    (h : S'.scalarThomClass = S.scalarThomClass) : S'.thomClass = S.thomClass :=
  injective_map_scalarValues (S'.map_thomClass.trans (h.trans S.map_thomClass.symm))

end SpinorModule

end KTheory
