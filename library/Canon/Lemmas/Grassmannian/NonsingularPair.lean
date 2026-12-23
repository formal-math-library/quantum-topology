/-
Continuity and identity theorems for regular maps of nonsingular varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.Lemmas.Grassmannian.CoframeSection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nonsingular sets of pairs of subspaces

## Main results

* `Module.Grassmannian.IsNonsingularPair.exists_chart`: a holomorphic chart of the coframes.
* `Module.Grassmannian.IsRegularPairMap.mem_interior_of_mem_closure`: on a nonsingular variety
  the locus where a Plücker coordinate of the image of a regular map vanishes has a closed
  interior.
-/

open Set Filter Topology

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

/-- The forms of the rows of a matrix in the standard basis. -/
theorem rowForm_eq_rowForms {n c : ℕ} (f : Fin c → Fin n → ℂ) :
    rowForm f = rowForms (Pi.basisFun ℂ (Fin n)) (Matrix.of f) :=
  funext fun i => (Pi.basisFun ℂ (Fin n)).ext fun k => by
    simp [rowForm, Pi.basisFun_apply, Pi.single_apply]

/-- A surjective map of finite-dimensional spaces is a coordinate projection: paired with a
projection to its kernel it is an equivalence. -/
theorem exists_equiv_prod_ker {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    (hL : Function.Surjective L) :
    ∃ (K : Submodule ℂ E) (P : E →L[ℂ] K) (e : E ≃L[ℂ] F × K),
      (e : E →L[ℂ] F × K) = L.prod P := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.ker L.toLinearMap)
  have hb : Function.Bijective (L.toLinearMap.prod P.toLinearMap) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
      exact congrArg Subtype.val ((hP ⟨x, h1⟩).symm.trans h2)
    · rintro ⟨y, k⟩
      obtain ⟨x, hx⟩ := hL y
      refine ⟨x - (P x : E) + (k : E), Prod.ext ?_ ?_⟩
      · have h1 : L (P x : E) = 0 := (P x).2
        have h2 : L (k : E) = 0 := k.2
        show L (x - (P x : E) + (k : E)) = y
        rw [map_add, map_sub, h1, h2, sub_zero, add_zero, hx]
      · show P (x - (P x : E) + (k : E)) = k
        rw [map_add, map_sub, hP, hP, sub_self, zero_add]
  exact ⟨_, P, (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, rfl⟩

/-- A nonsingular variety has, around each of its coframes, a chart: a differentiable map of a
ball onto a neighbourhood. -/
theorem IsNonsingularPair.exists_chart {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : A ∈ coframeSpace S) :
    ∃ (K : Submodule ℂ (Fin a ⊕ Fin b → Fin n → ℂ)) (h : K → Fin a ⊕ Fin b → Fin n → ℂ)
      (B : Set K) (M : Set (Fin a ⊕ Fin b → Fin n → ℂ)),
      IsOpen B ∧ Convex ℝ B ∧ DifferentiableOn ℂ h B ∧ MapsTo h B (coframeSpace S) ∧
        IsOpen M ∧ A ∈ M ∧ coframeSpace S ∩ M ⊆ h '' B := by
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := hS A hA
  have hgA : ContDiffAt ℂ 1 g A := hg.contDiffAt (hU.mem_nhds hAU)
  obtain ⟨K, P, e, he⟩ := exists_equiv_prod_ker (fderiv ℂ g A) (hsurj A hAU)
  let Φ : (Fin a ⊕ Fin b → Fin n → ℂ) → (Fin r → ℂ) × K := fun x => (g x, P x)
  have hΦ : ContDiffAt ℂ 1 Φ A := hgA.prodMk P.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (e : (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] (Fin r → ℂ) × K) A :=
    by rw [he]; exact ((hgA.differentiableAt one_ne_zero).hasFDerivAt).prodMk P.hasFDerivAt
  let T := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hgA0 : g A = 0 := ((Set.ext_iff.1 hSU A).1 ⟨hA, hAU⟩).2
  have hsymm : ∀ᶠ y in 𝓝 (Φ A), ContDiffAt ℂ 1 T.symm y :=
    (hΦ.to_localInverse hΦ' one_ne_zero).eventually (by simp)
  have hTU : ∀ᶠ y in 𝓝 (Φ A), y ∈ T.target ∧ T.symm y ∈ U := by
    have h1 : T.target ∈ 𝓝 (Φ A) := T.open_target.mem_nhds
      (T.map_source (hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero))
    have h2 : T.symm (Φ A) = A :=
      T.left_inv (hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero)
    have h3 : ContinuousAt T.symm (Φ A) := T.continuousAt_symm
      (T.map_source (hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero))
    exact Filter.inter_mem h1 (h3.preimage_mem_nhds (by rw [h2]; exact hU.mem_nhds hAU))
  have hins : Continuous fun k : K => ((0 : Fin r → ℂ), k) := by fun_prop
  have h0 : ((0 : Fin r → ℂ), P A) = Φ A := by rw [← hgA0]
  have hev : ∀ᶠ k in 𝓝 (P A), ContDiffAt ℂ 1 T.symm (0, k) ∧ (0, k) ∈ T.target ∧
      T.symm (0, k) ∈ U :=
    (hins.tendsto' (P A) (Φ A) h0).eventually (hsymm.and hTU)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hconv : Convex ℝ (Metric.ball (P A) ε) := convex_ball _ _
  have hM : IsOpen (U ∩ T.source ∩ P ⁻¹' Metric.ball (P A) ε) :=
    (hU.inter T.open_source).inter (Metric.isOpen_ball.preimage P.continuous)
  have hsrc : A ∈ T.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hcen : A ∈ P ⁻¹' Metric.ball (P A) ε := Set.mem_preimage.2 (Metric.mem_ball_self hε)
  have hAM : A ∈ U ∩ T.source ∩ P ⁻¹' Metric.ball (P A) ε :=
    Set.mem_inter (Set.mem_inter hAU hsrc) hcen
  have hBo : IsOpen (Metric.ball (P A) ε) := Metric.isOpen_ball
  refine ⟨K, fun k => T.symm (0, k), Metric.ball (P A) ε,
    U ∩ T.source ∩ P ⁻¹' Metric.ball (P A) ε, ?_, ?_, ?_, ?_, hM, hAM, ?_⟩
  · exact hBo
  · exact hconv
  · intro k hk
    exact (((hB k hk).1.differentiableAt one_ne_zero).comp k
      ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  · intro k hk
    have hz : g (T.symm (0, k)) = 0 := congrArg Prod.fst (T.right_inv (hB k hk).2.1)
    exact ((Set.ext_iff.1 hSU _).2 ⟨(hB k hk).2.2, hz⟩).1
  · rintro x ⟨hxS, ⟨hxU, hxT⟩, hxB⟩
    refine ⟨P x, hxB, ?_⟩
    have hg0 : g x = 0 := ((Set.ext_iff.1 hSU x).1 ⟨hxS, hxU⟩).2
    have : ((0 : Fin r → ℂ), P x) = T x := by
      rw [← hg0]; rfl
    show T.symm (0, P x) = x
    rw [this, T.left_inv hxT]

/-- A differentiable function on a convex open set that vanishes on a non-empty open part of it
vanishes on all of it. -/
theorem eqOn_zero_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    (hB : IsOpen B) (hconv : Convex ℝ B) {ψ : E → ℂ} (hψ : DifferentiableOn ℂ ψ B) {O : Set E}
    (hO : IsOpen O) (hOB : O ⊆ B) (hne : O.Nonempty) (hzero : EqOn ψ 0 O) : EqOn ψ 0 B := by
  obtain ⟨p, hp⟩ := hne
  intro q hq
  let l : ℂ → E := fun z => p + z • (q - p)
  have hl : Differentiable ℂ l := by fun_prop
  have hD : IsOpen (l ⁻¹' B) := hB.preimage hl.continuous
  have hconvD : Convex ℝ (l ⁻¹' B) := by
    intro z hz w hw s t hs ht hst
    have := hconv hz hw hs ht hst
    show l (s • z + t • w) ∈ B
    convert this using 1
    simp only [l, smul_add, add_smul, smul_assoc]
    rw [add_add_add_comm, ← add_smul, hst, one_smul]
  have h0 : (0 : ℂ) ∈ l ⁻¹' B := by simpa [l] using hOB hp
  have h1 : (1 : ℂ) ∈ l ⁻¹' B := by simpa [l] using hq
  have han : AnalyticOnNhd ℂ (ψ ∘ l) (l ⁻¹' B) :=
    (hψ.comp hl.differentiableOn (mapsTo_preimage l B)).analyticOnNhd hD
  have hev : ψ ∘ l =ᶠ[𝓝 0] 0 := by
    filter_upwards [(hO.preimage hl.continuous).mem_nhds (show (0 : ℂ) ∈ l ⁻¹' O by simpa [l])]
      with z hz
    exact hzero hz
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconvD.isPreconnected h0 hev h1
  simpa [l] using this

/-- The values of the Plücker coordinates are differentiable in the rows. -/
theorem differentiable_pairCoord_eval {n a b : ℕ}
    (p : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ) :
    Differentiable ℂ fun A : Fin a ⊕ Fin b → Fin n → ℂ =>
      MvPolynomial.eval (pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr))) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    rcases v with v | v <;>
    · simp only [pairCoord, Sum.elim_inl, Sum.elim_inr, pluckerCoord, Matrix.det_apply',
        Matrix.of_apply, rowForm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Function.comp_apply, smul_eq_mul]
      fun_prop

/-- On a nonsingular variety, the set of points whose image under a regular map has a vanishing
Plücker coordinate has a closed interior. -/
theorem IsRegularPairMap.mem_interior_of_mem_closure {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {a' b' : ℕ}
    {T : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {f : S → T}
    (hf : IsRegularPairMap S T f) (v : Fin a' → V') {C : Set S}
    (hC : ∀ s, s ∈ C ↔ ∀ φ, (f s).1.1.IsCoframe φ → pluckerCoord φ v = 0) {s : S}
    (hs : s ∈ closure (interior C)) : s ∈ interior C := by
  obtain ⟨F, G, hne, hprop⟩ := hf s
  obtain ⟨N₁, σ₁, hN₁, hs₁, hσ₁, hco₁⟩ := exists_section_coframe s.1.1
  obtain ⟨N₂, σ₂, hN₂, hs₂, hσ₂, hco₂⟩ := exists_section_coframe s.1.2
  replace hco₁ : ∀ W ∈ N₁, W.IsCoframe (rowForm (σ₁ W)) := fun W hW =>
    (rowForm_eq_rowForms (σ₁ W)).symm ▸ hco₁ W hW
  replace hco₂ : ∀ W ∈ N₂, W.IsCoframe (rowForm (σ₂ W)) := fun W hW =>
    (rowForm_eq_rowForms (σ₂ W)).symm ▸ hco₂ W hW
  let σ : S → Fin a ⊕ Fin b → Fin n → ℂ := fun y => Sum.elim (σ₁ y.1.1) (σ₂ y.1.2)
  have hσ : Continuous σ := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp (hσ₁.comp (continuous_fst.comp continuous_subtype_val))
    · exact (continuous_apply i).comp (hσ₂.comp (continuous_snd.comp continuous_subtype_val))
  let N : Set S := {y | y.1.1 ∈ N₁ ∧ y.1.2 ∈ N₂}
  have hN : IsOpen N := (hN₁.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (hN₂.preimage (continuous_snd.comp continuous_subtype_val))
  have hσS : ∀ y ∈ N, σ y ∈ coframeSpace S := fun y hy =>
    ⟨y.1, y.2, hco₁ _ hy.1, hco₂ _ hy.2⟩
  let E := fun (w : Fin a' → V') (A : Fin a ⊕ Fin b → Fin n → ℂ) =>
    MvPolynomial.eval (pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr))) (F w)
  obtain ⟨v₀, hv₀⟩ := (hne _ _ (hco₁ _ hs₁) (hco₂ _ hs₂)).1
  change E v₀ (σ s) ≠ 0 at hv₀
  obtain ⟨K, h, B, M, hB, hconv, hdiff, hmaps, hM, hsM, hMB⟩ :=
    hS.exists_chart (hσS s ⟨hs₁, hs₂⟩)
  -- the point of `S` with given rows
  let π : coframeSpace S → S := fun A => ⟨Classical.choose A.2, (Classical.choose_spec A.2).1⟩
  have hπ : ∀ A : coframeSpace S, (π A).1.1.IsCoframe (rowForm (A.1 ∘ Sum.inl)) ∧
      (π A).1.2.IsCoframe (rowForm (A.1 ∘ Sum.inr)) := fun A => (Classical.choose_spec A.2).2
  have hπc : Continuous π :=
    ((continuous_of_isCoframe (A := fun A : coframeSpace S => Matrix.of (A.1 ∘ Sum.inl))
      (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val)
      fun A => rowForm_eq_rowForms (A.1 ∘ Sum.inl) ▸ (hπ A).1).prodMk
      (continuous_of_isCoframe (A := fun A : coframeSpace S => Matrix.of (A.1 ∘ Sum.inr))
        (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp continuous_subtype_val)
        fun A => rowForm_eq_rowForms (A.1 ∘ Sum.inr) ▸ (hπ A).2)).subtype_mk _
  have hπσ : ∀ y (hy : y ∈ N), π ⟨σ y, hσS y hy⟩ = y := fun y hy =>
    Subtype.ext (Prod.ext (Grassmannian.ext ((hπ _).1.symm.trans (hco₁ _ hy.1)))
      (Grassmannian.ext ((hπ _).2.symm.trans (hco₂ _ hy.2))))
  -- the coordinate and the polynomial vanish together where the polynomials do not degenerate
  have key : ∀ A : coframeSpace S, (π A ∈ C → E v₀ A.1 ≠ 0 → E v A.1 = 0) ∧
      (E v A.1 = 0 → E v₀ A.1 ≠ 0 → π A ∈ C) := by
    intro A
    obtain ⟨φ', hφ'⟩ := exists_isCoframe (f (π A)).1.1
    obtain ⟨ψ', hψ'⟩ := exists_isCoframe (f (π A)).1.2
    have e : ∀ φ, (f (π A)).1.1.IsCoframe φ → ∀ w w', pluckerCoord φ w * E w' A.1 =
        pluckerCoord φ w' * E w A.1 := fun φ hφ =>
      (hprop (π A) _ _ φ ψ' (hπ A).1 (hπ A).2 hφ hψ').1
    refine ⟨fun hAC h0 => ?_, fun hAv h0 => (hC _).2 fun φ hφ => ?_⟩
    · have h1 := e φ' hφ'
      obtain ⟨w, hw⟩ := hφ'.exists_pluckerCoord_ne_zero
      have := h1 w v
      rw [(hC _).1 hAC φ' hφ', zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hw
    · have := e φ hφ v v₀
      rw [hAv, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right h0
  have hd : ∀ w, Differentiable ℂ (E w) := fun w => differentiable_pairCoord_eval _
  -- work inside the open set where `E v₀` does not vanish
  obtain ⟨M', hM', hsM', hM'sub⟩ : ∃ M' : Set (Fin a ⊕ Fin b → Fin n → ℂ),
      IsOpen M' ∧ σ s ∈ M' ∧ ∀ A ∈ M', A ∈ M ∧ E v₀ A ≠ 0 :=
    ⟨M ∩ {A | E v₀ A ≠ 0}, hM.inter (isOpen_ne_fun (hd v₀).continuous continuous_const),
      ⟨hsM, hv₀⟩, fun A hA => hA⟩
  let O := N ∩ σ ⁻¹' M'
  have hO : IsOpen O := hN.inter (hM'.preimage hσ)
  obtain ⟨y, hyO, hyC⟩ := mem_closure_iff.1 hs O hO ⟨⟨hs₁, hs₂⟩, hsM'⟩
  obtain ⟨k₀, hk₀, hk₀y⟩ := hMB ⟨hσS y hyO.1, (hM'sub _ hyO.2).1⟩
  let hr : B → coframeSpace S := fun k => ⟨h k, hmaps k.2⟩
  have hrc : Continuous hr :=
    (hdiff.continuousOn.domRestrict).subtype_mk fun k => hmaps k.2
  let O' : Set B := (fun k => π (hr k)) ⁻¹' interior C ∩ {k | E v₀ (h k) ≠ 0}
  have hO' : IsOpen O' := (isOpen_interior.preimage (hπc.comp hrc)).inter
    (isOpen_ne_fun ((hd v₀).continuous.comp hdiff.continuousOn.domRestrict) continuous_const)
  have hzero : EqOn (fun k => E v (h k)) 0 B := by
    refine eqOn_zero_of_convex hB hconv ((hd v).comp_differentiableOn hdiff)
      (hB.isOpenMap_subtype_val _ hO') (by rintro _ ⟨k, -, rfl⟩; exact k.2)
      ⟨k₀, ⟨k₀, hk₀⟩, ⟨?_, ?_⟩, rfl⟩ ?_
    · show π (hr ⟨k₀, hk₀⟩) ∈ interior C
      have : hr ⟨k₀, hk₀⟩ = ⟨σ y, hσS y hyO.1⟩ := Subtype.ext hk₀y
      rw [this, hπσ y hyO.1]
      exact hyC
    · show E v₀ (h k₀) ≠ 0
      rw [hk₀y]
      exact (hM'sub _ hyO.2).2
    · rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact (key (hr k)).1 (interior_subset hk1) hk2
  refine mem_interior.2 ⟨O, fun z hz => ?_, hO, ⟨hs₁, hs₂⟩, hsM'⟩
  obtain ⟨k, hk, hkz⟩ := hMB ⟨hσS z hz.1, (hM'sub _ hz.2).1⟩
  rw [← hπσ z hz.1]
  refine (key _).2 ?_ (hM'sub _ hz.2).2
  show E v (σ z) = 0
  rw [← hkz]
  exact hzero hk

end Module.Grassmannian
