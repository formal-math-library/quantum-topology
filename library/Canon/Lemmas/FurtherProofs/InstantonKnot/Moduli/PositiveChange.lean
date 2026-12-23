/-
Changes between oriented parametrisations of the solutions on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SliceFirstOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyDirections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.VectorConditions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns

/-!
# Changes between positive families of solutions

On a closed four-manifold two positive families which parametrise the same solutions up to gauge
equivalence differ by a differentiable map of the parameters.  Its determinant is positive, and the
pull-backs of basic forms correspond to each other.

## Main results

* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.exists_hasFDerivAt`: changes from any
  smooth family to a positive one.
* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.exists_change`: changes between
  positive families.
-/

open scoped Manifold ContDiff NNReal ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter Topology
open FurtherProofs.PropertyP (FormSpace relSign)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Alternating maps which vanish on certain vectors. -/
private theorem alternatingMap_add_eq {X : Type*} [AddCommGroup X] [Module ℝ X] {l : ℕ}
    (f : X [⋀^Fin l]→ₗ[ℝ] ℝ) {a c : Fin l → X} (h : ∀ y i, y i = c i → f y = 0) :
    f (a + c) = f a := by
  classical
  refine (f.toMultilinearMap.map_add_univ a c).trans
    ((Finset.sum_eq_single Finset.univ (fun s _ hs => ?_) (by simp)).trans ?_)
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! h2
      exact hs (Finset.eq_univ_of_forall h2)
    exact h _ i (Finset.piecewise_eq_of_notMem _ _ _ hi)
  · rw [Finset.piecewise_univ]
    rfl

/-- Two parametrisations of parts of a space differ by a continuous map. -/
private theorem exists_transition {U Q : Type*} [TopologicalSpace U] [TopologicalSpace Q]
    {V V' : Set U} (hV : IsOpen V) {φ φ' : U → Q}
    (h : IsOpenEmbedding (V.domRestrict φ)) (h' : IsOpenEmbedding (V'.domRestrict φ')) {s t : U}
    (hs : s ∈ V) (ht : t ∈ V') (hst : φ s = φ' t) :
    ∃ θ : U → U, θ s = t ∧ ContinuousAt θ s ∧ ∀ᶠ u in 𝓝 s, θ u ∈ V' ∧ φ' (θ u) = φ u := by
  have h1 (u : U) : ∃ u', (∃ v ∈ V', φ' v = φ u) → u' ∈ V' ∧ φ' u' = φ u := by
    by_cases hu : ∃ v ∈ V', φ' v = φ u
    · obtain ⟨v, hv⟩ := hu
      exact ⟨v, fun _ => hv⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose θ hθ using h1
  have hinj {u v : U} (hu : u ∈ V') (hv : v ∈ V') (huv : φ' u = φ' v) : u = v :=
    congrArg Subtype.val (h'.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  have hφ : ContinuousAt φ s :=
    (continuousOn_iff_continuous_domRestrict.2 h.continuous).continuousAt (hV.mem_nhds hs)
  have hN {N : Set U} (hN : N ∈ 𝓝 t) : ∀ᶠ u in 𝓝 s, ∃ v ∈ V' ∩ N, φ' v = φ u := by
    have h2 : V'.domRestrict φ' '' (Subtype.val ⁻¹' N) ∈ 𝓝 (φ' t) :=
      h'.isOpenMap.image_mem_nhds (x := (⟨t, ht⟩ : V'))
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
    filter_upwards [hφ.preimage_mem_nhds (hst ▸ h2)] with u hu
    obtain ⟨v, hv, hvu⟩ := hu
    exact ⟨v, ⟨v.2, hv⟩, hvu⟩
  have h2 := hθ s ⟨t, ht, hst.symm⟩
  have h3 : θ s = t := hinj h2.1 ht (h2.2.trans hst)
  refine ⟨θ, h3, fun N hN' => ?_, ?_⟩
  · rw [h3] at hN'
    show ∀ᶠ u in 𝓝 s, θ u ∈ N
    filter_upwards [hN hN'] with u hu
    obtain ⟨v, hv, hvu⟩ := hu
    have h4 := hθ u ⟨v, hv.1, hvu⟩
    rw [hinj h4.1 hv.1 (h4.2.trans hvu.symm)]
    exact hv.2
  · filter_upwards [hN univ_mem] with u hu
    obtain ⟨v, hv, hvu⟩ := hu
    exact hθ u ⟨v, hv.1, hvu⟩

/-- Further conditions do not change the equation. -/
private theorem fst_withVectors_apply {X Y Z Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {k : ℕ} (L : X →L[ℝ] Y × Φ) (q : X →L[ℝ] Z →L[ℝ] ℝ)
    (b b' : Fin k → Z) (x : X) : (withVectors L q b x).1 = (withVectors L q b' x).1 := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {P : Family F Λ}
  {K : Set (Λ × (M → FormSpace))} [(P.problem fun _ _ => ()).IsInvariant K] {V V' : Set U}
  {γ γ' : U → (P.problem fun _ _ => ()).SolutionSpace K} {s : U}

omit [I.Boundaryless] [T2Space M] in
/-- On a closed manifold the constant function is a cut-off. -/
private theorem isSlowCutoff_one : T.IsSlowCutoff fun _ _ => 1 where
  contMDiff _ := contMDiff_const
  hasCompactSupport _ := .of_compactSpace _
  abs_le_one _ _ := by simp
  tendsto _ := tendsto_const_nhds
  tendsto_deriv i := by
    have h1 : frameDeriv T.frame i (fun _ : M => (1 : ℝ)) = 0 := funext fun x => by
      simp [frameDeriv]
      rfl
    simp [h1]

omit [NormedSpace ℝ U] in
/-- Near a point a Lipschitz map changes distances by a factor. -/
private theorem exists_edist_le {X : Type*} [PseudoEMetricSpace X] {f : U → X} (hV : IsOpen V)
    (hf : LocallyLipschitzOn V f) (hs : s ∈ V) :
    ∃ B : ℝ≥0, ∀ᶠ u in 𝓝 s, edist (f u) (f s) ≤ B * edist u s := by
  obtain ⟨B, N, hN, hB⟩ := hf hs
  rw [hV.nhdsWithin_eq hs] at hN
  exact ⟨B, eventually_of_mem hN fun u hu => hB hu (mem_of_mem_nhds hN)⟩

omit [NormedSpace ℝ U] in
/-- **To first order the inner products with the kernel** agree for two families which parametrise
the same orbits. -/
private theorem eventually_product_le (hV : IsOpen V) (hV' : IsOpen V')
    (hγ : LocallyLipschitzOn V γ) (hγ' : LocallyLipschitzOn V' γ') {θ : U → U} (hs : s ∈ V)
    (ht : θ s ∈ V') (hθ : ContinuousAt θ s) (hst : γ s = γ' (θ s))
    (hmk : ∀ᶠ u in 𝓝 s, (OrbitSpace.mk (γ' (θ u)) : OrbitSpace F.boundedGaugeGroup _) =
      OrbitSpace.mk (γ u)) {C : ℝ≥0} (hC : F.HasGap (γ s).field C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((γ s).parameter, (γ s).field) L)
    {y : Λ × F.imaginaryForms.jets} (hy : L y = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u in 𝓝 s, |P.product (γ s).parameter (y.1, F.imaginaryForms.jetValue y.2)
      (((γ u).parameter, F.theory.difference (γ s).field (γ u).field) -
        ((γ' (θ u)).parameter, F.theory.difference (γ' (θ s)).field (γ' (θ u)).field))| ≤
      c * (‖θ u - θ s‖ + ‖u - s‖) := by
  obtain ⟨B, hB⟩ := exists_edist_le hV hγ hs
  obtain ⟨B', hB'⟩ := exists_edist_le hV' hγ' ht
  have h0 (l : Λ) (A : M → FormSpace) (hA : F.IsConnection A) (x : M) : P.term l A x 0 = 0 := by
    obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
    rw [← hQ]
    exact Q.apply_zero x hA
  lift c to ℝ≥0 using hc.le
  have hc' : 0 < c / (B + B' + 1) := div_pos (NNReal.coe_pos.1 hc) (by positivity)
  have h1 := Problem.SolutionSpace.eventually_inner_le (P := P.problem fun _ _ => ())
    P.isSmoothFamily_metric P.isCompact_core (fun l _ hx => P.metric_eq_one l hx)
    isSlowCutoff_one h0 (γ s) hC hL hy hc'
  have h2 : Tendsto (fun u => (γ u, γ' (θ u))) (𝓝 s) (𝓝 (γ s, γ s)) := by
    refine (hγ.continuousOn.continuousAt (hV.mem_nhds hs)).prodMk_nhds ?_
    rw [hst]
    exact (hγ'.continuousOn.continuousAt (hV'.mem_nhds ht)).comp hθ
  filter_upwards [h2.eventually h1, hB, hθ.eventually hB', hmk] with u a1 a2 a3 a4
  obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 a4.symm
  have h3 : (γ u).parameter = (γ' (θ u)).parameter := by
    rw [← hg, Problem.SolutionSpace.parameter_smul]
  have h4 : P.product (γ s).parameter (y.1, F.imaginaryForms.jetValue y.2)
      (((γ u).parameter, F.theory.difference (γ s).field (γ u).field) -
        ((γ' (θ u)).parameter, F.theory.difference (γ' (θ s)).field (γ' (θ u)).field)) =
      ⟪P.spaces.embedding (γ s).parameter (F.imaginaryForms.jetValue y.2),
        P.spaces.embedding (γ s).parameter (F.theory.difference (γ s).field (γ u).field -
          F.theory.difference (γ s).field (γ' (θ u)).field)⟫ := by
    have h5 (l : Λ) (x z : Λ × Lp (ImaginaryForm 4) 2 T.volume) : P.product l x z =
      inner ℝ (toEuclidean x.1) (toEuclidean z.1) +
        inner ℝ (P.spaces.embedding l x.2) (P.spaces.embedding l z.2) := rfl
    rw [h5, ← hst, h3]
    simp
  rw [h4, ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine (a1 ⟨g, hg⟩).trans ?_
  rw [← hst] at a3
  refine (mul_le_mul_right (add_le_add a2 a3) _).trans ?_
  have h5 (b b' x x' : ℝ≥0) : c / (b + b' + 1) * (b * x + b' * x') ≤ c * (x' + x) := by
    refine (mul_le_mul_right (b := b * x + b' * x') (c := (b + b' + 1) * (x' + x)) ?_ _).trans_eq ?_
    · rw [add_comm x' x, mul_add]
      exact add_le_add (mul_le_mul_left (le_add_right le_self_add) _)
        (mul_le_mul_left (le_add_right le_add_self) _)
    · rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have h6 : ENNReal.ofReal (c * (‖θ u - θ s‖ + ‖u - s‖)) =
      (c * (‖θ u - θ s‖₊ + ‖u - s‖₊) : ℝ≥0) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [h6, edist_nndist, edist_nndist, nndist_eq_nnnorm, nndist_eq_nnnorm]
  exact_mod_cast h5 B B' ‖u - s‖₊ ‖θ u - θ s‖₊

variable [FiniteDimensional ℝ U] {t : U}

omit [(P.problem fun _ _ => ()).IsInvariant K] in
/-- **Derivatives of two families of solutions** with the same inner products with the kernel of the
linearised problem differ by gauge directions. -/
private theorem exists_variation_eq (hV : IsOpen V) (hV' : IsOpen V')
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hf' : F.forms.IsSmoothFamily V' fun u => (γ' u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V)
    (hp' : ContDiffOn ℝ ∞ (fun u => (γ' u).parameter) V') (hs : s ∈ V) (ht : t ∈ V')
    (hst : γ s = γ' t) {C : ℝ≥0} (hC : F.HasGap (γ s).field C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((γ s).parameter, (γ s).field) L) {v v' : U}
    (h0 : ∀ y, L y = 0 → P.product (γ s).parameter (y.1, F.imaginaryForms.jetValue y.2)
      (Problem.SolutionSpace.velocity γ s v) = P.product (γ s).parameter
        (y.1, F.imaginaryForms.jetValue y.2) (Problem.SolutionSpace.velocity γ' t v')) :
    ∃ ξ : M → ℍ[ℝ], F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧ variation (fun u => (γ u).field) s v =
      variation (fun u => (γ' u).field) t v' + F.covForm (γ s).field ξ := by
  obtain ⟨J, -, hJ⟩ := Problem.SolutionSpace.exists_velocity_eq hV hf hp hs
  obtain ⟨J', -, hJ'⟩ := Problem.SolutionSpace.exists_velocity_eq hV' hf' hp' ht
  obtain ⟨h1, h2⟩ := hJ v
  obtain ⟨h3, h4⟩ := hJ' v'
  have h5 := Family.ae_linearization_velocity hV hf hp hs hL v h2
  have h6 := Family.ae_linearization_velocity hV' hf' hp' ht (hst ▸ hL) v' h4
  have hJJ : F.imaginaryForms.IsJet (J v - J' v').1 fun x =>
      imaginaryPart (variation (fun u => (γ u).field) s v x) -
        imaginaryPart (variation (fun u => (γ' u).field) t v' x) := h2.sub h4
  have h7 : L (fderiv ℝ (fun u => (γ u).parameter) s v - fderiv ℝ (fun u => (γ' u).parameter) t v',
      J v - J' v') = L (fderiv ℝ (fun u => (γ u).parameter) s v, J v) -
        L (fderiv ℝ (fun u => (γ' u).parameter) t v', J' v') := by
    rw [← map_sub, Prod.mk_sub_mk]
  obtain ⟨-, ξ, h8, h9, h10⟩ := Family.exists_eq_covForm (γ s).isSolution hC hL hJJ
    (l := fderiv ℝ (fun u => (γ u).parameter) s v - fderiv ℝ (fun u => (γ' u).parameter) t v')
    (by
      filter_upwards [h5, h6, Lp.coeFn_sub (L (fderiv ℝ (fun u => (γ u).parameter) s v, J v)).1
        (L (fderiv ℝ (fun u => (γ' u).parameter) t v', J' v')).1] with x a1 a2 a3 i
      rw [h7, Prod.fst_sub, a3, Pi.sub_apply, map_sub, PiLp.sub_apply, a1, a2, sub_zero])
    (fun y hy => by
      have h11 := h0 y hy
      rw [h1, h3, ← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, ← map_sub] at h11
      exact h11)
  have h11 {V : Set U} {γ : U → (P.problem fun _ _ => ()).SolutionSpace K} {s : U} (hV : IsOpen V)
      (hf : F.forms.IsSmoothFamily V fun u => (γ u).field) (hs : s ∈ V) (v : U) (x : M) :
      toForm (imaginaryPart (variation (fun u => (γ u).field) s v x)) =
        variation (fun u => (γ u).field) s v x :=
    toForm_imaginaryPart ((QuaternionBundle.isConnection_fderiv hV hf
      (fun u _ => (γ u).isSolution.isField.1.2) hs v).2 x)
  refine ⟨ξ, h8, h9, funext fun x => ?_⟩
  rw [← h10, Pi.add_apply, map_sub, h11 hV hf hs, h11 hV' hf' ht, add_sub_cancel]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ U] [NormedAddCommGroup U]
  [NormedSpace ℝ U] in
/-- The relative sign of two operators with the sign `1`. -/
private theorem relSign_eq_one {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] {S : Set (M → FormSpace)} (o : P.Signs S) {z : Λ × (M → FormSpace)}
    (hz : z.2 ∈ S)
    {A B : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hA : .fst ℝ _ Φ ∘L A ∘L .inr ℝ Λ _ = (P.problem fun _ _ => ()).fieldOperator z)
    (hi : A.IsInvertible) (hi' : B.IsInvertible) (h : ∀ x, (B x).1 = (A x).1)
    (h1 : o.sgn z A = 1) (h2 : o.sgn z B = 1) : relSign A B = 1 := by
  have hsgn (A : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ) :
      o.sgn z A = o.signOf (⟨z, hz⟩ : T.FieldSpace {z | z.2 ∈ S}) A := dif_pos hz
  rw [hsgn] at h1 h2
  have h3 := o.signOf_eq_mul_relSign (z := (⟨z, hz⟩ : T.FieldSpace {z | z.2 ∈ S})) hA hi hi' h
  rwa [h1, h2, one_mul, eq_comm] at h3

/-- **Changes to a positive family** are differentiable.  The derivatives of both families have the
same products with the kernel of the linearised problem. -/
theorem Family.Signs.IsPositiveFamily.exists_hasFDerivAt {S : Set (M → FormSpace)} {o : P.Signs S}
    {k : ℕ} {e : Basis (Fin k) ℝ U} (h' : o.IsPositiveFamily e V' γ') (hV : IsOpen V)
    (hγ : IsOpenEmbedding (V.domRestrict fun u =>
      (OrbitSpace.mk (γ u) : OrbitSpace F.boundedGaugeGroup _)))
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V) (ht : t ∈ V')
    (hst : γ s = γ' t) {C : ℝ≥0} (hC : F.HasGap (γ s).field C) :
    ∃ (θ : U → U) (θ' : U →L[ℝ] U), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, (OrbitSpace.mk (γ' (θ u)) : OrbitSpace F.boundedGaugeGroup _) =
        OrbitSpace.mk (γ u)) ∧
      ∀ y, (P.problem fun _ _ => ()).linearization ((γ s).parameter, (γ s).field) y = 0 → ∀ v,
        P.product (γ s).parameter (y.1, F.imaginaryForms.jetValue y.2)
          (Problem.SolutionSpace.velocity γ s v) = P.product (γ s).parameter
            (y.1, F.imaginaryForms.jetValue y.2) (Problem.SolutionSpace.velocity γ' t (θ' v)) := by
  obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨L, hL⟩ := P.exists_isLinearization (z := ((γ s).parameter, (γ s).field))
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (γ s).isSolution.isField hD
  have hi' := h'.isInvertible t ht
  rw [← hst] at hi'
  obtain ⟨θ', h1, h3⟩ := exists_hasFDerivAt_of_withVectors
    (B := Problem.SolutionSpace.velocity γ s) hi'
  obtain ⟨θ, hθs, hθc, hθ⟩ := exists_transition hV hγ h'.isOpenEmbedding hs ht
    (congrArg OrbitSpace.mk hst)
  have hl := Problem.SolutionSpace.locallyLipschitzOn hV hf hp
  have hl' := Problem.SolutionSpace.locallyLipschitzOn h'.isOpen h'.isSmoothFamily
    h'.contDiffOn_parameter
  obtain ⟨-, hd, -⟩ := Problem.SolutionSpace.exists_velocity_eq hV hf hp hs
  obtain ⟨-, hd', -⟩ := Problem.SolutionSpace.exists_velocity_eq h'.isOpen h'.isSmoothFamily
    h'.contDiffOn_parameter ht
  subst hθs
  refine ⟨θ, θ', rfl, h3 hθc hd hd' (by rw [hst]) fun y hy c hc => ?_, hθ.mono fun u hu => hu.2, h1⟩
  rw [hL.linearization_eq] at hy
  exact eventually_product_le hV h'.isOpen hl hl' hs ht hθc hst (hθ.mono fun u hu => hu.2) hC hL hy
    hc

/-- **Changes between positive families** which agree at one point. -/
private theorem exists_change_of_eq {S : Set (M → FormSpace)} {o : P.Signs S} {k : ℕ}
    {e : Basis (Fin k) ℝ U} (h : o.IsPositiveFamily e V γ) (h' : o.IsPositiveFamily e V' γ')
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S) (hs : s ∈ V) (ht : t ∈ V')
    (hst : γ s = γ' t) {C : ℝ≥0} (hC : F.HasGap (γ s).field C) {l : ℕ}
    {Ω : SectionForm M FormSpace l} {𝒟 : Set (M → FormSpace)} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : (γ s).field ∈ 𝒟) :
    ∃ (θ : U → U) (θ' : U →L[ℝ] U), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, (OrbitSpace.mk (γ' (θ u)) : OrbitSpace F.boundedGaugeGroup _) =
        OrbitSpace.mk (γ u)) ∧ 0 < θ'.det ∧ Ω.pullback (fun u => (γ u).field) s =
          (Ω.pullback (fun u => (γ' u).field) t).compContinuousLinearMap θ' := by
  obtain ⟨θ, θ', hθs, hθ, hmk, h1⟩ := h'.exists_hasFDerivAt h.isOpen h.isOpenEmbedding
    h.isSmoothFamily h.contDiffOn_parameter hs ht hst hC
  have hz := (γ s).isSolution
  obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨L, hL⟩ := P.exists_isLinearization (z := ((γ s).parameter, (γ s).field))
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hz.isField hD
  have hi := h.isInvertible s hs
  have hi' := h'.isInvertible t ht
  rw [← hst] at hi'
  have h2 := relSign_withVectors hi hi' h1
  rw [hL.linearization_eq] at h1
  refine ⟨θ, θ', hθs, hθ, hmk, ?_, ?_⟩
  · have h4 := (fst_comp_withVectors L (P.product (γ s).parameter ∘L
      (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue) fun i =>
        Problem.SolutionSpace.velocity γ' t (e i)).trans
          (Family.fst_comp_eq_fieldOperator hL hz.isField)
    rw [← hL.linearization_eq] at h4
    have h5 := h'.sgn_eq_one t ht
    rw [← hst] at h5
    have h6 := relSign_eq_one o (z := ((γ s).parameter, (γ s).field)) (hS (γ s)) h4 hi' hi
      (fst_withVectors_apply _ _ _ _) h5 (h.sgn_eq_one s hs)
    refine sign_eq_one_iff.1 ?_
    have h7 := h2.symm.trans h6
    generalize SignType.sign θ'.det = σ at h7 ⊢
    revert h7
    cases σ <;> decide
  · ext v
    choose ξ hξ hξ0 h4 using fun i => exists_variation_eq h.isOpen h'.isOpen h.isSmoothFamily
      h'.isSmoothFamily h.contDiffOn_parameter h'.contDiffOn_parameter hs ht hst hC hL
        (v := v i) (v' := θ' (v i)) fun y hy => h1 y hy (v i)
    rw [SectionForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      SectionForm.pullback_apply, ← hst, funext h4]
    exact alternatingMap_add_eq (Ω (γ s).field) (c := fun i => F.covForm (γ s).field (ξ i))
      fun y i hy => hΩ.apply_eq_zero h𝒟 hz.isField.1 (hξ i) (hξ0 i) hy

/-- **Changes between positive families** of solutions: they have positive determinants, and the
pull-backs of basic forms correspond to each other. -/
theorem Family.Signs.IsPositiveFamily.exists_change {S : Set (M → FormSpace)} {o : P.Signs S}
    {k : ℕ} {e : Basis (Fin k) ℝ U} (h : o.IsPositiveFamily e V γ) (h' : o.IsPositiveFamily e V' γ')
    (ho : o.IsInvariant) (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S)
    (hs : s ∈ V) (ht : t ∈ V')
    (hst : (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk (γ' t))
    {C : ℝ≥0} (hC : F.HasGap (γ' t).field C) {l : ℕ} {Ω : SectionForm M FormSpace l}
    {𝒟 : Set (M → FormSpace)} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ 𝒟) :
    ∃ (θ : U → U) (θ' : U →L[ℝ] U), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, (OrbitSpace.mk (γ' (θ u)) : OrbitSpace F.boundedGaugeGroup _) =
        OrbitSpace.mk (γ u)) ∧ 0 < θ'.det ∧ Ω.pullback (fun u => (γ u).field) s =
          (Ω.pullback (fun u => (γ' u).field) t).compContinuousLinearMap θ' := by
  obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 hst
  have hmk (u : U) : (OrbitSpace.mk (g • γ u) : OrbitSpace F.boundedGaugeGroup _) =
      OrbitSpace.mk (γ u) := (OrbitSpace.mk_eq_iff.2 ⟨g, rfl⟩).symm
  have h1 := exists_change_of_eq (h.smul ho hS g) h' hS hs ht hg (hg.symm ▸ hC) hΩ (h𝒟 _)
  rw [hΩ.pullback_smul h.isOpen h.isSmoothFamily hs (h𝒟 _) g] at h1
  simpa only [hmk] using h1

end FurtherProofs.InstantonKnot
