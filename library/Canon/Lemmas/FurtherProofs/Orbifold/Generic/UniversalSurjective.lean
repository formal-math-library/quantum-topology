/-
The linearised equation with variable perturbations is onto, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndsDetection
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermsOnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.UniversalCharts

/-!
# The linearised equation with variable perturbations over orbifolds

Let the equations in a family of equations of anti-self-duality have unique continuation from some
of the ends, and let further perturbations on these ends detect the coclosed forms on the slices.
If these perturbations are parameters, then the linearised equation is onto at each solution with
regular limits.

## Main results

* `FurtherProofs.Orbifold.Family.surjective_universal_of_detectsAt`,
  `FurtherProofs.Orbifold.Family.surjective_universal`: the linearised equation is onto.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.InstantonKnot (DeterminesOn ImaginaryForm Represents toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Operators

variable {Λ U J Y Y' Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [CompleteSpace Y']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- An operator with parameters and conditions on them is onto if only zero is orthogonal to its
values for given conditions. -/
private theorem surjective_of_forall_inner_eq_zero {L : (Λ × U) × J →L[ℝ] Y × Φ} (i : Y ≃L[ℝ] Y')
    (hF : (L ∘L .inr ℝ (Λ × U) J).IsFredholm) (h0 : ∀ u a, (L ((0, u), a)).2 = 0)
    (hΦ : ∀ φ, ∃ l, (L ((l, 0), 0)).2 = φ)
    (h : ∀ p : Y', (∀ u a, ⟪p, i (L ((0, u), a)).1⟫ = 0) → p = 0) : Surjective L := by
  obtain ⟨v, hv⟩ := hF.exists_isQuasiInverse
  have h1 : (LinearMap.inl ℝ Y Φ).IsQuasiInverse (LinearMap.fst ℝ Y Φ) := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => Prod.ext ?_ ?_)).mpr
        ((LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inr ℝ Y Φ)).comp_right
          (LinearMap.snd ℝ Y Φ)) <;> simp
    · exact (congrArg LinearMap.HasFiniteRange (sub_eq_zero.2 rfl)).mpr .zero
  have h2 : ((i : Y →L[ℝ] Y') ∘L .fst ℝ Y Φ ∘L L ∘L .inr ℝ (Λ × U) J).IsFredholm :=
    .of_isQuasiInverse (v := v ∘L .inl ℝ Y Φ ∘L (i.symm : Y' →L[ℝ] Y))
      ((hv.comp h1).comp i.isQuasiInverse)
  have h3 := PropertyP.surjective_of_forall_inner_eq_zero h2
    (L := (i : Y →L[ℝ] Y') ∘L .fst ℝ Y Φ ∘L L ∘L (ContinuousLinearMap.inr ℝ Λ U).prodMap (.id ℝ J))
    (fun a => ⟨(0, a), rfl⟩) fun p hp => h p fun u a => hp (u, a)
  rintro ⟨y, φ⟩
  obtain ⟨l, hl⟩ := hΦ φ
  obtain ⟨⟨u, a⟩, hua⟩ := h3 (i (y - (L ((l, 0), 0)).1))
  refine ⟨((l, 0), 0) + ((0, u), a), ?_⟩
  rw [map_add]
  refine Prod.ext ?_ ?_
  · exact (congrArg _ (i.injective hua)).trans (add_sub_cancel _ _)
  · exact (congrArg₂ _ hl (h0 u a)).trans (add_zero _)

end Operators

/-- Functions which determine the continuous ones, at other times. -/
private theorem determinesOn_comp_add {β : ℕ → ℝ → ℝ} {O : Set ℝ} (h : DeterminesOn β O) (c : ℝ) :
    DeterminesOn (fun j t => β j (t + c)) ((· + c) ⁻¹' O) := fun U hU hUO g hg h0 t ht => by
  have h1 : ContinuousOn (fun s => g (s - c)) ((· - c) ⁻¹' U) :=
    hg.comp (by fun_prop) fun _ h => h
  have h2 := h ((· - c) ⁻¹' U) (hU.preimage (by fun_prop))
    (fun s hs => by simpa using hUO hs) (fun s => g (s - c)) h1 (fun j hj => ?_) (t + c)
    (by simpa using ht)
  · simpa using h2
  · rw [← integral_add_right_eq_self _ c]
    simpa using h0 j ((tsupport_comp_subset_preimage (β j) (by fun_prop)).trans fun s hs => by
      simpa using hj hs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace}
  {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {κ₀ : Set κ}

omit [SigmaCompactSpace M] in
/-- Detection at a solution. -/
private theorem eq_zero_of_detects
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {Z : M → Set M}
    (hZ : ∀ k x, ∀ y ∈ Z x, x ∈ (W.endAt k).map.target ∨ y ∈ (W.endAt k).map.target →
      x ∈ (W.endAt k).map.target ∧ y ∈ (W.endAt k).map.target ∧
        ((W.endAt k).map.symm y).1 = ((W.endAt k).map.symm x).1)
    (hc : F.HasContinuation Z {x | ∃ k ∈ κ₀, x ∈ (W.endAt k).map.target}) {P : Perturbation F}
    (hP : F.DependsOn Z P.toFun) (hA : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (h𝓣 : ∀ k ∈ κ₀, ∀ t, 0 < ε k * t → SliceTerm.DetectsAt (𝓣 k) ((W.toEnd k).slice A t))
    (hs : ∀ k, P.IsSymmetricOn (W.endAt k).map.target)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) {p : Lp (ImaginaryForm 4) 2 T.volume}
    (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0)
    (h : ∀ k, ∃ a b, a < b ∧ (∀ t ∈ Ioo a b, 0 < ε k * t) ∧ ∃ β, DeterminesOn β (Ioo a b) ∧
      ∀ S ∈ 𝓣 k, ∀ j, ∃ Q : Perturbation F,
        (W.toEnd k).IsWeightedTerm S (β j) {t | 0 < ε k * t} Q.toFun ∧
          (∃ K, IsCompact K ∧ ∀ x ∉ K ∩ (W.endAt k).map.target, Q.toFun A x = 0) ∧
            ∫ x, ⟪toForm (p x), Q.toFun A x⟫ ∂T.volume = 0) : p = 0 := by
  refine W.eq_zero_of_detects hM hZ hc hP hA hb hC hp fun k hk => ?_
  obtain ⟨a, b, hab, hab0, β, hβ, hS⟩ := h k
  refine ⟨a, b, hab, hab0, (hs k).mono ?_, 𝓣 k, β, hβ, fun t ht => h𝓣 k hk t (hab0 t ht), hS⟩
  rintro _ ⟨⟨t, y⟩, ht, rfl⟩
  exact (W.endAt k).map.map_source (((W.endAt k).mem_source_map _).2 (hab0 t ht))

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Family

omit [SigmaCompactSpace M] in
/-- Detection for the metric of the parameter of the solution. -/
private theorem eq_zero_of_detects {P : Family F Λ} {l : Λ} {c : Λ → (M → FormSpace) → Φ}
    (hz : (P.problem c).IsSolution (l, A))
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, A) L)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {R : ℝ}
    (hP : (P.metric l, P.term l) ∈ W.continuationData R κ₀)
    (h𝓣 : ∀ k ∈ κ₀, ∀ t, R < ε k * t → SliceTerm.DetectsAt (𝓣 k) ((W.toEnd k).slice A t))
    (hs : ∀ Q : Perturbation F, Q.toFun = P.term l → ∀ k,
      Q.IsSymmetricOn {x | x ∈ (W.endAt k).map.target ∧ R < W.time x})
    {D : PerturbationSpace F X} (hD : D.IsDetecting W 𝓣 R)
    {p : Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume}
    (hp : ∀ K, ∫ x, ⟪p x, (L (0, K)).1 x⟫ ∂(T.stretch (P.metric l)).volume = 0)
    (hp' : ∀ v, ∫ x, ⟪toForm (p x), (D.perturbation v).toFun A x⟫
      ∂(T.stretch (P.metric l)).volume = 0) : p = 0 := by
  obtain ⟨e, v, L', hv, hL', hz', hL''⟩ := exists_rebase hz hL
  obtain ⟨Q, -, hQ, -, -⟩ := (P.rebase l).exists_perturbation l
  have hR := (QuaternionBundle.Ends.pos_of_mem_continuationData hP).le
  obtain ⟨⟨r, -, hrR, h1⟩, Z, hZ, hc, hPZ⟩ := hP
  have h1 (x : M) (hx : R < W.time x) : (P.metric l).toFun x = 1 := h1 x (hrR.trans hx)
  let W' := W.stretch hR h1
  have hW' (k : κ) : (W'.endAt k).map.target = {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} :=
    W.target_stretch hR h1 k
  have ht (k : κ) {t : ℝ} : ε k * (t + ε k * R) = ε k * t + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  obtain ⟨S, hS⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  have hC := (F.stretch (P.metric l)).imaginaryForms.isEmbedded hS
  have hA' := hz'.isField
  have hsol := isSolution_of_metric_eq_one (P.rebase_metric_self l) hQ hz'
  refine Orbifold.eq_zero_of_detects (W := W') (𝓣 := 𝓣) (κ₀ := κ₀) ?_
    (fun k x y hy hxy => hZ.stretch hR h1 hy hxy) (fun f g hfg h0 => hc (P.metric l) R f g hfg ?_)
      (P := Q) (hQ ▸ hPZ.stretch) hsol hA'.2 (fun k hk t h0 => ?_) (fun k => ?_) hC (fun K => ?_)
        fun k => ?_
  · exact fun U hU hne => let ⟨y, hy, h⟩ := W.isEndSystem.exists_lt hU (hM U hU hne) R
      ⟨y, hy, sub_pos.2 h⟩
  · filter_upwards [h0] with x hx ⟨hr, k, hk, hxk⟩ using hx ⟨k, hk, (hW' k).superset ⟨hxk, hr⟩⟩
  · rw [W.slice_stretch hR _ _ h0]
    exact h𝓣 k hk _ (by linarith [ht k (t := t)])
  · obtain ⟨Q', -, hQ', -, -⟩ := P.exists_perturbation l
    rw [hW']
    refine ((hs Q' hQ' k).stretch P.isCompact_core (fun _ => P.metric_eq_one l) fun x hx =>
      h1 x hx.2).congr fun B _ => ?_
    rw [hQ]
    exact (congrFun hQ' _).symm
  · obtain ⟨K, rfl⟩ := e.surjective K
    rw [← linearization_apply_zero (P.rebase_metric_self l) hQ hA'.1 hL'' hA'.2 hC, hL',
      L2.inner_def]
    refine (integral_congr_ae ?_).trans (hp K)
    filter_upwards [hv (L (0, K)).1] with x hx
    rw [hx]
  · obtain ⟨a, b, hab, hab0, β, hβ, h⟩ := hD.exists_determinesOn k
    have h2 : (· + ε k * R) ⁻¹' Ioo a b = Ioo (a - ε k * R) (b - ε k * R) := by simp
    refine ⟨_, _, sub_lt_sub_right hab (ε k * R), fun t h0 => ?_, _,
      h2 ▸ determinesOn_comp_add hβ (ε k * R), fun S hS j => ?_⟩
    · linarith [hab0 _ (h2 ▸ h0 : t ∈ (· + ε k * R) ⁻¹' Ioo a b), ht k (t := t)]
    obtain ⟨v, hv, hv0⟩ := h S hS j
    have h3 : ((D.perturbation v).stretch P.isCompact_core fun _ => P.metric_eq_one l).toFun
      ((P.metric l).components A) = (D.perturbation v).toFun A := Perturbation.stretch_toFun ..
    refine ⟨(D.perturbation v).stretch P.isCompact_core fun _ => P.metric_eq_one l,
      W.isWeightedTerm_stretch hR h1 hv, ⟨D.domain, D.isSummable.isCompact, fun x hx => ?_⟩, ?_⟩
    · rw [h3]
      by_cases hxD : x ∈ D.domain
      · exact hv0 A x fun hxk => hx ⟨hxD, (hW' k).superset ⟨hxk, hD.lt_time hxD⟩⟩
      · exact (D.perturbation v).eq_zero hxD
    · rw [h3]
      exact hp' v

omit [SigmaCompactSpace M] [Finite κ] in
/-- **Solutions with regular limits** are irreducible on the slices of the ends where the metric is
constant. -/
private theorem eq_zero_of_covForm_slice {P : Family F Λ} {l : Λ} {c : Λ → (M → FormSpace) → Φ}
    (hz : (P.problem c).IsSolution (l, A)) {R : ℝ} (hR : 0 ≤ R)
    (h1 : ∀ x, R < W.time x → (P.metric l).toFun x = 1) (hx : A ∈ W.withLimits x) {k : κ}
    (hN : (N k).term.IsRegular)
    (hq : ∃ C, ∀ A, F.IsConnection A → ∀ t, R < ε k * t → ∃ q,
      (N k).bundle.HasSymmetries ((W.toEnd k).slice A t) q C ∧
        ∀ y, P.term l A ((W.endAt k).map (t, y)) = liftForm (q y)) {t : ℝ} (ht : R < ε k * t)
    {ψ : (N k).Slice → ℍ[ℝ]} (hψ : (N k).bundle.IsTest ψ)
    (h0 : (N k).bundle.covForm ((W.toEnd k).slice A t) ψ = 0) : ψ = 0 := by
  let e := (P.problem c).transferRebase P.isCompact_core fun _ => P.metric_eq_one l
  obtain ⟨Q, -, hQ, -, -⟩ := (P.rebase l).exists_perturbation l
  have h2 : (F.stretch (P.metric l)).IsSolution Q.toFun ((P.metric l).components A) :=
    isSolution_of_metric_eq_one (P.rebase_metric_self l) hQ ((P.problem c).transferRebase_field
      P.isCompact_core (fun _ => P.metric_eq_one l) A ▸ (e.isomorphism.isSolution_iff l A).2 hz)
  have h3 (t : ℝ) : ε k * (t + ε k * R) = ε k * t + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  obtain ⟨C, hC⟩ := hq
  have h4 : 0 < ε k * (t - ε k * R) := by
    linarith [(congrArg (ε k * ·) (sub_add_cancel t (ε k * R))).symm.trans (h3 (t - ε k * R))]
  refine QuaternionBundle.Ends.eq_zero_of_covForm_slice (W := W.stretch hR h1) h2
    ((W.mem_withLimits_stretch hR h1 hz.isField.1 x).2 hx) hN le_rfl (C := C) (fun s hs => ?_) h4 hψ
      (by rwa [W.slice_stretch hR _ _ h4, sub_add_cancel])
  obtain ⟨q, hq, h⟩ := hC A hz.isField.1 (s + ε k * R) (by linarith [h3 s])
  refine ⟨q, ?_, fun y => ?_⟩
  · rw [W.slice_stretch hR _ _ hs]
    exact hq
  · rw [hQ, ← h y]
    exact congrArg (fun B => P.term l B _) ((P.metric l).components_inv A)

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {ι : Type} [Fintype ι] {P : Family F Λ}
  {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
include hb

/-- **The linearised equation with variable perturbations is onto** if only zero is orthogonal to
its values for fixed parameters and to the perturbations. -/
theorem surjective_universal_of_forall (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f) {l : Λ} {w : ι → X}
    (hz : (P.universal D b fun l _ => f l).IsSolution ((l, w), A)) (hx : A ∈ W.withLimits x) {i : ι}
    (hi : b i l ≠ 0) (hfz : Surjective (fderiv ℝ f l))
    {L : (Λ × (ι → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.universal D b fun l _ => f l).IsLinearization ((l, w), A) L)
    (h : ∀ p : Lp (ImaginaryForm 4) 2 (T.stretch ((P.withTerms D w hb).metric l)).volume,
      (∀ K, ∫ x, ⟪p x, (L (0, K)).1 x⟫
        ∂(T.stretch ((P.withTerms D w hb).metric l)).volume = 0) →
      (∀ v, ∫ x, ⟪toForm (p x), (D.perturbation v).toFun A x⟫
        ∂(T.stretch ((P.withTerms D w hb).metric l)).volume = 0) → p = 0) : Surjective L := by
  classical
  have hA := hz.isField
  have hFr := (isFredholm_universal hb hW hM hN hf hz hx hL).1
  have hLw := isLinearization_withTerms hb hA.1 hL
  obtain ⟨-, v, -, hv, -⟩ := exists_rebase ((isSolution_withTerms_iff hb).2 hz) hLw
  have h3 (u : ι → X) := linearization_universal_apply hb hA.1 hL u
  have h4 (w' : X) : ∃ u, Represents (L ((0, u), 0)).1 ((D.perturbation w').toFun A) := by
    set u : ι → X := Pi.single i ((b i l)⁻¹ • w')
    have h5 : (D.perturbation w').toFun A = ∑ j, b j l • (D.perturbation (u j)).toFun A := by
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
        show u i = _ from Pi.single_eq_same .., D.perturbation_smul_toFun hA.1, smul_smul,
        mul_inv_cancel₀ hi, one_smul]
      rw [show u j = 0 from Pi.single_eq_of_ne hj _]
      have h6 := D.perturbation_smul_toFun hA.1 0 0
      rw [zero_smul, zero_smul] at h6
      rw [h6, smul_zero]
    exact ⟨u, h5 ▸ (h3 u).1⟩
  have h5 (p : Lp (ImaginaryForm 4) 2 (T.stretch ((P.withTerms D w hb).metric l)).volume) (y) :
      ⟪p, v y⟫ = ∫ x, ⟪p x, y x⟫ ∂(T.stretch ((P.withTerms D w hb).metric l)).volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv y] with x hx
    rw [hx]
  refine surjective_of_forall_inner_eq_zero v hFr (fun u K => ?_) (fun φ => ?_) fun p hp =>
    h p (fun K => (h5 p _).symm.trans (hp 0 K)) fun w' => ?_
  · have h6 : ((0, u), K) = (((0 : Λ), u), (0 : F.imaginaryForms.jets)) + ((0, 0), K) := by simp
    rw [h6, map_add, Prod.snd_add, (h3 u).2, zero_add]
    exact linearization_apply_zero_snd hLw K
  · obtain ⟨l', hl⟩ := hfz φ
    have h6 : HasDerivAt (fun s : ℝ => l + s • l') l' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l').const_add l
    have h7 : HasDerivAt (fun s : ℝ => f (l + s • l')) (fderiv ℝ f l l') 0 :=
      (hf.differentiable (by simp) l).hasFDerivAt.comp_hasDerivAt_of_eq 0 h6 (by simp)
    exact ⟨l', (hL (l', 0) 0 0 .zero).2.unique (hl ▸ h7)⟩
  · obtain ⟨u, hu⟩ := h4 w'
    refine Eq.trans (integral_congr_ae ?_) ((h5 p _).symm.trans (hp u 0))
    have h6 : (T.stretch ((P.withTerms D w hb).metric l)).volume ≪ T.volume := by
      rw [MetricFrame.Stretch.volume_stretch]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [h6.ae_le hu] with x hx
    rw [← toForm.inner_map_map, hx]

/-- **The linearised equation with variable perturbations is onto** if these detect the coclosed
forms on the slices of the solution, on ends from which the equation has unique continuation. -/
theorem surjective_universal_of_detectsAt {R : ℝ} (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f) (hD : D.IsDetecting W 𝓣 R)
    {z : (Λ × (ι → X)) × (M → FormSpace)}
    (h𝓣 : ∀ k ∈ κ₀, ∀ t, R < ε k * t → SliceTerm.DetectsAt (𝓣 k) ((W.toEnd k).slice z.2 t))
    (hP : (P.metric z.1.1, P.term z.1.1) ∈ W.continuationData R κ₀)
    (hs : P.HasSliceTerms z.1.1 W R)
    (hz : (P.universal D b fun l _ => f l).IsSolution z) (hx : z.2 ∈ W.withLimits x) {i : ι}
    (hi : b i z.1.1 ≠ 0) (hfz : Surjective (fderiv ℝ f z.1.1))
    {L : (Λ × (ι → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.universal D b fun l _ => f l).IsLinearization z L) : Surjective L := by
  obtain ⟨⟨l, w⟩, A⟩ := z
  have hR := (QuaternionBundle.Ends.pos_of_mem_continuationData hP).le
  have hq := QuaternionBundle.IsSliced.tsum fun i =>
    (QuaternionBundle.Ends.isLate_of_isDetecting hD (w i)).const_smul (b i l)
  exact surjective_universal_of_forall hb hW hM hN hf hz hx hi hfz hL fun p hp hp' =>
    eq_zero_of_detects ((isSolution_withTerms_iff hb).2 hz)
      (isLinearization_withTerms hb hz.isField.1 hL) hM
      (QuaternionBundle.Ends.mem_continuationData_add (c := 1) hP hq fun A x => by
        rw [one_smul, tsum_fintype]
        exact (congrFun (P.addTerms_term _ _ _ _ l A) x).trans
          (congrArg (P.term l A x + ·) (Finset.sum_apply ..))) h𝓣
      (fun Q hQ k => hs.isSymmetricOn_withTerms hb hR hD k hQ) hD hp hp'

/-- **The linearised equation with variable perturbations is onto.** -/
theorem surjective_universal {R : ℝ} (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f) (hD : D.IsDetecting W 𝓣 R)
    (h𝓣 : ∀ k, SliceTerm.Detects (𝓣 k)) {z : (Λ × (ι → X)) × (M → FormSpace)}
    (hP : (P.metric z.1.1, P.term z.1.1) ∈ W.continuationData R) (hs : P.HasSliceTerms z.1.1 W R)
    (hz : (P.universal D b fun l _ => f l).IsSolution z) (hx : z.2 ∈ W.withLimits x) {i : ι}
    (hi : b i z.1.1 ≠ 0) (hfz : Surjective (fderiv ℝ f z.1.1))
    {L : (Λ × (ι → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.universal D b fun l _ => f l).IsLinearization z L) : Surjective L := by
  have hR := (QuaternionBundle.Ends.pos_of_mem_continuationData hP).le
  obtain ⟨r, -, hrR, h1⟩ := hP.1
  exact surjective_universal_of_detectsAt hb hW hM hN hf hD (fun k _ t ht => h𝓣 k _
    ((W.toEnd k).isConnection_slice hz.isField.1 (hR.trans_lt ht)) fun ψ hψ h0 =>
      eq_zero_of_covForm_slice ((isSolution_withTerms_iff hb).2 hz) hR
        (fun x hx => h1 x (hrR.trans hx)) hx (hN k)
          (hs.exists_hasSymmetries_withTerms hb hR hD k) ht hψ h0) hP hs hz hx hi hfz hL

end Family

end FurtherProofs.Orbifold
