/-
The `dd^c` lemma.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Decomposition
import Canon.Lemmas.Manifold.HodgeDecomposition.Local
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Identities
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Orientation

/-!
# The `dd^c` lemma

On a closed Kähler manifold a form that is exact for one of the operators `d` and `d^c` and closed
for the other one is `d d^c` of a form.

## Main results

* `FurtherNotions.WeightFiltration.exists_deriv_conj_eq`: the lemma for operators of a space with an
  inner product that satisfy the Hodge decomposition and the Kähler identity.
* `FurtherNotions.WeightFiltration.IsKahler.exists_extDeriv_eq`: the lemma for forms that are exact
  for `d`.
* `FurtherNotions.WeightFiltration.IsKahler.exists_conjDeriv_eq`: the lemma for forms that are exact
  for `d^c`.
-/

open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherNotions.WeightFiltration

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The `dd^c` lemma for operators.**  Let `D` be a differential with adjoint `δ` and with a Hodge
decomposition, `C` an isometry with inverse `C'`, and let `δ` conjugated by `C` be the commutator of
an operator `Λ` with `D`.  If `D y` is killed by `C' D C`, then it is `D (C' D C) z`. -/
theorem exists_deriv_conj_eq (D δ C C' Λ : V →ₗ[ℝ] V) (hCC' : ∀ v, C (C' v) = v)
    (hC'C : ∀ v, C' (C v) = v) (hC : ∀ u v, ⟪C u, C v⟫ = ⟪u, v⟫) (hD : ∀ v, D (D v) = 0)
    (hadj : ∀ u v, ⟪D u, v⟫ = ⟪u, δ v⟫)
    (hodge : ∀ v, ∃ h a b, D h = 0 ∧ δ h = 0 ∧ v = h + D a + δ b)
    (hK : ∀ v, δ (C v) = C (Λ (D v) - D (Λ v))) (hΛ : ∀ v, Λ (C v) = C (Λ v))
    (hδ : ∀ v, δ (C (C v)) = -C (C (δ v)))
    (hanti : ∀ v, D (C' (D (C v))) = -C' (D (C (D v)))) {y : V} (hy : C' (D (C (D y))) = 0) :
    ∃ z, D y = D (C' (D (C z))) := by
  have hΛ' : ∀ v, Λ (C' v) = C' (Λ v) := fun v => by rw [← hC'C (Λ (C' v)), ← hΛ, hCC']
  -- the second identity
  have hK' : ∀ v, δ v = C' (D (C (Λ v))) - Λ (C' (D (C v))) := fun v => by
    have h1 := congrArg (fun w => C' (C' w)) (hK (C v))
    simp only [hδ, map_neg, hC'C, hΛ, map_sub] at h1
    rw [hΛ', ← neg_sub, ← h1, neg_neg]
  obtain ⟨h, a, b, hDh, hδh, hdec⟩ := hodge (C y)
  -- a form that is harmonic for the conjugated operators is closed
  have hH : D (C' h) = 0 := by
    have h1 : C' (D (C (D (C' h)))) = 0 := by
      rw [← neg_eq_zero, ← hanti, hCC', hDh, map_zero, map_zero]
    have h2 : δ (D (C' h)) = C' (D (C (Λ (D (C' h))))) := by rw [hK', h1, map_zero, sub_zero]
    rw [← inner_self_eq_zero (𝕜 := ℝ), hadj, h2, ← hC, hCC', hCC', real_inner_comm, hadj, hδh,
      inner_zero_right]
  have hy' : D y = D (C' (D (C (C' a)))) + D (C' (δ (C (C' b)))) := by
    rw [hCC', hCC', ← map_add, ← map_add]
    conv_lhs => rw [← hC'C y, hdec, map_add, map_add, map_add, map_add, hH, zero_add]
    rw [← map_add, ← map_add]
  have hc : ∀ v, C' (δ (C v)) = Λ (D v) - D (Λ v) := fun v => by rw [hK, hC'C]
  set b' := C' b
  have hw : D (C' (δ (C b'))) = -C' (δ (C (D b'))) := by
    rw [hc, hc, map_sub, hD, hD, map_zero, sub_zero, zero_sub, neg_neg]
  have hzero : C' (δ (C (D b'))) = 0 := by
    have h1 : C' (D (C (C' (δ (C (D b')))))) = 0 := by
      have h2 := hy
      rw [hy', hw, map_add, map_add, map_add, map_neg, map_neg, map_neg] at h2
      have h3 : C' (D (C (D (C' (D (C (C' a))))))) = 0 := by
        rw [← neg_eq_zero, ← hanti, hCC', hD, map_zero, map_zero]
      rwa [h3, zero_add, neg_eq_zero] at h2
    rw [hCC'] at h1
    have h4 : D (δ (C (D b'))) = 0 := by rw [← hCC' (D (δ (C (D b')))), h1, map_zero]
    have h5 : ⟪δ (C (D b')), δ (C (D b'))⟫ = 0 := by
      rw [← hadj, h4, inner_zero_left]
    rw [inner_self_eq_zero.1 h5, map_zero]
  exact ⟨C' a, by rw [hy', hw, hzero, neg_zero, add_zero]⟩

end Abstract

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

section Total

variable [NeZero n]

variable (g o) in
/-- A local operator on smooth families of forms, as a linear map on the smooth sections. -/
def sectionMap (L : (∀ x : M, FormsAt n x) → ∀ x : M, FormsAt n x) (hL : IsLocalOperator L) :
    (formCharts g o).SmoothSection →ₗ[ℝ] (formCharts g o).SmoothSection where
  toFun s := ⟨L s.1, (mem_sections_formCharts_iff g o _).2
    (hL.isSmooth ((mem_sections_formCharts_iff g o _).1 s.2))⟩
  map_add' s t := Subtype.ext (hL.map_add ((mem_sections_formCharts_iff g o _).1 s.2)
    ((mem_sections_formCharts_iff g o _).1 t.2))
  map_smul' r s := Subtype.ext (hL.map_smul r s.1)

variable (g o) in
/-- The exterior derivative of smooth families of forms. -/
abbrev sectionD : (formCharts g o).SmoothSection →ₗ[ℝ] (formCharts g o).SmoothSection :=
  sectionMap g o totalD isLocalOperator_totalD

variable (g o) in
/-- The codifferential of smooth families of forms. -/
abbrev sectionCodiff : (formCharts g o).SmoothSection →ₗ[ℝ] (formCharts g o).SmoothSection :=
  sectionMap g o (totalCodiff g o) isLocalOperator_totalCodiff

variable [T2Space M] [CompactSpace M]

/-- The codifferential is the adjoint of the derivative, for forms of one degree each. -/
theorem sectionInner_totalD_formSingle {p q : ℕ}
    {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β) :
    (formCharts g o).sectionInner MeasureTheory.volume (totalD (formSingle p α)) (formSingle q β) =
      (formCharts g o).sectionInner MeasureTheory.volume (formSingle p α)
        (totalCodiff g o (formSingle q β)) := by
  have h0 : ∀ k, (0 : ∀ x : M, FormsAt n x) = formSingle k 0 := fun k => funext fun x =>
    (Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) k).symm
  rw [totalD_formSingle]
  cases q with
  | zero =>
    rw [totalCodiff_formSingle_zero, h0 (p + 1), sectionInner_formSingle_of_ne (by omega),
      sectionInner_formSingle_of_ne (by omega)]
  | succ j =>
    rw [totalCodiff_formSingle_succ]
    rcases eq_or_ne p j with rfl | hpj
    · exact formInner_extDeriv_left hα hβ
    · rw [sectionInner_formSingle_of_ne (by omega), sectionInner_formSingle_of_ne hpj]

omit [IsManifold (𝓡 n) ∞ M] [NeZero n] [T2Space M] [CompactSpace M] in
/-- A family of forms is the sum of its components. -/
theorem sum_formSingle (s : ∀ x : M, FormsAt n x) :
    ∑ q ∈ Finset.range (n + 1), formSingle q (fun x => s x q) = s := by
  funext x k
  rw [Finset.sum_apply, Finset.sum_apply]
  have h : ∀ q, q ≠ k → formSingle q (fun x => s x q) x k = 0 := fun q hq =>
    congrFun (formSingle_of_ne hq.symm fun x => s x q) x
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single_of_mem k hk fun q _ hq => h q hq]
    exact congrFun (formSingle_same k fun x => s x k) x
  · have hkn : n < k := by simpa using hk
    rw [Finset.sum_eq_zero fun q hq => h q (ne_of_mem_of_not_mem hq hk)]
    exact (congrFun (eq_zero_of_lt hkn fun x => s x k) x).symm

/-- **The codifferential is the adjoint of the derivative** on families of forms. -/
theorem sectionInner_sectionD (s t : (formCharts g o).SmoothSection) :
    (formCharts g o).sectionInner MeasureTheory.volume (sectionD g o s).1 t.1 =
      (formCharts g o).sectionInner MeasureTheory.volume s.1 (sectionCodiff g o t).1 := by
  let _ := (formCharts g o).normedAddCommGroup MeasureTheory.volume
  let _ := (formCharts g o).innerProductSpace MeasureTheory.volume
  have hsm : ∀ (s : (formCharts g o).SmoothSection) (q : ℕ), IsSmoothForm (𝓡 n) fun x => s.1 x q :=
    fun s => (mem_sections_formCharts_iff g o _).1 s.2
  have hsum : ∀ s : (formCharts g o).SmoothSection,
      s = ∑ q ∈ Finset.range (n + 1), formSection g o _ (hsm s q) := fun s => Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_formSingle s.1).symm
  let a := fun q => formSection g o _ (hsm s q)
  let b := fun q => formSection g o _ (hsm t q)
  have hab : ∀ p q, ⟪sectionD g o (a p), b q⟫ = ⟪a p, sectionCodiff g o (b q)⟫ := fun p q =>
    sectionInner_totalD_formSingle (hsm s p) (hsm t q)
  have h1 : sectionD g o s = ∑ p ∈ Finset.range (n + 1), sectionD g o (a p) :=
    (congrArg _ (hsum s)).trans (map_sum _ _ _)
  have h2 : sectionCodiff g o t = ∑ q ∈ Finset.range (n + 1), sectionCodiff g o (b q) :=
    (congrArg _ (hsum t)).trans (map_sum _ _ _)
  have h3 : ⟪sectionD g o s, t⟫ = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      ⟪sectionD g o (a p), b q⟫ := by
    rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (congrArg (inner ℝ (sectionD g o (a p))) (hsum t)).trans (inner_sum _ _ _)
  have h4 : ⟪s, sectionCodiff g o t⟫ = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      ⟪a p, sectionCodiff g o (b q)⟫ := by
    refine (congrArg (fun r => inner ℝ r (sectionCodiff g o t)) (hsum s)).trans ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h2, inner_sum]
  refine Eq.trans h3 (Eq.trans ?_ h4.symm)
  simp only [hab]

omit [NeZero n] [T2Space M] [CompactSpace M] in
/-- The complex structure on forms of all degrees is a local operator. -/
theorem isLocalOperator_totalRotate {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : CommutesWithCharts A M) :
    IsLocalOperator (totalRotate A : (∀ x : M, FormsAt n x) → _) where
  congr h := by
    have hx := h.self_of_nhds
    funext q
    exact congrArg (fun w => ContinuousAlternatingMap.compContinuousLinearMap w _) (congrFun hx q)
  isSmooth hs q := isSmoothForm_rotate hA (hs q)
  map_add _ _ := rfl
  map_smul _ _ := rfl

omit [T2Space M] [CompactSpace M] in
/-- The contraction with the two-form is a local operator. -/
theorem isLocalOperator_contractKahler (hM : CommutesWithCharts J M) :
    IsLocalOperator (contractKahler J g o) where
  congr h := by
    unfold contractKahler
    rw [h.self_of_nhds]
  isSmooth hs := isSmoothForm_contractKahler hM hs
  map_add {s t} _ _ := funext fun x => by
    simp only [contractKahler, Pi.add_apply, map_add]
  map_smul r s := funext fun x => by
    simp only [contractKahler, Pi.smul_apply, map_smul]

/-- The complex structure is an isometry of families of forms. -/
theorem IsKahler.sectionInner_totalRotate (h : IsKahler J g) (s t : ∀ x : M, FormsAt n x) :
    (formCharts g o).sectionInner MeasureTheory.volume (totalRotate J s) (totalRotate J t) =
      (formCharts g o).sectionInner MeasureTheory.volume s t := by
  have hd : (formCharts g o).innerDensity (totalRotate J s) (totalRotate J t) =
      (formCharts g o).innerDensity s t := funext fun x => by
    have hL := isPosOrthoFrame_positiveFrameMap (g := g) (o := o)
      (mem_extChartAt_source (I := 𝓡 n) x)
    refine congrArg (volumeDensity g o x * ·) ?_
    refine (congrArg₂ (inner ℝ) (pointCoeff_totalRotate hL.isInvertible s)
      (pointCoeff_totalRotate hL.isInvertible t)).trans ?_
    set K := frameConj J (positiveFrameMap g o x x)
    rw [inner_pull_left (T := -K) fun i j => by
      rw [h.frameConj_skew hL i j, _root_.neg_apply, PiLp.neg_apply], FormCoeff.pull_pull]
    have hK : K.comp (-K) = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun v => by
      show K (-K v) = v
      rw [map_neg, h.frameConj_frameConj hL, neg_neg]
    rw [hK, FormCoeff.pull_id]
    rfl
  rw [DiracSystem.SectionCharts.sectionInner, DiracSystem.SectionCharts.sectionInner, hd]

omit [T2Space M] [CompactSpace M] in
/-- The contraction with the two-form commutes with the complex structure. -/
theorem IsKahler.contractKahler_totalRotate (h : IsKahler J g) (s : ∀ x : M, FormsAt n x) :
    contractKahler J g o (totalRotate J s) = totalRotate J (contractKahler J g o s) :=
  funext fun x => by
    have hL := isPosOrthoFrame_positiveFrameMap (g := g) (o := o)
      (mem_extChartAt_source (I := 𝓡 n) x)
    refine pointCoeff_injective hL.isInvertible ?_
    rw [pointCoeff_contractKahler hL, pointCoeff_totalRotate hL.isInvertible,
      pointCoeff_totalRotate hL.isInvertible, pointCoeff_contractKahler hL]
    exact dualLefschetz_pull (h.inner_frameConj hL) (fun _ => rfl) _

omit [IsManifold (𝓡 n) ∞ M] [NeZero n] [T2Space M] [CompactSpace M] in
/-- The square of a complex structure on forms of one degree is a sign. -/
theorem totalRotate_totalRotate (hJ : ∀ v, J (J v) = -v) (s : ∀ x : M, FormsAt n x) (x : M)
    (q : ℕ) : totalRotate J (totalRotate J s) x q = (-1 : ℝ) ^ q • s x q :=
  ContinuousAlternatingMap.ext fun v => by
    refine Eq.trans ?_ (((s x q).toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) v).trans
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl))
    exact congrArg (s x q) (funext fun i => (hJ (v i)).trans (neg_one_smul ℝ (v i)).symm)

omit [NeZero n] [T2Space M] [CompactSpace M] in
/-- The codifferential anticommutes with the square of a complex structure. -/
theorem totalCodiff_totalRotate_totalRotate (hJ : ∀ v, J (J v) = -v) (s : ∀ x : M, FormsAt n x) :
    totalCodiff g o (totalRotate J (totalRotate J s)) =
      -totalRotate J (totalRotate J (totalCodiff g o s)) := by
  funext x q
  have h1 : (fun y => totalRotate J (totalRotate J s) y (q + 1)) =
      (-1 : ℝ) ^ (q + 1) • fun y => s y (q + 1) :=
    funext fun y => totalRotate_totalRotate hJ s y (q + 1)
  show codiff g o q (fun y => totalRotate J (totalRotate J s) y (q + 1)) x =
    -totalRotate J (totalRotate J (totalCodiff g o s)) x q
  rw [h1, codiff_smul, totalRotate_totalRotate hJ, pow_succ, mul_neg_one]
  exact neg_smul ((-1 : ℝ) ^ q) (totalCodiff g o s x q)

/-- **The Hodge decomposition** of families of forms. -/
theorem exists_sectionD_add_sectionCodiff (v : (formCharts g o).SmoothSection) :
    ∃ h a b, sectionD g o h = 0 ∧ sectionCodiff g o h = 0 ∧
      v = h + sectionD g o a + sectionCodiff g o b := by
  let _ := (formCharts g o).normedAddCommGroup MeasureTheory.volume
  let _ := (formCharts g o).innerProductSpace MeasureTheory.volume
  obtain ⟨p, hp, u, hpq⟩ := (isDirac_totalOperator g o).exists_mem_ker_add_apply v
  have hh := mem_harmonicForms_of_totalOperator_eq_zero (LinearMap.mem_ker.1 hp)
  refine ⟨p, u, u, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · funext x q
    match q with
    | 0 => rfl
    | j + 1 => exact congrFun (hh j).2.1 x
  · funext x q
    exact congrFun (codiff_eq_zero_of_mem_harmonicForms (hh (q + 1))) x
  · rw [hpq, add_assoc]
    rfl

omit [NeZero n] [T2Space M] [CompactSpace M] in
/-- The operators `d` and `d^c` anticommute on families of forms. -/
theorem totalD_totalRotate_totalD (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v)
    {s : ∀ x : M, FormsAt n x} (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) :
    totalD (totalRotate (-J) (totalD (totalRotate J s))) =
      -totalRotate (-J) (totalD (totalRotate J (totalD s))) := by
  have h0 : extDeriv (𝓡 n) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ) = 0 := by
    simpa using extDeriv_smul (I := 𝓡 n) (k := 0) (V := ℝ) 0
      (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ)
  funext x q
  match q with
  | 0 => exact neg_zero.symm
  | 1 =>
    refine (congrFun h0 x).trans ?_
    refine Eq.trans neg_zero.symm (congrArg (- ·) ?_)
    refine Eq.trans ?_ (congrArg (fun w : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ =>
      rotate (-J) w x) h0.symm)
    rfl
  | j + 2 => exact congrFun (extDeriv_conjDeriv hM hJ (hs j)) x

/-- **The `dd^c` lemma** on families of forms. -/
theorem IsKahler.exists_totalD_eq (o : Manifold.Orientation (𝓡 n) M) (h : IsKahler J g)
    {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q)
    (h0 : totalRotate (-J) (totalD (totalRotate J (totalD s))) = 0) :
    ∃ t : ∀ x : M, FormsAt n x, (∀ q, IsSmoothForm (𝓡 n) fun x => t x q) ∧
      totalD s = totalD (totalRotate (-J) (totalD (totalRotate J t))) := by
  let _ := (formCharts g o).normedAddCommGroup MeasureTheory.volume
  let _ := (formCharts g o).innerProductSpace MeasureTheory.volume
  have hsm : ∀ s : (formCharts g o).SmoothSection, ∀ q, IsSmoothForm (𝓡 n) fun x => s.1 x q :=
    fun s => (mem_sections_formCharts_iff g o _).1 s.2
  have hc := isLocalOperator_totalRotate h.commutes
  have hc' := isLocalOperator_totalRotate h.commutes.neg
  have hΛ := isLocalOperator_contractKahler (g := g) (o := o) h.commutes
  obtain ⟨t, ht⟩ := exists_deriv_conj_eq (sectionD g o) (sectionCodiff g o)
    (sectionMap g o _ hc) (sectionMap g o _ hc') (sectionMap g o _ hΛ)
    (fun v => Subtype.ext (funext fun x => funext fun q => congrFun
      (rotate_rotate_eq (fun v => by simp [h.apply_apply]) _) x))
    (fun v => Subtype.ext (funext fun x => funext fun q => congrFun
      (rotate_rotate_eq (fun v => by simp [h.apply_apply]) _) x))
    (fun u v => h.sectionInner_totalRotate u.1 v.1)
    (fun v => Subtype.ext (funext fun x =>
      HasSmoothGerm.totalD_totalD ⟨v.1, hsm v, Eventually.of_forall fun _ => rfl⟩))
    sectionInner_sectionD exists_sectionD_add_sectionCodiff
    (fun v => Subtype.ext (h.totalCodiff_totalRotate (hsm v)))
    (fun v => Subtype.ext (h.contractKahler_totalRotate v.1))
    (fun v => Subtype.ext (totalCodiff_totalRotate_totalRotate h.apply_apply v.1))
    (fun v => Subtype.ext (totalD_totalRotate_totalD h.commutes h.apply_apply (hsm v)))
    (y := ⟨s, (mem_sections_formCharts_iff g o _).2 hs⟩) (Subtype.ext h0)
  exact ⟨t.1, hsm t, congrArg Subtype.val ht⟩

end Total

section Forms

variable [T2Space M] [CompactSpace M] {k : ℕ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] in
/-- The complex structure on a form of one degree. -/
theorem totalRotate_formSingle (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    totalRotate A (formSingle k η) = formSingle k (rotate A η) := by
  funext x q
  rcases eq_or_ne q k with rfl | hq
  · have h1 := formSingle_same q η
    have h2 := congrFun (formSingle_same q (rotate A η)) x
    refine Eq.trans ?_ h2.symm
    exact congrArg (fun w : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ => rotate A w x) h1
  · have h1 := formSingle_of_ne hq η
    have h2 := congrFun (formSingle_of_ne hq (rotate A η)) x
    refine Eq.trans ?_ h2.symm
    exact congrArg (fun w : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ => rotate A w x) h1

/-- An exact form that is killed by `d^c`, on forms of all degrees. -/
theorem IsKahler.exists_totalD_formSingle [NeZero n] (h : IsKahler J g)
    {y : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hy : IsSmoothForm (𝓡 n) y)
    (hd : conjDeriv J (extDeriv (𝓡 n) y) = 0) :
    ∃ t : ∀ x : M, FormsAt n x, (∀ q, IsSmoothForm (𝓡 n) fun x => t x q) ∧
      formSingle (k + 1) (extDeriv (𝓡 n) y) =
        totalD (totalRotate (-J) (totalD (totalRotate J t))) := by
  obtain ⟨o⟩ := h.commutes.nonempty_orientation h.apply_apply
  rw [← totalD_formSingle]
  refine h.exists_totalD_eq o (isSmoothForm_formSingle hy) ?_
  rw [totalD_formSingle, totalRotate_formSingle, totalD_formSingle, totalRotate_formSingle]
  refine (congrArg (formSingle (k + 2)) hd).trans ?_
  exact funext fun x => Pi.single_zero (M := fun q => TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) (k + 2)

/-- **The `dd^c` lemma**: on a closed Kähler manifold an exact form that is killed by `d^c` is
`d d^c` of a form. -/
theorem IsKahler.exists_extDeriv_eq (h : IsKahler J g)
    {y : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hy : IsSmoothForm (𝓡 n) y)
    (hd : conjDeriv J (extDeriv (𝓡 n) y) = 0) :
    ∃ z : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) z ∧
      extDeriv (𝓡 n) y = extDeriv (𝓡 n) (conjDeriv J z) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, isSmoothForm_zero, (eq_zero_of_lt (by omega) _).trans
      (eq_zero_of_lt (by omega) _).symm⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨t, ht, hyt⟩ := h.exists_totalD_formSingle hy hd
  refine ⟨fun x => t x k, ht k, (formSingle_same (k + 2) _).symm.trans ?_⟩
  exact funext fun x => congrFun (congrFun hyt x) (k + 2)

/-- A function with `d^c d f = 0` on a closed Kähler manifold has `d f = 0`. -/
theorem IsKahler.extDeriv_eq_zero (h : IsKahler J g)
    {f : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ} (hf : IsSmoothForm (𝓡 n) f)
    (hd : conjDeriv J (extDeriv (𝓡 n) f) = 0) : extDeriv (𝓡 n) f = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact eq_zero_of_lt (by omega) _
  have : NeZero n := ⟨hn⟩
  obtain ⟨t, ht, hft⟩ := h.exists_totalD_formSingle hf hd
  have h0 : extDeriv (𝓡 n) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ) = 0 := by
    simpa using extDeriv_smul (I := 𝓡 n) (k := 0) (V := ℝ) 0
      (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ)
  refine (formSingle_same 1 _).symm.trans (Eq.trans ?_ h0)
  exact funext fun x => congrFun (congrFun hft x) 1

omit [T2Space M] [CompactSpace M] in
/-- A Kähler metric is one for the conjugate complex structure. -/
theorem IsKahler.neg (h : IsKahler J g) : IsKahler (-J) g where
  apply_apply v := by simp [h.apply_apply]
  commutes := h.commutes.neg
  inner_apply x u v := by
    have h1 : ∀ (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (a b),
        B (-a) (-b) = B a b := fun B a b => by simp
    exact (h1 _ _ _).trans (h.inner_apply x u v)
  closed c u v w := by
    rw [← neg_eq_zero, ← h.closed c u v w]
    simp only [_root_.neg_apply, map_neg]
    ring

omit [T2Space M] [CompactSpace M] in
/-- The operator `d^c` of the conjugate complex structure on the rotated form. -/
theorem conjDeriv_neg_extDeriv (y : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    conjDeriv (-J) (extDeriv (𝓡 n) (rotate J y)) =
      rotate J (extDeriv (𝓡 n) (conjDeriv J y)) := by
  rw [conjDeriv, neg_neg]
  rfl

/-- **The `dd^c` lemma** with the two operators exchanged. -/
theorem IsKahler.exists_conjDeriv_eq (h : IsKahler J g)
    {y : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hy : IsSmoothForm (𝓡 n) y)
    (hd : extDeriv (𝓡 n) (conjDeriv J y) = 0) :
    ∃ z : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) z ∧
      conjDeriv J y = extDeriv (𝓡 n) (conjDeriv J z) := by
  obtain ⟨z, hz, hyz⟩ := h.neg.exists_extDeriv_eq (isSmoothForm_rotate h.commutes hy) (by
    rw [conjDeriv_neg_extDeriv, hd]
    rfl)
  have hz' := isSmoothForm_rotate h.commutes.neg hz
  refine ⟨(-1 : ℝ) • rotate (-J) z, hz'.const_smul _, ?_⟩
  have h1 : conjDeriv J y = conjDeriv J (extDeriv (𝓡 n) (rotate (-J) z)) := by
    rw [conjDeriv, hyz, conjDeriv, neg_neg]
    rfl
  rw [h1, ← neg_neg (conjDeriv J _), ← extDeriv_conjDeriv h.commutes h.apply_apply hz', conjDeriv,
    conjDeriv, rotate_smul, Manifold.extDeriv_smul, rotate_smul, Manifold.extDeriv_smul,
    neg_one_smul]

/-- A function with `d d^c f = 0` on a closed Kähler manifold has `d^c f = 0`. -/
theorem IsKahler.conjDeriv_eq_zero (h : IsKahler J g)
    {f : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ} (hf : IsSmoothForm (𝓡 n) f)
    (hd : extDeriv (𝓡 n) (conjDeriv J f) = 0) : conjDeriv J f = 0 := by
  rw [conjDeriv, h.neg.extDeriv_eq_zero (isSmoothForm_rotate h.commutes hf) (by
    rw [conjDeriv_neg_extDeriv, hd]
    rfl)]
  rfl

end Forms

end FurtherNotions.WeightFiltration

end
